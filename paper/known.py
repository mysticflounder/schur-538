"""Statistics of all known 545-words: scan the ledger and word lists, print a report.

  known.py --db LEDGER.db [--words LIST.txt ...] [--full] [--write-known] [--json]
                                             (needs numpy and scipy; run landscape.py first)

--full adds the dilate statistics (slower). --full --write-known replaces known.json, which feeds
the numbers and two figures of the paper. The database is opened read-only; --db is not needed when
--words is given. Every word is checked again (proper, six colours, named in order of first use) and
matched with the 23 patterns of landscape.json. The run stops if a word fails or has no pattern.
"""
import argparse
import json
import os
import sqlite3
import sys
import time
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

from align import latest_start, nested_orders
from landscape import corpus
from mirrors import zero_sum_free
from words import HERE

CHUNK = 10000
N = 545


def load_patterns():
    """For each family, the fixed positions of each of its six colours."""
    cores = json.loads((HERE / "landscape.json").read_text())["cores"]
    assert len(cores) == 23 and all(len(p) == N for p in cores)
    return [[np.array([i for i, x in enumerate(p) if x == c]) for c in "012345"] for p in cores]


def families(a, patterns):
    """The family number 1..23 of each word, up to the names of the colours."""
    out = np.zeros(len(a), int)
    for number, classes in enumerate(patterns, 1):
        names = np.stack([a[:, c[0]] for c in classes], 1)
        good = (np.diff(np.sort(names, axis=1), axis=1) > 0).all(1)
        for k, c in enumerate(classes):
            rows = np.flatnonzero(good)
            good[rows] = (a[np.ix_(rows, c)] == names[rows, k:k + 1]).all(1)
        if (out[good] != 0).any():
            raise ValueError("a word matches two families")
        out[good] = number
    return out


def block(job):
    rows, stored, full = job
    if any(len(r) != N for r in rows):
        raise ValueError("a word does not have 545 letters")
    a = np.frombuffer("".join(rows).encode("ascii"), dtype=np.uint8).reshape(len(rows), N) - 48
    first = np.stack([(a == k).argmax(1) for k in range(1, 7)], 1)
    if a.min() != 1 or a.max() != 6 or not (np.diff(first, axis=1) > 0).all() \
            or not all((a == k).any(1).all() for k in range(1, 7)):
        raise ValueError("a word is not a six-colouring named in order of first use")
    (m, b, low), bad = corpus(a)
    if bad:
        raise ValueError(f"{bad} words are not proper")
    family = families(a, load_patterns())
    if (family == 0).any():
        raise ValueError(f"{int((family == 0).sum())} words belong to no family, first: "
                         + rows[int(np.flatnonzero(family == 0)[0])])
    differ = sum(s is not None and s != f for s, f in zip(stored, family.tolist()))
    free = sum(int(zero_sum_free(a[s:s + 4000]).sum()) for s in range(0, len(a), 4000))
    start = Counter(latest_start(a).tolist()) if full else Counter()
    nested = nested_orders(a) if full else (0, 0)
    return (len(rows), Counter(zip(m.tolist(), b.tolist())), Counter(low.tolist()),
            Counter(family.tolist()), free, differ, sum(s is None for s in stored), start, nested)


def read(path, extra, lengths):
    """Yield (words, stored families) in chunks: the ledger, then the listed words that it lacks."""
    rows, stored, table = [], [], []
    if path:
        db = sqlite3.connect(f"{path.resolve().as_uri()}?mode=ro", uri=True)
        table = db.execute(
            "SELECT length, family, CASE WHEN length = 545 THEN canonical_word END FROM verified_coloring")
    for length, family, word in table:
        lengths[length] += 1
        if length != N:
            continue
        extra.discard(word)
        rows.append(word)
        stored.append(family)
        if len(rows) == CHUNK:
            yield rows, stored
            rows, stored = [], []
    if rows:
        yield rows, stored
    rest = sorted(extra)
    for s in range(0, len(rest), CHUNK):
        yield rest[s:s + CHUNK], [0] * len(rest[s:s + CHUNK])


def scan(args):
    listed = {x for p in args.words for x in p.read_text().split("\n") if x and x[0] != "#"}
    extra, lengths = set(listed), Counter()
    words = free = differ = unlabelled = 0
    pairs, low, family, start = (Counter() for _ in range(4))
    nested = [0, 0]
    begin = time.time()
    with ProcessPoolExecutor(args.workers) as pool:
        waiting = deque()

        def take():
            nonlocal words, free, differ, unlabelled
            n, p, l, f, g, d, u, s, o = waiting.popleft().result()
            words, free, differ, unlabelled = words + n, free + g, differ + d, unlabelled + u
            for total, part in zip((pairs, low, family, start), (p, l, f, s)):
                total.update(part)
            nested[:] = [x + y for x, y in zip(nested, o)]
            if words // 500000 != (words - n) // 500000:
                print(f"{words:,} words, {time.time() - begin:.0f} s", file=sys.stderr)

        for rows, stored in read(args.db, extra, lengths):
            waiting.append(pool.submit(block, (rows, stored, args.full)))
            if len(waiting) >= 3 * args.workers:
                take()
        while waiting:
            take()
    in_db = lengths[N]
    splits = Counter()
    for (m, _), n in pairs.items():
        splits[m] += n
    out = {"words": words, "m_b": sorted([m, b, n] for (m, b), n in pairs.items()), "m_hist": sorted(splits.items()),
           "least_blockers": sorted(low.items()), "pattern_of_words": sorted(family.items())}
    if args.full:
        out |= {"latest_start": sorted(start.items()), "nested_orders": nested}
    out["with_sum_free_punctured_mirror"] = free
    ledger = {"database": str(args.db), "date": time.strftime("%Y-%m-%d"), "lengths": sorted(lengths.items()),
              "words_in_database": in_db, "listed": len(listed), "listed_only": words - in_db,
              "stored_family_differs": differ - (words - in_db), "stored_family_missing": unlabelled}
    return out, ledger


def report(out, ledger):
    n, show = out["words"], lambda c: "  ".join(f"{k}: {v:,}" for k, v in c)
    print(f"{ledger['database']}, {ledger['date']}")
    print(f"545-words: {n:,} ({ledger['words_in_database']:,} in the database, {ledger['listed_only']:,} only in the lists)")
    print("all rows by length:", show(ledger["lengths"]))
    s, b = [m for m, _, _ in out["m_b"]], [b for _, b, _ in out["m_b"]]
    print(f"split pairs: {min(s)} to {max(s)}   modular sums: {min(b)} to {max(b)}")
    few = sum(v for m, v in out["m_hist"] if m <= 6)
    m, b, top = max(out["m_b"], key=lambda x: x[2])
    print(f"at most six split pairs: {few:,} ({100 * few / n:.1f} %)")
    print(f"most frequent: {m} split pairs with {b} modular sums, {top:,} words")
    free = out["with_sum_free_punctured_mirror"]
    print(f"punctured mirror without modular sum: {free:,}; with one: {n - free:,}")
    print("least number of blocking pairs of a colour at 546:", out["least_blockers"][0][0])
    print("words by split pairs:", show(out["m_hist"]))
    print("words by family:", show(out["pattern_of_words"]))
    print(f"family column: {ledger['stored_family_differs']:,} differ, {ledger['stored_family_missing']:,} missing")
    if "latest_start" in out:
        print("latest first position of a colour over all dilates:", show(out["latest_start"]))
        print("dilates with a colour that starts at 158: {:,}, proper: {:,}".format(*out["nested_orders"]))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--db", type=Path, metavar="LEDGER")
    p.add_argument("--words", type=Path, action="append", default=[], metavar="LIST")
    p.add_argument("--full", action="store_true")
    p.add_argument("--write-known", action="store_true")
    p.add_argument("--json", action="store_true")
    p.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 1))
    args = p.parse_args()
    if args.write_known and not args.full:
        p.error("--write-known needs --full")
    if not args.db and not args.words:
        p.error("give --db or --words")
    out, ledger = scan(args)
    if args.json:
        print(json.dumps(out | {"ledger": ledger}))
    else:
        report(out, ledger)
    if args.write_known:
        target = HERE / "known.json"
        part = target.with_suffix(".json.part")
        part.write_text(json.dumps(out) + "\n")
        part.replace(target)
        print(f"wrote {target}", file=sys.stderr)


if __name__ == "__main__":
    main()
