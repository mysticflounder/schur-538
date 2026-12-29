"""Statistics of all known 545-words, computed in parallel; write known.json.

usage: known.py SCAN.py WORDS.txt [WORDS2.txt ...]     (needs numpy and scipy; run landscape.py first)

The words come from our ledgers of verified colourings together with the two public lists. Every
word is checked again here. The counts are those of landscape.py, align.py and mirrors.py.
"""
import json
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

from align import latest_start, nested_orders
from landscape import corpus, patterns
from mirrors import zero_sum_free
from words import HERE

CHUNK = 20000


def block(job):
    scan, rows = job
    a = np.frombuffer("".join(rows).encode(), dtype=np.uint8).reshape(len(rows), 545) - 48
    assert a.min() == 1 and a.max() == 6
    # the colours are named in the order of first use, so distinct rows are distinct partitions
    first = np.stack([(a == k).argmax(1) for k in range(1, 7)], 1)
    assert (np.diff(first, axis=1) > 0).all() and all((a == k).any(1).all() for k in range(1, 7))
    (m, b, low), bad = corpus(a)
    assert bad == 0 and (2 * b <= m * (m + 1)).all()
    mod, cores = patterns(scan)
    match = mod.matcher(cores)
    free = sum(int(zero_sum_free(a[s:s + 4000]).sum()) for s in range(0, len(a), 4000))
    pairs = Counter(zip(m.tolist(), b.tolist()))
    return (pairs, Counter(low.tolist()), Counter(match(r.encode()) for r in rows),
            Counter(latest_start(a).tolist()), nested_orders(a), free)


if __name__ == "__main__":
    scan, *paths = sys.argv[1:]
    rows = sorted({x for p in paths for x in Path(p).read_text().split("\n") if x and x[0] != "#"})
    jobs = [(scan, rows[s:s + CHUNK]) for s in range(0, len(rows), CHUNK)]
    totals = [Counter() for _ in range(4)]
    orders, free = [0, 0], 0
    with ProcessPoolExecutor(10) as pool:
        for *counts, nested, good in pool.map(block, jobs):
            for t, c in zip(totals, counts):
                t.update(c)
            orders = [x + y for x, y in zip(orders, nested)]
            free += good
    pairs, low, family, start = totals
    hist = Counter()
    for (m, _), n in pairs.items():
        hist[m] += n
    out = {"words": len(rows), "m_b": sorted([m, b, n] for (m, b), n in pairs.items()), "m_hist": sorted(hist.items()),
           "least_blockers": sorted(low.items()), "pattern_of_words": sorted(family.items()),
           "latest_start": sorted(start.items()), "nested_orders": orders, "with_sum_free_punctured_mirror": free}
    (HERE / "known.json").write_text(json.dumps(out) + "\n")
    print({k: v for k, v in out.items() if k != "m_b"})
    print("s", min(hist), max(hist), "B", min(b for _, b in pairs), max(b for _, b in pairs))
