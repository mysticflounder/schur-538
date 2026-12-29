"""Put every 545-word and every locked pattern in nested coordinates; write align.json.

usage: align.py [WORDS.txt ...]    (needs numpy and scipy; run landscape.py first)
Without word lists the counts over the lists are kept from the previous run.

For a word c and a unit u mod 546 let s(u) be the largest first position of a colour in the
dilate i -> c(u i). The nested coordinates of c are those of a unit with the largest s(u).
"""
import json
import sys
from collections import Counter

import numpy as np
from scipy.optimize import linear_sum_assignment

from landscape import M, UNITS, read
from words import DATA, HERE, dilate, load, proper_prefix

IDX = np.arange(1, M)


def latest_start(a):
    """For each word, the largest first position of a colour over all unit dilates."""
    best = np.zeros(len(a), int)
    for u in UNITS:
        img = a[:, u * IDX % M - 1]
        first = np.stack([(img == k).argmax(1) for k in range(1, 7)], 1) + 1
        best = np.maximum(best, first.max(1))
    return best


def nested_orders(a, start=158):
    """Dilates in which a colour starts at the given position: how many, and how many are proper."""
    count = proper = 0
    for u in UNITS:
        img = a[:, u * IDX % M - 1]
        first = np.stack([(img == k).argmax(1) for k in range(1, 7)], 1) + 1
        rows = img[first.max(1) == start]
        count += len(rows)
        for x in range(1, 273):
            if not len(rows):
                break
            y = np.arange(x, 546 - x)
            c = rows[:, x - 1:x]
            rows = rows[~((rows[:, y - 1] == c) & (rows[:, x + y - 1] == c)).any(1)]
        proper += len(rows)
    return count, proper


def nested_unit(c):
    """The unit with the largest first position of a colour; ties go to the longer proper prefix."""
    key = lambda u: (max(dilate(c, u, M).index(k) for k in range(1, 7)), proper_prefix(dilate(c, u, M)))
    return max(UNITS, key=key)


def match(p, ref):
    """Renaming of p that agrees most with ref (0 = no letter): agreements, conflicts, renaming."""
    t = np.zeros((7, 7), int)
    np.add.at(t, (p, ref), 1)
    t = t[1:, 1:]
    i, j = linear_sum_assignment(-t)
    agree = int(t[i, j].sum())
    return agree, int(t.sum()) - agree, [0] + [int(k) + 1 for k in j]


if __name__ == "__main__":
    W = load()
    old = HERE / "align.json"
    out = {}
    if sys.argv[1:]:
        _, a = read(sys.argv[1:])
        out["latest_start"] = sorted((int(s), n) for s, n in Counter(latest_start(a)).items())
        out["nested_orders"] = nested_orders(a)
    else:
        out.update({k: json.loads(old.read_text())[k] for k in ("latest_start", "nested_orders")})
    names = ("eser545", "goyal545", "stored")
    out["nested_unit"] = {k: nested_unit(W[k]) for k in names}
    ref = np.array(dilate(W["stored"], out["nested_unit"]["stored"], M)[1:])
    out["nested"] = {}
    for k in names:
        d = dilate(W[k], out["nested_unit"][k], M)
        agree, _, rename = match(np.array(d[1:]), ref)
        out["nested"][k] = {"word": "".join(str(rename[x]) for x in d[1:]), "agree": agree,
                            "prefix": proper_prefix(d)}
    box = np.array([0] + [int(s) if len(s) == 1 else 0 for s in (DATA / "public/box.txt").read_text().split()])
    key = lambda u: (match(box[u * IDX % M], ref)[1], -match(box[u * IDX % M], ref)[0])
    out["box_unit"] = min(UNITS, key=key)
    out["box_conflicts"] = key(out["box_unit"])[0]
    out["patterns"] = []
    for core in json.loads((HERE / "landscape.json").read_text())["cores"]:
        p = np.array([0] + [0 if ch == "." else int(ch) + 1 for ch in core])
        best = None
        for u in UNITS:
            q = p[u * IDX % M]
            agree, conflict, rename = match(q, ref)
            if best is None or (conflict, -agree) < best[:2]:
                best = (conflict, -agree, u, "".join(str(rename[x]) for x in q))
        out["patterns"].append({"conflicts": best[0], "agree": -best[1], "unit": best[2], "row": best[3]})
    old.write_text(json.dumps(out) + "\n")
    print(out["latest_start"], out["nested_orders"], out["nested_unit"], out["box_unit"], out["box_conflicts"])
    print({k: (v["agree"], v["prefix"]) for k, v in out["nested"].items()})
    print([(p["conflicts"], p["agree"]) for p in out["patterns"]])
