"""Compute the statistics of the public list of 545-words and of the 23 locked patterns.

usage: landscape.py SCAN.py WORDS.txt [WORDS2.txt ...]   (needs numpy and scipy; writes landscape.json)
SCAN.py is research/edit-bound-545/scan.py of schur-numbers-research; it builds the 23 patterns.
"""
import importlib.util
import json
import sys
from collections import Counter
from math import gcd
from pathlib import Path

import numpy as np
from scipy.optimize import linear_sum_assignment

from words import HERE, dilate, load, proper_prefix

M = 546
UNITS = [u for u in range(1, M) if gcd(u, M) == 1]


def read(paths):
    rows = set()
    sizes = []
    for p in paths:
        lines = [l for l in Path(p).read_text().split("\n") if l and l[0] != "#"]
        sizes.append(len(lines))
        rows.update(lines)
    rows = sorted(rows)
    a = np.frombuffer("".join(rows).encode(), dtype=np.uint8).reshape(len(rows), 545) - 48
    assert a.min() == 1 and a.max() == 6
    return sizes, a


def corpus(a):
    """Splits, unordered modular sums, blockers at 546 and proper check for each word."""
    m, b, low, bad = [], [], [], 0
    for s in range(0, len(a), 4000):
        c = a[s:s + 4000]
        n = len(c)
        rev = c[:, ::-1]                       # letter 546 - i
        match = c == rev
        m.append((~match[:, :272]).sum(1))
        total = np.zeros(n, int)
        blocks = np.zeros((n, 6), int)
        ordinary = np.zeros(n, int)
        for k in range(1, 7):
            x = np.zeros((n, 1100), np.float32)
            x[:, 1:546] = c == k
            blocks[:, k - 1] = (match[:, :273] & (c[:, :273] == k)).sum(1)
            f = np.fft.rfft(x, axis=1)
            conv = np.rint(np.fft.irfft(f * f, n=1100, axis=1)).astype(int)
            ordinary += (conv[:, 1:546] * (x[:, 1:546] > 0)).sum(1)
            wrap = conv[:, 547:1092]           # sums z + 546, z = 1..545
            total += (wrap * (x[:, 1:546] > 0)).sum(1)
            # doubles y + y = z + 546 are counted once; pairs twice
            y = np.arange(274, 546)
            total += ((x[:, 274:546] > 0) & (x[:, 2 * y - 546] > 0)).sum(1)
        bad += int((ordinary > 0).sum())
        assert (total % 2 == 0).all()
        b.append(total // 2)
        low.append(blocks.min(1))
    return map(np.concatenate, (m, b, low)), bad


def distance(p, q):
    """Fewest changed letters between p and an image of q under a unit and a renaming."""
    p, q = np.array(p[1:]), np.array(q)
    best = (546, 0)
    idx = np.arange(1, 546)
    for u in UNITS:
        r = q[u * idx % M]
        table = np.zeros((7, 7), int)
        np.add.at(table, (p, r), 1)
        i, j = linear_sum_assignment(-table[1:, 1:])
        best = min(best, (545 - int(table[1:, 1:][i, j].sum()), u))
    return best


def patterns(scan):
    spec = importlib.util.spec_from_file_location("scan", scan)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    first = {}
    for k, p in enumerate(mod.patterns()):
        first.setdefault(p, k)
    cores = list(first)
    return mod, cores


if __name__ == "__main__":
    scan, *paths = sys.argv[1:]
    W = load()
    out = {}
    sizes, a = read(paths)
    out["list_sizes"], out["words"] = sizes, len(a)
    (m, b, low), bad = corpus(a)
    assert bad == 0
    out["m_b"] = sorted([int(x), int(y), n] for (x, y), n in Counter(zip(m, b)).items())
    out["m_hist"] = sorted((int(x), n) for x, n in Counter(m).items())
    out["least_blockers"] = sorted((int(x), n) for x, n in Counter(low).items())
    out["bound_ok"] = bool((2 * b <= m * (m + 1)).all())
    mod, cores = patterns(scan)
    out["cores"] = [p.decode() for p in cores]
    match = mod.matcher(cores)
    count = Counter(match(bytes(r + 48)) for r in a)
    out["pattern_of_words"] = sorted(count.items())
    out["pattern_images"] = {}
    for name in ("eser545", "goyal545", "ours545"):
        row = []
        for u in UNITS:
            d = dilate(W[name], u, M)
            if proper_prefix(d) == 545:
                row.append((u, match("".join(map(str, d[1:])).encode())))
        out["pattern_images"][name] = row
    pairs = [("eser545", "goyal545"), ("eser545", "ours545"), ("goyal545", "ours545")]
    out["distance"] = {f"{p}-{q}": distance(W[p], W[q]) for p, q in pairs}
    (HERE / "landscape.json").write_text(json.dumps(out) + "\n")
    print({k: v for k, v in out.items() if k not in ("cores", "m_b")})
