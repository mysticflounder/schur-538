"""Punctured mirrors about 546; write mirrors.json.

usage: mirrors.py WORDS.txt [WORDS2.txt ...]     (needs numpy and scipy)

The punctured mirror of a word c is the colouring p of the nonzero residues mod 546 with
p(x) = p(546 - x) = c(x) for 1 <= x <= 273, and with 182 and 364 left blank.
"""
import json
import sys
from itertools import product
from math import gcd

import numpy as np

from landscape import read
from words import DATA, HERE, canonical, load

M = 546


def punctured(c):
    p = [0] * M
    for x in range(1, 274):
        p[x] = p[M - x] = c[x]
    p[182] = p[364] = 0
    return p


def sums(p, modular):
    """Monochromatic sums x <= y among the coloured positions, ordinary or modular."""
    top = M if modular else 0
    return [(x, y) for x in range(1, M) if p[x] for y in range(x, M if modular else M - x)
            if p[x] == p[y] and (x + y) % M and p[(x + y) % M] == p[x]]


def fits(w, i, a):
    """Can position i take colour a, all other letters being kept?"""
    return not (any(w[x] == a == w[x + i] for x in range(1, M - i) if x != i) or
                (2 * i < M and w[2 * i] == a) or
                any(w[x] == a == w[i - x] for x in range(1, i // 2 + 1)))


def repairs(p):
    """Fill 182 and 364 and change at most one other letter: all ways to a proper word."""
    out = []
    for a, b in product(range(1, 7), repeat=2):
        if a == b:
            continue
        w = p[:]
        w[182], w[364] = a, b
        bad = [{x, y, x + y} for x, y in sums(w, False)]
        if not bad:
            out.append((a, b))
            continue
        for i in set.intersection(*bad) - {182, 364}:
            old = w[i]
            out += [(a, b, i, d) for d in range(1, 7) if d != old and fits(w, i, d)]
    return out


def zero_sum_free(a):
    """For each word: no monochromatic x + y + z = 546 with x, y, z <= 273, except 3 * 182."""
    good = np.ones(len(a), bool)
    for k in range(1, 7):
        x = np.zeros((len(a), 1100), np.float32)
        x[:, 1:274] = a[:, :273] == k
        x[:, 182] = 0
        f = np.fft.rfft(x, axis=1)
        conv = np.rint(np.fft.irfft(f * f, n=1100, axis=1))
        good &= ~((conv[:, 546 - np.arange(1, 274)] > 0) & (x[:, 1:274] > 0)).any(1)
    return good


if __name__ == "__main__":
    W = load()
    out = {}
    if sys.argv[1:]:
        _, a = read(sys.argv[1:])
        out["words"] = len(a)
        out["with_sum_free_punctured_mirror"] = int(sum(zero_sum_free(a[s:s + 4000]).sum()
                                                        for s in range(0, len(a), 4000)))
    # a listed word (line 55948 of all-545-words.txt) whose punctured mirror needs more than one change
    W["listed"] = canonical((DATA / "public/listed-55948.txt").read_text().strip())
    for name in ("eser545", "goyal545", "stored", "listed"):
        p = punctured(W[name])
        assert not sums(p, True)
        hits = {}
        for u in range(1, M):
            if gcd(u, M) == 1:
                r = repairs([0] + [p[u * i % M] for i in range(1, M)])
                if r:
                    hits[u] = r
        out[name] = {"units": len(hits), "repairs": hits}
        print(name, len(hits), list(hits.items())[:2])
    (HERE / "mirrors.json").write_text(json.dumps(out) + "\n")
    print({k: v for k, v in out.items() if isinstance(v, int)})
