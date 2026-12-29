"""Check fixed_cost.json: for each unit u and colour a, the a-pairs in Q force at least v departures.
See PROOF.md, direct stage.
"""

from math import gcd
from collections import Counter
from pathlib import Path
import json
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def src(name):
    return (Path(__file__).resolve().parent.parent / "data" / name).read_text()


from itertools import combinations_with_replacement as pairs


def packed(W):
    used = set()
    num = 0
    for v in sorted(W, key=lambda v: (len(v), v)):
        if used.isdisjoint(v):
            used.update(v)
            num += 1
    return num


def validate(mask, u, a, Q):
    p = [None] + [mask[(i * u) % 546 - 1] for i in range(1, 546)]
    pairs_a = {x for x in range(1, 273) if p[x] == a == p[546 - x]}
    assert len(set(Q)) == len(Q) and set(Q) <= pairs_a
    options = {(0,) * len(Q): 0}
    indexes = list(product((0, 1), repeat=len(Q)))
    for b in "123456":
        if b == a:
            continue
        B = [i for i in range(1, 546) if p[i] == b]
        U = set(B)
        forcing = {}
        for x in Q:
            for z in (x, 546 - x):
                G = set()
                for v in U:
                    if z + z == v or v + v == z:
                        G.add((v,))
                    for w in (z + v, z - v):
                        if w in U and w > v:
                            G.add((v, w))
                forcing[z] = G
        out = {}
        for row in indexes:
            active = [q for q, t in zip(Q, row) if t]
            cost = 546
            for pick in product(*[(q, 546 - q) for q in active]):
                required = set()
                for x in pick:
                    required.update(forcing[x])
                for v, w in pairs(pick, 2):
                    for y in (v + w, abs(v - w)):
                        if y in U:
                            required.add((y,))
                cost = min(cost, packed(required))
            # A larger set of constraints must incur at least all subset lower bounds.
            out[row] = max(
                [cost]
                + [out[row[:i] + (0,) + row[i + 1 :]] for i, t in enumerate(row) if t]
            )
        after = {}
        for v, r in options.items():
            for w, s in out.items():
                t = tuple(i + j for i, j in zip(v, w))
                if 2 in t:
                    continue
                after[t] = min(after.get(t, 999), r + s)
        options = after
    return len(pairs_a) + options[(1,) * len(Q)]


if __name__ == "__main__":
    pattern = src("common-pattern.txt").splitlines()[3]
    cert = json.loads(Path(__file__).with_name("fixed_cost.json").read_text())
    assert len(cert) == 864 and {(u, a) for u, a, v, Q in cert} == {
        (i, b) for i in range(1, 546) if gcd(i, 546) == 1 for b in "123456"
    }
    counts = Counter()
    for u, a, v, Q in cert:
        got = validate(pattern, u, a, Q)
        assert got == v, (u, a, v, Q, got)
        counts[a, v] += 1
    print(
        "certificates",
        sum(counts.values()),
        "overall minimum",
        min(v for a, v in counts),
        "by terminal colour",
        [min(v for a, v in counts if a == b) for b in "123456"],
    )
