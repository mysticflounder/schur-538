"""Check the entries of quota48.json and the budget vectors that they exclude.
See PROOF.md, budget stage. usage: quota_verify.py 48
"""

from check_cost import Counter, Path, gcd, json, packed, pairs, product, src, validate
from itertools import combinations
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def minimum(B, x):
    # Charge singleton blockers first. On the remainder each maximum
    # vertex has at most one possible partner smaller than itself.
    V = set(B)
    cost = 0
    for y in (2 * x, x // 2 if x % 2 == 0 else 0):
        if y in V:
            V.remove(y)
            cost += 1
    for y in sorted(V, reverse=True):
        if y not in V:
            continue
        V.remove(y)
        if abs(x - y) in V:
            V.remove(abs(x - y))
            cost += 1
    return cost


def pack_by_degree(G, sign):
    deg = Counter(i for e in G for i in e)
    used = set()
    count = 0
    for e in sorted(
        G, key=lambda e: (len(e), sum(deg[i] for i in e), tuple(sign * i for i in e))
    ):
        if used.isdisjoint(e):
            used.update(e)
            count += 1
    return count


def verify_pattern(K, u, a, C, goal):
    p = [None] + [K[(i * u) % 546 - 1] for i in range(1, 546)]
    P = [i for i in range(1, 273) if p[i] == p[546 - i] == a]
    n = len(P)
    A = [{i for i in range(1, 546) if p[i] == b} for b in "123456" if b != a]
    for B in A:
        assert not any(x + y in B for x in B for y in B)

    @lru_cache(None)
    def support(b, x):
        U = A[b]
        forbidden = {(t,) for t in U if 2 * t == x or t == 2 * x}
        forbidden.update((v, w) for v in U for w in (v + x, x - v) if v < w and w in U)
        return forbidden

    def grouping(b, T, val):
        assert 0 <= b < 5 and len(set(T)) == len(T) and set(T) <= set(P) and T
        for Z in product(*[(q, 546 - q) for q in T]):
            if any(x + y in Z for x, y in pairs(Z, 2)):
                continue
            G = set().union(*(support(b, x) for x in Z))
            G.update(
                (v,) for x, y in pairs(Z, 2) for v in (x + y, abs(x - y)) if v in A[b]
            )
            assert (
                packed(G) >= val
                or pack_by_degree(G, 1) >= val
                or pack_by_degree(G, -1) >= val
            ), (u, a, b, T, val, Z, packed(G))
        return sum(1 << P.index(q) for q in T)

    rules = [(b, v, grouping(b, T, v)) for b, v, T in C]
    limit = goal - 1 - n
    masks = []
    for b, B in enumerate(A):
        singles = [min(minimum(B, q), minimum(B, 546 - q)) for q in P]
        masks.append(
            [
                sum(1 << j for j, m in enumerate(singles) if m <= d)
                for d in range(limit + 1)
            ]
        )
    full = (1 << n) - 1
    counts = Counter()
    missing = []
    for x, y, z, t in combinations(range(limit + 4), 4):
        D = (x, y - x - 1, z - y - 1, t - z - 1, limit + 3 - t)
        M = [v[d] for d, v in zip(D, masks)]
        it = 0
        while M[0] | M[1] | M[2] | M[3] | M[4] == full:
            it += 1
            before = M.copy()
            for b, v, T in rules:
                if v <= D[b]:
                    continue
                # If all other pairs are forced to b, remove b from the
                # last pair. A completely forced subset is impossible.
                choice = T & (M[b - 1] | M[b - 2] | M[b - 3] | M[b - 4])
                if not choice:
                    M[b] &= ~T
                elif not choice & (choice - 1):
                    M[b] &= ~choice
            if M == before:
                missing.append(D)
                break
        counts[it] += 1
    return counts, missing


if __name__ == "__main__":
    import sys

    goal = int(sys.argv[1])
    K = src("common-pattern.txt").splitlines()[3]
    base = json.loads(Path(__file__).with_name("fixed_cost.json").read_text())
    cert = json.loads(Path(__file__).with_name(f"quota{goal}.json").read_text())
    assert len(base) == 864 and {(u, a) for u, a, v, Q in base} == {
        (i, b) for i in range(1, 546) if gcd(i, 546) == 1 for b in "123456"
    }
    assert [(u, a) for u, a, C in cert] == [(u, a) for u, a, v, Q in base if v < goal]
    assert all(validate(K, u, a, Q) >= goal for u, a, v, Q in base if v >= goal)
    count = Counter()
    failed = []
    for u, a, C in cert:
        hist, missing = verify_pattern(K, u, a, C, goal)
        count += hist
        if missing:
            failed.append((u, a, len(missing), missing[:2]))
    print(
        "verified higher fixed rows",
        len(base) - len(cert),
        "budget rows",
        len(cert),
        "inequalities",
        sum(len(C) for u, a, C in cert),
    )
    print(
        "budget counts",
        sum(count.values()),
        count,
        "exceptions",
        len(failed),
        failed[:12],
    )
    assert not failed
    print("verified uniform lower bound", goal)
