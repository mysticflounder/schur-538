"""At least 49 departures from the 420 fixed positions of every dilate of K.

The whole finite check of PROOF.md: the two first stages, then the 12,872 budget vectors that they leave.
"""

from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

prior = Path(__file__).resolve().parent
source = prior.parent / "data/common-pattern.txt"
sys.path.insert(0, str(prior))
from quota_verify import minimum, validate, verify_pattern

K = source.read_text().splitlines()[3]
assert (
    sha256(K.encode()).hexdigest()
    == "38687735f147dbfce551d9fc3c704e579b6f331800f99686ee5f830d66e1e9f0"
)
assert len(K) == 545 and K.count(".") == 125


def prices():
    base = json.loads((prior / "fixed_cost.json").read_text())
    assert len(base) == 864 and {(u, a) for u, a, _, _ in base} == {
        (u, a) for u in range(1, 546) if gcd(u, 546) == 1 for a in "123456"
    }
    cert = {(u, a): C for u, a, C in json.loads((prior / "quota48.json").read_text())}
    direct = totals = 0
    residual = []
    for u, a, v, Q in base:
        if v >= 49:
            assert validate(K, u, a, Q) >= 49
            direct += 1
            continue
        hist, miss = verify_pattern(K, u, a, cert.get((u, a), []), 49)
        totals += sum(hist.values())
        residual.extend((u, a, D) for D in miss)
    print("Direct rows", direct, "vectors priced", totals, "residual", len(residual))
    return residual


# Bit x represents the site x. X excludes the terminal, END contains it.
X = (1 << 546) - 2
END = 1 << 546
LOW = (1 << 274) - 2


def indices(F):
    while F:
        y = F & (-F)
        yield y.bit_length() - 1
        F -= y


def bits(P):
    return sum(1 << x for x in P)


def rev(F):
    return bits(546 - x for x in indices(F))


def forbidden(F):
    """Ordinary sums, positive differences and integral halves, through 546."""
    Y = 0
    for x in indices(F):
        Y |= F >> x | F << x
        if x % 2 == 0:
            Y |= 1 << (x // 2)
    return Y & (X | END)


def bad(F):
    return any(F & (F << x) for x in indices(F))


def joint(F, B, d, T):
    """F can take only a,b. B is the old class of b and d its departure bound."""
    W = F & rev(F)
    if not W:
        return None
    U = F & forbidden(T)
    T |= F & forbidden(U)
    U = F & forbidden(T)
    if bad(T) or bad(U) or T & U:
        return "two-colour clash"
    split = b_charge = 0
    for x in indices(W & LOW):
        y = 546 - x
        # Under b on both x,y, V goes to a and Y goes to b.
        V = T | (F & ((W >> x) | (W >> y)))
        Y = U | (1 << x) | (1 << y)
        if not (V & Y or bad(V)):
            Y |= F & forbidden(V)
            V |= F & forbidden(Y)
            if not (V & Y or bad(Y) or bad(V)):
                continue
        # The premise failed, so x,y have distinct colours.
        if x == y:
            return "midpoint"
        split |= (1 << x) | (1 << y)
        b_charge += (B >> x) & (B >> y) & 1
        if b_charge > d:
            return "forced departures"
    for x in indices(split):
        if split & (split >> x) & (split >> (2 * x)):
            return "four sites"
    return None


def projection(u):
    M, A = {}, {}
    for c in "123456":
        B = {x for x in range(1, 546) if K[(x * u) % 546 - 1] == c}
        M[c] = bits(B)
        assert not bad(M[c])
        G = [0] * 49
        for x in range(1, 546):
            d = 0 if x in B else minimum(B, x)
            if d <= 48:
                G[d] |= 1 << x
        for d in range(1, 49):
            G[d] |= G[d - 1]
        A[c] = G
    return M, A


def affordable(B, H, d):
    """Forced members H. Erase every charged old site once, including pair ends."""
    if bad(H):
        return False
    W = B & forbidden(H)
    k = W.bit_count()
    if k > d:
        return False
    V = B & ~(H | W)
    J = H & ~B
    while V:
        t = V.bit_length() - 1
        V ^= 1 << t
        for x in indices(J):
            v = abs(x - t)
            if (V >> v) & 1:
                assert 0 < v < t and (v + t == x or v + x == t)
                V ^= 1 << v
                k += 1
                if k > d:
                    return False
                break
    return True


def forced(Z):
    T = END | (X & ~(Z[0] | Z[1] | Z[2] | Z[3] | Z[4]))
    F = [X & ~(Z[i - 1] | Z[i - 2] | Z[i - 3] | Z[i - 4]) for i in range(5)]
    return T, F


def reject(a, D, M, A):
    colors = [c for c in "123456" if c != a]
    B = [M[c] for c in colors]
    Z = [A[c][d] for c, d in zip(colors, D)]
    T, F = forced(Z)
    if bad(T):
        return "initial terminal"
    for i in sorted(range(5), key=lambda i: -D[i]):
        reason = joint(F[i], B[i], D[i], T)
        if reason:
            return reason
    # One simultaneous strengthening, followed by one new clash test.
    for i in range(5):
        H = F[i] & forbidden(T)
        if not H & ~B[i]:
            continue
        if not affordable(B[i], H, D[i]):
            return "shared pack"
        Z[i] = bits(x for x in indices(Z[i]) if affordable(B[i], H | (1 << x), D[i]))
    T1, F1 = forced(Z)
    if bad(T1):
        return "strengthened terminal"
    for f in F1:
        U = f & forbidden(T1)
        if U & T1 or bad(U):
            return "strengthened other"
    return None


def main():
    counts = Counter()
    previous = None
    for u, a, D in prices():
        if previous != u:
            M, A = projection(u)
            previous = u
        assert len(D) == 5 and all(0 <= d <= 48 for d in D)
        assert sum(D) + (M[a] & rev(M[a]) & (LOW ^ (1 << 273))).bit_count() == 48
        reason = reject(a, D, M, A)
        assert reason, (u, a, D)
        counts[reason] += 1
    assert sum(counts.values()) == 12872
    print(counts)
    print(
        "All 144 units and six terminal colours require at least 49 fixed-site departures."
    )


if __name__ == "__main__":
    main()
