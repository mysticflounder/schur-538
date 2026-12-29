"""The 66 families of proper five-colourings of [160].

usage: five.py      (standard library; reads data/five-colour-families.txt)

Line 1 of the file is a pattern on the residues modulo 161 with 110 fixed positions. Each further
line is a pattern on [160] and the number of its proper completions. The program checks that
  - the 66 patterns lie, up to the names of the colours, in the 66 dilates of the first one;
  - no two of them agree under a renaming, so no colouring completes two of them;
  - each number of completions is right, by a count that splits the open positions into independent parts;
  - the sum is the number of extreme colourings that Heule reports, 2 447 113 088.
"""
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from math import gcd
from pathlib import Path

N = 160


def renaming(p, q):
    """True when some renaming of the colours makes p and q agree wherever both are fixed."""
    pairs = {(a, b) for a, b in zip(p, q) if a != "." != b}
    return len(pairs) == len({a for a, _ in pairs}) == len({b for _, b in pairs})


def completions(core):
    dom = {i: {ch} if ch != "." else set("12345") for i, ch in enumerate(core, 1)}
    triples = [{x, y, x + y} for x in range(1, N) for y in range(x, N - x + 1)]
    open_, bans = [i for i in dom if len(dom[i]) > 1], []
    for t in triples:
        for a in "12345":
            free = [i for i in t if len(dom[i]) > 1]
            if all(dom[i] == {a} for i in t if i not in free):
                assert free, "the pattern is not proper"
                bans.append((a, frozenset(free)))
    for a, s in bans:
        if len(s) == 1:
            dom[min(s)] = dom[min(s)] - {a}
    bans = {(a, s) for a, s in bans if len(s) > 1}
    memo = {}

    def count(d, bans):
        """Completions of the positions in d (position: allowed colours) that satisfy the bans on them."""
        while True:  # apply the bans that have one open position left
            live, change = set(), False
            for a, s in bans:
                rest = frozenset(i for i in s if d[i] != a)
                if any(a not in d[i] for i in rest):
                    continue
                if not rest:
                    return 0
                if len(rest) == 1:
                    i = min(rest)
                    d[i], change = d[i].replace(a, ""), True
                    if not d[i]:
                        return 0
                else:
                    live.add((a, rest))
            bans = live
            if not change:
                break
        link = {i: i for i in d}

        def top(i):
            while link[i] != i:
                i = link[i]
            return i

        for _, s in bans:
            for i in s:
                link[top(i)] = top(min(s))
        parts, total = {}, 1
        for i in d:
            parts.setdefault(top(i), ({}, set()))[0][i] = d[i]
        for ban in bans:
            parts[top(min(ban[1]))][1].add(ban)
        for part, own in parts.values():
            if own:
                key = frozenset(part.items()), frozenset(own)
                if key not in memo:
                    pick = max(part, key=lambda i: (sum(i in s for _, s in own), i))
                    memo[key] = sum(count({**part, pick: a}, own) for a in part[pick])
                total *= memo[key]
            else:
                for allowed in part.values():
                    total *= len(allowed)
        return total

    return count({i: "".join(sorted(dom[i])) for i in open_}, bans)


def families():
    first, *rest = (Path(__file__).parent / "data/five-colour-families.txt").read_text().split("\n")[:-1]
    return first, [(line.split()[0], int(line.split()[1])) for line in rest]


def main():
    template, rows = families()
    assert len(template) == N and N - template.count(".") == 110 and len(rows) == 66
    dilates = {u: "".join(template[u * i % 161 - 1] for i in range(1, 161)) for u in range(1, 81) if gcd(u, 161) == 1}
    home = [[u for u, t in dilates.items() if renaming(core, t) and all(b != "." for a, b in zip(core, t) if a != ".")] for core, _ in rows]
    assert all(len(h) == 1 for h in home) and len({h[0] for h in home}) == len(dilates) == 66
    assert not any(renaming(p, q) for (p, _), (q, _) in combinations(rows, 2))
    sizes = sorted({N - core.count(".") for core, _ in rows})
    with ProcessPoolExecutor(4) as pool:
        assert list(pool.map(completions, [core for core, _ in rows])) == [n for _, n in rows]
    assert sum(n for _, n in rows) == 2447113088
    print("66 families, fixed positions", sizes, "smallest and largest", min(n for _, n in rows), max(n for _, n in rows))


if __name__ == "__main__":
    main()
