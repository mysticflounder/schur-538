"""Load the partitions discussed in the paper. Colours are renamed 1..6 by least element."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"


def canonical(letters):
    """Tuple indexed from 0 with a dummy entry at 0; colours 1..6 in order of first use."""
    names = {}
    out = [0]
    for a in letters:
        out.append(names.setdefault(a, len(names) + 1))
    return tuple(out)


def goyal():
    parts = json.loads((DATA / "goyal-545.json").read_text())["parts"]
    colour = {x: k for k, part in enumerate(parts) for x in part}
    assert sorted(colour) == list(range(1, 546)) and sum(map(len, parts)) == 545
    return canonical(colour[i] for i in range(1, 546))


def dilate(c, u, modulus):
    """The word i -> c(u i mod modulus)."""
    return (0,) + tuple(c[u * i % modulus] for i in range(1, modulus))


def stored():
    """Our search word in its stored coordinates, with its mirror completion about 546.

    The file holds the unit 103 and the dilate by it. Letters 1..534 of the result are the stored word.
    """
    unit, word = (DATA / "search-word.tsv").read_text().split("\t")
    d = (0,) + tuple(int(a) for a in word.strip())
    return canonical(dilate(d, pow(int(unit), -1, 546), 546)[1:])


def load():
    text = lambda name: (DATA / name).read_text().split()[-1]
    return {
        "fs536": canonical(text("fredricksen-sweet-536.word")),
        "czl537": canonical(text("chen-zhu-long-537.txt")),
        "mck538": canonical(text("mckenna-538.word")),
        "eser545": canonical(text("eser-545.txt")),
        "goyal545": goyal(),
        "stored": stored(),
        "ours545": canonical(dilate(stored(), 103, 546)[1:]),
    }


def violations(c, n=None):
    """All x <= y with x + y <= n and one colour on x, y, x + y."""
    n = n or len(c) - 1
    return [(x, y) for x in range(1, n // 2 + 1) for y in range(x, n - x + 1)
            if c[x] == c[y] == c[x + y]]


def proper_prefix(c):
    """Length of the longest proper prefix."""
    for z in range(2, len(c)):
        if any(c[x] == c[z - x] == c[z] for x in range(1, z // 2 + 1)):
            return z - 1
    return len(c) - 1


def splits(c, m):
    """Smaller endpoints of the pairs {x, m - x} with two colours (both ends coloured)."""
    lo = max(1, m - len(c) + 1)
    return [x for x in range(lo, (m + 1) // 2) if c[x] != c[m - x]]


def modular_sums(c, m):
    """Unordered pairs x <= y with x, y, x + y mod m nonzero and of one colour."""
    return [(x, y) for x in range(1, m) for y in range(x, m)
            if (x + y) % m and c[x] == c[y] == c[(x + y) % m]]


def blockers(c, z):
    """For each colour, the smaller ends of the pairs with sum z inside that colour."""
    out = {a: [] for a in range(1, 7)}
    for x in range(max(1, z - len(c) + 1), z // 2 + 1):
        if c[x] == c[z - x]:
            out[c[x]].append(x)
    return out
