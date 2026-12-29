"""Check the statements of the paper about the words. Standard library only.

usage: check.py
The counts over the public word lists come from landscape.json, align.json and mirrors.json,
which landscape.py, align.py and mirrors.py write; here they are compared with the text.
"""
import json
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from math import gcd

import five
from tables import closest, common_pattern, family_names, fixed_splits
from words import (DATA, HERE, blockers, canonical, dilate, load, modular_sums, proper_prefix,
                   splits, violations)

W = load()
SIZES = {"mck538": [131, 85, 67, 63, 58, 134], "eser545": [147, 80, 107, 66, 83, 62],
         "goyal545": [119, 80, 78, 96, 67, 105], "ours545": [64, 112, 142, 77, 83, 67]}
TABLE = {"fs536": (537, 1, 0, 356, 356), "czl537": (538, 0, 0, 268, 268), "mck538": (539, 14, 6, 15, 420),
         "eser545": (546, 3, 2, 12, 144), "goyal545": (546, 18, 13, 1, 144)}


def table_of_records():
    for key, (m, s, b, full, units) in TABLE.items():
        c = W[key]
        assert len(c) == m and not violations(c)
        us = [u for u in range(1, m) if gcd(u, m) == 1]
        good = sum(proper_prefix(dilate(c, u, m)) == m - 1 for u in us)
        assert (len(splits(c, m)), len(modular_sums(c, m)), good, len(us)) == (s, b, full, units), key
        assert not b or 2 * good <= len(us)
    for key, sizes in SIZES.items():
        assert [W[key][1:].count(a) for a in range(1, 7)] == sizes
    assert splits(W["fs536"], 537) == [179]
    assert sum(n // 2 for n in range(2, 539)) == 72361 and sum(n // 2 for n in range(2, 546)) == 74256


def four_colours():
    rows = [canonical(w) for w in (DATA / "schur4-44.txt").read_text().split()]
    assert len(rows) == 273 and not any(violations(c) for c in rows)
    count = [len(splits(c, 45)) for c in rows]
    assert set(count) == {1, 2, 3, 4, 5, 6} and count.count(1) == 24
    assert all(15 in splits(c, 45) for c in rows)


def eser_example():
    c = W["eser545"]
    w = [0] + [c[min(i, 546 - i)] for i in range(1, 546)]
    bad = lambda: [(x, y, x + y) for x, y in violations(w)]
    assert bad() == [(182, 182, 364)] and w[364] == 1
    w[364] = 3
    assert bad() == [(43, 321, 364)] and w[321] == 3
    w[321] = 5
    assert bad() == [] and splits(w, 546) == [182, 225] and w[545] == 1
    w[545] = 3
    assert tuple(w) == c and modular_sums(c, 546) == [(225, 364), (321, 321)]
    assert (225 + 364) % 546 == 43 and 642 % 546 == 96
    for key, low, high in (("eser545", 31, 73), ("goyal545", 30, 56)):
        n = [len(b) for b in blockers(W[key], 546).values()]
        assert (min(n), max(n)) == (low, high)


def search_word():
    c = W["stored"]
    assert proper_prefix(c) == 534 and modular_sums(c, 546) == [(171, 364), (375, 375)]
    assert all(c[x] == c[546 - x] for x in range(535, 546))
    good = [u for u in range(1, 546) if gcd(u, 546) == 1 and proper_prefix(dilate(c, u, 546)) == 545]
    assert len(good) == 12 and good[0] == 103
    assert canonical(dilate(c, 103, 546)[1:]) == W["ours545"]


def lists():
    L, A, R = (json.loads((HERE / f"{n}.json").read_text()) for n in ("landscape", "align", "mirrors"))
    assert L["words"] == R["words"] == 149175 and sum(n for _, _, n in L["m_b"]) == 149175
    assert (min(m for m, _, _ in L["m_b"]), max(m for m, _, _ in L["m_b"])) == (2, 46)
    assert (min(b for _, b, _ in L["m_b"]), max(b for _, b, _ in L["m_b"])) == (2, 37)
    assert L["bound_ok"] and L["least_blockers"][0][0] == 27
    assert A["latest_start"] == [[158, 149175]] and R["with_sum_free_punctured_mirror"] == 147324
    assert A["nested_orders"] == [291991, 0]
    fixed = [545 - p.count(".") for p in L["cores"]]
    assert len(fixed) == 23 and (min(fixed), max(fixed)) == (423, 449)
    count = dict(map(tuple, L["pattern_of_words"]))
    assert 0 not in count and sum(count.values()) == 149175
    assert all(images and all(k for _, k in images) for images in L["pattern_images"].values())
    assert L["distance"]["eser545-goyal545"][0] == 76
    assert (A["nested"]["eser545"]["agree"], A["nested"]["goyal545"]["agree"]) == (509, 468)
    assert [A["nested"][k]["prefix"] for k in ("eser545", "goyal545", "stored")] == [534, 361, 534]
    assert max(p["conflicts"] for p in A["patterns"]) == 10
    free = [i for p in A["patterns"] for i, a in enumerate(p["row"], 1) if a == "0"]
    middle = sum(158 <= i <= 388 for i in free)
    assert (middle, len(free)) == (1745, 2319)
    for key in ("eser545", "goyal545", "stored"):
        r = R[key]
        assert r["units"] == 24 and all(len(w) == 4 for v in r["repairs"].values() for w in v)
    c = canonical((DATA / "public/listed-55948.txt").read_text().strip())
    assert not violations(c) and len(splits(c, 546)) == 8 and R["listed"]["units"] == 0
    sites = (DATA / "public/box.txt").read_text().split()
    masks = [sum(1 << int(a) for a in s) for s in [""] + sites]
    assert [sum(len(s) == k for s in sites) for k in (1, 2, 3)] == [455, 88, 2]
    assert not any(masks[x] & masks[y] & masks[x + y] for x in range(1, 273) for y in range(x, 546 - x))


def known_words():
    """known.json holds the counts over all known words; the listed words are part of them."""
    K, L = (json.loads((HERE / f"{n}.json").read_text()) for n in ("known", "landscape"))
    n = K["words"]
    assert n >= L["words"] and sum(k for _, _, k in K["m_b"]) == sum(k for _, k in K["m_hist"]) == n
    assert sum(k for _, k in K["least_blockers"]) == n and K["latest_start"] == [[158, n]] and K["nested_orders"][1] == 0
    pairs = {(m, b): k for m, b, k in K["m_b"]}
    assert all(k <= pairs[m, b] for m, b, k in L["m_b"]) and all(2 * b <= m * (m + 1) for m, b in pairs)
    assert max(pairs, key=pairs.get) == (4, 2) and round(100 * sum(k for (m, _), k in pairs.items() if m <= 6) / n) == 63
    assert min(m for m, _ in pairs) >= 2 and min(b for _, b in pairs) >= 2
    rows = [[int(v) for v in r.split()] for r in (DATA / "family-splits.txt").read_text().split("\n") if r and r[0] != "#"]
    top, count = {s: b for s, b, _ in rows}, {s: k for s, _, k in rows}
    total = sum(count.values())
    assert total == 712826054562792178056737849344 and (min(top), max(top), max(top.values())) == (2, 59, 56)
    assert all(b <= top[m] for m, b in pairs) and all(2 * b < s * (s + 1) for s, b in top.items())
    assert round(sum(s * k for s, k in count.items()) / total, 1) == 28.5
    assert .8e-10 < sum(k for s, k in count.items() if s <= 6) / total < 1.2e-10
    family, size = dict(K["pattern_of_words"]), [int(x) for x in (DATA / "family-counts.txt").read_text().split()]
    assert sorted(family) == list(range(1, 24)) and sum(family.values()) == n and max(family, key=family.get) == 23
    assert sum(size) == 712826054562792178056737849344 and min(size) == size[22] == 801642996280401078937190400
    assert max(size) == size[2] and round(size[2] / 1e29, 1) == 2.0 and round(100 * size[22] / sum(size), 1) == .1


def families():
    """One proper word for each family, in the order of the patterns."""
    rows = [r.split("\t") for r in (DATA / "family-paintings.tsv").read_text().split("\n") if r[:1].isdigit()]
    cores = json.loads((HERE / "landscape.json").read_text())["cores"]
    assert len(rows) == 23 and len({row[1] for row in rows}) == 23
    names = family_names(cores, common_pattern()[1])
    for row, core, name in zip(rows, cores, names):
        assert row[1] == name
        assert len(row[5]) == 545 and not violations(canonical(row[5]))
        names = {(a, b) for a, b in zip(core, row[5]) if a != "."}
        assert len(names) == len({a for a, _ in names}) == len({b for _, b in names}) == 6


def family_descriptions():
    """The descriptions of the 23 families: fixed positions, split pairs, distances and common positions."""
    cores = json.loads((HERE / "landscape.json").read_text())["cores"]
    size = [int(x) for x in (DATA / "family-counts.txt").read_text().split()]
    pair, near = closest(cores)
    close = {k: at for k, (d, _, at) in pair.items() if d == 4}
    assert close == {(1, 2): [112, 215, 261, 364], (7, 19): [45, 56, 263, 364], (10, 16): [15, 140, 209, 364]}
    rest = {k: d for k, (d, _, _) in pair.items() if k not in close}
    assert min(rest.values()) == 213 and [k for k, d in rest.items() if d == 213] == [(13, 22)]
    assert size[1] > size[0] and size[15] < size[9] and size[18] < size[6]
    second = [[x for x in fixed_splits(c) if x != 182] for c in cores]
    assert [k for k, c in enumerate(cores, 1) if 182 not in fixed_splits(c)] == [4]
    assert [k for k, p in enumerate(second, 1) if not p] == [3, 4] and all(len(p) <= 1 for p in second)
    odd = sorted(p[0] for p in second if p)
    assert len(set(odd)) == 21 and all(p % 2 for p in odd) and (odd[0], odd[-1]) == (183, 263)
    fixed, early = [545 - c.count(".") for c in cores], [131 - c[:131].count(".") for c in cores]
    assert (fixed.index(423), fixed.count(423), [k for k, n in enumerate(fixed, 1) if n == 449]) == (3, 1, [14, 20])
    assert [fixed[k - 1] for k in (9, 12, 17, 18)] == [444, 444, 446, 445]
    assert (min(early), early.index(99), early.count(99), max(early), early.index(118), early.count(118)) == (99, 4, 1, 118, 22, 1)
    of = lambda j: [k for k, (_, who) in near.items() if j in [i for i, _ in who]]
    assert len(of(4)) == 9 and of(17) == [9] and of(18) == [12, 20] and of(9) == [21] and 6 in of(4) and near[4][1][0][0] == 6
    assert [k for k, (_, who) in near.items() if len(who) > 1] == [21] and near[18][1] == [(13, 362)]
    assert [k for k, (d, _) in near.items() if d == max(d for d, _ in near.values())] == [8] and near[8][0] == 263
    common = [x for x in range(1, 546) if all(c[x - 1] != "." for c in cores)]
    assert common == [2, 16, 20, 39, 69, 88, 91, 99, 117, 135, 195, 219, 261, 327, 351, 429, 455, 507, 526, 544]
    same = {(x, y) for x in common for y in common if x < y and all(c[x - 1] == c[y - 1] for c in cores)}
    differ = {(x, y) for x in common for y in common if x < y and all(c[x - 1] != c[y - 1] for c in cores)}
    half = (2, 20, 39, 91, 117, 195)
    fold = lambda x: 546 - x if 546 - x in half else x
    assert same == {(x, 546 - x) for x in half}
    basic = {(2, 91), (39, 117), (39, 195), (117, 195)}
    assert differ == {(x, y) for x in common for y in common if x < y and tuple(sorted((fold(x), fold(y)))) in basic}


def one_pattern():
    """The common pattern K: its place in each of the 23 patterns, the second split pair, and the bounds 40, 42 and 53."""
    cores = json.loads((HERE / "landscape.json").read_text())["cores"]
    figure = [p["unit"] for p in json.loads((HERE / "align.json").read_text())["patterns"]]
    K, units = common_pattern()
    assert len(K) == 545 and 545 - K.count(".") == 420 and set(K) == set(".123456")
    assert not fixed_splits(K) and K[181] != "." and all(K[x - 1] == "." for x in (364, 257, 289, 267, 279))
    assert min(sum(K[x - 1] == a == K[545 - x] for x in range(1, 273)) for a in "123456") == 26
    outside, second = [], []
    for k, (core, u) in enumerate(zip(cores, units), 1):
        assert gcd(u, 546) == 1 and figure[k - 1] * u % 546 in (107, 439)
        placed = [K[u * i % 546 - 1] for i in range(1, 546)]
        names = {(a, b) for a, b in zip(placed, core) if a != "." != b}
        assert len(names) == len({a for a, _ in names}) == len({b for _, b in names}) == 6
        extra = [i for i in range(1, 546) if placed[i - 1] != "." == core[i - 1]]
        assert extra == ([182, 202, 441, 524] if k == 4 else [])
        outside.append(sum(a == "." != b for a, b in zip(placed, core)))
        p = fixed_splits(core)[-1:]
        second.append(min(u * p[0] % 546, -u * p[0] % 546) if p and p != [182] else None)
    assert outside[3] == 7 and (min(outside[:3] + outside[4:]), max(outside)) == (18, 29)
    assert [k for k, p in enumerate(second, 1) if p is None] == [3, 4]
    assert (second.count(257), second.count(267)) == (10, 11)
    shared = {u: [k for k, v in enumerate(units, 1) if u == v] for u in units}
    assert len(shared) == 20 and [s for s in shared.values() if len(s) > 1] == [[1, 2], [7, 19], [10, 16]]
    assert all({second[a - 1], second[b - 1]} == {257, 267} for a, b in ((1, 2), (7, 19), (10, 16)))
    for key, k in (("eser545", 11), ("goyal545", 2), ("ours545", 15)):
        names = {(K[units[k - 1] * i % 546 - 1], W[key][i]) for i in range(1, 546)}
        names = {(a, b) for a, b in names if a != "."}
        assert len(names) == len({a for a, _ in names}) == len({b for _, b in names}) == 6
    assert (60 - outside[0], 60 - outside[2], 60 - outside[3]) == (40, 42, 53)
    # In the order of K, the 22 patterns other than pattern 4 have exactly K in common.
    turned = []
    for k, (core, u) in enumerate(zip(cores, units), 1):
        back = [core[pow(u, -1, 546) * i % 546 - 1] for i in range(1, 546)]
        names = {b: a for a, b in zip(K, back) if a != "."}
        turned.append([names[b] if b != "." else "." for b in back] if k != 4 else None)
    rows = [t for t in turned if t]
    fixed = [i for i in range(545) if all(t[i] != "." for t in rows)]
    same = [i for i in fixed if len({t[i] for t in rows}) == 1]
    assert same == [i for i in range(545) if K[i] != "."] and all(rows[0][i] == K[i] for i in same)
    assert [i + 1 for i in fixed if i not in same] == [364] and len({t[363] for t in rows}) == 2
    # K agrees with its dilate by r only for r = 1 and -1; patterns 1 and 2 disagree in both directions.
    assert [r for r in range(546) if gcd(r, 546) == 1 and compatible(K, [K[r * i % 546 - 1] for i in range(1, 546)])] == [1, 545]
    assert not compatible(cores[0], cores[1]) and not compatible(cores[0], cores[1][::-1])


def compatible(p, q):
    """The two patterns agree at their common fixed positions, up to the names of the colours."""
    names = {(a, b) for a, b in zip(p, q) if a != "." != b}
    return len(names) == len({a for a, _ in names}) == len({b for _, b in names})


def forty_nine():
    """The bound 49 for every unit and every terminal colour (common49/PROOF.md), and the numbers of a-pairs."""
    K = common_pattern()[0]
    for a, number in zip("123456", (32, 40, 35, 26, 41, 33)):
        assert sum(K[x - 1] == a == K[545 - x] for x in range(1, 273)) == number
    run = subprocess.run([sys.executable, "-B", str(HERE / "common49/verify.py")], capture_output=True, text=True)
    assert run.returncode == 0 and "require at least 49 fixed-site departures" in run.stdout, run.stderr
    # below 13 * 45 = 585 > 546 every multiple is a position
    assert 12 * 45 <= 546 < 13 * 45


def terminal_26():
    """Combinations (q above 273, r odd below, s odd above) of 26 terminal positions that the bounds leave."""
    left = {(q, r, s) for q in range(1, 15) for r in range(26 - q) for s in range(q + 1) if r + s >= 7}
    ten = {(q, 19 - q, q) for q in (1, 2, 3, 4, 5, 6, 7, 13)} | {(14, 7, 10), (14, 10, 6)}
    assert len(ten) == 10 and ten <= left and (len(left), len(left - ten)) == (1617, 1607)


def words_and_families():
    """Which patterns the printed words complete; the three earlier records conflict with each pattern early."""
    cores = json.loads((HERE / "landscape.json").read_text())["cores"]

    def agrees(w, core):
        names = {(a, b) for a, b in zip(core, w[1:]) if a != "."}
        return len(names) == len({a for a, _ in names}) == len({b for _, b in names})

    for key, k in (("eser545", 11), ("goyal545", 2), ("ours545", 15)):
        assert [i for i, core in enumerate(cores, 1) if agrees(W[key], core)] == [k]
    for key, first in (("fs536", [1, 2, 3, 4, 6, 7]), ("czl537", [1, 2, 3, 4, 38, 151]), ("mck538", [1, 2, 4, 5, 6, 145])):
        assert not any(agrees(W[key][:10], core) for core in cores)
        b = blockers(W[key], len(W[key]))
        assert [min(min(p) if isinstance(p, tuple) else p for p in b[a]) for a in range(1, 7)] == first


def modular_numbers():
    """The mirror of W about 539 has no modular sum; 22 of the 23 patterns contain one about 546."""
    w = load()["mck538"]
    p = (0,) + tuple(w[min(i, 539 - i)] for i in range(1, 539))
    assert not modular_sums(p, 539) and not splits(p, 539) and set(p[1:]) == set(range(1, 7))
    cores = json.loads((HERE / "landscape.json").read_text())["cores"]
    fixed = [[0] + [int(a) + 1 if a != "." else 0 for a in core] for core in cores]
    free = [k for k, c in enumerate(fixed, 1) if not any(
        (x + y) % 546 and c[x] and c[x] == c[y] == c[(x + y) % 546] for x in range(1, 546) for y in range(x, 546))]
    assert free == [4]
    rows = [p["row"] for p in json.loads((HERE / "align.json").read_text())["patterns"]]
    assert sum(len(set(column) - {"0"}) > 1 for column in zip(*rows)) == 8


def five_colours():
    five.main()


def repaired_words():
    """Every repair in mirrors.json gives a proper word (checked at the least unit of each source)."""
    R = json.loads((HERE / "mirrors.json").read_text())
    for key in ("eser545", "goyal545", "stored"):
        p = [0] * 546
        for x in range(1, 274):
            p[x] = p[546 - x] = W[key][x]
        for u, rs in R[key]["repairs"].items():
            for a, b, i, d in rs:
                w = [0] + [p[int(u) * k % 546] for k in range(1, 546)]
                w[182], w[364], w[i] = a, b, d
                assert proper_prefix(w) == 545
    # the words as printed: at the unit 1 one more letter is enough, and the filling alone is not
    for key in ("eser545", "goyal545", "ours545"):
        w = [0] + [W[key][min(i, 546 - i)] for i in range(1, 546)]
        found = False
        for a, b in ((a, b) for a in range(1, 7) for b in range(1, 7) if a != b):
            w[182], w[364] = a, b
            assert proper_prefix(w) < 545
            for i in (i for i in range(1, 546) if i not in (182, 364)):
                old = w[i]
                for d in range(1, 7):
                    w[i] = d
                    found = found or (d != old and proper_prefix(w) == 545)
                w[i] = old
                if found:
                    break
            if found:
                break
        assert found, key


def larger_centre():
    """The punctured mirror about 549: no modular sum, and no filling is proper past 357.

    The same measure for the punctured mirror of Eser's word about 546 is 452."""
    s = (DATA / "punctured-549.txt").read_text().split()[0]
    p = [0] + [0 if a == "." else int(a) + 1 for a in s]
    assert len(p) == 549 and [i for i in range(1, 549) if not p[i]] == [183, 366]
    assert all(p[i] == p[549 - i] for i in range(1, 549))
    assert not any(p[x] and p[x] == p[y] == p[(x + y) % 549]
                   for x in range(1, 549) for y in range(x, 549) if (x + y) % 549)
    q = [0] + [W["eser545"][min(i, 546 - i)] for i in range(1, 546)]
    for word, m, length in ((p, 549, 357), (q, 546, 452)):
        best = 0
        units = [u for u in range(1, m) if gcd(u, m) == 1]
        for u in units:
            w = [0] + [word[u * k % m] for k in range(1, m)]
            for a in range(1, 7):
                for b in range(1, 7):
                    w[m // 3], w[2 * m // 3] = a, b
                    best = max(best, proper_prefix(w))
        assert best == length and len(units) == {549: 360, 546: 144}[m]


def numbers():
    assert 712826054562792178056737849344 // 10**27 == 712 and 9 * 2**88 == 2785365088392105618523029504
    assert 11117 * 2**83 == 107517026693246660281668468736
    assert (5 * 61 + 2, 6 * 306 + 2) == (307, 1838)
    assert (5 * 59 + 2, 6 * 296 + 2 - 2) == (297, 1776)
    assert (5 * 60 + 2, 6 * 301 + 2 - 2, 2 * 6 * (301 // 2) + 1) == (302, 1806, 1801)
    assert (10 * 545 + 2, 380 * 545 + 148, 1242 * 545 + 536, 4095 * 545 + 1750) == (5452, 207248, 677426, 2233525)
    assert (10 * 538 + 2, 380 * 538 + 148, 10 * 204588 + 2) == (5382, 204588, 2045882)
    assert (4 * 545 + 2, 140 * 545 + 36, 4 * 207248 + 2, 4 * 677426 + 2, 4 * 2233525 + 2) == (2182, 76336, 828994, 2709706, 8934102)
    assert round(384518 / 3600 / 11, 1) == 9.7


TESTS = (larger_centre, table_of_records, repaired_words, four_colours, eser_example, search_word,
         lists, known_words, families, family_descriptions, one_pattern, forty_nine, terminal_26, words_and_families, modular_numbers, five_colours, numbers)

if __name__ == "__main__":
    with ProcessPoolExecutor(4) as pool:
        for test, run in [(t, pool.submit(t)) for t in TESTS]:
            run.result()
            print("ok", test.__name__, flush=True)
