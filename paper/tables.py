"""Write generated.tex: the word tables, and the comparison numbers used in the text."""
import hashlib
import json
import re
from itertools import combinations, permutations

from words import DATA, HERE, blockers, dilate, load, modular_sums, proper_prefix, splits, violations
from math import gcd

M = 546


def grid(c, name):
    digits = "".join(map(str, c[1:]))
    rows = []
    for s in range(0, len(digits), 60):
        groups = " ".join(digits[s + k:s + k + 10] for k in range(0, 60, 10)).strip().replace(".", r"\free{}")
        rows.append(rf"{s + 1} & \texttt{{\frenchspacing {groups}}}\\")
    return "\\newcommand{\\%s}{\\begin{tabular}{@{}r@{\\hskip 10pt}l@{}}\n%s\n\\end{tabular}}\n" % (
        name, "\n".join(rows))


def families():
    """No., name, fixed positions, known words and partitions of the 23 families, in two halves."""
    cores = json.loads((HERE / "landscape.json").read_text())["cores"]
    names = family_names(cores, common_pattern()[1])
    known = dict(json.loads((HERE / "known.json").read_text())["pattern_of_words"])
    size = [int(n) for n in (DATA / "family-counts.txt").read_text().split()]
    cell = [(rf"{k} & {names[k - 1]} & {545 - cores[k - 1].count('.')} & "
             + f"{known[k]:,}".replace(",", r"\,") + rf" & {size[k - 1] / 1e27:.1f}") for k in range(1, 24)] + ["& & & &"]
    rows = "\n".join(rf"{cell[k]} & {cell[k + 12]}\\" for k in range(12))
    head = r"No. & Family & Fixed & Known words & Size"
    return ("\\newcommand{\\FamilyTable}{\\begin{tabular}{@{}rlrrr@{\\hskip 22pt}rlrrr@{}}\n\\toprule\n"
            + head + " & " + head + "\\\\\n\\midrule\n" + rows + "\n\\bottomrule\n\\end{tabular}}\n")


# @k stands for the name of family k
DESCRIPTIONS = r"""
1. In one group with @2.
2. The word in Goyal's repository completes this pattern. In one group with @1.
3. The largest family. Its pattern splits only $\{182,364\}$.
4. The fewest fixed positions, $423$. The only pattern that fixes no split pair and no modular sum. The closest pattern of nine others.
5. The fewest fixed positions up to $131$.
6. Closest to pattern~4, and pattern~4 to it, but in another group.
7. In one group with @19.
8. The largest distance to its closest pattern, $263$.
9. $444$ fixed positions. One of the two closest patterns of @21.
10. In one group with @16.
11. E\c{s}er's word completes this pattern.
12. $444$ fixed positions. Closest to @18, which is closer to @13.
13. With @22 the closest two patterns from different groups.
14. The most fixed positions, $449$, with @20.
15. Our word in \hyperref[tab:O]{Table~\ref*{tab:O}} completes this pattern.
16. The smaller family in the group with @10.
17. $446$ fixed positions. The closest pattern of @9.
18. $445$ fixed positions. The closest pattern of @12 and @20.
19. The smaller family in the group with @7.
20. The most fixed positions, $449$, with @14.
21. The only pattern with two closest patterns.
22. With @13 the closest two patterns from different groups.
23. The smallest family, with the most fixed positions up to $131$. The only one that needs the colour of $103$ in the check described in the text.
"""


def distance(a, b):
    """Least number of disagreements on the jointly fixed positions over all renamings, their number, the positions."""
    joint = [i for i in range(545) if a[i] != "." != b[i]]
    table = [[0] * 6 for _ in range(6)]
    for i in joint:
        table[int(a[i])][int(b[i])] += 1
    best, p = max((sum(table[k][p[k]] for k in range(6)), p) for p in permutations(range(6)))
    return len(joint) - best, len(joint), [i + 1 for i in joint if p[int(a[i])] != int(b[i])]


def fixed_splits(core):
    """The x < 273 for which the fixed letters at x and 546 - x differ."""
    return [x for x in range(1, 273) if core[x - 1] != "." != core[M - x - 1] != core[x - 1]]


def family_names(cores, units):
    """The name of a family: its unit u, and for a unit with two families the second split pair in the order of K."""
    out = []
    for core, u in zip(cores, units):
        second = [min(u * x % M, -u * x % M) for x in fixed_splits(core) if x != 182]
        out.append(f"Dilate {u}" + (f", pair {second[0]}" if units.count(u) > 1 else ""))
    return out


def common_pattern():
    """The common pattern K (a dot is a free position), and for each family the unit u with w(i) = K(ui)."""
    rows = [r for r in (DATA / "common-pattern.txt").read_text().split("\n") if r and r[0] != "#"]
    return rows[0], [int(u) for u in rows[1].split()]


def closest(cores):
    """For each pattern: the least distance, and the patterns that attain it with their numbers of joint positions."""
    pair = {(i, j): distance(cores[i - 1], cores[j - 1]) for i, j in combinations(range(1, 24), 2)}
    out = {}
    for i in range(1, 24):
        near = [(d, sum(k) - i, n) for k, (d, n, _) in pair.items() if i in k]
        out[i] = min(near)[0], [(j, n) for d, j, n in near if d == min(near)[0]]
    return pair, out


def descriptions():
    cores = json.loads((HERE / "landscape.json").read_text())["cores"]
    names = family_names(cores, common_pattern()[1])
    named = re.sub(r"@(\d+)", lambda m: names[int(m[1]) - 1], DESCRIPTIONS)
    text = dict(line.split(". ", 1) for line in named.strip().split("\n"))
    near = closest(cores)[1]
    rows = []
    for k, core in enumerate(cores, 1):
        d, who = near[k]
        rows.append(rf"{k} & {names[k - 1]} & {", ".join(map(str, fixed_splits(core)[::-1])) or "none"} & {131 - core[:131].count('.')} & "
                    + r"\newline ".join(f"{names[j - 1]}, {d} ({n})" for j, n in who) + rf" & {text[str(k)]}\\")
    return ("\\newcommand{\\FamilyDescriptions}{\\begin{tabular}{@{}rlrr>{\\raggedright\\arraybackslash}p{37mm}"
            ">{\\raggedright\\arraybackslash}p{61mm}@{}}\n\\toprule\n"
            "No. & Family & Split & To 131 & Closest & Description\\\\\n\\midrule\n" + "\n".join(rows) + "\n\\bottomrule\n\\end{tabular}}\n")


def known():
    """The counts of known.json that the text uses, as macros."""
    k = json.loads((HERE / "known.json").read_text())
    s, b = [m for m, _, _ in k["m_b"]], [b for _, b, _ in k["m_b"]]
    values = {"KnownWords": k["words"], "KnownFree": k["with_sum_free_punctured_mirror"],
              "KnownNotFree": k["words"] - k["with_sum_free_punctured_mirror"], "KnownMinS": min(s), "KnownMaxS": max(s),
              "KnownMinB": min(b), "KnownMaxB": max(b), "KnownBlock": k["least_blockers"][0][0],
              "KnownOurs": dict(k["pattern_of_words"])[23], "KnownPeak": max(n for _, _, n in k["m_b"])}
    return "".join("\\newcommand{\\%s}{%s}\n" % (n, f"{v:,}".replace(",", r"\,")) for n, v in values.items())


def row(c, m):
    units = [u for u in range(1, m) if gcd(u, m) == 1]
    full = sum(proper_prefix(dilate(c, u, m)) == m - 1 for u in units)
    return len(splits(c, m)), len(modular_sums(c, m)), full, len(units)


if __name__ == "__main__":
    W = load()
    out = ["% generated by tables.py; do not edit\n"]
    for key, name in (("mck538", "WordW"), ("eser545", "WordE"), ("goyal545", "WordG"), ("ours545", "WordO")):
        assert not violations(W[key])
        c = W[key]
        if key == "mck538":  # print the word of version 1 with its own names of the colours
            c = (0,) + tuple(int(a) for a in (DATA / "mckenna-538.word").read_text().strip())
        out.append(grid(c, name))
        digits = "".join(map(str, c[1:]))
        out.append("\\newcommand{\\Hash%s}{%s}\n" % (name[-1], hashlib.sha256(digits.encode()).hexdigest()))
    for key, m in (("fs536", 537), ("czl537", 538), ("mck538", 539), ("eser545", 546), ("goyal545", 546), ("ours545", 546)):
        c = W[key]
        print(key, m, "splits, sums, full, units", row(c, m), "sizes", [c[1:].count(a) for a in range(1, 7)],
              "blockers", {a: len(b) for a, b in blockers(c, m).items()},
              "sums", [(x, y, (x + y) % m) for x, y in modular_sums(c, m)][:4])
    out += [grid("." + common_pattern()[0], "WordK"), families(), descriptions(), known()]
    (HERE / "generated.tex").write_text("".join(out))
