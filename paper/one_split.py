"""No completion of the 23 locked patterns has {182, 364} as its only split pair, and none is
without modular sums.

usage: one_split.py      (reads landscape.json; needs cadical and drat-trim on the PATH)

A colouring whose only split pair about 546 is {182, 364} is given by the colours of 1..273 and
of 364. A pattern whose fixed letters split another pair has no such completion. For each other
pattern the formula below has one variable for each class of positions and each colour.
Control: the same formula, with the split pairs of a listed word that completes the pattern left
free, must have a solution, and the solution must be a proper word that completes the pattern.

For the second statement, a pattern whose fixed letters contain a modular sum has no completion
without one. For each other pattern the formula has all positions as unknowns and forbids every
modular sum. Control: without the sums that pass 546 it must have a solution.
"""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from words import HERE, violations

M = 546


def formula(core, free, modular=False):
    """Clauses for: proper on [545], completes the pattern, only the pairs in free may split, and optionally no modular sum."""
    cell = lambda x: x if min(x, M - x) in free else min(x, M - x)
    var = lambda x, a: 6 * (cell(x) - 1) + a + 1
    out = {tuple(var(x, a) for a in range(6)) for x in range(1, M)}
    out |= {(-var(x, a), -var(x, b)) for x in range(1, M) for a in range(6) for b in range(a)}
    out |= {tuple(sorted({-var(x, a), -var(y, a), -var(x + y, a)}))
            for x in range(1, M // 2) for y in range(x, M - x) for a in range(6)}
    if modular:
        out |= {tuple(sorted({-var(x, a), -var(y, a), -var(x + y - M, a)}))
                for x in range(1, M) for y in range(x, M) if x + y > M for a in range(6)}
    out |= {(var(x, int(ch)),) for x, ch in enumerate(core, 1) if ch != "."}
    return sorted(out), var


def solve(clauses, folder):
    cnf, drat = folder / "f.cnf", folder / "f.drat"
    cnf.write_text(f"p cnf {6 * M} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
    run = subprocess.run(["cadical", "-q", str(cnf), str(drat)], capture_output=True, text=True)
    if run.returncode == 20:
        check = subprocess.run(["drat-trim", str(cnf), str(drat)], capture_output=True, text=True).stdout
        assert "s VERIFIED" in check
        return None
    assert run.returncode == 10
    return {int(t) for line in run.stdout.splitlines() if line.startswith("v ") for t in line[2:].split()}


def completion(word, core):
    """The renaming of the word that agrees with the pattern, or None."""
    to, back = {}, {}
    for a, ch in zip(word, core):
        if ch != "." and (to.setdefault(a, ch) != ch or back.setdefault(ch, a) != a):
            return None
    return to


def modular_sums(core):
    w = "." + core
    return [(x, y) for x in range(1, M) for y in range(x, M) if (x + y) % M and w[x] != "." and w[x] == w[y] == w[(x + y) % M]]


def proper_completion(model, var, core):
    word = [0] + [next(a + 1 for a in range(6) if var(x, a) in model) for x in range(1, M)]
    assert not violations(tuple(word)) and all(ch == "." or int(ch) + 1 == word[x] for x, ch in enumerate(core, 1))


def control_of_the_wrap_clauses(folder):
    """The same clauses for four colours modulo 45: a listed word of length 44 solves them exactly when it has no modular sum."""
    words44 = (HERE / "data/schur4-44.txt").read_text().split()
    wrap = [(x, y, (x + y) % 45) for x in range(1, 45) for y in range(x, 45) if (x + y) % 45]
    clean = [w for w in words44 if not any(w[x - 1] == w[y - 1] == w[z - 1] for x, y, z in wrap)]
    base = {tuple(4 * (x - 1) + a + 1 for a in range(4)) for x in range(1, 45)}
    base |= {(-(4 * (x - 1) + a + 1), -(4 * (x - 1) + b + 1)) for x in range(1, 45) for a in range(4) for b in range(a)}
    base |= {tuple(sorted({-(4 * (t - 1) + a + 1) for t in s})) for s in wrap for a in range(4)}
    digits = sorted(set("".join(words44)))
    fixed = lambda w: {(4 * (x - 1) + digits.index(ch) + 1,) for x, ch in enumerate(w, 1)}
    solved = [w for w in words44 if solve(sorted(base | fixed(w)), folder) is not None]
    assert solved == clean and len(clean) == 24
    print("control modulo 45:", len(solved), "of", len(words44), "words without modular sums")


def without_modular_sums(cores, folder):
    control_of_the_wrap_clauses(folder)
    left = [k for k, core in enumerate(cores, 1) if not modular_sums(core)]
    print("patterns without a modular sum in the fixed letters", left)
    for k in left:
        core, free = cores[k - 1], set(range(1, 273))
        assert solve(formula(core, free, modular=True)[0], folder) is None
        clauses, var = formula(core, free)
        proper_completion(solve(clauses, folder), var, core)
        print("pattern", k, "no completion without modular sums; proof verified; control: solution found")


if __name__ == "__main__":
    data = json.loads((HERE / "landscape.json").read_text())
    lists = [line for path in sys.argv[1:] for line in Path(path).read_text().split("\n") if line and line[0] != "#"]
    split = lambda w: [x for x in range(1, 273) if w[x - 1] != "." != w[M - x - 1] != w[x - 1]]
    left = [k for k, core in enumerate(data["cores"]) if not set(split(core)) - {182}]
    print("patterns", len(data["cores"]), "without a second fixed split pair", left)
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        without_modular_sums(data["cores"], folder)
        for k in left:
            core = data["cores"][k]
            assert solve(formula(core, {182})[0], folder) is None
            print("pattern", k, "fixed", 545 - core.count("."), "no completion with one split pair; proof verified")
            words = [w for w in lists if completion(w, core)]
            if words:
                pairs = set(min((split(w) for w in words), key=len))
                clauses, var = formula(core, pairs)
                proper_completion(solve(clauses, folder), var, core)
                print("  control with split pairs", sorted(pairs), "in", len(words), "listed words: solution found")
