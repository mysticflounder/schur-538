# S(6) ≤ 1836 in Lean

S(k) is the largest n such that {1, …, n} splits into k sum-free sets. R_k(3) is the least N such that every colouring of the edges of the complete graph on N vertices with k colours has a triangle in one colour. This Lean 4 package proves

| Theorem | Statement |
|---|---|
| `triangleRamsey_four_62` | R₄(3) ≤ 62 |
| `triangleRamsey_five_307`, `triangleRamsey_six_1838` | R₅(3) ≤ 307 and R₆(3) ≤ 1838 |
| `schurNumber_five_le_301` | S(5) ≤ 301 |
| `schurNumber_six_le_1836` | S(6) ≤ 1836 |
| `schurPalNumber_le_schurModNumber` | for every k, the palindromic Schur number is at most the modular one |

All are in the namespace `ClassicalSchur`. `UpperBound.lean` states each of them.

None of these bounds is new. R₄(3) ≤ 62 is the theorem of S. E. Fettes, R. L. Kramer and S. P. Radziszowski, *An upper bound of 62 on the classical Ramsey number R(3,3,3,3)*, Ars Combinatoria 72 (2004), 41–63, and the others follow from it by known arguments. S(5) = 160 is a theorem of M. J. H. Heule (2018), which this package does not prove.

## The proof

The proof follows the route of Fettes, Kramer and Radziszowski through two vertices with 16 neighbours in one colour. It does not use their tables. Lean computes a list of 4,148 partial colourings such that every colouring of the 62 vertices without such a triangle contains one of them. Each is refuted by a tree of cases, which the Lean kernel checks. There are no SAT certificates, and the proof does not use `native_decide`.

The program `emit_fkr62.cpp` wrote the files `OrbitTables.lean`, `Models.lean` and `Cert0` to `Cert5`. The proof does not depend on the program: Lean checks everything that it wrote.

## Build

```sh
lake exe cache get
lake build
```

The toolchain is in `lean-toolchain` (Lean v4.37.0), and Mathlib is pinned in `lakefile.toml`. With the Mathlib cache, a build takes about two hours of processor time, and one Lean process needs up to 11 GB of memory.

`UpperBound.lean` checks that no module of the package declares an axiom and that each of its theorems depends only on `propext`, `Classical.choice` and `Quot.sound`. The build fails otherwise.

## Check with Comparator

`Challenge.lean` states S(6) ≤ 1836 with Mathlib alone, and `Solution.lean` proves it from this package. The workflow [`upper-bound.yml`](../.github/workflows/upper-bound.yml) builds the package on a GitHub runner and runs `lake comparator` with [`comparator.json`](comparator.json). It checks that both files state the same theorem, that the proof uses only the three axioms above, and that the kernels of Lean and nanoda accept it.

## Tools and licence

AI systems wrote the Lean files, under the direction of Adam McKenna. The licence is the [Apache License 2.0](LICENSE).
