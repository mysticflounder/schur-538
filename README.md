# The sixth Schur number is at least 538

A paper, the partitions it discusses, the programs that check them, and a Lean 4 proof. S(k) is the largest n such that the integers 1 to n have a colouring with k colours and no monochromatic x + y = z, with x = y allowed.

**The record is S(6) ≥ 545.** Onur Eşer proved it in the [preprint of 12 December 2026](https://github.com/Hephaestus-Zero/schur-545/tree/v1). Alana Goyal's repository [swarm-studies](https://github.com/alanagoyal/swarm-studies) contains a partition of the same length from a run dated 12 December 2026. Version 1 of this paper (November 2026) proved S(6) ≥ 538.

The second version of the paper keeps the partition of {1, …, 538} and adds:

- both partitions of {1, …, 545}, checked;
- the rules behind the length 545, each with a proof, and a recipe that uses them;
- the 3 581 986 partitions of {1, …, 545} that we know, and their common shape; 149 175 of them are in a public list;
- a description of each of the 23 families into which they fall, and one pattern of 420 positions that recognizes all of them;
- the modular and palindromic variants of the problem, and a comparison with five colours;
- what is known about 546, with the results of Eşer on split pairs. Whether S(6) ≥ 546 is open: 545 ≤ S(6) ≤ 1836;
- an account of the program that found the partition of {1, …, 538}.

Read [the paper](paper/schur-six-538.pdf). To cite it, use the DOI [10.5281/zenodo.23937655](https://doi.org/10.5281/zenodo.23937655) or `CITATION.cff`. Please cite Eşer's preprint for the bound S(6) ≥ 545.

## Files

| Path | Content |
|---|---|
| `paper/schur-six-538.pdf` | The paper. Its source, its figures, its data and its programs are in [`paper/`](paper/README.md). |
| `lean/SchurSix538.lean` | The Lean theorem for 538 and its proof. Imports Lean core only. |
| `lean/Challenge.lean` | The statement alone, with `sorry`, for the comparator. |
| `lean/comparator.json`, `lean/formalization.yaml` | The comparator configuration and the metadata of the formalization. |
| `lean-upper-bound/` | A separate Lean package that proves S(6) ≤ 1836. It uses Mathlib; see its [README](lean-upper-bound/README.md). |
| `schur6-538.word` | The colouring of 1 to 538: letter i is the colour of the integer i. |
| `schur6-538-b.word` | A second colouring in the same format. The Lean theorem and the paper do not use it. |
| `check_recursive_bounds.py` | Builds the partitions behind the bounds of version 1 for S(8), S(11) and S(13), and checks them directly. |

Version 1 of the paper is in the [release v1.2.0](https://github.com/mysticflounder/schur-538/releases/tag/v1.2.0).

## Check it

The Lean theorem:

```lean
theorem schur_six_538 :
    ∃ c : Nat → Fin 6, ∀ x y : Nat, 1 ≤ x → 1 ≤ y → x + y ≤ 538 →
      ¬ (c x = c y ∧ c y = c (x + y))
```

```sh
cd lean
lake build
```

The toolchain is in `lean/lean-toolchain` (Lean v4.35.0-rc3). The build prints the axioms of four theorems, among them `schur_six_538`. For `schur_six_538` they are `propext` and `Quot.sound`. The proof file has no `sorry` and no `native_decide`. The Lean files here do not cover the length 545; Eşer's repository has a Lean proof of that bound.

The partitions and the numbers that the paper states about them need Python only:

```sh
python3 paper/check.py
```

The workflow `.github/workflows/lean.yml` runs the Lean build and this program. `python3 check_recursive_bounds.py` checks the partitions for S(8), S(11) and S(13); it runs for several minutes.

## License

[CC BY 4.0](LICENSE), except for `paper/data/goyal-545.json`, which has the MIT licence in `paper/data/LICENSE-goyal-545.txt`, and for `lean-upper-bound/`, which has the [Apache License 2.0](lean-upper-bound/LICENSE).
