# Source of the paper

`schur-six-538.tex` is the source of `schur-six-538.pdf`. It reads `generated.tex` (the tables of words), `appendix-program.tex`, `appendix-ai.tex` and the figures.

## Build

`./build.sh` writes the tables of words and the PDF. `./build.sh --figures` draws the figures first. It needs `uv`, pdfLaTeX, `pdfinfo` and the Libertinus fonts.

## Programs

| File | Purpose |
|---|---|
| `check.py` | checks the partitions, and the numbers that the text states about them (standard library) |
| `words.py` | loads the partitions; split pairs, modular sums, dilates, proper prefixes |
| `landscape.py`, `align.py`, `mirrors.py` | counts over the public word lists; they write the `.json` files (numpy, scipy) |
| `known.py` | the same counts over all known words, from our databases; it wrote `known.json` |
| `five.py` | the 66 families of proper five-colourings of [160] and their sizes |
| `common49/` | every proper six-colouring of {1,…,546} differs from each dilate of the common pattern in at least 49 of its 420 fixed positions: the written argument (`PROOF.md`), the tables and `verify.py` (standard library, about 30 s) |
| `one_split.py` | no completion of the 23 patterns has {182, 364} as its only split pair, and none is free of modular sums about 546 (`cadical`, `drat-trim`) |
| `figures.py` | the eleven figures (matplotlib, numpy, scipy) |
| `tables.py` | writes `generated.tex`; the distances between the patterns and the descriptions of the families |
| `extreme4.cpp` | the 273 proper four-colourings of 1 to 44, in `data/schur4-44.txt` |

## Data

| File in `data/` | Source |
|---|---|
| `fredricksen-sweet-536.word` | Fredricksen and Sweet, Electron. J. Combin. 7 (2000), #R32 |
| `chen-zhu-long-537.txt` | Chen, Zhu and Long, [arXiv:2610.31362](https://arxiv.org/abs/2610.31362v1) |
| `mckenna-538.word` | version 1 of this paper; the same letters as `../schur6-538.word` |
| `eser-545.txt` | Onur Eşer, [schur-545](https://github.com/Hephaestus-Zero/schur-545/tree/v1), `anc/S6-545.txt`; the repository states its licence, CC BY 4.0 for the certificate data, since commit `6542d0e1`, where the file is the same |
| `goyal-545.json` | Alana Goyal, [swarm-studies](https://github.com/alanagoyal/swarm-studies), commit `de21cf8c`, `problems/schur-6/found/codex63-545.json` (MIT, see `LICENSE-goyal-545.txt`) |
| `search-word.tsv` | the search word of Section 5.4: the unit 103, and the word of length 545 that is its dilate by 103 |
| `punctured-549.txt` | a punctured mirror about 549, with 183 and 366 blank |
| `public/listed-55948.txt` | line 55948 of `research/all-545-words.txt` in [schur-numbers-research](https://github.com/mysticflounder/schur-numbers-research) at commit `4e93a397` |
| `family-paintings.tsv` | one verified word of each of the 23 families |
| `common-pattern.txt` | the pattern *K* of 420 fixed positions that recognizes the 23 families, and the unit of each family; from `lean/ClassicalSchur/SingleMaskData545.lean` in schur-numbers-research at commit `fc30d5a5` |
| `five-colour-families.txt` | the template modulo 161 and the 66 patterns on [160] with their numbers of completions |
| `family-splits.txt` | over all partitions in the families: the largest number of modular sums and the number of partitions for each number of split pairs, from `research/edit-bound-545/modular_families.py --details` in schur-numbers-research at commit `fc30d5a5` |
| `family-counts.txt` | the number of partitions in each family, from `research/independent-site-family/packing3072/locked-check.out` in schur-numbers-research |
| `public/box.txt` | `research/independent-site-family/box.txt` in the same repository and commit |

## Recompute the counts

With `R` the `research/` folder of [schur-numbers-research](https://github.com/mysticflounder/schur-numbers-research) at commit `4e93a3971587fcf1380dec60ddd33e01b1fd6ba6`:

```sh
PY="uv run --no-project --with numpy --with scipy python -B"
$PY landscape.py $R/edit-bound-545/scan.py $R/all-545-words.txt $R/all-545-words-2.txt
$PY align.py $R/all-545-words.txt $R/all-545-words-2.txt
$PY mirrors.py $R/all-545-words.txt $R/all-545-words-2.txt
python3 one_split.py $R/all-545-words.txt $R/all-545-words-2.txt
python3 check.py
```
