# At least 49 changes on the common pattern

The proof of the bound 49 in the corollary on the common pattern K. `verify.py` in this folder makes the finite
checks (standard library, about 30 s): `python3 paper/common49/verify.py`. The checks for the
last 12,872 cases were also repeated by a second program with its own implementation, with the same
result. That program is not in this folder, and it did not repeat the two earlier stages.

**Definitions.** K is the pattern in `../data/common-pattern.txt` (the table of the common pattern in the
paper): 420 of the positions 1, …, 545 have one of six colours and 125 are free. Its 545 characters have SHA-256
`38687735f147dbfce551d9fc3c704e579b6f331800f99686ee5f830d66e1e9f0`. For a unit u modulo 546, the
dilate of K gives position i the colour K(ui mod 546). A *site* is a position.

**Statement (PROVEN on paper, conditional on the finite checks below).** Let u be a unit modulo 546, π a
bijection of the six colours, and f a proper six-colouring of [1,546]. Then f(i) differs from
π(K(ui mod 546)) at **at least 49** of the 420 sites i at which the dilate has a colour. The free sites and
546 are not counted. We do not claim that 49 is attained.

## The budget and the first two stages

Rename the colours of f by π⁻¹. Let B_c be the set of sites to which the dilate gives colour c. The program checks that each B_c is sum-free. Let
a = f(546), and let d_c be the number of sites of B_c at which f does not have colour c, the *departures* from B_c.
For every p < 273 with p and 546−p both in B_a (an *a-pair*), at least one of the two departs, because
p + (546−p) = 546. Let n be the number of a-pairs; they are disjoint. Suppose that there are at most 48
departures in all. Then the five d_b with b ≠ a sum to at most 48−n, so there are integers D_b ≥ d_b ≥ 0
with sum 48−n. Such a choice of the five D_b is a *budget vector*.

For each a-pair choose one member that departs, its *representative*, and let b be its new colour. If x has
colour b in f, then every y in B_b with y = 2x or 2y = x departs, and so does at least one of y, z for every
two sites y, z of B_b of which x is the sum or the difference. Disjoint sets {y} and {y,z} of this kind give
different departures from B_b. We call such a family a *packing* and its size the cost of x in b. If several representatives have colour b, their
sums and positive differences cannot have colour b either, which gives further one-element sets.

1. *Direct stage.* `fixed_cost.json` has a row [u, a, v, Q] for each of the 864 cases. Q is a set of a-pairs,
   given by their smaller members. The program goes through all choices of representatives and of their new
   colours for the pairs in Q and finds at least v departures in all, including one for every a-pair. In 422 cases v ≥ 49.
2. *Budget stage.* For the other 442 cases, `quota48.json` has a row [u, a, C]. An entry [b, m, T] of C says:
   if every a-pair in T has a representative with new colour b, then there are at least m departures from B_b. Here b
   is the index, from 0, in the list of the five colours other than a. The program proves each entry again for
   every choice of representatives. Then it goes through all budget vectors. An a-pair cannot go to b when the
   cost in b of each of its members exceeds D_b. If m > D_b and all pairs of T but one can only go to b, the last
   one cannot go to b. A vector is excluded when some pair has no colour left, or when all pairs of T can only go to b.

This leaves 12,872 budget vectors in 413 cases. The rest of the proof excludes them.

## Using all sites

For each nonterminal b, let Z_b consist of the sites in [1,545] whose cost in b is at most D_b, together with all of B_b. Every site actually assigned b lies in Z_b. This also holds for the free sites.

Let T contain 546 and every site in none of the Z_b. It must be coloured a. Write F_b for the sites outside every Z_c with c distinct from a,b. Each must take a or b. For a set S let L(S) consist of all sums with repetition, positive differences and integral halves through 546. No site of L(S) may receive the colour of a monochromatic S.

Fix b and abbreviate F_b to F. Set U = F ∩ L(T), forced to b. Enlarge T by F ∩ L(U), then recompute U. An intersection or an ordinary sum in T or U is a contradiction. This enlargement is local to the chosen b.

Consider W = {x in F with 546−x in F}. If a complementary pair x,546−x in W is monochromatic, both members must have colour b because 546 has colour a. For t either member, **every y in F with y+t in W must then be a**. Otherwise y+t is a, its complement 546−y−t is b, and y+(546−y−t)=546−t is monochromatic in b. Adjoin these y to T to form V. Adjoin the pair and F ∩ L(V) to U to form Y, then enlarge V by F ∩ L(Y). A clash forces the original pair to split. A split at 273 is impossible. Every forced split with both sites in B_b charges one departure to d_b. Distinct such pairs are disjoint.

Write R for all sites of forced split pairs for this b. Whenever x,y,x+y belong to R, x and y agree in colour. If different, the colour at 546−x−y equals one of theirs, say that of x. But then x+(546−x−y)=546−y is monochromatic since y belongs to a split pair. The other case uses y. Thus x+y has the other colour. Consequently x,y,x+y,2x+y cannot all lie in R, by also applying the agreement to x and x+y. Equality x=y is permitted.

## A conditional packing for the last 76 vectors

Use the original T and F_b and put H_b = F_b ∩ L(T). These sites are forced into b. For any forced subset H of b, including H_b or H_b together with a putative further site z, use the following lower bound on departures from B_b.

* If H contains an ordinary sum, the condition is impossible.
* Charge every site of B_b ∩ L(H) as a singleton. Each must leave b. Remove those sites and H from the available sites of B_b.
* On the remainder, take the largest t, remove it, and consider x in H ∖ B_b in increasing order. If v = |x−t| is still present, remove v and charge one for {v,t}, then move to the next largest remaining site. Either v+t=x or v+x=t. If no v is present, discard t without charge.

The charges concern disjoint sets of sites of B_b, so sharing a forced arrival among charges causes no double counting. There is no claim of optimality. If H_b alone exceeds the budget this is a contradiction. Otherwise remove z from Z_b whenever the test on H_b ∪ {z} fails. For speed one may skip this strengthening when H_b is contained in B_b. Use the initial H_b for every colour. A single simultaneous update suffices. Recompute T and each F_b just once and check T and F_b ∩ L(T) for a clash.

**EMPIRICALLY VERIFIED.** All 144 units and six possible terminal colours are represented. Direct inequalities handle 422 rows. For the other 442 rows the previous budget inequalities are checked over 3,369,592 vectors. The remaining 12,872 are rejected in the following mutually exclusive counts, ordered by first recorded reason for each vector.

| Reason | Vectors |
| --- | ---: |
| Two-colour forced clash | 8,629 |
| Too many forced split departures from B_b | 3,905 |
| Four sites x,y,x+y,2x+y | 262 |
| Conditional pack on H_b | 14 |
| Terminal clash after one strengthening | 54 |
| Other forced clash after one strengthening | 8 |
