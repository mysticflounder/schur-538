/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Mathlib.Data.Fin.Basic

/-!
# Comparator challenge: `S(6) ≤ 1836`

This file imports one Mathlib file and nothing of this package. It states the theorem with
`sorry`, so that a reader can read the claim here. `Solution.lean` proves it, and
`lake comparator` checks that both files state the same theorem.

The statement: every colouring of the positive integers with 6 colours has `x`, `y` and `x + y`
of one colour with `x + y ≤ 1837`, where `x = y` is allowed. So `{1, …, 1837}` is not the union
of six sum-free sets, and `S(6) ≤ 1836` for the Schur number `S(6)`.
-/

namespace SchurUpperBound

/-- Every colouring with 6 colours has a solution of `x + y = z` in one colour within
`1, …, 1837`. -/
theorem schur_six_le_1836 :
    ∀ c : ℕ → Fin 6, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 1837 ∧ c x = c y ∧ c (x + y) = c x := by
  sorry

end SchurUpperBound
