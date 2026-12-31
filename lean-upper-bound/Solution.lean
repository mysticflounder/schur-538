/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.TriangleRamseyFour62

/-!
# Comparator solution: `S(6) ≤ 1836`

Proves the theorem of `Challenge.lean` from `ClassicalSchur.schurNumber_six_le_1836`.
-/

namespace SchurUpperBound

open ClassicalSchur

/-- Every colouring with 6 colours has a solution of `x + y = z` in one colour within
`1, …, 1837`. -/
theorem schur_six_le_1836 :
    ∀ c : ℕ → Fin 6, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 1837 ∧ c x = c y ∧ c (x + y) = c x := by
  intro c
  by_contra h
  have hc : SchurColoring 1837 c := fun x y hx hy hxy hsame hsum =>
    h ⟨x, y, hx, hy, hxy, hsame, hsum⟩
  have hle : 1837 ≤ schurNumber 6 := le_csSup (bddAbove_schurColoring 6) ⟨c, hc⟩
  exact absurd (hle.trans schurNumber_six_le_1836) (by decide)

end SchurUpperBound
