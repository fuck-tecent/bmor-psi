import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1Six

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

private theorem natRem (n k : ℕ) : Nat.mod n k = HMod.hMod n k := rfl

/-!
The determinant-38 child is an index-four affine neighbour of
`x² + y² + 2z²`.  If

`a² + b² + 2c² = 2n - 19`,

then exactly one of `a,b` is odd.  Splitting that odd coordinate modulo four
gives one of four integral neighbour maps.  Each map satisfies
`2 * F1_6 = a² + b² + 2c² + 19`.  Thus the existing odd `⟨1,1,2⟩`
theorem closes every `n ≥ 10`; the nine smaller values are explicit.
-/

private def q16 {R : Type*} [CommRing R] (x y z w : R) : R :=
  x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 2 * y * w + 6 * w ^ 2

private theorem represents_F1_6_large (n : ℕ) (hn : 10 ≤ n) :
    ∃ x y z w : ℤ, q16 x y z w = (n : ℤ) := by
  let N := 2 * n - 19
  have hNodd : Nat.mod N 2 = 1 := by
    dsimp [N]
    (simp only [natRem] at *; omega)
  have hNcast : (N : ℤ) = 2 * (n : ℤ) - 19 := by
    dsimp [N]
    (simp only [natRem] at *; omega)
  have hNshape : (N : ℤ) = 2 * (N / 2 : ℕ) + 1 := by (simp only [natRem] at *; omega)
  obtain ⟨a, b, c, habc⟩ := Ternary.repr112_odd N hNodd
  rcases Int.even_or_odd a with ⟨A, hA⟩ | ⟨A, hA⟩ <;>
    rcases Int.even_or_odd b with ⟨B, hB⟩ | ⟨B, hB⟩
  · exfalso
    rw [hA, hB, hNshape] at habc
    ring_nf at habc
    (simp only [natRem] at *; omega)
  · -- `a = 2A`; split the odd coordinate `b = 2B+1` modulo four.
    rcases Int.even_or_odd B with ⟨D, hD⟩ | ⟨D, hD⟩
    · refine ⟨-c, -A - D, D - 1, D + 1, ?_⟩
      rw [hNcast, hA, hB, hD] at habc
      dsimp [q16]
      ring_nf at habc ⊢
      nlinarith only [habc]
    · refine ⟨-c, -A + D + 1, -D - 2, -D, ?_⟩
      rw [hNcast, hA, hB, hD] at habc
      dsimp [q16]
      ring_nf at habc ⊢
      nlinarith only [habc]
  · -- `b = 2B`; split the odd coordinate `a = 2A+1` modulo four.
    rcases Int.even_or_odd A with ⟨D, hD⟩ | ⟨D, hD⟩
    · refine ⟨-c, -D - B, D - 1, D + 1, ?_⟩
      rw [hNcast, hA, hB, hD] at habc
      dsimp [q16]
      ring_nf at habc ⊢
      nlinarith only [habc]
    · refine ⟨-c, D - B + 1, -D - 2, -D, ?_⟩
      rw [hNcast, hA, hB, hD] at habc
      dsimp [q16]
      ring_nf at habc ⊢
      nlinarith only [habc]
  · exfalso
    rw [hA, hB, hNshape] at habc
    ring_nf at habc
    (simp only [natRem] at *; omega)

theorem represents_F1_6 (n : ℕ) (hn : 0 < n) :
    ∃ x y z w : ℤ, q16 x y z w = (n : ℤ) := by
  by_cases hlarge : 10 ≤ n
  · exact represents_F1_6_large n hlarge
  · have hsmall : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
        n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨-1, 0, 0, 0, by norm_num [q16]⟩
    · exact ⟨0, -1, 0, 0, by norm_num [q16]⟩
    · exact ⟨-1, -1, 0, 0, by norm_num [q16]⟩
    · exact ⟨-2, 0, 0, 0, by norm_num [q16]⟩
    · exact ⟨-1, -1, 1, 0, by norm_num [q16]⟩
    · exact ⟨-2, -1, 0, 0, by norm_num [q16]⟩
    · exact ⟨-1, -1, 0, 1, by norm_num [q16]⟩
    · exact ⟨-2, -1, 1, 0, by norm_num [q16]⟩
    · exact ⟨-3, 0, 0, 0, by norm_num [q16]⟩

theorem universal_F1_6 : IsUniversal (childMatrix 1 0 6) :=
  isUniversal_of_poly (by simpa [q16] using represents_F1_6)

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1
