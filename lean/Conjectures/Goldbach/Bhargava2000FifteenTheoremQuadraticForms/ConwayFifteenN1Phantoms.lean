import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1Certs

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

theorem phantom_F0_0 : ¬ Represents (childMatrix 0 0 0) (7 : ℤ) := by
  rintro ⟨v, hv⟩
  apply N1_not_represents_7
  refine ⟨![v 0, v 1, v 2], ?_⟩
  rw [evalQ_childMatrix] at hv
  simp [evalQ, Fin.sum_univ_three]
  norm_num at hv ⊢
  linear_combination hv

private theorem z_small {z : ℤ} (h : z ^ 2 ≤ 2) : z = -1 ∨ z = 0 ∨ z = 1 := by
  have hlo : -2 < z := by nlinarith
  have hhi : z < 2 := by nlinarith
  omega

private theorem phantom_core {b k : ℤ} (hb : b = 2 ∨ b = 4)
    (hk : (b = 2 ∧ k = 2) ∨ (b = 4 ∧ k = 8)) :
    ¬ ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 +
        b * z * w + k * w ^ 2 = 7 := by
  rintro ⟨x, y, z, w, hq⟩
  have hdbl :
      2 * x ^ 2 + (2 * y + z) ^ 2 + (z + b * w) ^ 2 + 6 * z ^ 2 = 14 := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
  have hzsq : z ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg (2 * y + z), sq_nonneg (z + b * w)]
  rcases z_small hzsq with rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · have hdec : ∀ a d e : ZMod 8,
          2 * a ^ 2 + (2 * d - 1) ^ 2 + (-1 + 2 * e) ^ 2 + 6 ≠ 14 := by
        decide
      apply hdec (x : ZMod 8) (y : ZMod 8) (w : ZMod 8)
      have hc := congrArg (fun t : ℤ => (t : ZMod 8)) hdbl
      push_cast at hc
      exact (by simpa only [Int.cast_ofNat, Int.cast_negSucc, sub_eq_add_neg] using hc)
    · have hdec : ∀ a d e : ZMod 8,
          2 * a ^ 2 + (2 * d - 1) ^ 2 + (-1 + 4 * e) ^ 2 + 6 ≠ 14 := by
        decide
      apply hdec (x : ZMod 8) (y : ZMod 8) (w : ZMod 8)
      have hc := congrArg (fun t : ℤ => (t : ZMod 8)) hdbl
      push_cast at hc
      exact (by simpa only [Int.cast_ofNat, Int.cast_negSucc, sub_eq_add_neg] using hc)
  · rcases hb with rfl | rfl
    · have hdec : ∀ a d e : ZMod 16,
          2 * a ^ 2 + (2 * d) ^ 2 + (2 * e) ^ 2 ≠ 14 := by
        decide
      apply hdec (x : ZMod 16) (y : ZMod 16) (w : ZMod 16)
      have hc := congrArg (fun t : ℤ => (t : ZMod 16)) hdbl
      push_cast at hc
      simpa only [Int.cast_ofNat, zero_mul, add_zero, zero_add] using hc
    · have hdec : ∀ a d e : ZMod 16,
          2 * a ^ 2 + (2 * d) ^ 2 + (4 * e) ^ 2 ≠ 14 := by
        decide
      apply hdec (x : ZMod 16) (y : ZMod 16) (w : ZMod 16)
      have hc := congrArg (fun t : ℤ => (t : ZMod 16)) hdbl
      push_cast at hc
      simpa only [Int.cast_ofNat, zero_mul, add_zero, zero_add] using hc
  · rcases hb with rfl | rfl
    · have hdec : ∀ a d e : ZMod 8,
          2 * a ^ 2 + (2 * d + 1) ^ 2 + (1 + 2 * e) ^ 2 + 6 ≠ 14 := by
        decide
      apply hdec (x : ZMod 8) (y : ZMod 8) (w : ZMod 8)
      have hc := congrArg (fun t : ℤ => (t : ZMod 8)) hdbl
      push_cast at hc
      exact (by simpa only [Int.cast_ofNat] using hc)
    · have hdec : ∀ a d e : ZMod 8,
          2 * a ^ 2 + (2 * d + 1) ^ 2 + (1 + 4 * e) ^ 2 + 6 ≠ 14 := by
        decide
      apply hdec (x : ZMod 8) (y : ZMod 8) (w : ZMod 8)
      have hc := congrArg (fun t : ℤ => (t : ZMod 8)) hdbl
      push_cast at hc
      exact (by simpa only [Int.cast_ofNat] using hc)

theorem phantom_F2_2 : ¬ Represents (childMatrix 0 1 2) (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_childMatrix] at hv
  apply phantom_core (b := 2) (k := 2) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)
  exact ⟨v 0, v 1, v 2, v 3, by norm_num at hv ⊢; linear_combination hv⟩

theorem phantom_F3_8 : ¬ Represents (childMatrix 0 2 8) (7 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_childMatrix] at hv
  apply phantom_core (b := 4) (k := 8) (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)
  exact ⟨v 0, v 1, v 2, v 3, by norm_num at hv ⊢; linear_combination hv⟩

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1
