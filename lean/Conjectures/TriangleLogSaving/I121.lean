import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Complex

theorem Conjectures.TriangleLogSaving.I121 :
∀ (a z : ℕ → ℂ) (u v m : ℕ),
  0 < u → 0 < v → 0 < m →
  (∀ n : ℕ, 0 < n → ‖a n‖ = 1 ∧ ‖z n‖ = 1) →
  (∀ x y : ℕ, 0 < x → 0 < y → a (x * y) = a x * a y) →
  ‖a v * starRingEnd ℂ (a u) - z (v * m) * starRingEnd ℂ (z (u * m))‖ ^ 2
    ≤ 2 * (‖a (v * m) - z (v * m)‖ ^ 2 + ‖a (u * m) - z (u * m)‖ ^ 2) := by
  intro a z u v m hu hv hm h ha
  have iden : a (v*m) * starRingEnd ℂ (a (u*m)) = a v * starRingEnd ℂ (a u) := by
    rw [ha v m hv hm, ha u m hu hm, map_mul, mul_mul_mul_comm,
      Complex.mul_conj', (h m hm).1]
    simp
  rw [← iden]
  have aux (x y b c : ℂ) (hy : ‖y‖ = 1) (hb : ‖b‖ = 1) :
      ‖x * starRingEnd ℂ y - b * starRingEnd ℂ c‖ ^ 2 ≤
        2 * (‖x-b‖ ^ 2 + ‖y-c‖ ^ 2) := by
    have ht := norm_add_le ((x-b) * starRingEnd ℂ y) (b * starRingEnd ℂ (y-c))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hy, hb,
      mul_one, one_mul, map_sub] at ht
    rw [show x * starRingEnd ℂ y - b * starRingEnd ℂ c =
        (x-b) * starRingEnd ℂ y + b * (starRingEnd ℂ y - starRingEnd ℂ c) by ring]
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by
      nlinarith only [sq_nonneg (‖x-b‖ - ‖y-c‖)])
  exact aux _ _ _ _ (h _ (Nat.mul_pos hu hm)).1 (h _ (Nat.mul_pos hv hm)).2

