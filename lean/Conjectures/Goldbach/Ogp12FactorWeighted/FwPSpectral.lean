import Conjectures.Goldbach.Ogp12FactorWeighted.FwPBasic

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]

lemma sup_l2 {H : ℝ} (hH : 0 ≤ H) (f : V p → ℂ) (hf : ∀ x, ‖f x‖ ≤ H) :
    Real.sqrt (∑ x, ‖f x‖ ^ 2) ≤ (p : ℝ) * H := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _x : V p, H^2 := sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, cardV, Nat.cast_pow, mul_pow]

lemma hit_row (a : ZMod p) (g : V p → ℂ) (x : V p) :
    (∑ y, hit a x y * g y) = (p : ℂ) *
      ((∑ y, if N x * N (y-x) = a then g y else 0) / (p : ℂ) -
        (∑ y, g y) / (p : ℂ)^2) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [hit, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← mul_sum]
  field_simp

lemma bilinear {C H : ℝ} (hC : 0 ≤ C) (hs : Spec C) (hp : 2 < p) (hH : 0 ≤ H)
    (a : ZMod p) (ha : a ≠ 0) (f g : V p → ℂ) (hf : ∀ x, ‖f x‖ ≤ H) (hg : ∀ x, ‖g x‖ ≤ H) :
    ‖∑ x, f x * (∑ y, hit a x y * g y)‖ ≤
      H^2 * (p : ℝ)^3 * (C * (p : ℝ)^(-(1:ℝ)/8)) := by
  let T := fun x : V p =>
    (∑ y, if N x * N (y-x) = a then g y else 0) / (p : ℂ) - (∑ y, g y) / (p : ℂ)^2
  have hpr : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hT := hs p a hp ha g
  change Real.sqrt ((∑ x, ‖T x‖^2) / (p:ℝ)^2) ≤ C * (p : ℝ)^(-(1:ℝ)/8) * Real.sqrt ((∑ x, ‖g x‖^2) / (p:ℝ)^2) at hT
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hpr.le,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hpr] at hT
  have hsum : (∑ x, f x * (∑ y, hit a x y * g y)) = (p:ℂ) * ∑ x, f x * T x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [hit_row, mul_left_comm]
  rw [hsum, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (p:ℝ) * ∑ x, ‖f x * T x‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hpr.le
    _ = (p:ℝ) * ∑ x, ‖f x‖ * ‖T x‖ := by simp_rw [norm_mul]
    _ ≤ (p:ℝ) * (Real.sqrt (∑ x, ‖f x‖ ^ 2) * Real.sqrt (∑ x, ‖T x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hpr.le
    _ ≤ (p:ℝ) * (((p:ℝ) * H) * (C * (p:ℝ)^(-(1:ℝ)/8) * ((p:ℝ) * H))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (sup_l2 hH f hf) (hT.trans (mul_le_mul_of_nonneg_left
          (sup_l2 hH g hg) (by positivity))) (by positivity) (by positivity)) hpr.le
    _ = _ := by ring

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
