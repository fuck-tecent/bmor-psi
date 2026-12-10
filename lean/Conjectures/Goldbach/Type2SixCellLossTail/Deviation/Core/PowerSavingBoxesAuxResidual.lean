import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.PowerSavingDefs

/-
Candidate port from goldbach-frontier b9a1090c996159da138958e0939535a836e49d63.
Original authors and contributors; Apache-2.0. Exact inputs and source removals are bound in the adjacent manifest.
Isolated static candidate: no compilation or formal verification has been run.
-/


/-! Box counts, vanishing Möbius coordinates and the normalized shell estimate. -/

namespace Goldbach.GlobalDeviation.Boxes
open Goldbach
variable {σ : ℝ}
open Finset
open scoped Classical
noncomputable section

theorem model_le_V (p : PSExponents) {X : ℕ} (hx : 1 ≤ x X) :
    x X ^ (1 - a p + p.s + ξ p) ≤ V X p := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  have h := p.margin
  unfold rangeGap at h
  unfold dStar w a c ξ s
  linarith [p.s_pos]

private lemma shell_fraction {X : ℕ} {A : Finset ℕ} (p : PSExponents) (hx : 0 < x X)
    (hA : x X ^ a p ≤ m A)
    (hspec : ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A)) :
    ((ℋ X A p).card : ℝ) / P X ≤ x X ^ (2*ξ p - a p) := by
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have ha := Real.rpow_pos_of_pos hx (a p)
  calc
    _ ≤ ((Spec X A p).card : ℝ) / P X := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast card_filter_le _ _
    _ ≤ _ := hspec
    _ ≤ 1 / (η X p ^ 2 * x X ^ a p) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    _ = _ := by
      unfold η
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, one_div, ← Real.rpow_neg hx.le]
      congr 1
      push_cast
      ring

private lemma finite_norm_bound (P : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k ∈ E, ‖Z (gridPoint P k)‖ ≤ C) :
    gridNorm P E Z ≤ Real.sqrt ((E.card : ℝ)/P) * C := by
  unfold gridNorm gridMean
  calc
    _ ≤ Real.sqrt ((∑ _k ∈ E, C^2)/(P:ℝ)) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) _
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_div_right_comm, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hC]

theorem residual_bound {X : ℕ} {A : Finset ℕ} (p : PSExponents) (hx : 0 < x X)
    (hA : x X ^ a p ≤ m A) (hspec : ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A))
    (hs : 32 ≤ x X ^ (p.s - 2*ξ p - tau p / 2)) (Z : ℝ → ℂ)
    (hz : ∀ k ∈ ℋ X A p, ‖Z (α_k X k)‖ ≤ 2*x X^ξ p*V X p) :
    gridNorm (P X) (ℋ X A p) Z ≤ Real.sqrt (shellScale X p) / 16 := by
  have hC : 0 ≤ 2*x X ^ ξ p * V X p := by unfold V; positivity
  calc
    _ ≤ _ := finite_norm_bound (P X) (ℋ X A p) Z _ hC hz
    _ ≤ Real.sqrt (x X ^ (2*ξ p-a p)) * (2*x X^ξ p*V X p) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (shell_fraction p hx hA hspec)) hC
    _ = 2 * x X ^ (1/2 - p.s + 2*ξ p) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
      unfold V
      calc
        _ = 2*((x X ^ ((2*ξ p-a p)*(1/2:ℝ)) * x X^ξ p) * x X^dStar p) := by ring
        _ = _ := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]
          unfold dStar w
          congr 2
          ring
    _ ≤ _ := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16), shellScale, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hx.le]
      calc
        _ = 32*x X ^ (1/2 - p.s + 2*ξ p) := by ring
        _ ≤ x X ^ (p.s - 2*ξ p - tau p / 2) * x X ^ (1/2 - p.s + 2*ξ p) :=
          mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hx.le _)
        _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

end
end Goldbach.GlobalDeviation.Boxes
