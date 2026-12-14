import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Level104

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors
open Mine41 Real

variable {B M L : ℝ}

theorem factor_growth (hb : 100000000 ≤ B) :
    ∀ᶠ L in atTop, -log (factor B L) ≤ L / 20000000 := by
  filter_upwards [weighted_band B,eventually_ge_atTop (0:ℝ)] with L h hp
  have h₂ : 2 ≤ B := by linarith
  have he := (log_band h₂ L (fun i hi => (reg h₂ L i hi).2)).2
  have hx : 100000000 * (∑ i ∈ band B L, g i) ≤ ∑ i ∈ band B L, ell i * g i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (hb.trans (mem_band.mp hi).2.1.le) (reg h₂ L i hi).1
  linarith

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem remainder (hb : 100000000 ≤ B) :
    ∀ᶠ L in atTop, precision L * (factor B L)⁻¹^10 ≤ 1/1000000 * factor B L := by
  filter_upwards [factor_growth hb,eventually_ge_atTop (100000000:ℝ)] with L hl hx
  have hp := factor_pos (by linarith : 2 ≤ B) L
  apply (mul_le_mul_iff_left₀ (inv_pos.mpr hp)).mp
  rw [mul_assoc, mul_assoc (1/1000000:ℝ),mul_inv_cancel₀ hp.ne',mul_one,← pow_succ]
  have eq : (factor B L)⁻¹ = exp (-log (factor B L)) := by
    rw [exp_neg, exp_log hp]
  rw [eq,← exp_nat_mul,precision,← exp_add]
  apply le_trans (exp_le_exp.mpr (show -L/4000 + (10+1:ℕ)* -log (factor B L) ≤ -(15:ℝ) by
    push_cast; linarith))
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (15:ℝ) = (15:ℕ)*1 by norm_num,exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 15
  linarith

theorem sub_remainder (hb : 2 ≤ B) (M : ℝ) (hm : M ≤ L)
    (he : precision L * (factor B L)⁻¹^10 ≤ 1/1000000 * factor B L) :
    precision L * (factor B M)⁻¹^10 ≤ 1/1000000 * factor B L := by
  have h := one_div_le_one_div_of_le (factor_pos hb L) (factor_anti hb hm)
  simp only [one_div] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (inv_nonneg.mpr (factor_pos hb M).le) h _) (exp_pos _).le) he

theorem total_remainder (hb : 2 ≤ B)
    (he : precision L * (factor B L)⁻¹^10 ≤ 1/1000000 * factor B L) :
    precision L ≤ 1/1000000 * factor B L := by
  have hv : 1 ≤ (factor B L)⁻¹ := by
    rw [← one_div,le_div_iff₀ (factor_pos hb L),one_mul]
    exact factor_le_one hb L
  exact (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hv (n := 10))).trans he

end Disc104.Fine
end
