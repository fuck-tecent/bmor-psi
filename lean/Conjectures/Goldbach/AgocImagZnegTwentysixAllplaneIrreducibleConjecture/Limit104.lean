import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Credit104
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Mixed104

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/
open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

theorem long_remainder (hb : 100000000 ≤ B) :
    ∀ᶠ L in atTop, precision L * (factor B (6*L))⁻¹^10 ≤ 1/1000000 * factor B (6*L) := by
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<6)).eventually (factor_growth hb),eventually_ge_atTop (100000000:ℝ)] with L hl hx
  change -log (factor B (6*L)) ≤ 6*L/20000000 at hl
  have hp := factor_pos (by linarith : 2 ≤ B) (6*L)
  apply (mul_le_mul_iff_left₀ (inv_pos.mpr hp)).mp
  rw [mul_assoc, mul_assoc (1/1000000:ℝ),mul_inv_cancel₀ hp.ne',mul_one,← pow_succ]
  have eq : (factor B (6*L))⁻¹ = exp (-log (factor B (6*L))) := by
    rw [exp_neg, exp_log hp]
  rw [eq,← exp_nat_mul,precision,← exp_add]
  apply le_trans (exp_le_exp.mpr (show -L/4000 + (10+1:ℕ)* -log (factor B (6*L)) ≤ -(15:ℝ) by
    push_cast; linarith))
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (15:ℝ) = (15:ℕ)*1 by norm_num,exp_nat_mul]
  have h := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 15
  linarith

variable {z : R}

namespace Stage

variable (S : Stage z B)

structure Sound (L : ℝ) : Prop where
  fit : S.Eligible L
  counts : Weighed L
  small : precision L * (factor B (6*L))⁻¹^10 ≤ 1/1000000 * factor B (6*L)

theorem sound (h : RangeBase B) (h6 : Six) :
    ∀ᶠ L in atTop, S.Sound L := by
  filter_upwards [S.eligible h,weighed h6,long_remainder h.big] with L he hw hr
  exact ⟨he,hw,hr⟩

variable {S}

theorem Sound.valid (h : S.Sound L) (hi : Rich L I) : Valid B L I :=
  ⟨by linarith [h.fit.window.1],h.fit.window.2.1,S.threshold,hi,h.fit.finite,h.counts⟩

theorem Sound.error (h : S.Sound L) (I : Idl) (hj : j ≤ 1325) :
    precision L * (V (weight L) (levels B L I j))⁻¹^10 ≤ 1/1000000 * factor B L := by
  have hl : 0 < L := by linarith [h.fit.window.1]
  have hr := (levels_reg (I := I) hl h.fit.window.2.1 S.threshold hj).V_pos
  have he := one_div_le_one_div_of_le (factor_pos S.threshold _)
    (v_lower (I := I) hl h.fit.window.2.1 S.threshold hj)
  simp only [one_div] at he
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) he 10)
    (show 0 ≤ precision L from (exp_pos _).le)).trans (h.small.trans ?_)
  exact mul_le_mul_of_nonneg_left (factor_anti S.threshold (by linarith)) (by norm_num)

variable (S)

def guarded (L : ℝ) (I : Idl) (c : R) (j : ℕ) :=
  (S.along L I c).filter (safe (hit z L) (levels B L I j))

theorem guard_bound (h : S.Sound L) (hi : Rich L I) (c : R)
    (hj : j ∈ Ico 250 1325) (hsize : 250 * ell I ≤ ((j:ℝ)+1)*L) :
    ((S.guarded L I c j).card:ℝ) ≤ S.target L * (invN I * feeR j) := by
  have hv := h.valid hi
  have hl := hv.pos
  have hj' := (mem_Ico.mp hj).2.le
  have hg := hv.regular hj'
  have ht : slot j < 2650 := by unfold slot;omega
  have hu : 0 ≤ spanR L (slot j) := by unfold spanR;positivity
  have hw : 2 * spanR L (slot j) ≤ budget L - ell I := by
    rw [spanR,slot,Nat.cast_sub (by omega : j ≤ 2648),budget]
    push_cast
    linarith only [hsize]
  have hy := mul_pos (S.positive h.fit.window) (invN_pos hi.1.1)
  have htest := (S.refined h.fit.window hi c hj').selberg hg
    (fun p hp => weights_nn B (6*L) p (levels_sub hl hv.range hj' hp))
    hy.le (exp_pos _).le hu hw
  let V₀ := V (weight L) (levels B L I j)
  let H₀ := H (weight L) ell (levels B L I j) (spanR L (slot j))
  have hp : 0 < H₀ := zero_lt_one.trans_le (H_ge hg ell hu)
  have hV : 0 < V₀ := hg.V_pos
  have Hfee : H₀⁻¹ ≤ (feeR j - 1/1000000) * factor B L := by
    rw [← one_div,div_le_iff₀ hp,mul_assoc]
    exact (fee_cover hj).2.trans (mul_le_mul_of_nonneg_left
      (hv.grant hj ht) (sub_nonneg.mpr (fee_cover hj).1))
  have he : V₀ * (precision L * V₀⁻¹^10) ≤ 1/1000000 * factor B L :=
    (mul_le_of_le_one_left (mul_nonneg (exp_pos _).le (pow_nonneg (inv_nonneg.mpr hV.le) _))
      hg.V_le_one).trans (h.error I hj')
  have Hsum : V₀ * ((V₀ * H₀)⁻¹ + precision L * V₀⁻¹^10) ≤ factor B L * feeR j := by
    rw [mul_add,show V₀ * (V₀ * H₀)⁻¹ = H₀⁻¹ by field_simp]
    linarith only [he,Hfee]
  rw [cdf_eq,mul_assoc (S.y L * invN I)] at htest
  refine htest.trans ((mul_le_mul_of_nonneg_left Hsum hy.le).trans_eq ?_)
  unfold target
  ring

end Stage


end Disc104.Fine
end
