import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Surplus

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Windows.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


open Channel

structure Stage (F D : Idl) (r : R) (B L : ℝ) : Prop where
  line : Channel F D r
  small : ell F ≤ 1
  data : Local (F*D) B L
  large : B ≤ L
  sound : Sound L
  law : Channel.Ready F D L
  ray : ∀ ⦃J⦄, Rough L J → ∀ m : ℝ, L ≤ m →
    |window F D r J L m - residueDensity D * (exp m - exp L)| ≤
      residueDensity D * exp m / 10000

theorem stage (h : Channel F D r) (hb : Sieve.Base B) (hf : ell F ≤ 1)
    (hd : Below B (F*D)) : ∀ᶠ L in atTop, Stage F D r B L := by
  have hp := (residueDensity_bounds h.modulus).1
  filter_upwards [local_ok hb h.full hd,eventually_ge_atTop B,sound,Channel.ready F D,
    accurate 1 (by norm_num : (0:ℝ) ≤ 1),eventually_ge_atTop (mass D),
      eventually_ge_atTop (10000/residueDensity D)] with L h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨h,hf,h₁,h₂,h₃,h₄,?_⟩
  intro J hj m hm
  have hL := h₃.pos
  have hD : mass D ≤ exp (1*log L) := by rwa [one_mul,exp_log hL]
  apply (h₅ m hm h hD hj.1 ((hd.sub (dvd_mul_left ..)).coprime hj h₂)).trans
  have he : loss L 1 ≤ residueDensity D / 10000 := by
    rw [loss,Nat.cast_one,neg_one_mul,exp_neg,exp_log hL,← one_div]
    rw [div_le_div_iff₀ hL (by norm_num)]
    rw [div_le_iff₀ hp] at h₇
    linarith
  linarith [mul_le_mul_of_nonneg_left he (exp_pos m).le]

namespace Stage

theorem pow_limit (h : Stage F D r B L) (hj : Rough L J) :
    residueDensity D * exp (limitLog F J L) = source F D L * invN J := by
  rw [exp_limit h.line.fixed hj.1,source,mul_assoc (residueDensity D)]

theorem sky (h : Stage F D r B L) (hj : Rough L J) :
    pay F D r L J ≤ 1001/1000 * source F D L * invN J := by
  have he := h.pow_limit hj
  have hv := (residueDensity_bounds h.line.modulus).1
  unfold pay
  rcases le_total L (limitLog F J L) with hm|hm
  · have hh := (abs_le.mp (h.ray hj _ hm)).2
    rw [max_eq_right hm]
    linarith [mul_pos hv (exp_pos L),mul_pos hv (exp_pos (limitLog F J L))]
  rw [max_eq_left hm,window,band_empty le_rfl,sum_empty]
  exact mul_nonneg (mul_nonneg (by norm_num) (h.line.source_pos _).le) (invN_nonneg _)

theorem floor (h : Stage F D r B L) (hj : Rough L J) (hb : ell J ≤ 693/100*L) :
    999/1000 * source F D L * invN J ≤ pay F D r L J := by
  have he := h.pow_limit hj
  have hv := (residueDensity_bounds h.line.modulus).1
  have hm : L + 10 ≤ limitLog F J L := by unfold limitLog;linarith [h.small,h.data.big]
  have hh := (abs_le.mp (h.ray hj _ (show L ≤ limitLog F J L by linarith))).1
  have hx : (2000:ℝ) ≤ exp 10 := by
    have hy := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 10
    rw [← exp_nat_mul] at hy
    norm_num at hy
    linarith
  have hz := (mul_le_mul_of_nonneg_left hx (exp_pos L).le).trans
    ((exp_add L 10).ge.trans (exp_le_exp.mpr hm))
  rw [pay,max_eq_right (by linarith : L ≤ limitLog F J L)]
  linarith [mul_le_mul_of_nonneg_left hz hv.le,mul_pos hv (exp_pos L)]

theorem widen (h : Stage F D r B L) (hj : Rough L J) (hm : L ≤ m)
    (hm' : exp m ≤ 1001/1000 * exp (limitLog F J L)) :
    window F D r J L m ≤ pay F D r L J + 2/1000 * source F D L * invN J := by
  have he := h.pow_limit hj
  have hv := (residueDensity_bounds h.line.modulus).1
  have hu := (abs_le.mp (h.ray hj _ hm)).2
  have hi := mul_le_mul_of_nonneg_left hm' hv.le
  have hp := mul_pos hv (exp_pos (limitLog F J L))
  rcases le_total L (limitLog F J L) with h₁|h₁
  · have hl := (abs_le.mp (h.ray hj _ h₁)).1
    rw [pay,max_eq_right h₁]
    linarith
  linarith [pay_nonneg F D r L J,mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) hv.le]

theorem savings (h : Stage F D r B L) (ht : T ⊆ lot L) (ha : ∀ J ∈ T, ¬ Favor u J)
    {v : Idl → ℝ} (hv : ∀ J ∈ T, L ≤ v J)
    (hx : ∀ J ∈ T, exp (v J) ≤ 1001/1000 * exp (limitLog F J L)) :
    (∑ J ∈ T, window F D r J L (v J)) ≤ allowance u * ∑ J ∈ lot L, pay F D r L J := by
  refine budget_bound h.sound (h.line.source_pos _).le ht ha
    (fun _ _ => pay_nonneg ..) (fun _ hj => h.sky (lot_rough hj)) ?_ ?_
  · exact fun _ hj => h.floor (lot_rough (mem_filter.mp hj).1) (mem_filter.mp hj).2.2
  exact fun J hj => h.widen (lot_rough (ht hj)) (hv J hj) (hx J hj)

end Stage
end Disc47
