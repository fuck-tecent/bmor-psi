import Conjectures.Tfc.Tf086SmoothTests.Upstream.Bubble
/-
SPDX-License-Identifier: Apache-2.0
Original author: kamyururi (KamyuRuri), Goldbach Proofs, PR 10170.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests/Variation.lean
Modified by mili-ux for TF086. Moved to a local module directory,
updated dependency paths and isolated names under Tf086LocalProof.
The mathematical proofs and original notices are preserved.
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

namespace Tf086LocalProof

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)

def tailSix (R : ℝ) (z : X) := if R < ‖z‖ then kernel z ^ 2 else 0

theorem tailSix_nn (R : ℝ) (z : X) : 0 ≤ tailSix R z := by
  unfold tailSix
  split <;> positivity

theorem tailSix_int {R : ℝ} (hR : 0 < R) :
    Integrable (tailSix R) volume ∧ (∫ z, tailSix R z) = σ / 3 / R ^ 3 := by
  let a := (Ioi R).indicator (fun t : ℝ => t ^ (-4:ℝ))
  let b := fun r : ℝ => if R < r then ((r^3)⁻¹)^2 else 0
  have hte : tailSix R = fun z : X => b ‖z‖ := by
    funext z
    simp only [tailSix,b,kernel_eq]
  have ha : Integrable a volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_iff hR).mpr (by norm_num : (-4:ℝ) < -1))
  have he : (fun t : ℝ => t ^ (Module.finrank ℝ X - 1) • b t) = a := by
    funext t
    simp only [X,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,b,a,indicator,mem_Ioi]
    split
    · next ht =>
      have hp := hR.trans ht
      rw [Real.rpow_neg hp.le,show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
      field_simp
    · ring
  have hv : (∫ t, a t) = 1 / 3 / R^3 := by
    unfold a
    rw [integral_indicator measurableSet_Ioi,
      integral_Ioi_rpow_of_lt (by norm_num : (-4:ℝ)< -1) hR,
      show (-4:ℝ)+1 = -3 by norm_num,Real.rpow_neg hR.le,
      show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    ring
  have hsub : ∀ t ∉ Ioi (0:ℝ), a t = 0 := by
    intro t ht
    exact indicator_of_notMem (show t ∉ Ioi R from fun h => ht (hR.trans h)) _
  rw [hte]
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := b),he]
    exact ha.integrableOn
  · rw [integral_fun_norm_addHaar volume b,he,
      setIntegral_eq_integral_of_forall_compl_eq_zero hsub,hv,← sphere_factor]
    simp only [X,finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
    ring

def cutoffBal (R : ℝ) (z : X) :=
  (if ‖z‖ < 1 then kernel z else 0) - (if ‖z‖ < R then kernel z else 0)

theorem cutoffBal_int {R : ℝ} (hR : 0 < R) :
    Integrable (cutoffBal R) volume ∧
    (∫ z, cutoffBal R z) = - σ * Real.log R ∧
    (∫ z, |cutoffBal R z|) = σ * |Real.log R| := by
  rcases le_total 1 R with h | h
  · obtain ⟨hi,he⟩ := layer_int zero_lt_one h
    have hL : cutoffBal R =ᵐ[volume] fun z => -layer 1 R z := by
      filter_upwards [sphere_ae 1,sphere_ae R] with z hz hz'
      rcases lt_or_gt_of_ne hz with h1|h1
      · have hr := h1.trans_le h
        simp [cutoffBal,layer,indicator,h1,hr,h1.not_ge]
      · rcases lt_or_gt_of_ne hz' with h2|h2
        · simp [cutoffBal,layer,indicator,h1.not_gt,h1.le,h2,h2.le,kernel_eq]
        · simp [cutoffBal,layer,indicator,h1.not_gt,h2.not_gt,h2.not_ge]
    have hab : (fun z => |cutoffBal R z|) =ᵐ[volume] layer 1 R := by
      filter_upwards [hL] with z hz
      rw [hz,abs_neg,abs_of_nonneg]
      unfold layer
      exact indicator_nonneg (fun y (hy : y ∈ Icc 1 R) => inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hy.1) 3)) ‖z‖
    refine ⟨hi.neg.congr hL.symm,?_,?_⟩
    · rw [integral_congr_ae hL,integral_neg,he,Real.log_one]
      ring
    · rw [integral_congr_ae hab,he,Real.log_one,sub_zero,abs_of_nonneg (Real.log_nonneg h)]
  · obtain ⟨hi,he⟩ := layer_int hR h
    have hL : cutoffBal R =ᵐ[volume] layer R 1 := by
      filter_upwards [sphere_ae R,sphere_ae 1] with z hz hz'
      rcases lt_or_gt_of_ne hz with h1|h1
      · have hr := h1.trans_le h
        simp [cutoffBal,layer,indicator,h1,hr,h1.not_ge]
      · rcases lt_or_gt_of_ne hz' with h2|h2
        · simp [cutoffBal,layer,indicator,h1.not_gt,h1.le,h2,h2.le,kernel_eq]
        · simp [cutoffBal,layer,indicator,h1.not_gt,h2.not_gt,h2.not_ge]
    have hab : (fun z => |cutoffBal R z|) =ᵐ[volume] layer R 1 := by
      filter_upwards [hL] with z hz
      rw [hz,abs_of_nonneg]
      unfold layer
      exact indicator_nonneg (fun y (hy : y ∈ Icc R 1) => inv_nonneg.mpr (pow_nonneg (hR.le.trans hy.1) 3)) ‖z‖
    refine ⟨hi.congr hL.symm,?_,?_⟩
    · rw [integral_congr_ae hL,he,Real.log_one]
      ring
    · rw [integral_congr_ae hab,he,Real.log_one,zero_sub,abs_of_nonpos (Real.log_nonpos hR.le h)]

def massRadius (a : ℝ) := Real.exp (-Real.log (a^2)/3)

theorem massRadius_pos (a : ℝ) : 0 < massRadius a := Real.exp_pos _

theorem massRadius_log (a : ℝ) : Real.log (massRadius a) = -2/3 * Real.log a := by
  rw [massRadius,Real.log_exp,Real.log_pow]
  push_cast
  ring

theorem massRadius_cube {a : ℝ} (ha : a ≠ 0) : (massRadius a)^3 = (a^2)⁻¹ := by
  unfold massRadius
  rw [← Real.exp_nat_mul, show (↑(3:ℕ):ℝ) * (-Real.log (a^2)/3) = -Real.log (a^2) by
    push_cast; ring, Real.exp_neg, Real.exp_log (sq_pos_of_ne_zero ha)]

theorem massRadius_compare {a : ℝ} {z : X} (ha : a ≠ 0) (hz : z ≠ 0) :
    a^2 ≤ kernel z ↔ ‖z‖ ≤ massRadius a := by
  have hp := norm_pos_iff.mpr hz
  rw [kernel_eq,← inv_inv (a^2), inv_le_inv₀ (by positivity) (by positivity),
    ← massRadius_cube ha]
  exact pow_le_pow_iff_left₀ hp.le (massRadius_pos a).le (by norm_num)

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)

/-- Continuous truncation in the amplitude; this avoids moving cutoffs
when passing to an a.e. limit. -/
def rowCost (a : ℝ) (z : X) :=
  kernel z * ((if ‖z‖ < 1 then a^2 else 0) - min (a^2) (kernel z))
def rowCeil (a : ℝ) (z : X) := (min (a^2) (kernel z))^2

theorem rowCost_eq {a : ℝ} (ha : a ≠ 0) :
    rowCost a =ᵐ[volume] fun z => a^2 * cutoffBal (massRadius a) z - tailSix (massRadius a) z := by
  filter_upwards [sphere_ae (massRadius a),volume.ae_ne (0:X)] with z hz hn
  unfold rowCost cutoffBal tailSix
  rcases lt_or_gt_of_ne hz with h|h
  · rw [min_eq_left ((massRadius_compare ha hn).mpr h.le)]
    simp only [h,h.not_gt,ite_true,ite_false]
    split <;> ring
  · rw [min_eq_right (le_of_not_ge (mt (massRadius_compare ha hn).mp h.not_ge))]
    simp only [h,h.not_gt,ite_true,ite_false]
    split <;> ring

theorem rowCeil_eq {a : ℝ} (ha : a ≠ 0) :
    rowCeil a =ᵐ[volume] fun z =>
      (closedBall (0:X) (massRadius a)).indicator (fun _ => a^4) z + tailSix (massRadius a) z := by
  filter_upwards [sphere_ae (massRadius a),volume.ae_ne (0:X)] with z hz hn
  unfold rowCeil tailSix
  rcases lt_or_gt_of_ne hz with h|h
  · rw [min_eq_left ((massRadius_compare ha hn).mpr h.le),
      indicator_of_mem (mem_closedBall_zero_iff.mpr h.le)]
    simp only [h.not_gt,ite_false]
    ring
  · rw [min_eq_right (le_of_not_ge (mt (massRadius_compare ha hn).mp h.not_ge)),
      indicator_of_notMem (mt mem_closedBall_zero_iff.mp h.not_ge)]
    simp only [h,ite_true,zero_add]

theorem rowCeil_int (a : ℝ) :
    Integrable (rowCeil a) volume ∧ (∫ z, rowCeil a z) = (2*σ/3)*a^2 := by
  by_cases ha : a = 0
  · subst a
    have he : rowCeil 0 = fun _ => 0 := by
      funext z
      simp only [rowCeil,zero_pow (by norm_num : 2 ≠ 0),min_eq_left (kpos z)]
    simp [he]
  obtain ⟨ht,hv⟩ := tailSix_int (massRadius_pos a)
  have hb : Integrable ((closedBall (0:X) (massRadius a)).indicator (fun _ => a^4)) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  refine ⟨(hb.add ht).congr (rowCeil_eq ha).symm,?_⟩
  rw [integral_congr_ae (rowCeil_eq ha),integral_add hb ht,hv,
    integral_indicator measurableSet_closedBall,setIntegral_const,
    Measure.addHaar_real_closedBall _ _ (massRadius_pos a).le,smul_eq_mul]
  simp only [X,finrank_euclideanSpace_fin,massRadius_cube ha]
  rw [← sphere_factor]
  field_simp
  ring

theorem rowCost_int (a : ℝ) :
    Integrable (rowCost a) volume ∧
    (∫ z, rowCost a z) = (2*σ/3) * ent a - (σ/3)*a^2 ∧
    (∫ z, ‖rowCost a z‖) ≤ (2*σ/3) * |ent a| + (σ/3)*a^2 := by
  by_cases ha : a = 0
  · subst a
    have he : rowCost 0 = fun _ => 0 := by
      funext z
      simp [rowCost,min_eq_left (kpos z)]
    simp [he,ent]
  obtain ⟨ht,hv⟩ := tailSix_int (massRadius_pos a)
  obtain ⟨hb,hu,hu'⟩ := cutoffBal_int (massRadius_pos a)
  rw [massRadius_cube ha,div_inv_eq_mul] at hv
  have hi : Integrable (rowCost a) volume :=
    ((hb.const_mul (a^2)).sub ht).congr (rowCost_eq ha).symm
  refine ⟨hi,?_,?_⟩
  · rw [integral_congr_ae (rowCost_eq ha),integral_sub (hb.const_mul _) ht,
      integral_const_mul,hv,hu,massRadius_log,ent]
    ring
  · have he : ∀ᵐ z ∂volume, ‖rowCost a z‖ ≤
        a^2 * |cutoffBal (massRadius a) z| + tailSix (massRadius a) z := by
      filter_upwards [rowCost_eq ha] with z hz
      rw [hz]
      apply (norm_sub_le _ _).trans_eq
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg a),
        Real.norm_of_nonneg (tailSix_nn _ _)]
    refine (integral_mono_ae hi.norm ((hb.abs.const_mul _).add ht) he).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (hb.abs.const_mul _) ht,integral_const_mul,hv,hu',
      massRadius_log,ent,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a)]
    norm_num
    ring

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)

structure LogClass (f : X → ℝ) : Prop where
  space : Espace f
  mass : TF082.A f = 1
  entropy : Integrable (fun x => ent (f x)) volume

theorem valid_class {f : X → ℝ} (hf : valid f) : LogClass f :=
  ⟨((TF086transfer.adm_iff _).mpr hf).1,hf.2.2.2.2.1,ent_int hf⟩

theorem unit_class : LogClass unitBubble :=
  ⟨unitBubble_space,unitBubble_mass,unitBubble_ent_int⟩

def costPair (f : X → ℝ) (z : X × X) := rowCost (f z.1) (z.1-z.2)
def ceilPair (f : X → ℝ) (z : X × X) := rowCeil (f z.1) (z.1-z.2)

theorem kernel_measurable : Measurable (fun z : X × X => kernel (z.1-z.2)) := by
  unfold kernel; fun_prop

theorem costPair_meas {f : X → ℝ} (hf : LogClass f) : AEStronglyMeasurable (costPair f) μ := by
  have ha := hf.space.1.integrable_sq.aestronglyMeasurable.comp_fst (ν := (volume : Measure X))
  have hk := kernel_measurable.aestronglyMeasurable (μ := μ)
  have hi : AEStronglyMeasurable (fun z : X × X => if ‖z.1-z.2‖ < 1 then f z.1^2 else 0) μ :=
    by
      change AEStronglyMeasurable (({z : X × X | ‖z.1-z.2‖ < 1}).indicator (fun z => f z.1^2)) μ
      exact ha.indicator (measurableSet_lt (by fun_prop) measurable_const)
  exact hk.mul (hi.sub (ha.inf hk))

theorem ceilPair_meas {f : X → ℝ} (hf : LogClass f) : AEStronglyMeasurable (ceilPair f) μ := by
  have ha := hf.space.1.integrable_sq.aestronglyMeasurable.comp_fst (ν := (volume : Measure X))
  have hk := kernel_measurable.aestronglyMeasurable (μ := μ)
  exact (ha.inf hk).pow 2

theorem costPair_int {f : X → ℝ} (hf : LogClass f) :
    Integrable (costPair f) μ ∧
    (∫ z, costPair f z ∂μ) = (2*σ/3)*Ent f - σ/3 := by
  have hc := costPair_meas hf
  have hi : Integrable (costPair f) μ := by
    refine (integrable_prod_iff hc).mpr ⟨.of_forall fun x => (rowCost_int (f x)).1.comp_sub_left x,?_⟩
    refine ((hf.entropy.abs.const_mul (2*σ/3)).add
      (hf.space.1.integrable_sq.const_mul (σ/3))).mono' hc.norm.integral_prod_right' ?_
    filter_upwards with x
    change ‖∫ y, ‖rowCost (f x) (x-y)‖‖ ≤ _
    rw [integral_sub_left_eq_self (fun y => ‖rowCost (f x) y‖),
      Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (rowCost_int _).2.2
  refine ⟨hi,?_⟩
  have he (x : X) : (∫ y, costPair f (x,y)) = (2*σ/3)*ent (f x) - (σ/3)*f x^2 := by
    change (∫ y, rowCost (f x) (x-y)) = _
    rw [integral_sub_left_eq_self (rowCost (f x))]
    exact (rowCost_int _).2.1
  rw [integral_prod _ hi]
  simp only [he]
  rw [integral_sub (hf.entropy.const_mul _) (hf.space.1.integrable_sq.const_mul _),
    integral_const_mul,integral_const_mul]
  change _ - _ * TF082.A f = _
  rw [hf.mass,mul_one]
  rfl

theorem ceilPair_int {f : X → ℝ} (hf : LogClass f) :
    Integrable (ceilPair f) μ ∧ (∫ z, ceilPair f z ∂μ) = 2*σ/3 := by
  have hc := ceilPair_meas hf
  have he (x : X) : (∫ y, ceilPair f (x,y)) = (2*σ/3)*f x^2 := by
    change (∫ y, rowCeil (f x) (x-y)) = _
    rw [integral_sub_left_eq_self (rowCeil (f x))]
    exact (rowCeil_int _).2
  have hi : Integrable (ceilPair f) μ := by
    refine (integrable_prod_iff hc).mpr ⟨.of_forall fun x => (rowCeil_int (f x)).1.comp_sub_left x,?_⟩
    refine (hf.space.1.integrable_sq.const_mul (2*σ/3)).congr ?_
    filter_upwards with x
    have hnn (y : X) : 0 ≤ ceilPair f (x,y) := sq_nonneg _
    simp only [Real.norm_of_nonneg (hnn _),he]
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [he,integral_const_mul]
  change _ * TF082.A f = _
  rw [hf.mass,mul_one]

def renormPair (f : X → ℝ) (z : X × X) :=
  kernel (z.1-z.2) * (f z.1 * f z.2 -
    (min (f z.1^2) (kernel (z.1-z.2)) + min (f z.2^2) (kernel (z.1-z.2)))/2)

theorem pair_balance (f : X → ℝ) (z : X × X) :
    renormPair f z = far f f z - near f f z/2 +
      (costPair f z + costPair f z.swap)/2 := by
  unfold renormPair far near costPair rowCost
  simp only [Prod.fst_swap,Prod.snd_swap,kernel_eq,norm_sub_rev z.2 z.1]
  by_cases h : ‖z.1-z.2‖ < 1
  · simp only [h,h.not_ge,ite_true,ite_false,div_eq_mul_inv]
    ring
  · simp only [h,le_of_not_gt h,ite_true,ite_false,div_eq_mul_inv]
    ring

theorem renormPair_int {f : X → ℝ} (hf : LogClass f) (κ : ℝ) :
    Integrable (renormPair f) μ ∧
    (∫ z, renormPair f z ∂μ) = σ * (J κ f + 2/3*Ent f - κ - 1/3) := by
  obtain ⟨hc,hc'⟩ := costPair_int hf
  have hfar := TF086transfer.far_int hf.space hf.space
  have hnear := hf.space.2.1
  have he : renormPair f = fun z => far f f z - near f f z/2 +
      (costPair f z + (costPair f ∘ Prod.swap) z)/2 := funext (pair_balance f)
  rw [he]
  refine ⟨(hfar.sub (hnear.div_const _)).add ((hc.add hc.swap).div_const _),?_⟩
  have hsub : Integrable (fun z => far f f z - near f f z/2) μ := hfar.sub (hnear.div_const _)
  have hadd : Integrable (fun z => costPair f z + costPair f z.swap) μ := hc.add hc.swap
  have hsw : Integrable (fun z => costPair f z.swap) μ := hc.swap
  simp only [comp_apply]
  rw [integral_add hsub (hadd.div_const _),
    integral_sub hfar (hnear.div_const _),integral_div,integral_div,
    integral_add hc hsw,integral_prod_swap, hc',← TF086transfer.J_eq hf.space,TF086transfer.J]
  have hm : (∫ x, f x*f x) = 1 := by simpa only [TF082.A,sq] using hf.mass
  rw [hm]
  have hσ : 0 < σ := by unfold σ; positivity
  field_simp
  ring

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)

/-- The amplitude truncation even pays for the cross-term quadratic cost:
in the only nontrivial branch, at least one minimum equals k. -/
theorem renorm_scalar (a b k : ℝ) (hk : 0 ≤ k) :
    k * (a*b - (min (a^2) k + min (b^2) k)/2) ≤ a^2*b^2/2 := by
  by_cases h : a^2 ≤ k ∧ b^2 ≤ k
  · rw [min_eq_left h.1,min_eq_left h.2]
    exact (mul_nonpos_of_nonneg_of_nonpos hk (by nlinarith [sq_nonneg (a-b)])).trans
      (by positivity)
  · have hl : k ≤ min (a^2) k + min (b^2) k := by
      by_cases ha : a^2 ≤ k
      · rw [min_eq_right (le_of_not_ge (fun hb => h ⟨ha,hb⟩))]
        exact le_add_of_nonneg_left (le_min (sq_nonneg a) hk)
      · rw [min_eq_right (le_of_not_ge ha)]
        exact le_add_of_nonneg_right (le_min (sq_nonneg b) hk)
    nlinarith only [sq_nonneg (a*b-k),mul_le_mul_of_nonneg_left hl hk]

def renormGap (f : X → ℝ) (z : X × X) := f z.1^2 * f z.2^2 / 2 - renormPair f z

theorem renormGap_nn (f : X → ℝ) (z : X × X) : 0 ≤ renormGap f z :=
  sub_nonneg.mpr (renorm_scalar _ _ _ (kpos _))

theorem renormGap_int {f : X → ℝ} (hf : LogClass f) (κ : ℝ) :
    Integrable (renormGap f) μ ∧
    (∫ z, renormGap f z ∂μ) = 1/2 - σ * (J κ f + 2/3*Ent f - κ - 1/3) := by
  have hi := hf.space.1.integrable_sq.mul_prod hf.space.1.integrable_sq
  obtain ⟨ht,hv⟩ := renormPair_int hf κ
  refine ⟨(hi.div_const _).sub ht,?_⟩
  unfold renormGap
  rw [integral_sub (hi.div_const _) ht,integral_div,integral_prod_mul
    (fun x => f x^2) (fun x => f x^2),hv]
  change TF082.A f * TF082.A f / 2 - _ = _
  rw [hf.mass,one_mul]

theorem log_global_upper {f : X → ℝ} (hf : LogClass f) (κ : ℝ) :
    J κ f + 2/3 * Ent f ≤ κ + 1/3 + (1/2)/σ := by
  have h : 0 ≤ ∫ z, renormGap f z ∂μ := integral_nonneg (renormGap_nn f)
  rw [(renormGap_int hf κ).2] at h
  have hp : 0 < σ := by unfold σ; positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  linarith only [h]

theorem renormGap_pass {F : ℕ → X → ℝ} {f : X → ℝ}
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => renormGap (F n) z) atTop (𝓝 (renormGap f z)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
    Measure.quasiMeasurePreserving_snd.ae hl] with z hx hy
  have hk := tendsto_const_nhds (x := kernel (z.1-z.2)) (f := (atTop : Filter ℕ))
  exact (((hx.pow 2).mul (hy.pow 2)).div_const _).sub (hk.mul ((hx.mul hy).sub
    ((((hx.pow 2).min hk).add ((hy.pow 2).min hk)).div_const _)))

/-- Upper semicontinuity of the unpenalised conformal functional. No bounded
moments, common compact support, or decreasing rearrangements are needed. -/
theorem log_upper_pass {F : ℕ → X → ℝ} {f : X → ℝ} {κ a : ℝ}
    (hi : ∀ n, LogClass (F n)) (hf : LogClass f)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (ha : J κ f + 2/3*Ent f < a) :
    ∀ᶠ n in atTop, J κ (F n) + 2/3*Ent (F n) < a := by
  have hp : 0 < σ := by unfold σ; positivity
  have hb : 1/2 - σ * (a - κ - 1/3) < ∫ z, renormGap f z ∂μ := by
    rw [(renormGap_int hf κ).2]
    linarith only [mul_lt_mul_of_pos_left ha hp]
  filter_upwards [lower_pass (fun n => (renormGap_int (hi n) κ).1)
    (renormGap_int hf κ).1 (fun n => .of_forall (renormGap_nn (F n)))
    (renormGap_pass hl) hb] with n hn
  rw [(renormGap_int (hi n) κ).2] at hn
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hn]

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)

/-- Logarithmic mass-normalisation term for the multiplicative tests. -/
def symLog (u : ℝ) := ent (1+u) + ent (1-u)
def symMom (u : ℝ) := mom (1+u) + mom (1-u)

private theorem mulLog_squeeze {u : ℝ} (hu : 0 < 1+u) :
    u ≤ (1+u)*Real.log (1+u) ∧ (1+u)*Real.log (1+u) ≤ u + u^2 := by
  constructor
  · linarith only [Real.self_sub_one_le_mul_log hu.le]
  · nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hu.le]

private theorem variation_ent_diff (y : ℝ) (hy : 0 < y) :
    HasDerivAt ent (y * (2 * Real.log y + 1)) y := by
  have hx := ((hasDerivAt_id' y).pow 2).mul (Real.hasDerivAt_log hy.ne')
  unfold ent
  convert hx using 1
  norm_num
  field_simp

private def remainderDeriv (u : ℝ) :=
    2*((1+u)*Real.log (1+u) - (1-u)*Real.log (1-u) - 2*u)

private theorem remainder_hasDeriv {u : ℝ} (hu : 0 ≤ u) (ht : u < 1) :
    HasDerivAt (fun x => symLog x - 3*x^2) (remainderDeriv u) u := by
  have hp := (variation_ent_diff (1+u) (by linarith)).comp u ((hasDerivAt_id' u).const_add 1)
  have hm := (variation_ent_diff (1-u) (by linarith)).comp u ((hasDerivAt_id' u).const_sub 1)
  apply ((hp.add hm).sub (((hasDerivAt_id' u).pow 2).const_mul 3)).congr_deriv
  unfold remainderDeriv
  push_cast
  ring

private theorem remainder_bound {u : ℝ} (hu : 0 ≤ u) (ht : u < 1) :
    |remainderDeriv u| ≤ 2*u^2 := by
  obtain ⟨h1,h2⟩ := mulLog_squeeze (u := u) (by linarith)
  obtain ⟨h3,h4⟩ := mulLog_squeeze (u := -u) (by linarith)
  rw [← sub_eq_add_neg] at h3 h4
  unfold remainderDeriv
  exact abs_le.mpr ⟨by nlinarith only [h1,h4], by nlinarith only [h2,h3]⟩

private theorem symLog_estimate_pos {u : ℝ} (hu : 0 ≤ u) (ht : u < 1) :
    |symLog u - 3*u^2| ≤ 2*u^3 := by
  have h0 : symLog 0 = 0 := by simp [symLog,ent]
  rcases hu.eq_or_lt with h|h
  · subst u; simp [h0]
  let g := fun x => symLog x - 3*x^2
  have hc : ContinuousOn g (Icc 0 u) :=
    fun _ hx => (remainder_hasDeriv hx.1 (hx.2.trans_lt ht)).continuousAt.continuousWithinAt
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope g remainderDeriv h hc
    (fun _ hx => remainder_hasDeriv hx.1.le (hx.2.trans ht))
  simp only [g,h0,zero_pow (by norm_num : 2 ≠ 0),mul_zero,sub_zero] at he
  have he' := (eq_div_iff h.ne').mp he
  rw [← he',abs_mul, abs_of_pos h]
  calc
    _ ≤ (2*c^2) * u := mul_le_mul_of_nonneg_right (remainder_bound hc'.1.le
      (hc'.2.trans ht)) h.le
    _ ≤ (2*u^2) * u := by have := hc'.1; have := hc'.2; gcongr
    _ = _ := by ring

theorem symLog_estimate {u : ℝ} (ht : |u| < 1) :
    |symLog u - 3*u^2| ≤ 2*|u|^3 := by
  have he : symLog |u| = symLog u := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,symLog,symLog,sub_neg_eq_add,← sub_eq_add_neg,add_comm]
  simpa only [he,sq_abs] using symLog_estimate_pos (abs_nonneg _) ht

theorem mom_one_add {u : ℝ} (ht : |u| < 1) : mom (1+u) ≤ 4*u^2 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  obtain ⟨h3,h4⟩ := mulLog_squeeze (u := u) (by linarith)
  have hb : |(1+u)*Real.log (1+u)| ≤ 2*|u| := by
    have hm : u^2 ≤ |u| := by
      rw [← sq_abs]
      exact pow_le_of_le_one (abs_nonneg _) ht.le (by norm_num)
    exact abs_le.mpr ⟨by linarith [neg_le_abs u,abs_nonneg u],by linarith [le_abs_self u]⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  unfold mom
  rw [sq_abs,mul_pow (2:ℝ),sq_abs] at hs
  linarith only [hs]

theorem symMom_estimate {u : ℝ} (ht : |u| < 1) : symMom u ≤ 8*u^2 := by
  have h := mom_one_add (u := -u) (by rwa [abs_neg])
  rw [← sub_eq_add_neg,neg_sq] at h
  unfold symMom
  linarith only [h,mom_one_add ht]

def lagDensity (τ F y : ℝ) :=
  2/3 * ent y - τ/2 * mom y - (F+1/3)*y^2

def varDensity (τ F y : ℝ) :=
  lagDensity τ F y - (3*τ/2)*ent y + (1-2*τ)*y^2

def errDensity (τ y : ℝ) := 2 * |(2/3)*y^2 - τ * ent y|

private theorem lag_exact (τ F y : ℝ) {u : ℝ} (hu : |u| < 1) :
    lagDensity τ F ((1+u)*y) + lagDensity τ F ((1-u)*y) =
    2 * lagDensity τ F y + 2*u^2 * varDensity τ F y +
    ((2/3)*y^2 - τ * ent y) * (symLog u - 3*u^2) +
    (τ/2)*y^2 * (8*u^2 - symMom u) := by
  obtain ⟨hn,hp⟩ := abs_lt.mp hu
  have h₁ : 0 < 1+u := by linarith
  have h₂ : 0 < 1-u := by linarith
  unfold varDensity lagDensity
  rw [scale_ent h₁,scale_ent h₂,scale_mom h₁,scale_mom h₂]
  unfold symLog symMom ent mom
  ring

theorem lag_estimate {τ d : ℝ} (ht : 0 ≤ τ) (hd : 0 < d) (hd' : d < 1)
    (F y : ℝ) {v : ℝ} (hv : |v| ≤ 1) :
    2 * lagDensity τ F y + 2*d^2 * (v^2*varDensity τ F y) - d^3*errDensity τ y ≤
    lagDensity τ F (y+d*(y*v)) + lagDensity τ F (y+(-d)*(y*v)) := by
  have hu : |d*v| ≤ d := by
    rw [abs_mul,abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le hv
  have hu' := hu.trans_lt hd'
  have he : |((2/3)*y^2 - τ * ent y) * (symLog (d*v) - 3*(d*v)^2)| ≤ d^3 * errDensity τ y := by
    rw [abs_mul,errDensity]
    refine (mul_le_mul_of_nonneg_left (symLog_estimate hu') (abs_nonneg _)).trans ?_
    rw [show d^3 * (2*|(2/3)*y^2-τ*ent y|) = |(2/3)*y^2-τ*ent y| * (2*d^3) by ring]
    gcongr
  rw [show y+d*(y*v) = (1+d*v)*y by ring,show y+(-d)*(y*v) = (1-d*v)*y by ring,
    lag_exact τ F y hu']
  have hlast := mul_nonneg (show 0 ≤ τ/2*y^2 by positivity)
    (sub_nonneg.mpr (symMom_estimate hu'))
  linarith only [(abs_le.mp he).1,hlast]

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)
open TF086transfer (step step_space expand_area variation_J)

theorem lag_integral {g : X → ℝ} (hg : MemLp g 2 volume)
    (hm : Integrable (fun x => mom (g x)) volume) (τ F : ℝ) :
    Integrable (fun x => lagDensity τ F (g x)) volume ∧
    (∫ x, lagDensity τ F (g x)) = 2/3*Ent g - τ/2*M g - (F+1/3)*TF082.A g := by
  have hL : MemLp (fun x => g x * Real.log (g x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hg.aemeasurable.mul hg.aemeasurable.log).aestronglyMeasurable).mpr hm
  have he : Integrable (fun x => ent (g x)) volume := by
    apply (hg.integrable_mul hL).congr
    exact .of_forall fun x => by simp only [ent,Pi.mul_apply]; ring
  have hI : Integrable (fun x => 2/3*ent (g x)-τ/2*mom (g x)) volume :=
    (he.const_mul _).sub (hm.const_mul _)
  refine ⟨hI.sub (hg.integrable_sq.const_mul _),?_⟩
  unfold lagDensity
  rw [integral_sub hI (hg.integrable_sq.const_mul _),
    integral_sub (he.const_mul _) (hm.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul]
  rfl

theorem lag_at_max {f : X → ℝ} (hf : valid f) (κ τ : ℝ) :
    J κ f + (∫ x, lagDensity τ (J κ f - τ*M f/2) (f x)) = -1/3 := by
  rw [(lag_integral hf.mem hf.2.2.2.2.2.2 _ _).2,hf.2.2.2.2.2.1,hf.2.2.2.2.1]
  ring

theorem var_integral {f : X → ℝ} (hf : valid f) (κ τ : ℝ) :
    Integrable (fun x => varDensity τ (J κ f - τ*M f/2) (f x)) volume ∧
    (∫ x, varDensity τ (J κ f - τ*M f/2) (f x)) = 2/3 - 2*τ - J κ f := by
  let F := J κ f - τ*M f/2
  obtain ⟨hi,he⟩ := lag_integral hf.mem hf.2.2.2.2.2.2 τ F
  have hI : Integrable (fun x => lagDensity τ F (f x) - (3*τ/2)*ent (f x)) volume :=
    hi.sub ((ent_int hf).const_mul _)
  refine ⟨hI.add (hf.mem.integrable_sq.const_mul _),?_⟩
  change (∫ x, varDensity τ F (f x)) = _
  unfold varDensity
  rw [integral_add hI (hf.mem.integrable_sq.const_mul _),
    integral_sub hi ((ent_int hf).const_mul _),integral_const_mul,integral_const_mul,he]
  change 2/3*Ent f - τ/2*M f - (F+1/3)*TF082.A f - _*Ent f + _*TF082.A f = _
  rw [hf.2.2.2.2.1,hf.2.2.2.2.2.1]
  unfold F
  ring

theorem err_integral {f : X → ℝ} (hf : valid f) (τ : ℝ) :
    Integrable (fun x => errDensity τ (f x)) volume :=
  (((hf.mem.integrable_sq.const_mul (2/3:ℝ)).sub ((ent_int hf).const_mul τ)).abs.const_mul 2)

theorem var_weight_int {f : X → ℝ} {v : X → ℝ} (hf : valid f)
    (hv : ∀ x, |v x| ≤ 1) (hm : Measurable v) (κ τ : ℝ) :
    Integrable (fun x => v x^2 * varDensity τ (J κ f - τ*M f/2) (f x)) volume := by
  have hi := (var_integral hf κ τ).1
  apply hi.norm.mono' ((hm.pow_const 2).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (sq_nonneg (v x))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hv x))

theorem moment_factor {u : ℝ} (hu : |u| < 1) (y : ℝ) :
    mom ((1+u)*y) ≤ 8*mom y + 8*y^2 := by
  have hp : 0 < 1+u := by linarith only [(abs_lt.mp hu).1]
  have ha : (1+u)^2 ≤ 4 := by
    have h2 : 1+u ≤ 2 := by linarith only [(abs_lt.mp hu).2]
    exact (pow_le_pow_left₀ hp.le h2 2).trans_eq (by norm_num)
  have hb : mom (1+u) ≤ 4 := by
    have ht : u^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu.le
    linarith only [mom_one_add hu,ht]
  have hs : ((1+u) * (y*Real.log y) + (1+u)*Real.log (1+u) * y)^2 ≤
      2*((1+u)^2*mom y + mom (1+u)*y^2) := by
    unfold mom
    nlinarith only [sq_nonneg ((1+u)*(y*Real.log y)-(1+u)*Real.log (1+u)*y)]
  by_cases hy : y = 0
  · simp [hy,mom]
  rw [mom,Real.log_mul hp.ne' hy,
    show (1+u)*y*(Real.log (1+u)+Real.log y) =
      (1+u)*(y*Real.log y)+(1+u)*Real.log (1+u)*y by ring]
  apply hs.trans
  have hm : 0 ≤ mom y := sq_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_right hb (sq_nonneg y)]

theorem step_small {f : X → ℝ} {v : X → ℝ} {d : ℝ} (hf : valid f)
    (hv : ∀ x, |v x| ≤ 1) (hspace : Espace (fun x => f x * v x))
    (hd : |d| < 1) :
    let g := step f (fun x => f x*v x) d
    Espace g ∧ (∀ᵐ x ∂volume, 0 ≤ g x) ∧ Integrable (fun x => mom (g x)) volume := by
  let g := step f (fun x => f x*v x) d
  have hg : Espace g := step_space ((TF086transfer.adm_iff _).mpr hf).1 hspace _
  have he (x : X) : g x = (1+d*v x)*f x := by unfold g step; ring
  have hu (x : X) : |d*v x| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv x)).trans_lt hd
  refine ⟨hg,?_,?_⟩
  · filter_upwards [hf.2.1] with x hx
    change 0 ≤ g x
    rw [he]
    exact mul_nonneg (by linarith only [(abs_lt.mp (hu x)).1]) hx
  · have hme : AEStronglyMeasurable (fun x => mom (g x)) volume :=
      ((hg.1.aemeasurable.mul hg.1.aemeasurable.log).aestronglyMeasurable.pow 2)
    refine ((hf.2.2.2.2.2.2.const_mul 8).add
      (hf.mem.integrable_sq.const_mul 8)).mono' hme ?_
    filter_upwards with x
    change ‖mom (g x)‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ mom (g x) from sq_nonneg _),he]
    exact moment_factor (hu x) (f x)

theorem step_mass {f v : X → ℝ} (hf : valid f)
    (hspace : Espace (fun x => f x*v x)) (hc : (∫ x, (f x)^2*v x) = 0) (d : ℝ) :
    TF082.A (step f (fun x => f x*v x) d) = 1 + d^2 * TF082.A (fun x => f x*v x) := by
  have h0 : (∫ x, f x * (f x*v x)) = 0 := by simpa only [sq,mul_assoc] using hc
  rw [expand_area ((TF086transfer.adm_iff _).mpr hf).1 hspace, hf.2.2.2.2.1,h0]
  ring

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)
open TF086transfer (step step_space expand_area variation_J)

private theorem normalize_lag {τ F J A E M : ℝ} (ht : 0 ≤ τ) (ha : 0 < A)
    (h : J/A - (Real.log A - 2*E/A)/3 - (τ/2)*(M/A - (E/A)^2) ≤ F) :
    J + (2/3*E - τ/2*M - (F+1/3)*A) ≤ -1/3 + (A-1)^2/3 := by
  have he : A * (J/A - (Real.log A - 2*E/A)/3 - (τ/2)*(M/A - (E/A)^2)) =
      J + 2/3*E - A*Real.log A / 3 - τ/2*M + τ/2*A*(E/A)^2 := by
    field_simp
    ring
  have hh := mul_le_mul_of_nonneg_left h ha.le
  rw [he] at hh
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) ha.le
  linarith only [hh,hl,show 0 ≤ τ/2*A*(E/A)^2 by positivity]

theorem lag_upper {κ τ F : ℝ} (ht : 0 ≤ τ)
    (hmax : ∀ j, valid j → J κ j - τ*M j/2 ≤ F)
    {g : X → ℝ} (hg : Espace g) (hn : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hm : Integrable (fun x => mom (g x)) volume) (hb : 0 < TF082.A g) :
    J κ g + (∫ x, lagDensity τ F (g x)) ≤ -1/3 + (TF082.A g - 1)^2/3 := by
  obtain ⟨j,hj,he⟩ := normalize_value κ τ hg hn hm hb
  rw [(lag_integral hg.1 hm τ F).2]
  exact normalize_lag ht hb (he.ge.trans (hmax j hj))

theorem lag_lower_pair {f v : X → ℝ} {τ d : ℝ} (κ : ℝ) (ht : 0 ≤ τ)
    (hf : valid f) (hv : ∀ x, |v x| ≤ 1) (hm : Measurable v)
    (hspace : Espace (fun x => f x*v x)) (hd : 0 < d) (hd' : d < 1) :
    let F := J κ f - τ*M f/2
    let g := fun r => step f (fun x => f x*v x) r
    2*(∫ x, lagDensity τ F (f x)) + 2*d^2*(∫ x, v x^2*varDensity τ F (f x)) -
      d^3*(∫ x, errDensity τ (f x)) ≤
      (∫ x, lagDensity τ F (g d x)) + (∫ x, lagDensity τ F (g (-d) x)) := by
  let F := J κ f - τ*M f/2
  let g := fun r => step f (fun x => f x*v x) r
  have hi := (lag_integral hf.mem hf.2.2.2.2.2.2 τ F).1
  have hj := var_weight_int hf hv hm κ τ
  have hk := err_integral hf τ
  have h₁ : Integrable (fun x => 2 * lagDensity τ F (f x) +
      2*d^2 * (v x^2*varDensity τ F (f x))) volume :=
    (hi.const_mul _).add (hj.const_mul _)
  have h₂ (r : ℝ) (hr : |r| < 1) : Integrable (fun x => lagDensity τ F (g r x)) volume := by
    obtain ⟨hg,_,hgm⟩ := step_small hf hv hspace hr
    exact (lag_integral hg.1 hgm τ F).1
  have h₃ := h₂ d (by rwa [abs_of_pos hd])
  have h₄ := h₂ (-d) (by rwa [abs_neg,abs_of_pos hd])
  have hh := integral_mono (h₁.sub (hk.const_mul (d^3))) (h₃.add h₄)
    (fun x => lag_estimate ht hd hd' F (f x) (hv x))
  simp only [Pi.sub_apply,Pi.add_apply] at hh
  rw [integral_sub h₁ (hk.const_mul _),
    integral_add (hi.const_mul _) (hj.const_mul _),integral_add h₃ h₄,
    integral_const_mul,integral_const_mul,integral_const_mul] at hh
  exact hh

private theorem vanishing_cubic {a b c : ℝ}
    (h : ∀ d : ℝ, 0 < d → d < 1 → 2*d^2*a ≤ d^3*b + 2*(d^2*c)^2/3) : a ≤ 0 := by
  have hlim : Tendsto (fun d : ℝ => d*b/2 + d^2*c^2/3) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hi.mul_const b).div_const 2).add (((hi.pow 2).mul_const (c^2)).div_const 3)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with d hd hd'
  have hp : 0 < d := hd
  apply le_of_mul_le_mul_left _ (show 0 < 2*d^2 by positivity)
  exact (h d hp hd').trans_eq (by ring)

theorem var_one {κ τ : ℝ} {f v : X → ℝ} (ht : 0 ≤ τ) (hf : valid f)
    (hmax : ∀ j, valid j → J κ j - τ*M j/2 ≤ J κ f - τ*M f/2)
    (hc : (∫ x, (f x)^2 * v x) = 0) (hv : ∀ x, |v x| ≤ 1) (hm : Measurable v)
    (hspace : Espace (fun x => f x*v x)) :
    J κ (fun x => f x*v x) + (∫ x, v x^2 * varDensity τ (J κ f - τ*M f/2) (f x)) ≤ 0 := by
  let F := J κ f - τ*M f/2
  let h := fun x => f x*v x
  let g := step f h
  have hA : 0 ≤ TF082.A h := integral_nonneg fun _ => sq_nonneg _
  have hbound (r : ℝ) (hr : |r| < 1) : J κ (g r) + (∫ x, lagDensity τ F (g r x)) ≤
      -1/3 + (r^2 * TF082.A h)^2/3 := by
    obtain ⟨hg,hn,hgm⟩ := step_small hf hv hspace hr
    have hm' : TF082.A (g r) = 1 + r^2 * TF082.A h := step_mass hf hspace hc r
    have hp : 0 < TF082.A (g r) := by rw [hm']; positivity
    have hupper := lag_upper ht hmax hg hn hgm hp
    change J κ (g r) + (∫ x, lagDensity τ F (g r x)) ≤ -1/3 + (TF082.A (g r) - 1)^2/3 at hupper
    rwa [hm',add_sub_cancel_left] at hupper
  obtain ⟨j,hj⟩ := variation_J ((TF086transfer.adm_iff _).mpr hf).1 hspace κ
  refine vanishing_cubic (b := ∫ x, errDensity τ (f x)) (c := TF082.A h) ?_
  intro d hd hd'
  have hp := hbound d (by rwa [abs_of_pos hd])
  have hn := hbound (-d) (by rwa [abs_neg,abs_of_pos hd])
  have hJ : J κ (g d) + J κ (g (-d)) = 2*J κ f + 2*d^2*J κ h := by
    unfold g h
    rw [hj,hj]
    ring
  have hl := lag_lower_pair κ ht hf hv hm hspace hd hd'
  have he := lag_at_max hf κ τ
  change 2*d^2 * (J κ h + (∫ x, v x^2 * varDensity τ F (f x))) ≤ _
  change 2*(∫ x, lagDensity τ F (f x)) + 2*d^2*(∫ x, v x^2*varDensity τ F (f x)) -
      d^3*(∫ x, errDensity τ (f x)) ≤
      (∫ x, lagDensity τ F (g d x)) + (∫ x, lagDensity τ F (g (-d) x)) at hl
  change J κ f + (∫ x, lagDensity τ F (f x)) = -1/3 at he
  linarith only [hp,hn,hJ,hl,he]

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)
open TF086transfer (step step_space expand_area variation_J)

/-- Summed Frank–Lieb test. The error is uniform in the maximizer; in
particular no small-τ moment bound or smoothness of the profile is used. -/
theorem variation_trace {κ τ : ℝ} {f : X → ℝ} (ht : 0 ≤ τ) (hf : valid f)
    (hmax : ∀ j, valid j → J κ j - τ*M j/2 ≤ J κ f - τ*M f/2)
    (v : Fin 4 → X → ℝ)
    (hc : ∀ i, (∫ x, (f x)^2 * v i x) = 0)
    (hu : ∀ x, ∑ i, (v i x)^2 = 1)
    (hm : ∀ i, Measurable (v i))
    (hspace : ∀ i, Espace (fun x => f x * v i x)) :
    2/3 - 2*τ ≤ J κ f - ∑ i, J κ (fun x => f x * v i x) := by
  let p := fun x => varDensity τ (J κ f - τ*M f/2) (f x)
  have hv (i : Fin 4) (x : X) : |v i x| ≤ 1 := by
    have h0 : v i x ^ 2 ≤ 1 := (Finset.single_le_sum
      (f := fun j => (v j x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (hu x)
    apply le_of_sq_le_sq _ zero_le_one
    rwa [sq_abs,one_pow]
  have hi (i : Fin 4) : Integrable (fun x => (v i x)^2 * p x) volume :=
    var_weight_int hf (hv i) (hm i) κ τ
  have hs : ∑ i, (∫ x, (v i x)^2 * p x) = 2/3 - 2*τ - J κ f := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    simp only [← Finset.sum_mul,hu,one_mul]
    exact (var_integral hf κ τ).2
  have hv' (i : Fin 4) : J κ (fun x => f x*v i x) + (∫ x, (v i x)^2 * p x) ≤ 0 :=
    var_one ht hf hmax (hc i) (hv i) (hm i) (hspace i)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv' i)
  rw [Finset.sum_add_distrib,Finset.sum_const_zero,hs] at hh
  linarith only [hh]

end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)

/-- L²-preserving Euclidean recentering in the scale variable. -/
def centeredScale (R : ℝ) (f : X → ℝ) : X → ℝ := dilation (Real.sqrt (R^3)) R f

theorem centeredScale_class {f : X → ℝ} (hf : valid f) {R : ℝ} (hR : 0 < R) :
    LogClass (centeredScale R f) := by
  let a := Real.sqrt (R^3)
  let g := dilation a R f
  have ha : 0 < a := by unfold a; positivity
  have hr : a^2 / R^3 = 1 := by
    unfold a
    rw [Real.sq_sqrt (by positivity),div_self (by positivity)]
  have hs := ((TF086transfer.adm_iff _).mpr hf).1
  have hh := (J_exact hs hR a 0).1
  have hw := weighted_dil hs hR a
  have hB : TF082.A g = 1 := by rw [show g = dilation a R f by rfl,A_dil hR,hr,hf.2.2.2.2.1,one_mul]
  have hm : AEMeasurable g volume :=
    (hf.1.comp_quasiMeasurePreserving
      ((volume : Measure X).quasiMeasurePreserving_smul hR.ne')).const_mul a
  have hL : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    by_contra h
    unfold TF082.A at hB
    rw [integral_undef h] at hB
    exact zero_ne_one hB
  have hi : Integrable (fun x => mom (g x)) volume :=
    (moment_formulas hf.mem hf.2.2.2.2.2.2 hR ha).2.1
  have ht : MemLp (fun x => g x * Real.log (g x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hm.mul hm.log).aestronglyMeasurable).mpr hi
  refine ⟨⟨hL,(TF086transfer.H_iff hL).mpr hh,?_⟩,hB,?_⟩
  · exact hw.congr (.of_forall fun x => mul_comm _ _)
  · apply (hL.integrable_mul ht).congr
    exact .of_forall fun x => by change g x * (g x * Real.log (g x)) = ent (g x); unfold ent; ring

theorem centeredScale_value {f : X → ℝ} (hf : valid f) {R : ℝ} (hR : 0 < R) (κ : ℝ) :
    J κ (centeredScale R f) + 2/3*Ent (centeredScale R f) = J κ f := by
  let a := Real.sqrt (R^3)
  have ha : 0 < a := by unfold a; positivity
  have hr : a^2 / R^3 = 1 := by
    unfold a
    rw [Real.sq_sqrt (by positivity),div_self (by positivity)]
  have hl : Real.log a = 3/2 * Real.log R := by
    rw [show a = Real.sqrt (R^3) by rfl,Real.log_sqrt (by positivity),Real.log_pow]
    push_cast
    ring
  have hs := ((TF086transfer.adm_iff _).mpr hf).1
  change J κ (dilation a R f) + 2/3*Ent (dilation a R f) = _
  rw [(J_exact hs hR a κ).2,(moment_formulas hf.mem hf.2.2.2.2.2.2 hR ha).1,
    hf.2.2.2.2.1,hf.2.2.2.2.2.1,hr,hl]
  ring

theorem centeredScale_is_bubble {f : X → ℝ} {R : ℝ} (hR : 0 < R)
    (hb : centeredScale R f =ᵐ[volume] unitBubble) :
    ∃ C R' : ℝ, 0 < C ∧ 0 < R' ∧ ∀ᵐ x ∂volume, f x = bubbleProfile C R' ‖x‖ := by
  let a := Real.sqrt (R^3)
  have ha : 0 < a := by unfold a; positivity
  have hi := inv_pos.mpr hR
  refine ⟨a⁻¹ * (2/Real.pi) / (R⁻¹)^3,(R⁻¹)⁻¹,by positivity,by positivity,?_⟩
  filter_upwards [((volume : Measure X).quasiMeasurePreserving_smul hi.ne').ae hb] with x hx
  change a * f (R • (R⁻¹ • x)) = unitBubble (R⁻¹ • x) at hx
  rw [smul_inv_smul₀ hR.ne'] at hx
  rw [← dilated_bubble_profile hi,dilation,← hx,inv_mul_cancel_left₀ ha.ne']

theorem centeredScale_equality {f : X → ℝ} (hf : valid f) {R : ℝ} (hR : 0 < R)
    (he : (∫ x, (centeredScale R f x - unitBubble x)^2) ≤ 0) :
    ∃ C R' : ℝ, 0 < C ∧ 0 < R' ∧ ∀ᵐ x ∂volume, f x = bubbleProfile C R' ‖x‖ := by
  have hz := he.antisymm (integral_nonneg fun _ => sq_nonneg _)
  have hi : Integrable (fun x => (centeredScale R f x - unitBubble x)^2) volume :=
    ((centeredScale_class hf hR).space.1.sub unitBubble_mem).integrable_sq
  apply centeredScale_is_bubble hR
  have hh := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz
  exact hh.mono fun _ hx => sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end DotSpherical
end
end

section
noncomputable section
namespace TF086transfer

def omega (R : ℝ) (i : Fin 4) (x : EuclideanSpace ℝ (Fin 3)) :=
  if h : i.val < 3 then 2*R*x ⟨i.val,h⟩/(R^2+‖x‖^2)
  else (R^2-‖x‖^2)/(R^2+‖x‖^2)

def coord (R : ℝ) (i : Fin 4) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) := f x * omega R i x

end TF086transfer
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF086transfer



lemma norm_three (x : X) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]

lemma omega_cont {R : ℝ} (hR : 0 < R) (i : Fin 4) : Continuous (omega R i) := by
  unfold omega
  split <;> fun_prop (disch := intro x; positivity)

lemma omega_meas {R : ℝ} (hR : 0 < R) (i : Fin 4) : Measurable (omega R i) :=
  (omega_cont hR i).measurable

lemma omega_zero (R : ℝ) (x : X) : omega R 0 x = 2*R*x 0/(R^2+‖x‖^2) := rfl
lemma omega_one (R : ℝ) (x : X) : omega R 1 x = 2*R*x 1/(R^2+‖x‖^2) := rfl
lemma omega_two (R : ℝ) (x : X) : omega R 2 x = 2*R*x 2/(R^2+‖x‖^2) := rfl
lemma omega_three (R : ℝ) (x : X) : omega R 3 x = (R^2-‖x‖^2)/(R^2+‖x‖^2) := rfl

lemma omega_sq {R : ℝ} (hR : 0 < R) (x : X) : ∑ i, omega R i x ^ 2 = 1 := by
  have hd : 0 < R^2 + ‖x‖^2 := by positivity
  rw [Fin.sum_univ_four]
  simp only [omega_zero,omega_one,omega_two,omega_three]
  field_simp
  rw [norm_three]
  ring

lemma omega_abs {R : ℝ} (hR : 0 < R) (i : Fin 4) (x : X) : |omega R i x| ≤ 1 := by
  have h : omega R i x ^ 2 ≤ 1 := by
    rw [← omega_sq hR x]
    exact Finset.single_le_sum (f := fun j => omega R j x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [h,sq_abs (omega R i x),abs_nonneg (omega R i x)]

set_option maxHeartbeats 1200000 in
lemma omega_dist {R : ℝ} (hR : 0 < R) (x y : X) :
    ∑ i, (omega R i x - omega R i y)^2 =
      4 * R^2 * ‖x-y‖^2 / ((R^2+‖x‖^2)*(R^2+‖y‖^2)) := by
  have hx : 0 < R^2 + ‖x‖^2 := by positivity
  have hy : 0 < R^2 + ‖y‖^2 := by positivity
  rw [Fin.sum_univ_four]
  simp only [omega_zero,omega_one,omega_two,omega_three]
  field_simp
  rw [norm_three x,norm_three y,norm_three (x-y)]
  simp only [PiLp.sub_apply]
  ring

lemma omega_dot {R : ℝ} (hR : 0 < R) (x y : X) :
    1 - ∑ i, omega R i x * omega R i y =
      2 * R^2 * ‖x-y‖^2 / ((R^2+‖x‖^2)*(R^2+‖y‖^2)) := by
  have h := omega_dist hR x y
  simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,omega_sq hR,
    mul_assoc,← Finset.mul_sum] at h
  linear_combination h/2
end TF086transfer
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF086transfer

lemma omega_small {R : ℝ} (hR : 0 < R) (i : Fin 4) (x y : X) :
    (omega R i x - omega R i y)^2 ≤ 4 / R^2 * ‖x-y‖^2 := by
  have h : (omega R i x - omega R i y)^2 ≤ ∑ j, (omega R j x - omega R j y)^2 :=
    Finset.single_le_sum (f := fun j => (omega R j x - omega R j y)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [omega_dist hR] at h
  have hx : R^2 ≤ R^2 + ‖x‖^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hy : R^2 ≤ R^2 + ‖y‖^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hd := mul_le_mul hx hy (sq_nonneg _) (by positivity)
  apply (h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hd)).trans_eq
  field_simp

lemma omega_sq_le {R : ℝ} (hR : 0 < R) (i : Fin 4) (x : X) : omega R i x ^ 2 ≤ 1 := by
  rw [← omega_sq hR x]
  exact Finset.single_le_sum (f := fun j => omega R j x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma coord_sq_le {R : ℝ} (hR : 0 < R) (i : Fin 4) (f : X → ℝ) (x : X) :
    coord R i f x ^ 2 ≤ f x ^ 2 := by
  rw [coord,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (omega_sq_le hR i x)

lemma coord_mem {R : ℝ} (hR : 0 < R) {f : X → ℝ} (hf : MemLp f 2 volume) (i : Fin 4) :
    MemLp (coord R i f) 2 volume := by
  apply hf.mono
  · exact hf.aestronglyMeasurable.mul (omega_meas hR i).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [coord,norm_mul,Real.norm_eq_abs (omega R i x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (omega_abs hR i x)

lemma coord_diff {R : ℝ} (hR : 0 < R) (i : Fin 4) (f : X → ℝ) (x y : X) :
    (coord R i f x - coord R i f y)^2 ≤
      2 * (f x - f y)^2 + 8/R^2 * (f x^2 * ‖x-y‖^2) := by
  have ha := mul_le_mul_of_nonneg_left (omega_small hR i x y) (sq_nonneg (f x))
  have hb := mul_le_mul_of_nonneg_left (omega_sq_le hR i y) (sq_nonneg (f x - f y))
  have h : 8/R^2 * (f x^2 * ‖x-y‖^2) = 2 * (f x^2 * (4/R^2 * ‖x-y‖^2)) := by ring
  rw [h,coord,coord]
  nlinarith only [ha,hb,sq_nonneg (f x * (omega R i x - omega R i y) -
      (f x - f y) * omega R i y)]

def invLocal := (ball (0:X) 1).indicator (fun x : X => ‖x‖⁻¹)

def nearBound (R : ℝ) (f : X → ℝ) (z : X × X) :=
  2 * near f f z + 8/R^2 * (f z.1^2 * invLocal (z.1-z.2))

lemma nearBound_int (R : ℝ) {f : X → ℝ} (hf : Espace f) : Integrable (nearBound R f) μ := by
  have hh : Integrable (fun z : X × X => f z.1^2 * invLocal (z.1-z.2)) μ := by
    have tmp := (measurePreserving_prod_sub (volume : Measure X) volume).integrable_comp_of_integrable
      (hf.1.integrable_sq.mul_prod Smooth082.inv_ball_integrable)
    refine tmp.congr (.of_forall fun z => ?_)
    simp only [Function.comp_apply,invLocal,indicator,mem_ball,dist_zero_right,norm_sub_rev z.2 z.1]
  exact (hf.2.1.const_mul 2).add (hh.const_mul (8/R^2))

lemma coord_near_le {R : ℝ} (hR : 0 < R) (i : Fin 4) (f : X → ℝ) (z : X × X) :
    ‖near (coord R i f) (coord R i f) z‖ ≤ nearBound R f z := by
  rw [Real.norm_eq_abs,abs_of_nonneg (near_nn _ _)]
  simp only [near,nearBound,invLocal,indicator,mem_ball,dist_zero_right]
  by_cases hr : ‖z.1-z.2‖ < 1
  · simp only [hr,ite_true,← sq]
    apply (div_le_div_of_nonneg_right (coord_diff hR i f z.1 z.2)
      (pow_nonneg (norm_nonneg _) 3)).trans_eq
    rcases (norm_nonneg (z.1-z.2)).eq_or_lt with h|h
    · simp [← h]
    · field_simp
  · simp [hr]

theorem coord_Espace {R : ℝ} (hR : 0 < R) {f : X → ℝ} (hf : Espace f) (i : Fin 4) :
    Espace (coord R i f) := by
  have hm := coord_mem hR hf.1 i
  refine ⟨hm,(nearBound_int R hf).mono' (near_meas hm.aestronglyMeasurable hm.aestronglyMeasurable)
    (.of_forall (coord_near_le hR i f)),?_⟩
  have hw : Measurable TF082.W := by unfold TF082.W; fun_prop
  apply hf.2.2.mono' ((hm.aestronglyMeasurable.pow 2).mul hw.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖coord R i f x ^ 2 * TF082.W x‖ ≤ f x ^ 2 * TF082.W x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (TF082.W_nonneg _))]
  exact mul_le_mul_of_nonneg_right (coord_sq_le hR i f x) (TF082.W_nonneg _)
end TF086transfer
end
end

section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace TF086transfer

/-- Single signed form covering the near and far branches. -/
def mixedTerm (f : X → ℝ) (z : X × X) := far f f z - near f f z / 2

/-- The finite stereographic trace kernel, with the convention that
the diagonal value is zero (division by zero in the field). -/
def traceDensity (R : ℝ) (f : X → ℝ) (z : X × X) :=
  R^2 * f z.1 * f z.2 / ((R^2+‖z.1‖^2)*(R^2+‖z.2‖^2)*‖z.1-z.2‖)

lemma mixedTerm_int {f : X → ℝ} (hf : Espace f) : Integrable (mixedTerm f) μ :=
  (far_int hf hf).sub (hf.2.1.div_const 2)

lemma mixedTerm_repr (f : X → ℝ) (z : X × X) :
    mixedTerm f z = (f z.1 * f z.2 - (if ‖z.1-z.2‖ < 1 then
      (f z.1^2 + f z.2^2)/2 else 0)) / ‖z.1-z.2‖^3 := by
  by_cases h : ‖z.1-z.2‖ < 1
  · simp only [mixedTerm,far,near,h,h.not_ge,ite_true,ite_false]
    ring
  · simp [mixedTerm,far,near,h,le_of_not_gt h]

lemma coord_sq_sum {R : ℝ} (hR : 0 < R) (f : X → ℝ) (x : X) :
    ∑ i, coord R i f x ^ 2 = f x ^ 2 := by
  simp only [coord,mul_pow,← Finset.mul_sum,omega_sq hR,mul_one]

lemma coord_dot_sum (R : ℝ) (f : X → ℝ) (x y : X) :
    ∑ i, coord R i f x * coord R i f y =
      f x * f y * ∑ i, omega R i x * omega R i y := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by unfold coord; ring)

lemma trace_point {R : ℝ} (hR : 0 < R) (f : X → ℝ) (z : X × X) :
    mixedTerm f z - ∑ i, mixedTerm (coord R i f) z = 2 * traceDensity R f z := by
  have hd : (∑ i, if ‖z.1-z.2‖ < 1 then
        (coord R i f z.1^2 + coord R i f z.2^2)/2 else 0) =
      if ‖z.1-z.2‖ < 1 then (f z.1^2 + f z.2^2)/2 else 0 := by
    by_cases h : ‖z.1-z.2‖ < 1
    · simp only [h,ite_true,← Finset.sum_div,Finset.sum_add_distrib,coord_sq_sum hR]
    · simp [h]
  simp_rw [mixedTerm_repr]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,hd,coord_dot_sum,← sub_div,
    sub_sub_sub_cancel_right,← mul_one_sub,omega_dot hR,traceDensity]
  rcases (norm_nonneg (z.1-z.2)).eq_or_lt with h|h
  · simp [← h]
  · field_simp

lemma coord_A_sum {R : ℝ} (hR : 0 < R) {f : X → ℝ} (hf : Espace f) :
    ∑ i, TF082.A (coord R i f) = TF082.A f := by
  unfold TF082.A
  rw [← integral_finsetSum _ (fun i _ => (coord_mem hR hf.1 i).integrable_sq)]
  simp_rw [coord_sq_sum hR]

theorem traceDensity_integrable {R : ℝ} (hR : 0 < R) {f : X → ℝ} (hf : Espace f) :
    Integrable (traceDensity R f) μ := by
  have hs := integrable_finsetSum (Finset.univ : Finset (Fin 4))
    (fun i _ => mixedTerm_int (coord_Espace hR hf i))
  apply (((mixedTerm_int hf).sub hs).div_const 2).congr
  apply Eventually.of_forall
  intro z
  change (mixedTerm f z - ∑ i, mixedTerm (coord R i f) z) / 2 = _
  rw [trace_point hR]; ring

lemma mixed_trace {R : ℝ} (hR : 0 < R) {f : X → ℝ} (hf : Espace f) :
    (∫ z, mixedTerm f z ∂μ) - (∑ i, ∫ z, mixedTerm (coord R i f) z ∂μ) =
      2 * ∫ z, traceDensity R f z ∂μ := by
  have h (i : Fin 4) (_ : i ∈ Finset.univ) := mixedTerm_int (coord_Espace hR hf i)
  rw [← integral_finsetSum _ h,← integral_sub (mixedTerm_int hf) (integrable_finsetSum _ h),
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall (trace_point hR f))

lemma J_mixed {f : X → ℝ} (hf : Espace f) (κ : ℝ) :
    TF082.J κ f = κ * TF082.A f + (∫ z, mixedTerm f z ∂μ)/TF082.σ := by
  rw [← J_eq hf,J,TF082.A]
  unfold mixedTerm
  rw [integral_sub (far_int hf hf) (hf.2.1.div_const 2),integral_div]
  simp only [sq]
  ring

/-- Exact stereographic trace formula on the genuine form domain, with
no radiality, nonnegativity, centering or normalization assumption. -/
theorem omega_trace {R : ℝ} (hR : 0 < R) {f : X → ℝ} (hf : Espace f) (κ : ℝ) :
    TF082.J κ f - (∑ i, TF082.J κ (coord R i f)) =
      (2/TF082.σ) * (∫ z : X × X,
        R^2 * f z.1 * f z.2 / ((R^2+‖z.1‖^2)*(R^2+‖z.2‖^2)*‖z.1-z.2‖) ∂μ) := by
  rw [J_mixed hf κ]
  simp_rw [fun i => J_mixed (coord_Espace hR hf i) κ]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,coord_A_sum hR hf,← Finset.sum_div, add_sub_add_left_eq_sub,← sub_div,mixed_trace hR hf]
  unfold traceDensity
  ring
end TF086transfer
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
noncomputable section
namespace TF086transfer

/-- Compactification R=t/(1-t) of the stereographic radial parameter. -/
def liftPole (t : ℝ) (x : X) :=
  (t^2-(1-t)^2*‖x‖^2)/(t^2+(1-t)^2*‖x‖^2)

theorem liftPole_pos {x : X} (hx : x ≠ 0) (t : ℝ) :
    0 < t^2 + (1-t)^2*‖x‖^2 := by
  by_cases ht : t = 0
  · simp only [ht,sub_zero,zero_pow (by norm_num : 2 ≠ 0),one_pow,one_mul,zero_add]
    exact pow_pos (norm_pos_iff.mpr hx) _
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (by positivity)

theorem liftPole_abs {x : X} (hx : x ≠ 0) (t : ℝ) : |liftPole t x| ≤ 1 := by
  unfold liftPole
  rw [abs_div,abs_of_pos (liftPole_pos hx t),div_le_iff₀ (liftPole_pos hx t),one_mul]
  exact abs_sub_le_iff.mpr ⟨by linarith [show 0 ≤ (1-t)^2*‖x‖^2 by positivity],
    by linarith [sq_nonneg t]⟩

theorem liftPole_compact {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (x : X) :
    liftPole t x = ((t/(1-t))^2-‖x‖^2)/((t/(1-t))^2+‖x‖^2) := by
  have ht' : 0 < t := ht.1
  have hs : 0 < 1-t := sub_pos.mpr ht.2
  unfold liftPole
  have h : t^2+(1-t)^2*‖x‖^2 ≠ 0 := by positivity
  have h' : (t/(1-t))^2+‖x‖^2 ≠ 0 := by positivity
  rw [div_eq_div_iff h h']
  field_simp

theorem radial_pole {f : X → ℝ} (hf : MemLp f 2 volume) (hA : (∫ x, f x^2) = 1) :
    ∃ R : ℝ, 0 < R ∧ (∫ x, f x^2 * ((R^2-‖x‖^2)/(R^2+‖x‖^2))) = 0 := by
  let m (t : ℝ) := ∫ x, f x^2 * liftPole t x
  have hc : Continuous m := by
    refine continuous_of_dominated (F := fun t x => f x^2 * liftPole t x)
      ?_ ?_ hf.integrable_sq ?_
    · intro t
      have hm : Measurable (liftPole t) := by unfold liftPole; fun_prop
      exact hf.integrable_sq.aestronglyMeasurable.mul hm.aestronglyMeasurable
    · intro t
      filter_upwards [volume.ae_ne (0:X)] with x hx
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (liftPole_abs hx t)
    · filter_upwards [volume.ae_ne (0:X)] with x hx
      have hp : Continuous (fun t : ℝ => t^2-(1-t)^2*‖x‖^2) := by fun_prop
      have hq : Continuous (fun t : ℝ => t^2+(1-t)^2*‖x‖^2) := by fun_prop
      exact continuous_const.mul (hp.div hq (fun t => (liftPole_pos hx t).ne'))
  have hm : m 0 = -1 := by
    calc
      _ = ∫ x, -(f x^2) := by
        apply integral_congr_ae
        filter_upwards [volume.ae_ne (0:X)] with x hx
        have hz := pow_ne_zero 2 (norm_pos_iff.mpr hx).ne'
        simp only [liftPole,sub_zero,one_pow,one_mul,zero_pow (by norm_num : 2 ≠ 0),
          zero_add,zero_sub,neg_div,div_self hz,mul_neg,mul_one]
      _ = -1 := by rw [integral_neg,hA]
  have hp : m 1 = 1 := by simpa [m,liftPole] using hA
  have hv : (0:ℝ) ∈ Ioo (m 0) (m 1) := by rw [hm,hp]; norm_num
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn hv
  refine ⟨t/(1-t),div_pos ht.1 (sub_pos.mpr ht.2),?_⟩
  simpa only [m,liftPole_compact ht] using he

theorem omega_odd_integral {f : X → ℝ} (hr : radial f) (R : ℝ) {i : Fin 4} (hi : i.val < 3) :
    (∫ x, f x^2 * omega R i x) = 0 := by
  obtain ⟨g,he⟩ := hr
  let v : X → ℝ := fun x => (g ‖x‖)^2 * omega R i x
  have h : (∫ x, f x^2*omega R i x) = ∫ x, v x := by
    apply integral_congr_ae
    filter_upwards [he] with x hx using by rw [hx]
  have odd (x : X) : v (-x) = -v x := by
    simp only [v,norm_neg,omega,hi,dite_true,PiLp.neg_apply]
    ring
  have hn := integral_neg_eq_self v volume
  simp_rw [odd,integral_neg] at hn
  rw [h]
  linarith only [hn]

theorem center_exists {f : X → ℝ} (hf : MemLp f 2 volume) (hA : (∫ x, f x^2) = 1)
    (hr : radial f) :
    ∃ R : ℝ, 0 < R ∧ ∀ i : Fin 4, (∫ x, f x^2 * omega R i x) = 0 := by
  obtain ⟨R,hR,h⟩ := radial_pole hf hA
  refine ⟨R,hR,fun i => ?_⟩
  by_cases hi : i.val < 3
  · exact omega_odd_integral hr R hi
  · simpa only [omega,hi,dite_false] using h

end TF086transfer
end
end

section
open MeasureTheory Filter Topology
noncomputable section
namespace DotSpherical

theorem ae_subseq_of_l2_measure {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {g : ℕ → Y → ℝ} {b : Y → ℝ}
    (hg : ∀ n, MemLp (g n) 2 μ) (hb : MemLp b 2 μ)
    (ht : Tendsto (fun n => ∫ x, (g n x - b x)^2 ∂μ) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ x ∂μ, Tendsto (fun n => g (j n) x) atTop (𝓝 (b x)) := by
  have hl : Tendsto (fun n => eLpNorm (g n - b) 2 μ) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ht.sqrt
    simp only [Real.sqrt_zero,ENNReal.ofReal_zero] at h
    refine h.congr fun n => ?_
    rw [((hg n).sub hb).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [Real.sqrt_eq_rpow,Real.norm_eq_abs,Pi.sub_apply]
  have hm : TendstoInMeasure μ g atTop b :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hl
  exact hm.exists_seq_tendsto_ae

theorem ae_subseq_of_l2 {g : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ∀ n, MemLp (g n) 2 volume) (hb : MemLp b 2 volume)
    (ht : Tendsto (fun n => ∫ x, (g n x - b x)^2) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ x ∂volume, Tendsto (fun n => g (j n) x) atTop (𝓝 (b x)) :=
  ae_subseq_of_l2_measure hg hb ht

end DotSpherical
end
end

section
namespace ScoutNewtonPure
open MeasureTheory Filter Topology Set Metric Function Real EuclideanGeometry
open scoped ENNReal RealInnerProductSpace
noncomputable section

abbrev X := EuclideanSpace ℝ (Fin 3)
def σ : ℝ := 4*Real.pi
def ρ (s : ℝ) : ℝ := (1+s^2)^((-5:ℝ)/2)
def G (s : ℝ) : ℝ := (1+s^2)^((-3:ℝ)/2)/3

theorem sigma_pos : 0 < σ := by unfold σ; positivity

lemma G_eq (s : ℝ) : G s = (1+s^2) * ρ s / 3 := by
  unfold G ρ
  rw [show (-3:ℝ)/2 = (-5:ℝ)/2+1 by norm_num,
    Real.rpow_add_one (by positivity), mul_comm]

lemma G_deriv (s : ℝ) : HasDerivAt G (-(s * ρ s)) s := by
  have hbase : HasDerivAt (fun u : ℝ => 1+u^2) (2*s) s := by
    simpa using! (((hasDerivAt_id' s).pow 2).const_add 1)
  have hd := (hbase.rpow_const (p := (-3:ℝ)/2) (Or.inl (by positivity))).div_const 3
  convert hd using 1
  · rfl
  unfold ρ
  rw [show (-3:ℝ)/2-1=(-5:ℝ)/2 by norm_num]
  ring

theorem sphere_factor : 3 * volume.real (ball (0:X) 1) = σ := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one,one_pow,one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
  unfold σ; ring

/- The Kelvin transport and norm identities are shared with the local BubbleKelvin lane. -/
theorem kelvin_det {R : ℝ} (hR : 0 < R) (z : X) :
    |(fderiv ℝ (inversion (0:X) (Real.sqrt R)) z).det| = (R / ‖z‖^2)^3 := by
  rw [fderiv_inversion,dist_zero_right]
  let K := (ℝ ∙ (z - (0:X)))ᗮ
  change |LinearMap.det (((Real.sqrt R / ‖z‖)^2) •
    (K.reflection.toLinearMap : X →ₗ[ℝ] X))| = _
  rw [LinearMap.det_smul,Submodule.det_reflection,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg _),abs_pow,
    abs_neg,abs_one,one_pow,mul_one,
    div_pow,Real.sq_sqrt hR.le]
  simp only [X,finrank_euclideanSpace_fin]

theorem kelvin_transport {R : ℝ} (hR : 0 < R) (g : X → ℝ) :
    (Integrable g volume ↔ Integrable (fun z =>
      (R / ‖z‖^2)^3 * g (inversion (0:X) (Real.sqrt R) z)) volume) ∧
    (∫ z, g z) = ∫ z, (R / ‖z‖^2)^3 * g (inversion (0:X) (Real.sqrt R) z) := by
  let T := inversion (0:X) (Real.sqrt R)
  let S := ({0} : Set X)ᶜ
  have hT := inversion_bijective (0:X) (Real.sqrt_pos_of_pos hR).ne'
  have hS : MeasurableSet S := (measurableSet_singleton _).compl
  have him : T '' S = S := by
    unfold T S
    rw [Set.image_compl_eq hT,image_singleton,inversion_self]
  have hr : (volume : Measure X).restrict S = volume :=
    Measure.restrict_eq_self_of_ae_mem (volume.ae_ne (0:X))
  have hd : ∀ z ∈ S, HasFDerivWithinAt T (fderiv ℝ T z) S z := by
    intro z hz
    unfold T
    rw [fderiv_inversion]
    exact (hasFDerivAt_inversion hz).hasFDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hd hT.1.injOn g
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hS hd hT.1.injOn g
  rw [him] at hi he
  simp only [IntegrableOn,hr,smul_eq_mul,T,kelvin_det hR] at hi he
  exact ⟨hi,he⟩

def kelvinSize (x : X) := 1 + ‖x‖^2
def kelvinAt (x : X) := inversion (0:X) (Real.sqrt (kelvinSize x))

theorem kelvinSize_pos (x : X) : 0 < kelvinSize x := by unfold kelvinSize; positivity

theorem kelvinAt_norm (x z : X) : ‖kelvinAt x z‖ = kelvinSize x / ‖z‖ := by
  unfold kelvinAt
  simpa only [dist_zero_right, Real.sq_sqrt (kelvinSize_pos x).le] using
    dist_inversion_center (0:X) z (Real.sqrt (kelvinSize x))

theorem kelvinAt_smul (x z : X) : kelvinAt x z = (kelvinSize x / ‖z‖^2) • z := by
  simp [kelvinAt,inversion_def,div_pow,Real.sq_sqrt (kelvinSize_pos x).le]

theorem kelvinAt_size (x : X) {z : X} (hz : z ≠ 0) :
    kelvinSize (x + kelvinAt x z) = kelvinSize x * kelvinSize (x+z) / ‖z‖^2 := by
  have hp := norm_pos_iff.mpr hz
  rw [kelvinSize,norm_add_sq_real,kelvinAt_norm,kelvinAt_smul,real_inner_smul_right]
  unfold kelvinSize
  rw [norm_add_sq_real]
  field_simp
  ring

theorem mass_deriv (s : ℝ) : HasDerivAt (fun u => u^3 * G u) (s^2*ρ s) s := by
  have h3 : HasDerivAt (fun u : ℝ => u^3) (3*s^2) s := by
    simpa using! ((hasDerivAt_id' s).pow 3)
  convert h3.mul (G_deriv s) using 1
  rw [G_eq]
  ring

theorem mass_limit : Tendsto (fun r : ℝ => r^3 * G r) atTop (𝓝 (1/3)) := by
  have ht : Tendsto (fun r : ℝ => Real.sqrt (1+(r⁻¹)^2)) atTop (𝓝 1) := by
    have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using ((hi.pow 2).const_add 1).sqrt
  have hu : Tendsto (fun r : ℝ => ((Real.sqrt (1+(r⁻¹)^2))^3)⁻¹/3) atTop (𝓝 (1/3)) := by
    simpa using (((ht.pow 3).inv₀ (by norm_num)).div_const 3)
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have he : Real.sqrt (1+r^2) = r * Real.sqrt (1+(r⁻¹)^2) := by
    rw [show 1+r^2 = r^2*(1+(r⁻¹)^2) by field_simp; ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hr.le]
  unfold G
  rw [show (-3:ℝ)/2 = -((1/2:ℝ)*(3:ℕ)) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_mul_natCast (by positivity),← Real.sqrt_eq_rpow,he]
  field_simp

theorem mass_total : (∫ y : X, ρ ‖y‖) = σ/3 := by
  have hp (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) : 0 ≤ s^2 * ρ s := by unfold ρ; positivity
  have h : (∫ s in Ioi (0:ℝ), s^2 * ρ s) = 1/3 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => mass_deriv x) hp mass_limit]
    simp
  rw [integral_fun_norm_addHaar volume ρ, ← sphere_factor]
  simp only [X,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,h]
  ring

lemma rho_sqrt (y : X) : ρ ‖y‖ = ((Real.sqrt (kelvinSize y))^5)⁻¹ := by
  unfold ρ kelvinSize
  rw [show (-5:ℝ)/2 = -((1/2:ℝ)*(5:ℕ)) by norm_num,Real.rpow_neg (by positivity),
    Real.rpow_mul_natCast (by positivity),← Real.sqrt_eq_rpow]

theorem transport_row (x : X) {z : X} (hz : z ≠ 0) :
    (kelvinSize x / ‖z‖^2)^3 * (ρ ‖x+kelvinAt x z‖ / ‖kelvinAt x z‖) =
    (Real.sqrt (kelvinSize x))⁻¹ * ρ ‖x+z‖ := by
  have hx := kelvinSize_pos x
  have hs := kelvinSize_pos (x+z)
  have hp := norm_pos_iff.mpr hz
  rw [rho_sqrt,rho_sqrt,kelvinAt_size x hz,kelvinAt_norm,Real.sqrt_div (by positivity),
    Real.sqrt_sq hp.le,Real.sqrt_mul hx.le]
  have hsq := Real.sq_sqrt hx.le
  field_simp
  nlinarith [congrArg (fun q : ℝ => q^2) hsq]

theorem transported_value (x : X) :
    (∫ y : X, ρ ‖y‖ / ‖x-y‖) = σ/(3*Real.sqrt (1+‖x‖^2)) := by
  let g := fun z : X => ρ ‖x+z‖ / ‖z‖
  have htr : (∫ y : X, ρ ‖y‖ / ‖x-y‖) = ∫ z, g z := by
    rw [← integral_add_left_eq_self (μ:=volume) (fun y : X => ρ ‖y‖ / ‖x-y‖) x]
    simp [g]
  have ht := (kelvin_transport (kelvinSize_pos x) g).2
  have he : (fun z => (kelvinSize x / ‖z‖^2)^3 * g
      (inversion (0:X) (Real.sqrt (kelvinSize x)) z)) =ᵐ[volume]
      (fun z : X => (Real.sqrt (kelvinSize x))⁻¹ * ρ ‖x+z‖) := by
    filter_upwards [volume.ae_ne (0:X)] with z hz
    exact transport_row x hz
  rw [htr,ht,integral_congr_ae he,integral_const_mul,
    integral_add_left_eq_self (μ:=volume) (fun z : X => ρ ‖z‖) x,mass_total,kelvinSize]
  ring

theorem newton_row (x : X) :
    Integrable (fun y : X => (1+‖y‖^2)^((-5:ℝ)/2) / ‖x-y‖) ∧
    (∫ y : X, (1+‖y‖^2)^((-5:ℝ)/2) / ‖x-y‖) = σ/(3*Real.sqrt (1+‖x‖^2)) := by
  have he := transported_value x
  refine ⟨?_,he⟩
  change Integrable (fun y : X => ρ ‖y‖ / ‖x-y‖)
  by_contra hn
  rw [integral_undef hn] at he
  have := sigma_pos
  exact (show (0:ℝ) < σ/(3*Real.sqrt (1+‖x‖^2)) by positivity).ne he


def b (x : X) := (2/Real.pi) * (1+‖x‖^2)^((-3:ℝ)/2)
def T (x y : X) := (2/σ) / ((1+‖x‖^2)*(1+‖y‖^2)*‖x-y‖)

theorem b_pos (x : X) : 0 < b x := by unfold b; positivity

theorem b_sqrt (x : X) :
    b x = (2/Real.pi) / (Real.sqrt (1+‖x‖^2))^3 := by
  have hp : 0 < 1+‖x‖^2 := by positivity
  rw [b,show (-3:ℝ)/2 = -((1/2:ℝ)*(3:ℕ)) by norm_num,
    Real.rpow_neg hp.le,Real.rpow_mul_natCast hp.le,← Real.sqrt_eq_rpow,div_eq_mul_inv _ ((Real.sqrt _)^3)]

theorem T_symm (x y : X) : T x y = T y x := by
  unfold T
  rw [norm_sub_rev x y,mul_comm (1+‖x‖^2) (1+‖y‖^2)]

theorem T_nonneg (x y : X) : 0 ≤ T x y := by unfold T σ; positivity

theorem T_mul_b (x y : X) :
    T x y * b y =
      (((2/σ)*(2/Real.pi))/(1+‖x‖^2)) * ((1+‖y‖^2)^((-5:ℝ)/2) / ‖x-y‖) := by
  have hb : (1+‖y‖^2)^((-3:ℝ)/2) =
      (1+‖y‖^2)^((-5:ℝ)/2) * (1+‖y‖^2) := by
    rw [← Real.rpow_add_one (by positivity),show (-5:ℝ)/2+1=(-3:ℝ)/2 by norm_num]
  rw [T,b,hb]
  by_cases h : x = y
  · simp [h]
  · have hs := sigma_pos
    have hp := Real.pi_pos
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    field_simp

theorem eigen_row (x : X) :
    Integrable (fun y : X => T x y * b y) ∧
    (∫ y : X, T x y * b y) = (2/3:ℝ) * b x := by
  have hs := sigma_pos
  have hp := Real.pi_pos
  have hu : 0 < 1+‖x‖^2 := by positivity
  have ht := Real.sqrt_pos.mpr hu
  obtain ⟨hi,he⟩ := newton_row x
  simp_rw [T_mul_b]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul,he,b_sqrt]
  field_simp
  nlinarith [Real.sq_sqrt hu.le]

end
end ScoutNewtonPure
end

section
namespace ScoutNewtonPure
open MeasureTheory Filter
noncomputable section

def dilation (R : ℝ) (f : X → ℝ) (x : X) : ℝ := Real.sqrt (R^3) * f (R • x)
def traceRow (R : ℝ) (f : X → ℝ) (z : X × X) : ℝ :=
  R^2 * f z.1 * f z.2 / ((R^2+‖z.1‖^2)*(R^2+‖z.2‖^2)*‖z.1-z.2‖)
def trace (R : ℝ) (f : X → ℝ) : ℝ :=
  (2/σ) * ∫ z : X × X, traceRow R f z ∂volume.prod volume

lemma trace_scale_point {R : ℝ} (hR : 0 < R) (f : X → ℝ) (z : X × X) :
    T z.1 z.2 * dilation R f z.1 * dilation R f z.2 =
      ((2/σ)*R^6) * traceRow R f (R • z) := by
  simp only [T,dilation,traceRow,Prod.smul_fst,Prod.smul_snd,← smul_sub,norm_smul,
    Real.norm_of_nonneg hR.le]
  rw [show R^2+(R*‖z.1‖)^2 = R^2*(1+‖z.1‖^2) by ring,
      show R^2+(R*‖z.2‖)^2 = R^2*(1+‖z.2‖^2) by ring]
  by_cases he : z.1 = z.2
  · simp [he]
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hs := sigma_pos
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem trace_scale {R : ℝ} (hR : 0 < R) (f : X → ℝ) :
    trace R f =
      ∫ z : X × X, T z.1 z.2 * dilation R f z.1 * dilation R f z.2 ∂volume.prod volume := by
  simp_rw [trace_scale_point hR f]
  rw [integral_const_mul, Measure.integral_comp_smul]
  simp only [X,Module.finrank_prod,finrank_euclideanSpace_fin,show (3:ℕ)+3=6 by decide,
    smul_eq_mul,abs_of_pos (by positivity : 0 < (R^6)⁻¹),trace]
  field_simp

theorem trace_int_iff {R : ℝ} (hR : 0 < R) (f : X → ℝ) :
    Integrable (traceRow R f) (volume.prod volume) ↔
      Integrable (fun z : X × X => T z.1 z.2 * dilation R f z.1 * dilation R f z.2)
        (volume.prod volume) := by
  simp_rw [trace_scale_point hR f]
  have hs := sigma_pos
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : (2/σ)*R^6 ≠ 0)),
    integrable_comp_smul_iff _ _ hR.ne']

theorem dilation_norm_sq {R : ℝ} (hR : 0 < R) (f : X → ℝ) :
    (∫ x : X, (dilation R f x)^2) = ∫ x : X, (f x)^2 := by
  simp_rw [dilation,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ R^3)]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun y => (f y)^2) R]
  simp only [X,finrank_euclideanSpace_fin,smul_eq_mul,abs_of_pos (by positivity : 0 < (R^3)⁻¹)]
  field_simp

theorem dilation_mem {R : ℝ} (hR : 0 < R) {f : X → ℝ} (hf : MemLp f 2 volume) :
    MemLp (dilation R f) 2 volume := by
  have hsm : AEStronglyMeasurable (dilation R f) volume :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (volume.quasiMeasurePreserving_smul hR.ne')).const_mul _
  rw [memLp_two_iff_integrable_sq hsm]
  simp_rw [dilation,mul_pow]
  exact (hf.integrable_sq.comp_smul hR.ne').const_mul _

theorem dilation_nonneg {R : ℝ} (hR : 0 < R) {f : X → ℝ}
    (hf : ∀ᵐ x ∂volume, 0 ≤ f x) : ∀ᵐ x ∂volume, 0 ≤ dilation R f x := by
  filter_upwards [(volume.quasiMeasurePreserving_smul hR.ne').ae hf] with x hx
  exact mul_nonneg (Real.sqrt_nonneg _) hx


theorem trace_nested {R : ℝ} (hR : 0 < R) (f : X → ℝ) :
    (2/σ) * (∫ x : X, ∫ y : X, R^2*f x*f y /
      ((R^2+‖x‖^2)*(R^2+‖y‖^2)*‖x-y‖)) =
      ∫ x : X, ∫ y : X, T x y * dilation R f x * dilation R f y := by
  have he (x y : X) :
      T x y * dilation R f x * dilation R f y = ((2/σ)*R^6) * traceRow R f (R • x, R • y) :=
    trace_scale_point hR f (x,y)
  have hrow (x : X) :
      (∫ y : X, T x y * dilation R f x * dilation R f y) =
        ((2/σ)*R^6) * ((R^3)⁻¹ * ∫ y : X, traceRow R f (R • x,y)) := by
    simp_rw [he]
    rw [integral_const_mul, Measure.integral_comp_smul volume
      (fun y => traceRow R f (R • x,y)) R]
    simp only [X,finrank_euclideanSpace_fin,smul_eq_mul,abs_of_pos (by positivity : 0 < (R^3)⁻¹)]
  simp_rw [hrow]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_smul volume (fun x => ∫ y : X, traceRow R f (x,y)) R]
  simp only [X,finrank_euclideanSpace_fin,smul_eq_mul,abs_of_pos (by positivity : 0 < (R^3)⁻¹),
    traceRow]
  field_simp

end
end ScoutNewtonPure
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)
open TF086transfer (coord omega omega_sq omega_meas omega_trace coord_Espace center_exists)

def NewtonGap : Prop := ∀ {f : X → ℝ} {R : ℝ}, valid f → 0 < R →
    (Real.pi/16)*(∫ x, (centeredScale R f x - unitBubble x)^2) ≤
      2/3 - ScoutNewtonPure.trace R f

/-- A centered radial global maximizer for the penalised objective lies within
O(√τ) in L² of the conformal bubble. No endpoint inequality is assumed. -/
theorem centered_max_bound (hgap : NewtonGap) {f : X → ℝ} {κ τ : ℝ} (ht : 0 ≤ τ)
    (hf : valid f) (hr : TF086transfer.radial f)
    (hmax : ∀ j, valid j → J κ j - τ*M j/2 ≤ J κ f - τ*M f/2) :
    ∃ R : ℝ, 0 < R ∧ (∫ x, (centeredScale R f x - unitBubble x)^2) ≤ (2*τ)/(Real.pi/16) := by
  obtain ⟨R,hR,hc⟩ := center_exists hf.mem hf.2.2.2.2.1 hr
  have he := ((TF086transfer.adm_iff _).mpr hf).1
  have hv := variation_trace ht hf hmax (omega R) hc (omega_sq hR) (omega_meas hR)
    (coord_Espace hR he)
  have htr : J κ f - (∑ i, J κ (coord R i f)) = ScoutNewtonPure.trace R f :=
    omega_trace hR he κ
  change 2/3 - 2*τ ≤ J κ f - (∑ i, J κ (coord R i f)) at hv
  rw [htr] at hv
  refine ⟨R,hR,(le_div_iff₀ (by positivity : 0 < Real.pi/16)).mpr ?_⟩
  rw [mul_comm]
  exact (hgap hf hR).trans (by linarith only [hv])

theorem endpoint_upper_of_sequence (hgap : NewtonGap)
    {F : ℕ → X → ℝ} {τ : ℕ → ℝ} {κ : ℝ}
    (hτ : ∀ n, 0 ≤ τ n) (ht : Tendsto τ atTop (𝓝 0))
    (hf : ∀ n, valid (F n)) (hr : ∀ n, TF086transfer.radial (F n))
    (hm : ∀ n j, valid j → J κ j - τ n*M j/2 ≤ J κ (F n) - τ n*M (F n)/2)
    (g : X → ℝ) (hg : valid g) :
    J κ g ≤ J κ trialBubble := by
  choose R hR hbound using fun n => centered_max_bound hgap (hτ n) (hf n) (hr n) (hm n)
  let G := fun n => centeredScale (R n) (F n)
  have hi (n : ℕ) : LogClass (G n) := centeredScale_class (hf n) (hR n)
  have hl : Tendsto (fun n => ∫ x, (G n x - unitBubble x)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => (2*τ n)/(Real.pi/16)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_div] using (ht.const_mul 2).div_const (Real.pi/16)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => integral_nonneg fun _ => sq_nonneg _) hbound
  obtain ⟨j,hj,hconv⟩ := ae_subseq_of_l2 (fun n => (hi n).space.1) unitBubble_mem hl
  by_contra! hbad
  obtain ⟨a,ha,hag⟩ := exists_between hbad
  rw [trialBubble_J] at ha
  have hu := log_upper_pass (fun n => hi (j n)) unit_class hconv ha
  have hlow : Tendsto (fun n => J κ g - τ (j n)*M g/2) atTop (𝓝 (J κ g)) := by
    simpa only [comp_apply,zero_mul,zero_div,sub_zero] using
      (((ht.comp hj.tendsto_atTop).mul_const (M g)).div_const 2).const_sub (J κ g)
  obtain ⟨n,hn,ha'⟩ := (hu.and (hlow.eventually_const_lt hag)).exists
  have he : J κ (G (j n)) + 2/3 * Ent (G (j n)) = J κ (F (j n)) :=
    centeredScale_value (hf _) (hR _) κ
  rw [he] at hn
  have hn' : 0 ≤ M (F (j n)) := integral_nonneg fun _ => sq_nonneg _
  exact (not_lt.mpr ((hm (j n) g hg).trans (sub_le_self _
    (div_nonneg (mul_nonneg (hτ _) hn') (by norm_num))))) (hn.trans ha')

theorem radial_sharp_of_countersequence (hgap : NewtonGap) {τ : ℕ → ℝ}
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hc : ∀ n, physicalCounter (τ n)) : RadialSharp := by
  unfold physicalCounter at hc
  choose f r h hf hm hr hd hu using hc
  have hv (n : ℕ) := (TF086transfer.adm_iff _).mp (hf n)
  have hrad (n : ℕ) : TF086transfer.radial (f n) := ⟨r n,hr n⟩
  have hmax (n : ℕ) := TF086transfer.transfer_max (κ := physicalKappa) (t := τ n) (hf n) (hm n)
  have hupper := endpoint_upper_of_sequence hgap (fun n => (hτ n).1.le) ht hv hrad hmax
  intro g hg hdg
  refine ⟨hupper g hg,?_⟩
  intro he
  have hmax0 (j : X → ℝ) (hj : valid j) :
      J physicalKappa j - 0*M j/2 ≤ J physicalKappa g - 0*M g/2 := by
    simpa only [zero_mul,zero_div,sub_zero,he] using hupper j hj
  obtain ⟨u,_,hu'⟩ := hdg
  obtain ⟨R,hR,hb⟩ := centered_max_bound hgap (le_refl (0:ℝ)) hg ⟨u,hu'⟩ hmax0
  rw [mul_zero,zero_div] at hb
  exact centeredScale_equality hg hR hb

theorem no_small_counter_of_gap (hgap : NewtonGap) :
    ∃ β : ℝ, 0 < β ∧ ∀ τ : ℝ, 0 < τ → τ < β → ¬ physicalCounter τ := by
  by_contra! h
  choose τ hτ0 hτb hc using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have hτ (n : ℕ) : 0 < τ n ∧ τ n ≤ 1 :=
    ⟨hτ0 n,(hτb n).le.trans (div_le_self zero_le_one (by simp))⟩
  have ht : Tendsto τ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hτ0 n).le) (fun n => (hτb n).le)
  exact no_physical_countersequence (radial_sharp_of_countersequence hgap hτ ht hc) hτ ht hc

end DotSpherical
end
end

end Tf086LocalProof
