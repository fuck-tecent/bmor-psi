import Mathlib
/-
SPDX-License-Identifier: Apache-2.0
Original author: kamyururi (KamyuRuri), Goldbach Proofs, PR 10170.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests/Energy.lean
Modified by mili-ux for TF086. Moved to a local module directory,
updated dependency paths and isolated names under Tf086LocalProof.
The mathematical proofs and original notices are preserved.
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

namespace Tf086LocalProof

section
open Filter Set
open scoped Topology

namespace DotTailScalar

/-- A pair of disjoint unit-mass copies of the same zero-entropy profile:
the second one's original amplitude is e. -/
noncomputable def amplitude (e : ℝ) : ℝ :=
  Real.exp (-(e^2 * Real.log e) / (1 + e^2))

/-- The spatial normalizer that restores unit mass after the amplitude adjustment. -/
noncomputable def dilation (e : ℝ) : ℝ :=
  Real.exp ((2 * Real.log (amplitude e) + Real.log (1 + e^2)) / 3)

/-- The increase in the log-square moment after normalizing the disjoint copies. -/
noncomputable def cost (e : ℝ) : ℝ := e^2 * (Real.log e)^2 / (1 + e^2)^2

lemma amplitude_pos (e : ℝ) : 0 < amplitude e := Real.exp_pos _
lemma dilation_pos (e : ℝ) : 0 < dilation e := Real.exp_pos _

theorem entropy_cancel (e : ℝ) :
    Real.log (amplitude e) + e^2 * (Real.log (amplitude e) + Real.log e) = 0 := by
  rw [amplitude, Real.log_exp]
  have h : (1 + e^2 : ℝ) ≠ 0 := by positivity
  field_simp [h]
  ring

lemma dilation_cube_exp (e : ℝ) :
    dilation e ^ 3 = Real.exp (2 * Real.log (amplitude e) + Real.log (1 + e^2)) := by
  rw [dilation, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem mass_cancel (e : ℝ) : dilation e ^ 3 = amplitude e ^ 2 * (1 + e^2) := by
  rw [dilation_cube_exp, Real.exp_add,
    Real.exp_log (show (0 : ℝ) < 1 + e^2 by positivity)]
  congr 1
  calc
    Real.exp (2 * Real.log (amplitude e)) =
        Real.exp ((2:ℕ) * Real.log (amplitude e)) := by norm_cast
    _ = amplitude e ^ 2 := by rw [Real.exp_nat_mul, Real.exp_log (amplitude_pos e)]

theorem moment_cancel (e : ℝ) :
    ((Real.log (amplitude e))^2 +
      e^2 * (Real.log (amplitude e) + Real.log e)^2) / (1 + e^2) = cost e := by
  rw [amplitude, Real.log_exp, cost]
  have h : (1 + e^2 : ℝ) ≠ 0 := by positivity
  field_simp [h]
  ring

/-- For a positive cross-correlation, its linear gain dominates the conservative
cubic geometric loss and the log-square penalty. -/
theorem gain (c d t : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 1 ≤ dilation e ∧
      0 < (2 * e / (1 + e^2)) * c - d * (dilation e ^ 3 - 1) - (t/2) * cost e := by
  have h0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hb : Tendsto
      (fun x : ℝ => (4*d) * (x * Real.exp (-x)) +
        (2*d) * Real.exp (-x) + t/2 * (x^2 * Real.exp (-x))) atTop (𝓝 0) := by
    simpa using (((h1.const_mul (4*d)).add (h0.const_mul (2*d))).add (h2.const_mul (t/2)))
  have hxsmall : Tendsto (fun x : ℝ => 2*(x * Real.exp (-x)) + Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (h1.const_mul (2:ℝ)).add h0
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hb.eventually (Iio_mem_nhds hc))
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hxsmall.eventually (Iio_mem_nhds zero_lt_one))
  let x := max n (max m 1)
  have hx1 : 0 < x := lt_of_lt_of_le (by norm_num)
    ((le_max_right m 1).trans (le_max_right n (max m 1)))
  have hx : 0 ≤ x := hx1.le
  let e := Real.exp (-x)
  have he : 0 < e := Real.exp_pos _
  have he1 : e < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx1)
  have he2 : e^2 ≤ 1 := by nlinarith [sq_nonneg (1-e)]
  have hp : 0 < 1 + e^2 := by positivity
  have hf : 1 ≤ 1 + e^2 := by nlinarith
  have hlog : Real.log e = -x := Real.log_exp _
  have hn' : (4*d) * (x * e) + (2*d) * e + t/2 * (x^2 * e) < c :=
    hn x (le_max_left _ _)
  have hm' : 2*(x*e)+e < 1 := hm x ((le_max_left m 1).trans (le_max_right n (max m 1)))
  have ha0 : 0 ≤ Real.log (amplitude e) := by
    rw [amplitude, Real.log_exp, hlog]
    rw [mul_neg, neg_neg]
    positivity
  have hA : Real.log (amplitude e) ≤ e^2 * x := by
    rw [amplitude, Real.log_exp, hlog]
    apply (div_le_iff₀ hp).2
    calc
      -(e ^ 2 * -x) = e^2 * x := by ring
      _ = e^2*x*1 := by ring
      _ ≤ e^2*x*(1+e^2) := mul_le_mul_of_nonneg_left hf (by positivity)
  have hB : Real.log (1 + e^2) ≤ e^2 := by
    have h := Real.log_le_sub_one_of_pos hp
    linarith
  let z := 2*Real.log (amplitude e) + Real.log (1 + e^2)
  have hz0 : 0 ≤ z := add_nonneg (mul_nonneg (by norm_num) ha0) (Real.log_nonneg hf)
  have hzle : z ≤ 2*e^2*x+e^2 := by
    dsimp [z]
    linarith
  have h1z : z ≤ 1 := calc
    z ≤ 2*e^2*x+e^2 := hzle
    _ = e*(2*(x*e)+e) := by ring
    _ ≤ e*1 := mul_le_mul_of_nonneg_left hm'.le he.le
    _ ≤ 1 := by simpa using he1.le
  have hexpz : Real.exp z - 1 ≤ 2*z := by
    have h := Real.abs_exp_sub_one_sub_id_le (show |z| ≤ 1 by rwa [abs_of_nonneg hz0])
    have hh := (abs_le.mp h).2
    nlinarith [mul_le_mul_of_nonneg_left h1z hz0]
  have hD : d*(dilation e ^ 3 - 1) ≤ (4*d)*e^2*x+(2*d)*e^2 := by
    rw [dilation_cube_exp]
    change d*(Real.exp z - 1) ≤ _
    have hh := mul_le_mul_of_nonneg_left (hexpz.trans (mul_le_mul_of_nonneg_left hzle (by norm_num : (0:ℝ) ≤ 2))) hd
    linarith
  have hM : cost e ≤ e^2*x^2 := by
    rw [cost, hlog]
    apply (div_le_iff₀ (pow_pos hp 2)).2
    have hpp : 1 ≤ (1+e^2)^2 := by nlinarith
    simpa using (mul_le_mul_of_nonneg_left hpp (show 0 ≤ e^2*x^2 by positivity))
  have hC : e*c ≤ 2*e/(1+e^2)*c := by
    apply mul_le_mul_of_nonneg_right _ hc.le
    apply (le_div_iff₀ hp).2
    have hden : 1+e^2 ≤ 2 := by linarith
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left hden he.le)
  have hP := mul_le_mul_of_nonneg_left hM (show 0 ≤ t/2 by positivity)
  have hsmall := mul_lt_mul_of_pos_left hn' he
  have hd1 : 1 ≤ dilation e := by
    rw [dilation, Real.one_le_exp_iff]
    exact div_nonneg hz0 (by norm_num)
  refine ⟨e, he, he1, hd1, ?_⟩
  nlinarith only [hC, hD, hP, hsmall]

end DotTailScalar

namespace TF082

theorem scalar {c d t : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    ∃ e a L : ℝ, 0 < e ∧ e < 1 ∧ 0 < a ∧ 1 ≤ L ∧
      Real.log a = -e^2 * Real.log e / (1 + e^2) ∧ L^3 = a^2*(1+e^2) ∧
      0 < (2*e/(1+e^2))*c - d*(L^3-1) - (t/2)*(e^2*(Real.log e)^2/(1+e^2)^2) := by
  obtain ⟨e, he, he1, hL, h⟩ := DotTailScalar.gain c d t hc hd ht
  refine ⟨e, DotTailScalar.amplitude e, DotTailScalar.dilation e, he, he1,
    DotTailScalar.amplitude_pos e, hL, ?_, DotTailScalar.mass_cancel e, h⟩
  rw [DotTailScalar.amplitude, Real.log_exp]
  ring

end TF082

open MeasureTheory Set Metric Function Real Filter Topology
open scoped ENNReal
noncomputable section
namespace TF082

abbrev X := EuclideanSpace ℝ (Fin 3)
def dilation (a L : ℝ) (f : X → ℝ) (x : X) := a*f (L • x)
def kernel (z : X) : ℝ := ‖z‖^(-(3:ℝ))
def A (f : X → ℝ) := ∫ x, f x ^ 2
def Ent (f : X → ℝ) := ∫ x, f x ^ 2 * Real.log (f x)
def M (f : X → ℝ) := ∫ x, (f x * Real.log (f x)) ^ 2
def inc (f : X → ℝ) (z : X) := ∫ x, (f (x+z) - f x)^2
def corr (f : X → ℝ) (z : X) := ∫ x, f x * f (x+z)
def nr (r : ℝ) (f : X → ℝ) (z : X) := if 0 < ‖z‖ ∧ ‖z‖ < r then kernel z * inc f z else 0
def fr (r : ℝ) (f : X → ℝ) (z : X) := if r < ‖z‖ then kernel z * corr f z else 0
def H (f : X → ℝ) := ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
    ENNReal.ofReal (‖z‖^(-(3:ℝ))*(∫ x : X, (f (x+z)-f x)^2)) else 0
def σ : ℝ := 4 * Real.pi
def J (κ : ℝ) (f : X → ℝ) := κ*A f - (H f).toReal/(2*σ) + (∫ z, fr 1 f z)/σ
def shell (L : ℝ) : Set X := closedBall (0:X) L \ ball 0 1
def U := volume.real (ball (0:X) 1)
def w (L : ℝ) (z : X) := (shell L).indicator (fun _ => (1:ℝ)) z

theorem swap_scale {L : ℝ} (hL : 0 < L) (f : X → ℝ) :
    (∫ x : X, f (L • x)) = (L^3)⁻¹ * ∫ x, f x := by
  simpa only [X,finrank_euclideanSpace_fin,smul_eq_mul] using
    (volume : Measure X).integral_comp_smul_of_nonneg f L (hR := hL.le)

theorem A_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) :
    A (dilation a L f) = (a^2/L^3) * A f := by
  unfold A dilation
  simp_rw [mul_pow]
  rw [integral_const_mul,swap_scale hL (fun x => f x^2)]
  ring

theorem inc_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) (z : X) :
    inc (dilation a L f) z = (a^2/L^3) * inc f (L • z) := by
  unfold inc dilation
  simp_rw [smul_add,← mul_sub,mul_pow]
  rw [integral_const_mul,swap_scale hL (fun x => (f (x+L • z)-f x)^2)]
  ring

theorem corr_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) (z : X) :
    corr (dilation a L f) z = (a^2/L^3) * corr f (L • z) := by
  unfold corr dilation
  simp_rw [smul_add,mul_mul_mul_comm a _ a]
  rw [integral_const_mul,swap_scale hL (fun x => f x * f (x+L • z))]
  ring

theorem kernel_eq (z : X) : kernel z = (‖z‖^3)⁻¹ := by
  rw [kernel,Real.rpow_neg (norm_nonneg _)]
  norm_cast

theorem kernel_dil {L : ℝ} (hL : 0 < L) (z : X) :
    kernel (L • z) = (L^3)⁻¹ * kernel z := by
  rw [kernel_eq,kernel_eq,norm_smul,Real.norm_of_nonneg hL.le,mul_pow,mul_inv]

theorem nr_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) :
    nr 1 (dilation a L f) = fun z => a^2 * nr L f (L • z) := by
  funext z
  have h1 : ‖L • z‖ < L ↔ ‖z‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg hL.le,mul_lt_iff_lt_one_right hL]
  have h2 : 0 < ‖L • z‖ ↔ 0 < ‖z‖ := by
    rw [norm_smul,Real.norm_of_nonneg hL.le,mul_pos_iff_of_pos_left hL]
  simp only [nr,inc_dil hL,kernel_dil hL,h1,h2]
  split <;> ring

theorem fr_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) :
    fr 1 (dilation a L f) = fun z => a^2 * fr L f (L • z) := by
  funext z
  have h1 : L < ‖L • z‖ ↔ 1 < ‖z‖ := by
    rw [norm_smul,Real.norm_of_nonneg hL.le,lt_mul_iff_one_lt_right hL]
  simp only [fr,corr_dil hL,kernel_dil hL,h1]
  split <;> ring

theorem nr_meas {f : X → ℝ} (hm : AEStronglyMeasurable f volume) (r : ℝ) :
    AEStronglyMeasurable (nr r f) volume := by
  have ha : AEStronglyMeasurable (fun z : X × X => f (z.1+z.2)) (volume.prod volume) :=
    hm.comp_snd.comp_quasiMeasurePreserving
      (measurePreserving_prod_add volume volume).quasiMeasurePreserving
  have hb : AEStronglyMeasurable (inc f) volume := by
    unfold inc; simp_rw [add_comm]
    simp only [sq]
    exact ((ha.sub hm.comp_snd).mul (ha.sub hm.comp_snd)).integral_prod_right'
  have hk : Measurable kernel := by unfold kernel; fun_prop
  refine ((hk.aestronglyMeasurable.mul hb).indicator
    (s := {z : X | 0 < ‖z‖ ∧ ‖z‖ < r}) (by measurability)).congr (.of_forall fun z => ?_)
  simp [nr,indicator]

theorem fr_meas {f : X → ℝ} (hm : AEStronglyMeasurable f volume) (r : ℝ) :
    AEStronglyMeasurable (fr r f) volume := by
  have ha : AEStronglyMeasurable (fun z : X × X => f (z.1+z.2)) (volume.prod volume) :=
    hm.comp_snd.comp_quasiMeasurePreserving
      (measurePreserving_prod_add volume volume).quasiMeasurePreserving
  have hb : AEStronglyMeasurable (corr f) volume := by
    unfold corr; simp_rw [add_comm]
    exact (hm.comp_snd.mul ha).integral_prod_right'
  have hk : Measurable kernel := by unfold kernel; fun_prop
  exact (hk.aestronglyMeasurable.mul hb).indicator
    (s := {z : X | r < ‖z‖}) (by measurability)

theorem nr_nn (f : X → ℝ) (r : ℝ) (z : X) : 0 ≤ nr r f z := by
  unfold nr kernel inc
  split
  · exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  · exact le_rfl

theorem H_eq (f : X → ℝ) : H f = ∫⁻ z, ENNReal.ofReal (nr 1 f z) := by
  apply lintegral_congr
  intro z; unfold nr inc kernel; split <;> simp

theorem H_int {f : X → ℝ} (hm : AEStronglyMeasurable f volume) (hi : H f ≠ ⊤) :
    Integrable (nr 1 f) volume := by
  rw [H_eq] at hi
  refine ⟨nr_meas hm _, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_of_nonneg (nr_nn _ _ _)] using lt_top_iff_ne_top.mpr hi

theorem H_val {f : X → ℝ} (hi : Integrable (nr 1 f) volume) :
    H f ≠ ⊤ ∧ (H f).toReal = ∫ z, nr 1 f z := by
  rw [H_eq, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (nr_nn _ _))]
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (integral_nonneg (nr_nn _ _))⟩

theorem kpos (z : X) : 0 ≤ kernel z := by rw [kernel_eq]; positivity
theorem kle (z : X) (hz : 1 ≤ ‖z‖) : kernel z ≤ 1 := by
  rw [kernel_eq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)

theorem corr_le {f : X → ℝ} (hf : MemLp f 2 volume) (z : X) : |corr f z| ≤ A f := by
  have hz : MemLp (fun x => f (x+z)) 2 volume := hf.comp_measurePreserving (measurePreserving_add_right volume z)
  have hi : Integrable (fun x => f x*f (x+z)) volume := hf.integrable_mul hz
  apply (abs_integral_le_integral_abs).trans
  have hd := hf.integrable_sq
  have he := hd.comp_add_right z
  have hab : Integrable (fun x => f x^2 + f (x+z)^2) volume := hd.add he
  apply (integral_mono hi.abs (hab.div_const 2) ?_).trans_eq
  · change (∫ x, (f x^2 + f (x+z)^2)/2) = A f
    rw [integral_div,integral_add hd he, integral_add_right_eq_self (fun x => f x^2)]
    unfold A; ring
  · intro x
    change |f x*f (x+z)| ≤ (f x^2 + f (x+z)^2)/2
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (f x+f (x+z)),sq_nonneg (f x-f (x+z))]

theorem inc_eq {f : X → ℝ} (hf : MemLp f 2 volume) (z : X) : inc f z = 2*A f - 2*corr f z := by
  have hz : MemLp (fun x => f (x+z)) 2 volume := hf.comp_measurePreserving (measurePreserving_add_right volume z)
  have hi : Integrable (fun x => f x*f (x+z)) volume := hf.integrable_mul hz
  have hd := hf.integrable_sq
  have he := hd.comp_add_right z
  have hab : Integrable (fun x => f x^2 + f (x+z)^2) volume := hd.add he
  calc
    _ = ∫ x, (f x^2+f (x+z)^2) - 2*(f x*f (x+z)) := by
      apply integral_congr_ae
      exact .of_forall (fun x => by ring)
    _ = _ := by
      rw [integral_sub hab (hi.const_mul _), integral_add hd he,
        integral_add_right_eq_self (fun x => f x ^ 2),integral_const_mul]
      unfold A corr; ring

theorem w_int (L : ℝ) : Integrable (w L) volume := by
  apply (integrable_indicator_iff (measurableSet_closedBall.diff measurableSet_ball)).mpr
  refine integrableOn_const ?_
  exact (measure_mono (sdiff_subset : shell L ⊆ closedBall (0:X) L)).trans_lt measure_closedBall_lt_top |>.ne

theorem w_total {L : ℝ} (hL : 1 ≤ L) : (∫ z, w L z) = (L^3-1)*U := by
  unfold w shell U
  rw [integral_indicator (measurableSet_closedBall.diff measurableSet_ball),setIntegral_const,
      measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hL))
        measurableSet_ball measure_closedBall_lt_top.ne,Measure.addHaar_real_closedBall _ _ (zero_le_one.trans hL)]
  simp [X,sub_mul]

theorem nr_err {f : X → ℝ} (hf : MemLp f 2 volume) {L : ℝ} (hL : 1 ≤ L) (z : X) :
    |nr L f z - nr 1 f z| ≤ (4*A f) * w L z := by
  have ha : 0 ≤ A f := integral_nonneg fun x => sq_nonneg _
  have hw : 0 ≤ w L z := by unfold w; simp only [indicator]; split <;> norm_num
  by_cases h1 : ‖z‖ < 1
  · simp only [nr,h1,h1.trans_le hL,sub_self,abs_zero]
    positivity
  by_cases h2 : ‖z‖ < L
  · have hs : z ∈ shell L := ⟨mem_closedBall_zero_iff.mpr h2.le,fun h => h1 (mem_ball_zero_iff.mp h)⟩
    have hi : 0 ≤ inc f z := integral_nonneg fun _ => sq_nonneg _
    have he : inc f z ≤ 4*A f := by
      rw [inc_eq hf]; linarith [(abs_le.mp (corr_le hf z)).1]
    rw [w,indicator_of_mem hs,mul_one,nr,ite_eq_left ⟨zero_lt_one.trans_le (not_lt.mp h1),h2⟩,
      nr,ite_eq_right (fun h => h1 h.2),sub_zero,abs_of_nonneg (mul_nonneg (kpos z) hi)]
    exact (mul_le_of_le_one_left hi (kle z (not_lt.mp h1))).trans he
  · simp only [nr,h1,h2,and_false,ite_false,sub_self,abs_zero]
    positivity

theorem fr_err {f : X → ℝ} (hf : MemLp f 2 volume) {L : ℝ} (hL : 1 ≤ L) (z : X) :
    |fr L f z - fr 1 f z| ≤ A f * w L z := by
  have ha : 0 ≤ A f := integral_nonneg fun x => sq_nonneg _
  have hw : 0 ≤ w L z := by unfold w; simp only [indicator]; split <;> norm_num
  by_cases h2 : L < ‖z‖
  · simp only [fr,h2,hL.trans_lt h2,ite_true,sub_self,abs_zero]
    positivity
  by_cases h1 : 1 < ‖z‖
  · have hs : z ∈ shell L := ⟨mem_closedBall_zero_iff.mpr (not_lt.mp h2),fun h => h1.not_ge (mem_ball_zero_iff.mp h).le⟩
    rw [w,indicator_of_mem hs,mul_one,fr,ite_eq_right h2,fr,ite_eq_left h1,zero_sub,abs_neg,abs_mul,
      abs_of_nonneg (kpos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (kle z h1.le)).trans (corr_le hf z)
  · simp only [fr,h1,h2,ite_false,sub_self,abs_zero]
    positivity

def supp (f : X → ℝ) (R : ℝ) := ∀ᵐ x ∂volume, R < ‖x‖ → f x = 0

theorem corr_zero {f : X → ℝ} {R : ℝ} (hs : supp f R) {z : X} (hz : 2*R < ‖z‖) :
    corr f z = 0 := by
  unfold corr
  have h : (fun x => f x * f (x+z)) =ᵐ[volume] fun _ => (0:ℝ) := by
    filter_upwards [hs,(measurePreserving_add_right volume z).quasiMeasurePreserving.ae hs] with x hx hy
    change R < ‖x+z‖ → f (x+z)=0 at hy
    by_cases h : R < ‖x‖
    · rw [hx h,zero_mul]
    · have ht := norm_sub_le (x+z) x
      rw [add_sub_cancel_left] at ht
      rw [hy (by linarith),mul_zero]
  rw [integral_congr_ae h,integral_zero]

theorem fr_int {f : X → ℝ} {R : ℝ} (hf : MemLp f 2 volume) (hs : supp f R) :
    Integrable (fr 1 f) volume := by
  have hi : Integrable ((closedBall (0:X) (2*R)).indicator (fun _ => A f)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine hi.mono' (fr_meas hf.aestronglyMeasurable _) (.of_forall fun z => ?_)
  by_cases hz : ‖z‖ ≤ 2*R
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hz), fr, Real.norm_eq_abs]
    split
    · next h =>
      rw [abs_mul, abs_of_nonneg (kpos z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (kle z h.le)).trans (corr_le hf z)
    · rw [abs_zero]; exact integral_nonneg fun _ => sq_nonneg _
  · simp [indicator,hz,fr,corr_zero hs (not_le.mp hz)]

theorem total_err {g h : X → ℝ} {C L : ℝ} (hL : 1 ≤ L) (hi : Integrable h volume)
    (hg : AEStronglyMeasurable g volume) (hb : ∀ z, |g z - h z| ≤ C * w L z) :
    Integrable g volume ∧ |(∫ z, g z) - ∫ z, h z| ≤ C * ((L^3-1)*U) := by
  have hd : Integrable (fun z => g z - h z) volume :=
    ((w_int L).const_mul C).mono' (hg.sub hi.aestronglyMeasurable) (.of_forall hb)
  have hi' : Integrable g volume := by
    apply (hd.add hi).congr
    exact .of_forall fun x => by simp
  refine ⟨hi',?_⟩
  rw [← integral_sub hi' hi]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono hd.abs ((w_int L).const_mul C) hb).trans_eq
  rw [integral_const_mul,w_total hL]

theorem J_dil {f : X → ℝ} {L R : ℝ} (hL : 1 ≤ L) (hf : MemLp f 2 volume)
    (hi : H f ≠ ⊤) (hs : supp f R) (κ a : ℝ) :
    H (dilation a L f) ≠ ⊤ ∧
    (a^2/L^3)*(J κ f - 3*A f*((L^3-1)*U)/σ) ≤ J κ (dilation a L f) := by
  have hp := zero_lt_one.trans_le hL
  have hm := hf.aestronglyMeasurable
  have hi' := H_int hm hi
  obtain ⟨hn,hn'⟩ := total_err hL hi' (nr_meas hm L) (nr_err hf hL)
  obtain ⟨_,hf'⟩ := total_err hL (fr_int hf hs) (fr_meas hm L) (fr_err hf hL)
  have hdn : Integrable (nr 1 (dilation a L f)) volume := by
    rw [nr_dil hp]
    exact (hn.comp_smul hp.ne').const_mul _
  refine ⟨(H_val hdn).1,?_⟩
  rw [J,J,(H_val hi').2,(H_val hdn).2,nr_dil hp,fr_dil hp,integral_const_mul,
    integral_const_mul,swap_scale hp (nr L f),swap_scale hp (fr L f),A_dil hp]
  have hσ : 0 < σ := by unfold σ; positivity
  have hb : -(∫ z, nr 1 f z)/(2*σ)+(∫ z, fr 1 f z)/σ-3*A f*((L^3-1)*U)/σ ≤
      -(∫ z, nr L f z)/(2*σ)+(∫ z, fr L f z)/σ := by
    field_simp
    linarith only [(abs_le.mp hn').2,(abs_le.mp hf').1]
  convert mul_le_mul_of_nonneg_left (add_le_add_right hb (κ * A f)) (show 0 ≤ a^2/L^3 by positivity) using 1 <;> ring

def pair (f : X → ℝ) (v : X) (e : ℝ) (x : X) := f x + e * f (x+v)
def cross (f : X → ℝ) (v z : X) :=
  if 1 < ‖z‖ then kernel z * (corr f (z+v)+corr f (z-v)) else 0

theorem p_mem {f : X → ℝ} (hf : MemLp f 2 volume) (v : X) (e : ℝ) :
    MemLp (pair f v e) 2 volume :=
  hf.add ((hf.comp_measurePreserving (measurePreserving_add_right volume v)).const_mul e)

theorem p_supp {f : X → ℝ} {R : ℝ} (hs : supp f R) (v : X) (e : ℝ) :
    supp (pair f v e) (R+‖v‖) := by
  filter_upwards [hs,(measurePreserving_add_right volume v).quasiMeasurePreserving.ae hs] with x hx hy
  change R < ‖x+v‖ → f (x+v)=0 at hy
  intro hp
  have ht := norm_sub_le (x+v) v
  rw [add_sub_cancel_right] at ht
  simp [pair,hx (by linarith [norm_nonneg v]),hy (by linarith)]

theorem p_disj {f : X → ℝ} {R : ℝ} (hs : supp f R) {v : X} (hv : 2*R < ‖v‖) :
    ∀ᵐ x ∂volume, f x = 0 ∨ f (x+v) = 0 := by
  filter_upwards [hs,(measurePreserving_add_right volume v).quasiMeasurePreserving.ae hs] with x hx hy
  change R < ‖x+v‖ → f (x+v)=0 at hy
  have ht := norm_sub_le (x+v) x
  rw [add_sub_cancel_left] at ht
  by_cases hh : R < ‖x‖
  · exact Or.inl (hx hh)
  · exact Or.inr (hy (by linarith))

theorem p_corr {f : X → ℝ} (hf : MemLp f 2 volume) (v z : X) (e : ℝ) :
    corr (pair f v e) z = (1+e^2)*corr f z + e*(corr f (z+v)+corr f (z-v)) := by
  let b (z x : X) := f x * f (x+z)
  have hi (z : X) : Integrable (b z) volume :=
    hf.integrable_mul (hf.comp_measurePreserving (measurePreserving_add_right volume z))
  calc
    _ = ∫ x, (b z x + e^2*b z (x+v)) + e*(b (z+v) x + b (z-v) (x+v)) := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      simp only [b,pair]
      rw [show x + v + (z-v) = x+z by abel,show x+(z+v) = x+z+v by abel,
        show x+v+z = x+z+v by abel]
      ring
    _ = _ := by
      have h1 : Integrable (fun x => b z x + e^2*b z (x+v)) volume :=
        (hi z).add (((hi z).comp_add_right v).const_mul _)
      have h2 : Integrable (fun x => b (z+v) x + b (z-v) (x+v)) volume :=
        (hi _).add ((hi _).comp_add_right v)
      rw [integral_add h1 (h2.const_mul e),integral_add (hi z) (((hi z).comp_add_right v).const_mul _),
        integral_const_mul,integral_add_right_eq_self,integral_const_mul,
        integral_add (hi (z+v)) ((hi (z-v)).comp_add_right v),integral_add_right_eq_self]
      unfold b corr
      ring

theorem p_area {f : X → ℝ} (hf : MemLp f 2 volume) {R : ℝ} (hs : supp f R)
    {v : X} (hv : 2*R < ‖v‖) (e : ℝ) : A (pair f v e) = (1+e^2)*A f := by
  have he (g : X → ℝ) : A g = corr g 0 := by simp [A,corr,sq]
  rw [he,he,p_corr hf,zero_add,zero_sub,corr_zero hs hv,corr_zero hs (show 2*R < ‖-v‖ by simpa using hv)]
  ring

theorem p_nr {f : X → ℝ} (hf : MemLp f 2 volume) {R : ℝ} (hs : supp f R)
    {v : X} (hv : 2*R+1 < ‖v‖) (e : ℝ) :
    nr 1 (pair f v e) = fun z => (1+e^2) * nr 1 f z := by
  funext z
  unfold nr
  split
  · next h =>
    have h1 := norm_sub_le (z+v) z
    rw [add_sub_cancel_left] at h1
    have h2 := norm_sub_le (z-v) z
    rw [sub_right_comm,sub_self,zero_sub,norm_neg] at h2
    rw [inc_eq (p_mem hf v e),inc_eq hf,p_area hf hs (by linarith : 2*R < ‖v‖),
      p_corr hf,corr_zero hs (by linarith : 2*R < ‖z+v‖),corr_zero hs (by linarith : 2*R < ‖z-v‖)]
    ring
  · ring

theorem p_fr {f : X → ℝ} (hf : MemLp f 2 volume) (v : X) (e : ℝ) :
    fr 1 (pair f v e) = fun z => (1+e^2)*fr 1 f z + e*cross f v z := by
  funext z; unfold fr cross
  rw [p_corr hf]
  split <;> ring

theorem cross_int {f : X → ℝ} (hf : MemLp f 2 volume) {R : ℝ} (hs : supp f R)
    (v : X) : Integrable (cross f v) volume := by
  apply ((fr_int (p_mem hf v 1) (p_supp hs v 1)).sub ((fr_int hf hs).const_mul 2)).congr
  exact .of_forall fun z => by simp only [Pi.sub_apply,p_fr hf]; ring

theorem p_J {f : X → ℝ} (hf : MemLp f 2 volume) {R : ℝ} (hs : supp f R)
    {v : X} (hv : 2*R+1 < ‖v‖) (hi : H f ≠ ⊤) (κ e : ℝ) :
    H (pair f v e) ≠ ⊤ ∧
    J κ (pair f v e) = (1+e^2)*J κ f + e*(∫ z, cross f v z)/σ := by
  have hn := H_int hf.aestronglyMeasurable hi
  have hn' : Integrable (nr 1 (pair f v e)) volume := by
    rw [p_nr hf hs hv]
    exact hn.const_mul _
  refine ⟨(H_val hn').1,?_⟩
  rw [J,J,(H_val hn').2,(H_val hn).2,p_nr hf hs hv,integral_const_mul,p_fr hf,
    integral_add ((fr_int hf hs).const_mul _) ((cross_int hf hs v).const_mul _),
    integral_const_mul,integral_const_mul,p_area hf hs (by linarith : 2*R < ‖v‖)]
  ring

theorem corr_mass {f : X → ℝ} (hf : MemLp f 2 volume) {R : ℝ} (hs : supp f R)
    (ha : A f = 1) (hn : ∀ᵐ x ∂volume, 0 ≤ f x) :
    0 < ∫ z, corr f z := by
  have hi : Integrable f volume := by
    apply ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall (0:X) R)).integrable_of_ae_notMem_eq_zero
    filter_upwards [hs] with x hx
    exact fun h => hx (not_le.mp (fun h' => h (mem_closedBall_zero_iff.mpr h')))
  have hh : (∫ x, f x) ≠ 0 := by
    intro he
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (f := f) hn hi).mp he
    have h1 : (fun x => f x ^ 2) =ᵐ[volume] fun _ => (0:ℝ) := by
      filter_upwards [h0] with x hx
      simp [hx]
    unfold A at ha
    rw [integral_congr_ae h1,integral_zero] at ha
    exact zero_ne_one ha
  have hp : Integrable (fun z : X × X => f z.1 * f (z.1+z.2)) (volume.prod volume) :=
    (measurePreserving_prod_add volume volume).integrable_comp_of_integrable (hi.mul_prod hi)
  have he := (integral_prod_symm _ hp).symm.trans (integral_prod _ hp)
  change (∫ z, corr f z) = ∫ x, ∫ y, f x * f (x+y) at he
  simp_rw [integral_const_mul, integral_add_left_eq_self] at he
  rw [he,integral_mul_const]
  exact mul_self_pos.mpr hh

theorem cross_pos {f : X → ℝ} (hf : MemLp f 2 volume) {R : ℝ} (hs : supp f R)
    (ha : A f = 1) (hn : ∀ᵐ x ∂volume, 0 ≤ f x) {v : X} (hv : 2*R+1 < ‖v‖) :
    0 < ∫ z, cross f v z := by
  have hc (z : X) : 0 ≤ corr f z := by
    apply integral_nonneg_of_ae
    filter_upwards [hn,(measurePreserving_add_right volume z).quasiMeasurePreserving.ae hn] with x hx hy
    exact mul_nonneg hx hy
  have hp (z : X) : 0 ≤ cross f v z := by
    unfold cross; split
    · exact mul_nonneg (kpos _) (add_nonneg (hc _) (hc _))
    · exact le_rfl
  apply lt_of_le_of_ne (integral_nonneg hp)
  intro he
  have h0 := (integral_eq_zero_iff_of_nonneg (f := cross f v) hp (cross_int hf hs v)).mp he.symm
  have h1 : (fun z => corr f (z+v)) =ᵐ[volume] fun _ => (0:ℝ) := by
    filter_upwards [h0] with z hz
    change cross f v z = 0 at hz
    by_cases h : 1 < ‖z‖
    · rw [cross,ite_eq_left h] at hz
      have hk : 0 < kernel z := by rw [kernel_eq]; have := zero_lt_one.trans h; positivity
      have hh := (mul_eq_zero.mp hz).resolve_left hk.ne'
      linarith [hc (z+v),hc (z-v)]
    · have ht := norm_sub_le (z+v) z
      rw [add_sub_cancel_left] at ht
      exact corr_zero hs (by linarith)
  have ht := integral_add_right_eq_self (μ := volume) (corr f) v
  rw [integral_congr_ae h1,integral_zero] at ht
  exact (corr_mass hf hs ha hn).ne ht

def ent (x : ℝ) := x^2 * Real.log x
def mom (x : ℝ) := (x * Real.log x)^2
def W (x : X) := 1 + Real.log (2+‖x‖)
def valid (f : X → ℝ) := AEMeasurable f volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧
      H f≠⊤ ∧ Integrable (fun x => W x*(f x)^2) volume ∧ A f=1 ∧ Ent f=0 ∧
      Integrable (fun x => mom (f x)) volume

theorem valid.mem {f : X → ℝ} (hf : valid f) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable]
  by_contra h
  have ha := hf.2.2.2.2.1
  unfold A at ha
  rw [integral_undef h] at ha
  exact zero_ne_one ha

theorem scale_ent {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ent (a*x) = a^2 * (ent x + Real.log a * x^2) := by
  by_cases hx : x = 0
  · simp [hx,ent]
  unfold ent; rw [Real.log_mul ha.ne' hx]; ring

theorem scale_mom {a : ℝ} (ha : 0 < a) (x : ℝ) :
    mom (a*x) = a^2 * (mom x + (2*Real.log a)*ent x + (Real.log a)^2*x^2) := by
  by_cases hx : x = 0
  · simp [hx,mom,ent]
  unfold mom ent; rw [Real.log_mul ha.ne' hx]; ring

theorem ent_integral {f : X → ℝ} (hf : valid f) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => ent (a*f x)) volume ∧ (∫ x, ent (a*f x)) = a^2 * Real.log a := by
  have hA := hf.2.2.2.2.1
  have hE := hf.2.2.2.2.2.1
  have hM := hf.2.2.2.2.2.2
  have hm : MemLp (fun x => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.1.mul hf.1.log).aestronglyMeasurable).mpr hM
  have hi : Integrable (fun x => ent (f x)) volume := by
    apply (hf.mem.integrable_mul hm).congr
    exact .of_forall fun x => by simp only [ent,Pi.mul_apply]; ring
  simp_rw [scale_ent ha]
  refine ⟨(hi.add (hf.mem.integrable_sq.const_mul _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hi (hf.mem.integrable_sq.const_mul _),integral_const_mul]
  change a^2*(Ent f + Real.log a * A f) = _
  rw [hA,hE,mul_one,zero_add]

theorem mom_integral {f : X → ℝ} (hf : valid f) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => mom (a*f x)) volume ∧
    (∫ x, mom (a*f x)) = a^2 * (M f + (Real.log a)^2) := by
  have hA := hf.2.2.2.2.1
  have hE := hf.2.2.2.2.2.1
  have hM := hf.2.2.2.2.2.2
  have hi : Integrable (fun x => ent (f x)) volume := by
    simpa using (ent_integral hf zero_lt_one).1
  have hs : Integrable (fun x => mom (f x) + 2*Real.log a * ent (f x)) volume :=
    hM.add (hi.const_mul _)
  simp_rw [scale_mom ha]
  refine ⟨(hs.add (hf.mem.integrable_sq.const_mul _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hs (hf.mem.integrable_sq.const_mul _),integral_add hM (hi.const_mul _),
    integral_const_mul,integral_const_mul]
  change a^2*(M f + 2*Real.log a * Ent f + (Real.log a)^2 * A f) = _
  rw [hA,hE,mul_one,mul_zero,add_zero]

theorem p_value {f : X → ℝ} {R : ℝ} (hs : supp f R) {v : X} (hv : 2*R < ‖v‖)
    {L : ℝ} (hL : 0 < L) {a e : ℝ} (p : ℝ → ℝ) (hp : p 0 = 0)
    (hi : Integrable (fun x => p (a*f x)) volume)
    (hi' : Integrable (fun x => p (a*e*f x)) volume) :
    Integrable (fun x => p (dilation a L (pair f v e) x)) volume ∧
    (∫ x, p (dilation a L (pair f v e) x)) =
      (L^3)⁻¹ * ((∫ x, p (a*f x)) + ∫ x, p (a*e*f x)) := by
  have had : (fun x => p (a*pair f v e x)) =ᵐ[volume]
      fun x => p (a*f x) + p (a*e*f (x+v)) := by
    filter_upwards [p_disj hs hv] with x hx
    rcases hx with hx|hx <;> simp [pair,hx,hp,mul_assoc]
  have i1 := hi'.comp_add_right v
  have ii : Integrable (fun x => p (a*pair f v e x)) volume := (hi.add i1).congr had.symm
  refine ⟨ii.comp_smul hL.ne',?_⟩
  unfold dilation
  rw [swap_scale hL (fun x => p (a*pair f v e x)), integral_congr_ae had, integral_add hi i1,
    integral_add_right_eq_self (fun x => p (a*e*f x))]

theorem p_weight {g : X → ℝ} {R : ℝ} (hs : supp g R) (_hm : AEMeasurable g volume)
    (ha : A g = 1) : Integrable (fun x => W x * g x^2) volume := by
  have hi : Integrable (fun x => g x ^2) volume := by
    by_contra h
    unfold A at ha; rw [integral_undef h] at ha; exact zero_ne_one ha
  have hw : Measurable W := by unfold W; fun_prop
  refine (hi.const_mul (1+Real.log (2+|R|))).mono'
    (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [hs] with x hx
  by_cases hg : R < ‖x‖
  · simp [hx hg]
  have hl := Real.log_le_log (by positivity : 0 < 2+‖x‖)
    (add_le_add_right ((not_lt.mp hg).trans (le_abs_self _)) 2)
  have hp : 0 ≤ W x := add_nonneg zero_le_one (Real.log_nonneg (by linarith [norm_nonneg x]))
  rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (by unfold W; linarith) (sq_nonneg _)

open DotTailScalar (amplitude amplitude_pos cost mass_cancel moment_cancel entropy_cancel)
abbrev scale := DotTailScalar.dilation
noncomputable def trial (f : X → ℝ) (v : X) (e : ℝ) :=
  dilation (amplitude e) (scale e) (pair f v e)

theorem trial_em {f : X → ℝ} (hf : valid f) {R : ℝ} (hs : supp f R) {v : X}
    (hv : 2*R < ‖v‖) {e : ℝ} (he : 0 < e) :
    Ent (trial f v e) = 0 ∧ Integrable (fun x => mom (trial f v e x)) volume ∧
    M (trial f v e) = M f + cost e := by
  have hp := DotTailScalar.dilation_pos e
  have ha := amplitude_pos e
  obtain ⟨e1,v1⟩ := ent_integral hf ha
  obtain ⟨e2,v2⟩ := ent_integral hf (mul_pos ha he)
  obtain ⟨m1,w1⟩ := mom_integral hf ha
  obtain ⟨m2,w2⟩ := mom_integral hf (mul_pos ha he)
  have hE := (p_value hs hv hp ent (by simp [ent]) e1 e2).2
  have hM := p_value hs hv hp mom (by simp [mom]) m1 m2
  refine ⟨?_,hM.1,?_⟩
  · rw [v1,v2,Real.log_mul ha.ne' he.ne'] at hE
    apply hE.trans
    have hz : amplitude e^2*Real.log (amplitude e) + (amplitude e*e)^2 * (Real.log (amplitude e)+Real.log e) = 0 := by
      linarith only [congrArg (fun t : ℝ => amplitude e^2 * t) (entropy_cancel e)]
    rw [hz,mul_zero]
  · have hm := hM.2
    rw [w1,w2,Real.log_mul ha.ne' he.ne',mass_cancel] at hm
    apply hm.trans
    rw [← moment_cancel]
    field_simp
    ring

theorem trial_area {f : X → ℝ} (hf : valid f) {R : ℝ} (hs : supp f R) {v : X}
    (hv : 2*R < ‖v‖) (e : ℝ) : A (trial f v e) = 1 := by
  have ha := amplitude_pos e
  rw [trial,scale,A_dil (DotTailScalar.dilation_pos e),mass_cancel,p_area hf.mem hs hv,hf.2.2.2.2.1]
  field_simp

theorem trial_valid {f : X → ℝ} (hf : valid f) {R : ℝ} (hs : supp f R) {v : X}
    (hv : 2*R < ‖v‖) {e : ℝ} (he : 0 < e) (hH : H (trial f v e) ≠ ⊤) :
    valid (trial f v e) := by
  have hp := DotTailScalar.dilation_pos e
  have ht := (volume : Measure X).quasiMeasurePreserving_smul hp.ne'
  have hm : AEMeasurable (trial f v e) volume :=
    ((p_mem hf.mem v e).aemeasurable.comp_quasiMeasurePreserving ht).const_mul _
  have hn : ∀ᵐ x ∂volume, 0 ≤ pair f v e x := by
    filter_upwards [hf.2.1,(measurePreserving_add_right volume v).quasiMeasurePreserving.ae hf.2.1]
      with x hx hy
    exact add_nonneg hx (mul_nonneg he.le hy)
  have hg : ∀ᵐ x ∂volume, 0 ≤ trial f v e x := by
    filter_upwards [ht.ae hn] with x hx
    exact mul_nonneg (amplitude_pos e).le hx
  have hb : supp (trial f v e) ((R+‖v‖)/scale e) := by
    filter_upwards [ht.ae (p_supp hs v e)] with x hx
    intro hx'
    have hy : R + ‖v‖ < ‖scale e • x‖ := by
      rw [norm_smul,Real.norm_of_nonneg hp.le,mul_comm]
      exact (div_lt_iff₀ hp).mp hx'
    exact mul_eq_zero_of_right _ (hx hy)
  have ha := trial_area hf hs hv e
  have he' := trial_em hf hs hv he
  exact ⟨hm,hg,hH,p_weight hb hm ha,ha,he'.1,he'.2.1⟩

theorem trial_gain {f : X → ℝ} (hf : valid f) {R : ℝ} (hs : supp f R) {v : X}
    (hv : 2*R+1 < ‖v‖) (κ : ℝ) {e : ℝ} (he : 0 < e) (hL : 1 ≤ scale e) :
    valid (trial f v e) ∧
    J κ f + (2*e/(1+e^2))*((∫ z, cross f v z)/(2*σ)) - (3*U/σ)*(scale e^3-1) ≤
      J κ (trial f v e) := by
  obtain ⟨hH,hJ⟩ := p_J hf.mem hs hv hf.2.2.1 κ e
  obtain ⟨hH',hJ'⟩ := J_dil hL (p_mem hf.mem v e) hH (p_supp hs v e) κ (amplitude e)
  have hv' : 2*R < ‖v‖ := by linarith
  refine ⟨trial_valid hf hs hv' he hH', le_trans (le_of_eq ?_) hJ'⟩
  rw [hJ,p_area hf.mem hs hv',hf.2.2.2.2.1,scale,mass_cancel]
  have ha := amplitude_pos e
  have hσ : 0 < σ := by unfold σ; positivity
  field_simp

theorem tail_exclusion (κ t : ℝ) (ht : 0 ≤ t) (f : X → ℝ) (hf : valid f)
    (hm : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2)
    (R : ℝ) (hR : 0 < R) : ¬ supp f R := by
  intro hs
  obtain ⟨v,hv⟩ := exists_norm_eq X (show 0 ≤ 2*R+2 by positivity)
  have hV : 2*R+1 < ‖v‖ := by linarith
  have hσ : 0 < σ := by unfold σ; positivity
  have hU : 0 ≤ U := measureReal_nonneg
  have hc := cross_pos hf.mem hs hf.2.2.2.2.1 hf.2.1 hV
  obtain ⟨e,he,_,hL,hg⟩ := DotTailScalar.gain ((∫ z, cross f v z)/(2*σ)) (3*U/σ) t
    (by positivity) (by positivity) ht
  obtain ⟨ha,hj⟩ := trial_gain hf hs hV κ he hL
  have ht' := hm _ ha
  rw [(trial_em hf hs (by linarith : 2*R < ‖v‖) he).2.2] at ht'
  unfold scale at hj
  linarith only [ht',hj,hg]

theorem center_floor {κ t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf : valid f)
    (hm : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2)
    (hr : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x‖)
    (b : ℝ) (hb : 0 < b) : ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂volume, ‖x‖ ≤ b → d ≤ f x := by
  obtain ⟨g,hg,hfg⟩ := hr
  have hp : 0 < g b := by
    by_contra! h
    apply tail_exclusion κ t ht f hf hm b hb
    filter_upwards [hf.2.1,hfg] with x hx he
    intro hz
    exact le_antisymm (he.le.trans ((hg hb.le (norm_nonneg _) hz.le).trans h)) hx
  refine ⟨g b,hp,?_⟩
  filter_upwards [hfg] with x he using fun hx => (hg (norm_nonneg _) hb.le hx).trans he.ge

end TF082
end

theorem TF082.tail_and_floor : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let σ := 4*Real.pi;
    let ψ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x;
    let κ := -(ψ (3/2)+ψ 1)/2-Real.log 2;
    let W := fun x : X => 1+Real.log (2+‖x‖);
    let H := fun (f : X → ℝ) => ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(3:ℝ))*(∫ x : X, (f (x+z)-f x)^2)) else 0;
    let area := fun (f : X → ℝ) => ∫ x : X, (f x)^2;
    let Ent := fun (f : X → ℝ) => ∫ x : X, (f x)^2*Real.log (f x);
    let M := fun (f : X → ℝ) => ∫ x : X, (f x*Real.log (f x))^2;
    let J := fun (f : X → ℝ) => κ*area f-(H f).toReal/(2*σ) +
      (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(3:ℝ))*(∫ x : X, f x*f (x+z)) else 0)/σ;
    let A := fun (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      H f≠⊤ ∧ MeasureTheory.Integrable (fun x => W x*(f x)^2) MeasureTheory.volume ∧ area f=1 ∧ Ent f=0 ∧
      MeasureTheory.Integrable (fun x => (f x*Real.log (f x))^2) MeasureTheory.volume;
    let F := fun (s : ℝ) (f : X → ℝ) => J f-s*M f/2;
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let G := fun (s : ℝ) (f : X → ℝ) => A f ∧ centered f ∧ (∀ g, A g → F s g ≤ F s f);
    ∀ t : ℝ, 0 < t →
      (∀ f, A f → (∀ g, A g → F t g ≤ F t f) → ∀ b : ℝ, 0 < b → ¬(∀ᵐ x ∂MeasureTheory.volume, b < ‖x‖ → f x=0)) ∧
      (∀ f, G t f → (∀ b : ℝ, 0 < b → ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂MeasureTheory.volume, ‖x‖ ≤ b → d ≤ f x))) := by
  intro X σ ψ κ W H area Ent M J A F centered G t ht
  constructor
  · intro f hf hm
    exact TF082.tail_exclusion κ t ht.le f hf hm
  · intro f hf
    exact TF082.center_floor (κ := κ) (f := f) ht.le hf.1 hf.2.2 hf.2.1

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal Convolution

noncomputable section
namespace TF086transfer

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev μ : Measure (X × X) := (volume : Measure X).prod volume
def near (f g : X → ℝ) (z : X × X) : ℝ :=
  if ‖z.1-z.2‖ < 1 then
    ((f z.1 - f z.2)*(g z.1 - g z.2))/‖z.1-z.2‖^3 else 0
def far (f g : X → ℝ) (z : X × X) : ℝ :=
  if 1 ≤ ‖z.1-z.2‖ then f z.1*g z.2/‖z.1-z.2‖^3 else 0
def radial (f : X → ℝ) : Prop := ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x‖
def Espace (f : X → ℝ) : Prop :=
  MemLp f 2 volume ∧ Integrable (near f f) μ ∧
    Integrable (fun x => (f x)^2 * (1 + Real.log (2 + ‖x‖))) volume

def rk (R r : ℝ) : ℝ :=
  (Icc 1 R).indicator (fun t : ℝ => (t ^ 3)⁻¹) r +
  (Ioi R).indicator (fun t : ℝ => R * (t ^ 4)⁻¹) r

theorem rk_nonneg {R r : ℝ} (hR : 1 ≤ R) (hr : 0 ≤ r) : 0 ≤ rk R r := by
  have h : 0 < R := by linarith
  unfold rk
  apply add_nonneg <;> simp only [indicator] <;> split <;> positivity

theorem rk_math {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun x : X => rk R ‖x‖) volume ∧
    (∫ x : X, rk R ‖x‖) = 3 * volume.real (ball (0 : X) 1) * (Real.log R + 1) := by
  have hp : 0 < R := by linarith
  let a := (Icc 1 R).indicator (fun t : ℝ => t⁻¹)
  let b := (Ioi R).indicator (fun t : ℝ => R * t ^ (-2 : ℝ))
  have ha : Integrable a volume := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_id.inv₀ fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  have hb : Integrable b volume := by
    apply (integrable_indicator_iff measurableSet_Ioi).2
    exact ((integrableOn_Ioi_rpow_iff hp).2 (by norm_num : (-2 : ℝ) < -1)).const_mul _
  have he : (fun r : ℝ => r ^ (Module.finrank ℝ X - 1) • rk R r) = a + b := by
    funext r
    simp only [X, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, rk,
      Pi.add_apply, a, b, mul_add, indicator]
    congr 1
    · split
      · next hr =>
          have h : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
          field_simp
      · simp
    · split
      · next hr =>
          have h := hp.trans (show R < r from hr)
          rw [Real.rpow_neg h.le, Real.rpow_two]
          field_simp
      · simp
  have ea : (∫ r, a r) = Real.log R := by
    unfold a
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR, integral_inv_of_pos zero_lt_one hp, div_one]
  have eb : (∫ r, b r) = 1 := by
    unfold b
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt
      (by norm_num : (-2 : ℝ) < -1) hp]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  have sub : support (a + b) ⊆ Ioi (0 : ℝ) := by
    intro r hr
    change 0 < r
    by_contra! hn
    have h1 : r < 1 := by linarith
    have h2 : r ≤ R := by linarith
    simp [mem_support, a, b, h1.not_ge, h2.not_gt] at hr
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := rk R), he]
    exact (ha.add hb).integrableOn
  · rw [integral_fun_norm_addHaar volume (rk R), he, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun r hr => notMem_support.mp (mt (@sub r) hr)), integral_add' ha hb, ea, eb]
    simp [X, smul_eq_mul, mul_assoc]

def rwgt (x : X) := 2 + ‖x‖
def Rrow (x y : X) := rk ((rwgt x)^2) ‖x - y‖
def Rmain (h : X → ℝ) (z : X × X) := h z.1 ^ 2 * Rrow z.1 z.2

theorem rwgt_ge (x : X) : 1 ≤ rwgt x := by
  unfold rwgt
  linarith [norm_nonneg x]

theorem rkZ (x : X) : 1 ≤ rwgt x ^ 2 := one_le_pow₀ (rwgt_ge x)

theorem rrow_meas : Measurable (fun z : X × X => Rrow z.1 z.2) := by
  simp only [Rrow, rwgt, rk, indicator, mem_Icc, mem_Ioi]
  apply Measurable.add
  · exact Measurable.ite (by measurability) (by fun_prop) measurable_const
  · exact Measurable.ite (by measurability) (by fun_prop) measurable_const

set_option maxHeartbeats 900000 in
theorem rmain_int {h : X → ℝ} (hh : Espace h) : Integrable (Rmain h) μ := by
  have hm : AEStronglyMeasurable (Rmain h) μ :=
    (hh.1.aestronglyMeasurable.comp_fst.pow 2).mul rrow_meas.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro x
    change Integrable (fun y : X => h x ^ 2 * rk (rwgt x ^ 2) ‖x - y‖) volume
    exact ((rk_math (rkZ x)).1.comp_sub_left x).const_mul (h x ^ 2)
  · have he : (fun x : X => ∫ y : X, ‖Rmain h (x,y)‖) =
        fun x => 3 * volume.real (ball (0 : X) 1) *
         (2 * (h x ^ 2 * (1 + Real.log (2 + ‖x‖))) - h x ^ 2) := by
      funext x
      have hn : ∀ y : X, 0 ≤ Rmain h (x,y) :=
        fun y => mul_nonneg (sq_nonneg (h x)) (rk_nonneg (rkZ x) (norm_nonneg (x-y)))
      simp_rw [Real.norm_eq_abs, fun y => abs_of_nonneg (hn y)]
      change (∫ y : X, h x ^ 2 * rk (rwgt x ^ 2) ‖x - y‖) = _
      rw [integral_const_mul, integral_sub_left_eq_self (fun z : X => rk (rwgt x ^ 2) ‖z‖)
        volume x, (rk_math (rkZ x)).2, Real.log_pow]
      norm_num [rwgt]
      ring
    rw [he]
    exact (((hh.2.2.const_mul 2).sub hh.1.integrable_sq).const_mul _)

def rw_inv (x : X) : ℝ := (rwgt x ^ 4)⁻¹

theorem rw_inv_int : Integrable rw_inv volume := by
  have h : Integrable ((closedBall (0 : X) 1).indicator (fun _ : X => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine (h.add (rk_math le_rfl).1).mono' (by unfold rw_inv rwgt; fun_prop) ?_
  filter_upwards with x
  have hg := rwgt_ge x
  have hp : 0 < rwgt x := by linarith
  have hx : ‖x‖ ≤ rwgt x := by unfold rwgt; linarith
  rw [Pi.add_apply, Real.norm_eq_abs, rw_inv, abs_of_nonneg (by positivity)]
  by_cases hr : ‖x‖ ≤ 1
  · rw [indicator_of_mem (show x ∈ closedBall (0 : X) 1 by simpa using hr)]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hg)).trans
      (le_add_of_nonneg_right (rk_nonneg le_rfl (norm_nonneg x)))
  · have ht : 1 < ‖x‖ := lt_of_not_ge hr
    have hx0 : 0 < ‖x‖ := by linarith
    simp [rk, indicator, hr, ht, ht.ne']
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (norm_nonneg x) hx 4) |>.trans_eq (one_div _) |> (one_div _).symm.trans_le

theorem mul_le_add_sq (a b : ℝ) : a * b ≤ a^2 + b^2 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]

theorem far_trick {A r : ℝ} (hA : 1 ≤ A) (hr : A ^ 2 < r) (a b : ℝ) :
    |a * b| / r^3 ≤ a^2 * rk (A^2) r + b^2 * (A^4)⁻¹ := by
  have hp : 0 < A := by linarith
  have hq : A ≤ r := by nlinarith
  have hrp := hp.trans_le hq
  rw [abs_mul, show rk (A^2) r = A^2 * (r^4)⁻¹ by simp [rk, indicator, hr, hr.not_ge]]
  calc
    _ = (A * |a| / r ^ 2) * (|b| / (A * r)) := by field_simp
    _ ≤ (A * |a| / r ^ 2)^2 + (|b| / (A * r))^2 := by
      exact mul_le_add_sq _ _
    _ ≤ _ := by
      rw [div_pow, div_pow, mul_pow, sq_abs, sq_abs, ← pow_mul, mul_pow]
      norm_num
      rw [show A ^ 2 * a ^ 2 / r ^ 4 = a ^ 2 * (A ^ 2 * (r ^ 4)⁻¹) by ring]
      apply add_le_add le_rfl
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      rw [show A ^ 4 = A ^ 2 * A ^ 2 by ring]
      gcongr

def major (h : X → ℝ) (z : X × X) := Rmain h z + h z.1 ^ 2 * rw_inv z.2

theorem major_nn (h : X → ℝ) (z : X × X) : 0 ≤ major h z := by
  exact add_nonneg (mul_nonneg (sq_nonneg (h z.1))
    (rk_nonneg (rkZ z.1) (norm_nonneg (z.1-z.2))))
      (mul_nonneg (sq_nonneg _) (by unfold rw_inv; positivity))

theorem major_int {h : X → ℝ} (hh : Espace h) : Integrable (major h) μ :=
  (rmain_int hh).add (hh.1.integrable_sq.mul_prod rw_inv_int)

theorem far_bound (h k : X → ℝ) (z : X × X) :
    ‖far h k z‖ ≤ major h z + major k z.swap := by
  have h0 := major_nn h z
  have k0 := major_nn k z.swap
  unfold far
  split
  · next hr =>
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      have hx := rk_nonneg (rkZ z.1) (norm_nonneg (z.1-z.2))
      have hy := rk_nonneg (rkZ z.2) (norm_nonneg (z.1-z.2))
      simp only [major, Rmain, Rrow, Prod.fst_swap, Prod.snd_swap, rw_inv,
        norm_sub_rev z.2 z.1]
      by_cases ha : rwgt z.1 ^ 2 < ‖z.1 - z.2‖
      · apply (far_trick (rwgt_ge z.1) ha (h z.1) (k z.2)).trans
        have p := mul_nonneg (sq_nonneg (k z.2)) hy
        have u : 0 ≤ (h z.1)^2 * (rwgt z.2 ^ 4)⁻¹ := by positivity
        linarith only [p, u]
      by_cases hb : rwgt z.2 ^ 2 < ‖z.1 - z.2‖
      · rw [mul_comm (h z.1)]
        apply (far_trick (rwgt_ge z.2) hb (k z.2) (h z.1)).trans
        have p := mul_nonneg (sq_nonneg (h z.1)) hx
        have u : 0 ≤ (k z.2)^2 * (rwgt z.1 ^ 4)⁻¹ := by positivity
        linarith only [p, u]
      have he : ∀ R : ℝ, ¬ R < ‖z.1-z.2‖ → rk R ‖z.1-z.2‖ = (‖z.1-z.2‖ ^ 3)⁻¹ :=
        fun R hR => by simp [rk, indicator, hr, le_of_not_gt hR, hR]
      rw [he _ ha, he _ hb, abs_mul, div_eq_mul_inv]
      have hle : |h z.1| * |k z.2| ≤ (h z.1)^2 + (k z.2)^2 := by
        simpa only [sq_abs] using mul_le_add_sq |h z.1| |k z.2|
      apply (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (‖z.1-z.2‖ ^ 3)⁻¹)).trans
      rw [add_mul]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · simpa only [norm_zero] using add_nonneg h0 k0

theorem far_meas {h k : X → ℝ} (hh : AEStronglyMeasurable h volume)
    (hk : AEStronglyMeasurable k volume) : AEStronglyMeasurable (far h k) μ := by
  have hd : Measurable (fun z : X × X => (‖z.1-z.2‖ ^ 3)⁻¹) := by fun_prop
  unfold far
  simp only [div_eq_mul_inv]
  exact ((hh.comp_fst.mul hk.comp_snd).mul hd.aestronglyMeasurable).indicator
    (s := {z : X × X | 1 ≤ ‖z.1 - z.2‖}) (by measurability)

theorem far_int {h k : X → ℝ} (hh : Espace h) (hk : Espace k) : Integrable (far h k) μ := by
  exact ((major_int hh).add (integrable_swap_iff.mpr (major_int hk))).mono'
    (far_meas hh.1.aestronglyMeasurable hk.1.aestronglyMeasurable)
    (.of_forall (far_bound h k))

theorem near_meas {h k : X → ℝ} (hh : AEStronglyMeasurable h volume)
    (hk : AEStronglyMeasurable k volume) : AEStronglyMeasurable (near h k) μ := by
  have hd : Measurable (fun z : X × X => (‖z.1-z.2‖ ^ 3)⁻¹) := by fun_prop
  unfold near
  simp only [div_eq_mul_inv]
  exact (((hh.comp_fst.sub hh.comp_snd).mul (hk.comp_fst.sub hk.comp_snd)).mul
      hd.aestronglyMeasurable).indicator (s := {z : X × X | ‖z.1 - z.2‖ < 1}) (by measurability)

theorem near_nn (h : X → ℝ) (z : X × X) : 0 ≤ near h h z := by
  unfold near
  split
  · rw [← sq]
    positivity
  · exact le_rfl

abbrev shear := MeasurableEquiv.shearAddRight X
theorem mp : MeasurePreserving (⇑shear) μ μ := measurePreserving_prod_add volume volume

theorem near_point (f : X → ℝ) (x z : X) :
    near f f (shear (x,z)) =
    if 0 < ‖z‖ ∧ ‖z‖ < 1 then TF082.kernel z * (f (x+z)-f x)^2 else 0 := by
  change near f f (x,x+z) = _
  simp only [near,show x - (x+z) = -z by abel,norm_neg]
  by_cases h : z = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  simp only [hn,true_and,TF082.kernel_eq]
  split
  · rw [div_eq_mul_inv]
    ring
  · rfl

theorem near_fiber (f : X → ℝ) (z : X) :
    (∫ x, near f f (shear (x,z))) = TF082.nr 1 f z := by
  simp_rw [near_point]
  by_cases h : 0 < ‖z‖ ∧ ‖z‖ < 1
  · simp only [h,true_and,ite_true,integral_const_mul,TF082.nr,TF082.inc]
  · simp only [h,ite_false,integral_zero,TF082.nr]

theorem near_fiber_int {f : X → ℝ} (hf : MemLp f 2 volume) (z : X) :
    Integrable (fun x => near f f (shear (x,z))) volume := by
  simp_rw [near_point]
  by_cases h : 0 < ‖z‖ ∧ ‖z‖ < 1
  · simp only [h,true_and,ite_true]
    exact ((hf.comp_measurePreserving (measurePreserving_add_right volume z)).sub hf).integrable_sq.const_mul _
  · simp only [h,ite_false]; exact integrable_zero _ _ _

theorem near_iff {f : X → ℝ} (hf : MemLp f 2 volume) :
    Integrable (near f f) μ ↔ Integrable (TF082.nr 1 f) volume := by
  have hm := near_meas hf.aestronglyMeasurable hf.aestronglyMeasurable
  have hm' := hm.comp_quasiMeasurePreserving mp.quasiMeasurePreserving
  rw [← mp.integrable_comp hm, integrable_prod_iff' hm']
  have he : (fun z => ∫ x, ‖(near f f ∘ shear) (x,z)‖) = TF082.nr 1 f := by
    funext z
    simp only [comp_apply,Real.norm_of_nonneg (near_nn _ _),near_fiber]
  rw [he]
  exact and_iff_right (.of_forall (near_fiber_int hf))

theorem H_iff {f : X → ℝ} (hf : MemLp f 2 volume) :
    Integrable (near f f) μ ↔ TF082.H f ≠ ⊤ := by
  rw [near_iff hf]
  exact ⟨fun h => (TF082.H_val h).1,TF082.H_int hf.aestronglyMeasurable⟩

theorem H_eq {f : X → ℝ} (hf : Espace f) :
    (∫ z, near f f z ∂μ) = (TF082.H f).toReal := by
  have hi := mp.integrable_comp_of_integrable hf.2.1
  rw [(TF082.H_val ((near_iff hf.1).mp hf.2.1)).2, ← mp.integral_comp' (near f f)]
  exact (integral_prod_symm _ hi).trans (integral_congr_ae (.of_forall (near_fiber f)))

theorem far_fiber (f : X → ℝ) :
    (fun z => ∫ x, far f f (shear (x,z))) =ᵐ[volume] TF082.fr 1 f := by
  have hs : ∀ᵐ z : X ∂volume, ‖z‖ ≠ 1 := by
    rw [ae_iff]
    have he : {z : X | ¬ ‖z‖ ≠ 1} = sphere (0 : X) 1 := by ext z; simp
    rw [he,Measure.addHaar_sphere]
  filter_upwards [hs] with z hz
  change (∫ x, far f f (x,x+z)) = TF082.fr 1 f z
  have hn (x : X) : ‖x-(x+z)‖ = ‖z‖ := by rw [show x-(x+z) = -z by abel,norm_neg]
  have he : 1 ≤ ‖z‖ ↔ 1 < ‖z‖ := ⟨fun h => lt_of_le_of_ne h hz.symm,fun h => h.le⟩
  simp only [far,hn,he,TF082.fr,TF082.corr,TF082.kernel_eq]
  by_cases h : 1 < ‖z‖
  · simp only [h,ite_true,div_eq_mul_inv,integral_mul_const]; ring
  · simp only [h,ite_false,integral_zero]

theorem far_eq {f : X → ℝ} (hf : Espace f) :
    (∫ z, far f f z ∂μ) = ∫ z, TF082.fr 1 f z := by
  have hi := mp.integrable_comp_of_integrable (far_int hf hf)
  rw [← mp.integral_comp' (far f f)]
  exact (integral_prod_symm _ hi).trans (integral_congr_ae (far_fiber f))

def M (f : X → ℝ) := ∫ x, (f x)^2 * (Real.log (f x))^2
def admissible (f : X → ℝ) := Espace f ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧
    TF082.A f = 1 ∧ TF082.Ent f = 0 ∧ Integrable (fun x => f x^2 * Real.log (f x)^2) volume
def J (κ : ℝ) (f : X → ℝ) :=
  κ * (∫ x, f x*f x) - (∫ z, near f f z ∂μ)/(2*TF082.σ) + (∫ z, far f f z ∂μ)/TF082.σ

theorem adm_iff (f : X → ℝ) : admissible f ↔ TF082.valid f := by
  have hm : (fun x => f x^2 * Real.log (f x)^2) = fun x => TF082.mom (f x) := by
    funext x; exact (mul_pow _ _ _).symm
  have hw : (fun x => f x^2 * (1+Real.log (2+‖x‖))) = fun x => TF082.W x * f x^2 := by
    funext x; exact mul_comm _ _
  constructor
  · rintro ⟨⟨hf,he,hi⟩,hn,ha,hs,hv⟩
    rw [hw] at hi
    rw [hm] at hv
    exact ⟨hf.aemeasurable,hn,(H_iff hf).mp he,hi,ha,hs,hv⟩
  · intro h
    have hf := h.mem
    obtain ⟨_,hn,he,hi,ha,hs,hv⟩ := h
    rw [← hw] at hi
    rw [← hm] at hv
    exact ⟨⟨hf,(H_iff hf).mpr he,hi⟩,hn,ha,hs,hv⟩

theorem J_eq {f : X → ℝ} (hf : Espace f) (κ : ℝ) : J κ f = TF082.J κ f := by
  rw [J,H_eq hf,far_eq hf]
  simp only [TF082.J,TF082.A,sq]

theorem M_eq (f : X → ℝ) : M f = TF082.M f := by
  simp only [TF082.M,M,mul_pow]

theorem transfer_max {κ t : ℝ} {f : X → ℝ} (hf : admissible f)
    (hm : ∀ g, admissible g → J κ g - t*M g/2 ≤ J κ f - t*M f/2) :
    ∀ g, TF082.valid g → TF082.J κ g - t*TF082.M g/2 ≤ TF082.J κ f - t*TF082.M f/2 := by
  intro g hg
  have ha := (adm_iff g).mpr hg
  simpa only [J_eq ha.1,J_eq hf.1,M_eq] using hm g ha

theorem tail {κ t : ℝ} {f : X → ℝ} (ht : 0 ≤ t) (hf : admissible f)
    (hm : ∀ g, admissible g → J κ g - t*M g/2 ≤ J κ f - t*M f/2)
    (b : ℝ) (hb : 0 < b) : ¬ (∀ᵐ x ∂volume, b < ‖x‖ → f x = 0) :=
  TF082.tail_exclusion κ t ht f ((adm_iff f).mp hf) (transfer_max hf hm) b hb

theorem profile_pos {κ t : ℝ} {f : X → ℝ} (ht : 0 ≤ t) (hf : admissible f)
    (hm : ∀ g, admissible g → J κ g - t*M g/2 ≤ J κ f - t*M f/2)
    {fr : ℝ → ℝ} (hr : ∀ᵐ x ∂volume, f x = fr ‖x‖) (hd : AntitoneOn fr (Ioi 0)) :
    ∀ r : ℝ, 0 < r → 0 < fr r := by
  intro r h
  by_contra! he
  apply tail ht hf hm r h
  filter_upwards [hf.2.1,hr] with x hx hfx
  intro hz
  exact le_antisymm (hfx.le.trans ((hd h (h.trans hz) hz.le).trans he)) hx

end TF086transfer
end

theorem TF086transfer.positive_every_radius : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let σ := 4*Real.pi;
    let κ := deriv (fun a : ℝ => Real.Gamma ((3-a)/2) /
      ((2:ℝ)^a * Real.Gamma (3/2) * Real.Gamma (1+a/2))) 0;
    let near := fun (f g : X → ℝ) (z : X × X) =>
      if ‖z.1-z.2‖ < 1 then
        ((f z.1 - f z.2)*(g z.1 - g z.2))/‖z.1-z.2‖^3 else 0;
    let far := fun (f g : X → ℝ) (z : X × X) =>
      if 1 ≤ ‖z.1-z.2‖ then f z.1*g z.2/‖z.1-z.2‖^3 else 0;
    let μ := (MeasureTheory.volume : MeasureTheory.Measure X).prod MeasureTheory.volume;
    let space := fun f : X → ℝ => MeasureTheory.MemLp f 2 MeasureTheory.volume ∧ MeasureTheory.Integrable (near f f) μ ∧
      MeasureTheory.Integrable (fun x => (f x)^2*(1+Real.log (2+‖x‖))) MeasureTheory.volume;
    let J := fun f g : X → ℝ => κ * (∫ x : X, f x*g x) -
      (∫ z, near f g z ∂μ)/(2*σ)+(∫ z, far f g z ∂μ)/σ;
    let B := fun f : X → ℝ => ∫ x : X, (f x)^2;
    let E := fun f : X → ℝ => ∫ x : X, (f x)^2*Real.log (f x);
    let M := fun f : X → ℝ => ∫ x : X, (f x)^2*(Real.log (f x))^2;
    let adm := fun f : X → ℝ => space f ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      B f = 1 ∧ E f = 0 ∧ MeasureTheory.Integrable (fun x => (f x)^2*(Real.log (f x))^2) MeasureTheory.volume;
    ∀ τ : ℝ, 0 < τ →
      let F := fun f : X → ℝ => J f f - τ*M f/2;
      ∀ f : X → ℝ, adm f → (∀ j, adm j → F j ≤ F f) →
      ∀ fr : ℝ → ℝ, (∀ᵐ x ∂MeasureTheory.volume, f x = fr ‖x‖) →
        (AntitoneOn fr (Set.Ioi 0)) →
        ∀ r : ℝ, 0 < r → 0 < fr r) := by
  intro X σ κ near far μ space J B E M adm τ ht F f hf hm fr hr hd
  exact TF086transfer.profile_pos (κ := κ) (f := f) ht.le hf hm hr hd

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

theorem sphere_factor : 3 * volume.real (ball (0:X) 1) = σ := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one,one_pow,one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
  unfold σ; ring

def layer (r R : ℝ) (z : X) :=
  (Icc r R).indicator (fun t : ℝ => (t^3)⁻¹) ‖z‖

theorem layer_int {r R : ℝ} (hr : 0 < r) (hle : r ≤ R) :
    Integrable (layer r R) volume ∧
    (∫ z, layer r R z) = σ * (Real.log R - Real.log r) := by
  have hR := hr.trans_le hle
  let a := (Icc r R).indicator (fun t : ℝ => t⁻¹)
  let b := (Icc r R).indicator (fun t : ℝ => (t^3)⁻¹)
  have ha : Integrable a volume := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_id.inv₀ fun x hx => ne_of_gt (hr.trans_le hx.1)
  have he : (fun t : ℝ => t ^ (Module.finrank ℝ X - 1) • b t) = a := by
    funext t
    simp only [X, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul,b,a,indicator]
    split
    · next ht =>
      have h := hr.trans_le ht.1
      field_simp
    · simp
  have ea : (∫ t, a t) = Real.log R - Real.log r := by
    unfold a
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hr hR,
      Real.log_div hR.ne' hr.ne']
  have sub : support a ⊆ Ioi (0 : ℝ) := by
    intro t ht
    by_contra hn
    have h : ¬ t ∈ Icc r R := fun hx => hn (hr.trans_le hx.1)
    simp [mem_support,a,h] at ht
  change Integrable (fun z : X => b ‖z‖) volume ∧ (∫ z : X, b ‖z‖) = _
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := b),he]
    exact ha.integrableOn
  · rw [integral_fun_norm_addHaar volume b,he,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => notMem_support.mp (mt (@sub t) ht)),ea,← sphere_factor]
    simp [X,smul_eq_mul,mul_assoc]

theorem sphere_ae (r : ℝ) : ∀ᵐ z : X ∂volume, ‖z‖ ≠ r := by
  rw [ae_iff]
  have he : {z : X | ¬ ‖z‖ ≠ r} = sphere (0 : X) r := by ext z; simp
  rw [he,Measure.addHaar_sphere]

def bal (r : ℝ) (f : X → ℝ) (z : X) := fr r f z - nr r f z / 2

theorem bal_layer {f : X → ℝ} (hf : MemLp f 2 volume) {r R : ℝ}
    (hr : 0 < r) (hle : r ≤ R) :
    bal R f =ᵐ[volume] fun z => bal r f z - A f * layer r R z := by
  filter_upwards [sphere_ae r,sphere_ae R] with z hz hz'
  rcases lt_or_gt_of_ne hz with h|h
  · have hi := h.trans_le hle
    simp [bal,fr,nr,layer,h,hi,h.not_ge,hi.not_gt,h.not_gt]
  · rcases lt_or_gt_of_ne hz' with g|g
    · simp only [bal,fr,nr,layer,indicator,mem_Icc,h,g,h.le,g.le,h.not_gt,g.not_gt,
        hr.trans h, true_and,ite_true,ite_false,inc_eq hf,kernel_eq]
      ring
    · simp [bal,fr,nr,layer,h,g,h.not_gt,g.not_gt,g.not_ge]

theorem bal_drift {f : X → ℝ} (hf : MemLp f 2 volume) {r R : ℝ}
    (hr : 0 < r) (hle : r ≤ R) (hi : Integrable (bal r f) volume) :
    (∫ z, bal R f z) = (∫ z, bal r f z) - A f * (σ*(Real.log R-Real.log r)) := by
  obtain ⟨hl,hl'⟩ := layer_int hr hle
  rw [integral_congr_ae (bal_layer hf hr hle),integral_sub hi (hl.const_mul _),integral_const_mul,hl']

theorem fr_all {f : X → ℝ} (he : TF086transfer.Espace f) : Integrable (fr 1 f) volume := by
  have hi := TF086transfer.mp.integrable_comp_of_integrable (TF086transfer.far_int he he)
  exact hi.integral_prod_right.congr (TF086transfer.far_fiber f)

theorem change_radius {f : X → ℝ} (he : TF086transfer.Espace f) {L : ℝ} (hL : 0 < L) :
    Integrable (nr L f) volume ∧ Integrable (fr L f) volume ∧
    (∫ z, bal L f z) = (∫ z, bal 1 f z) - A f * (σ*Real.log L) := by
  have hf := he.1
  have hn := (TF086transfer.near_iff hf).mp he.2.1
  have hg := fr_all he
  have hb : Integrable (bal 1 f) volume := hg.sub (hn.div_const _)
  rcases le_total 1 L with h|h
  · have hn' := (total_err h hn (nr_meas hf.aestronglyMeasurable L) (nr_err hf h)).1
    have hg' := (total_err h hg (fr_meas hf.aestronglyMeasurable L) (fr_err hf h)).1
    exact ⟨hn',hg',by simpa using bal_drift hf zero_lt_one h hb⟩
  · have hn' : Integrable (nr L f) volume := by
      refine hn.mono' (nr_meas hf.aestronglyMeasurable L) (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (nr_nn _ _ _)]
      by_cases hz : 0 < ‖z‖ ∧ ‖z‖ < L
      · rw [nr,nr,ite_eq_left hz,ite_eq_left ⟨hz.1,hz.2.trans_le h⟩]
      · rw [nr,ite_eq_right hz]
        exact nr_nn _ _ _
    have hb' : Integrable (bal L f) volume := by
      refine (hb.add ((layer_int hL h).1.const_mul (A f))).congr ?_
      filter_upwards [bal_layer hf hL h] with z hz
      change bal 1 f z + A f * layer L 1 z = _
      rw [hz]; ring
    have hg' : Integrable (fr L f) volume := by
      refine (hb'.add (hn'.div_const 2)).congr ?_
      exact .of_forall fun z => by simp [bal]
    refine ⟨hn',hg',?_⟩
    have hh := bal_drift hf hL h hb'
    rw [Real.log_one] at hh
    linarith only [hh]
end TF082
end

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

theorem J_bal {f : X → ℝ} (hn : Integrable (nr 1 f) volume)
    (hg : Integrable (fr 1 f) volume) (κ : ℝ) :
    J κ f = κ * A f + (∫ z, bal 1 f z)/σ := by
  unfold J bal
  rw [(H_val hn).2, integral_sub hg (hn.div_const 2), integral_div]
  have hσ : 0 < σ := by unfold σ; positivity
  field_simp
  ring

theorem J_exact {f : X → ℝ} (hf : TF086transfer.Espace f) {L : ℝ}
    (hL : 0 < L) (a κ : ℝ) :
    H (dilation a L f) ≠ ⊤ ∧
    J κ (dilation a L f) = (a^2/L^3) * (J κ f - A f*Real.log L) := by
  obtain ⟨hn,hg,hb⟩ := change_radius hf hL
  have hi : Integrable (nr 1 (dilation a L f)) volume := by
    rw [nr_dil hL]
    exact (hn.comp_smul hL.ne').const_mul _
  have hj : Integrable (fr 1 (dilation a L f)) volume := by
    rw [fr_dil hL]
    exact (hg.comp_smul hL.ne').const_mul _
  have he : bal 1 (dilation a L f) = fun z => a^2 * bal L f (L • z) := by
    funext z; unfold bal
    rw [nr_dil hL,fr_dil hL]
    ring
  refine ⟨(H_val hi).1,?_⟩
  rw [J_bal hi hj,J_bal ((TF086transfer.near_iff hf.1).mp hf.2.1) (fr_all hf),
    he,integral_const_mul,swap_scale hL (bal L f),hb,A_dil hL]
  have hσ : 0 < σ := by unfold σ; positivity
  field_simp
  ring

theorem W_nonneg (x : X) : 0 ≤ W x := by
  exact add_nonneg zero_le_one (Real.log_nonneg (by linarith [norm_nonneg x]))

theorem W_shift {L : ℝ} (hL : 0 < L) (x : X) :
    W x ≤ W (L • x) + Real.log (1+L⁻¹) := by
  unfold W
  rw [add_assoc,← Real.log_mul (by positivity) (by positivity)]
  apply add_le_add_right
  apply Real.log_le_log (by positivity)
  rw [norm_smul, Real.norm_of_nonneg hL.le]
  field_simp
  nlinarith [norm_nonneg x,mul_nonneg hL.le (norm_nonneg x)]

theorem weighted_dil {f : X → ℝ} (hf : TF086transfer.Espace f) {L : ℝ}
    (hL : 0 < L) (a : ℝ) :
    Integrable (fun x => W x * dilation a L f x ^ 2) volume := by
  have hi : Integrable (fun x => f x^2 * W x) volume := hf.2.2
  have hj : Integrable (fun x => f x^2 * W x + Real.log (1+L⁻¹) * f x ^ 2) volume :=
    hi.add (hf.1.integrable_sq.const_mul _)
  have hm : Measurable W := by unfold W; fun_prop
  have hs : AEStronglyMeasurable (fun x => dilation a L f x^2) volume := by
    simp only [dilation,mul_pow]
    exact ((hf.1.integrable_sq.comp_smul hL.ne').const_mul _).aestronglyMeasurable
  refine ((hj.comp_smul hL.ne').const_mul (a^2)).mono' (hm.aestronglyMeasurable.mul hs) ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (mul_nonneg (W_nonneg x) (sq_nonneg _)),dilation,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (W_shift hL x)
    (mul_nonneg (sq_nonneg a) (sq_nonneg (f (L • x))))]

theorem moment_formulas {f : X → ℝ} (hf : MemLp f 2 volume)
    (hm : Integrable (fun x => mom (f x)) volume) {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    Ent (dilation a L f) = a^2/L^3 * (Ent f + Real.log a * A f) ∧
    Integrable (fun x => mom (dilation a L f x)) volume ∧
    M (dilation a L f) =
      a^2/L^3 * (M f + (2*Real.log a)* Ent f + (Real.log a)^2 * A f) := by
  have hmf : MemLp (fun x => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.aemeasurable.mul hf.aemeasurable.log).aestronglyMeasurable).mpr hm
  have hi : Integrable (fun x => ent (f x)) volume := by
    apply (hf.integrable_mul hmf).congr
    exact .of_forall fun x => by simp only [ent,Pi.mul_apply]; ring
  have hh : Integrable (fun x => mom (f x) + (2*Real.log a) * ent (f x)) volume :=
    hm.add (hi.const_mul _)
  have he : (fun x => ent (dilation a L f x)) = fun x =>
      a^2*(ent (f (L • x)) + Real.log a * f (L • x)^2) :=
    funext fun _ => scale_ent ha _
  have hv : (fun x => mom (dilation a L f x)) = fun x =>
      a^2*(mom (f (L • x)) + 2*Real.log a*ent (f (L • x)) + (Real.log a)^2 * f (L • x)^2) :=
    funext fun _ => scale_mom ha _
  change (∫ x, ent (dilation a L f x)) = _ ∧ _ ∧ (∫ x, mom (dilation a L f x)) = _
  rw [he,hv]
  refine ⟨?_,?_,?_⟩
  · rw [integral_const_mul,swap_scale hL (fun x => ent (f x) + Real.log a * f x^2),
      integral_add hi (hf.integrable_sq.const_mul _),integral_const_mul]
    unfold Ent A ent; ring
  · exact (((hh.add (hf.integrable_sq.const_mul ((Real.log a)^2))).comp_smul hL.ne').const_mul _)
  · rw [integral_const_mul,swap_scale hL (fun x =>
        mom (f x)+2*Real.log a*ent (f x)+(Real.log a)^2*f x^2),
      integral_add hh (hf.integrable_sq.const_mul _),integral_add hm (hi.const_mul _),
      integral_const_mul,integral_const_mul]
    unfold M A Ent mom ent; ring
end TF082
end

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

theorem normalize_value (κ t : ℝ) {f : X → ℝ} (hf : TF086transfer.Espace f)
    (hn : ∀ᵐ x ∂volume, 0 ≤ f x) (hm : Integrable (fun x => mom (f x)) volume)
    (hb : 0 < A f) :
    ∃ g : X → ℝ, valid g ∧
    J κ g - t*M g/2 = J κ f / A f - (Real.log (A f) - 2*Ent f / A f)/3 -
      (t/2) * (M f/A f - (Ent f/A f)^2) := by
  let a := Real.exp (-(Ent f / A f))
  let L := Real.exp ((Real.log (A f) - 2*Ent f / A f)/3)
  have ha : 0 < a := Real.exp_pos _
  have hl : 0 < L := Real.exp_pos _
  have ha' : Real.log a = -(Ent f / A f) := Real.log_exp _
  have hl' : Real.log L = (Real.log (A f) - 2*Ent f/A f)/3 := Real.log_exp _
  have he : L^3 = a^2*A f := by
    apply Real.log_injOn_pos (show 0 < L^3 by positivity) (show 0 < a^2*A f by positivity)
    change Real.log (L ^ 3) = Real.log (a^2*A f)
    rw [Real.log_pow, Real.log_mul (pow_pos ha 2).ne' hb.ne',Real.log_pow,ha',hl']
    push_cast
    ring
  have hx : a^2/L^3 = (A f)⁻¹ := by rw [he]; field_simp
  have hmap := (volume : Measure X).quasiMeasurePreserving_smul hl.ne'
  have hmeas : AEMeasurable (dilation a L f) volume :=
    (hf.1.aemeasurable.comp_quasiMeasurePreserving hmap).const_mul a
  have hnon : ∀ᵐ x ∂volume, 0 ≤ dilation a L f x := by
    filter_upwards [hmap.ae hn] with x h using mul_nonneg ha.le h
  obtain ⟨hH,hJ⟩ := J_exact hf hl a κ
  obtain ⟨hE,hi,hM⟩ := moment_formulas hf.1 hm hl ha
  rw [hx,ha'] at hE hM
  rw [hx,hl'] at hJ
  refine ⟨dilation a L f,⟨hmeas,hnon,hH,weighted_dil hf hl a,?_,?_,hi⟩,?_⟩
  · rw [A_dil hl,hx,inv_mul_cancel₀ hb.ne']
  · rw [hE]; field_simp; ring
  · rw [hJ,hM]
    field_simp
    ring
end TF082
end

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF086transfer

theorem near_bound (h k : X → ℝ) (z : X × X) {d : ℝ} (hd : 0 < d) :
    ‖near h k z‖ ≤ d⁻¹ * near h h z + d * near k k z := by
  unfold near
  by_cases hr : ‖z.1-z.2‖ < 1
  · simp only [hr, ite_true, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg
      (pow_nonneg (norm_nonneg _) _), ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    generalize h z.1 - h z.2 = a
    generalize k z.1 - k z.2 = b
    field_simp
    nlinarith [sq_nonneg (|a| - d * |b|), sq_abs a, sq_abs b,
      mul_nonneg (mul_nonneg hd.le (abs_nonneg a)) (abs_nonneg b),
      show (d * |b|)^2 = d^2 * b^2 by rw [mul_pow, sq_abs]]
  · simp [hr]

theorem near_int {h k : X → ℝ} (hm : AEStronglyMeasurable h volume)
    (km : AEStronglyMeasurable k volume) (hh : Integrable (near h h) μ)
    (hk : Integrable (near k k) μ) : Integrable (near h k) μ := by
  refine (hh.add hk).mono' (near_meas hm km) (.of_forall fun z => ?_)
  simpa only [inv_one, one_mul, Pi.add_apply] using near_bound h k z zero_lt_one

theorem expand_int {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {a b c d : Y → ℝ} (ha : Integrable a ν) (hb : Integrable b ν)
    (hc : Integrable c ν) (hd : Integrable d ν) (r : ℝ) {w : Y → ℝ}
    (hw : ∀ y, w y = a y + r * (b y + c y) + r^2 * d y) :
    Integrable w ν ∧
    (∫ y, w y ∂ν) = (∫ y, a y ∂ν) + r*((∫ y, b y ∂ν)+(∫ y, c y ∂ν)) + r^2 * ∫ y, d y ∂ν := by
  have hbc : Integrable (fun y => b y+c y) ν := hb.add hc
  have hab : Integrable (fun y => a y+r*(b y+c y)) ν := ha.add (hbc.const_mul r)
  rw [funext hw]
  refine ⟨hab.add (hd.const_mul _),?_⟩
  rw [integral_add hab (hd.const_mul _),integral_add ha (hbc.const_mul _),
    integral_const_mul,integral_const_mul,integral_add hb hc]

def step (f h : X → ℝ) (r : ℝ) (x : X) := f x + r*h x

theorem expand_near {f h : X → ℝ} (hf : Espace f) (hh : Espace h) (r : ℝ) :
    Integrable (near (step f h r) (step f h r)) μ ∧
    (∫ z, near (step f h r) (step f h r) z ∂μ) =
      (∫ z, near f f z ∂μ) + r*((∫ z, near f h z ∂μ)+(∫ z, near h f z ∂μ)) +
      r^2 * ∫ z, near h h z ∂μ := by
  refine expand_int hf.2.1 (near_int hf.1.aestronglyMeasurable hh.1.aestronglyMeasurable
    hf.2.1 hh.2.1) (near_int hh.1.aestronglyMeasurable hf.1.aestronglyMeasurable hh.2.1 hf.2.1)
    hh.2.1 r ?_
  intro z; unfold near step
  split <;> ring

theorem expand_far {f h : X → ℝ} (hf : Espace f) (hh : Espace h) (r : ℝ) :
    (∫ z, far (step f h r) (step f h r) z ∂μ) =
      (∫ z, far f f z ∂μ) + r*((∫ z, far f h z ∂μ)+(∫ z, far h f z ∂μ)) +
      r^2 * ∫ z, far h h z ∂μ := by
  refine (expand_int (far_int hf hf) (far_int hf hh) (far_int hh hf)
    (far_int hh hh) r (w := far (step f h r) (step f h r)) ?_).2
  intro z; unfold far step
  split <;> ring

theorem expand_area {f h : X → ℝ} (hf : Espace f) (hh : Espace h) (r : ℝ) :
    TF082.A (step f h r) = TF082.A f + r*(2*∫ x, f x*h x) + r^2 * TF082.A h := by
  have hi : Integrable (fun x => f x*h x) volume := hf.1.integrable_mul hh.1
  rw [two_mul]
  refine (expand_int hf.1.integrable_sq hi hi hh.1.integrable_sq r
    (w := fun x => step f h r x ^ 2) ?_).2
  intro x; unfold step; ring

theorem step_space {f h : X → ℝ} (hf : Espace f) (hh : Espace h) (r : ℝ) :
    Espace (step f h r) := by
  have hm : MemLp (step f h r) 2 volume := hf.1.add (hh.1.const_mul r)
  refine ⟨hm,(expand_near hf hh r).1,?_⟩
  have hw : Measurable TF082.W := by unfold TF082.W; fun_prop
  refine ((hf.2.2.const_mul 2).add (hh.2.2.const_mul (2*r^2))).mono'
    (hm.integrable_sq.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  refine .of_forall fun x => ?_
  change ‖step f h r x ^2 * TF082.W x‖ ≤
    2*(f x^2 * TF082.W x) + 2*r^2*(h x^2 * TF082.W x)
  have hp : 0 ≤ TF082.W x := add_nonneg zero_le_one (Real.log_nonneg (by linarith [norm_nonneg x]))
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp),step]
  linarith only [mul_nonneg (sq_nonneg (f x-r*h x)) hp]

theorem variation_J {f h : X → ℝ} (hf : Espace f) (hh : Espace h) (κ : ℝ) :
    ∃ j : ℝ, ∀ r : ℝ, TF082.J κ (step f h r) =
      TF082.J κ f + r*j + r^2*TF082.J κ h := by
  refine ⟨κ*(2*∫ x, f x*h x) - ((∫ z, near f h z ∂μ)+(∫ z, near h f z ∂μ))/(2*TF082.σ)
    + ((∫ z, far f h z ∂μ)+(∫ z, far h f z ∂μ))/TF082.σ, ?_⟩
  intro r
  rw [← J_eq (step_space hf hh r), ← J_eq hf, ← J_eq hh]
  have ha (v : X → ℝ) : (∫ x, v x*v x) = TF082.A v := by simp [TF082.A,sq]
  simp only [J, ha,(expand_near hf hh r).2, expand_area hf hh r, expand_far hf hh r]
  ring

theorem quad_deriv {w : ℝ → ℝ} {a b c : ℝ}
    (hw : ∀ r, w r = a + r*b + r^2*c) :
    HasDerivAt w b 0 := by
  rw [funext hw]
  have hv := (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c)
  simp at hv
  exact hv

theorem step_derivs {f h : X → ℝ} (hf : Espace f) (hh : Espace h) (κ : ℝ) :
    HasDerivAt (fun r => TF082.A (step f h r)) (2*∫ x, f x*h x) 0 ∧
    HasDerivAt (fun r => TF082.J κ (step f h r))
      (2*((TF082.J κ (fun x => f x+h x) - TF082.J κ (fun x => f x-h x))/4)) 0 := by
  refine ⟨quad_deriv (expand_area hf hh),?_⟩
  obtain ⟨j,hj⟩ := variation_J hf hh κ
  have h1 := hj 1
  have h2 := hj (-1)
  rw [show step f h 1 = (fun x => f x+h x) by ext; simp [step]] at h1
  rw [show step f h (-1) = (fun x => f x-h x) by ext; simp [step,sub_eq_add_neg]] at h2
  rw [h1,h2]
  convert quad_deriv hj using 1
  ring
end TF086transfer
end

open MeasureTheory Metric Set Function
noncomputable section
namespace Smooth082

abbrev X := EuclideanSpace ℝ (Fin 3)

def H (h : X → ℝ) : ENNReal := ∫⁻ z : X, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
    ENNReal.ofReal (‖z‖^(-(3:ℝ))*(∫ x : X, (h (x+z)-h x)^2)) else 0

theorem inc_le {h : X → ℝ} {C : NNReal} (hl : LipschitzWith C h)
    (hc : HasCompactSupport h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : X, ‖z‖ < 1 →
    (∫ x : X, (h (x+z) - h x)^2) ≤ A * ‖z‖^2 := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall (0:X)
  let S := closedBall (0:X) (R+1)
  refine ⟨volume.real S * (C:ℝ)^2, by positivity, ?_⟩
  intro z hz
  have hs (x : X) (hx : R < ‖x‖) : h x = 0 := by
    by_contra hne
    have hm : x ∈ tsupport h := subset_closure (show x ∈ support h from hne)
    exact hx.not_ge (mem_closedBall_zero_iff.mp (hR hm))
  have hu : Integrable (S.indicator (fun _ : X => ((C:ℝ)*‖z‖)^2)) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  calc
    _ ≤ ∫ x, S.indicator (fun _ : X => ((C:ℝ)*‖z‖)^2) x := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hu
      filter_upwards with x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        have hi := hl.dist_le_mul (x+z) x
        rw [Real.dist_eq,dist_eq_norm,add_sub_cancel_left] at hi
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      · rw [indicator_of_notMem hx]
        have hx' := not_le.mp (mt mem_closedBall_zero_iff.mpr hx)
        have hxl : R < ‖x+z‖ := by
          have ht := norm_sub_le (x+z) z
          rw [add_sub_cancel_right] at ht
          linarith
        rw [hs (x+z) hxl,hs x (by linarith),sub_zero,zero_pow (by decide : 2 ≠ 0)]
    _ = _ := by
      rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_pow,mul_assoc]

theorem inv_ball_integrable :
    Integrable ((ball (0:X) 1).indicator (fun z => ‖z‖⁻¹)) volume := by
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
    (by simp [X]) (by norm_num [X]) (ae_of_all _ fun z => ?_) ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg_one,one_mul]
  · exact (show Measurable (fun z : X => ‖z‖⁻¹) by fun_prop).aestronglyMeasurable

theorem finite_H {h : X → ℝ} (hd : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    H h ≠ ⊤ := by
  obtain ⟨C,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd one_ne_zero
  obtain ⟨A,hA,hinc⟩ := inc_le hl hc
  let g : X → ℝ := (ball (0:X) 1).indicator (fun z => ‖z‖⁻¹)
  have hg : Integrable (fun z => A * g z) volume := inv_ball_integrable.const_mul A
  have hn : 0 ≤ᵐ[volume] (fun z => A * g z) := by
    filter_upwards with z
    exact mul_nonneg hA (indicator_nonneg (fun z _ => by positivity) _)
  apply ne_of_lt
  calc
    H h ≤ ∫⁻ z, ENNReal.ofReal (A * g z) := by
      refine lintegral_mono fun z => ?_
      split
      · next hz =>
        apply ENNReal.ofReal_le_ofReal
        have hp := hz.1
        have hm : z ∈ ball (0:X) 1 := mem_ball_zero_iff.mpr hz.2
        unfold g
        rw [indicator_of_mem hm]
        exact (mul_le_mul_of_nonneg_left (hinc z hz.2) (by positivity :
          0 ≤ ‖z‖^(-(3:ℝ)))).trans (by
            rw [Real.rpow_neg hp.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
            field_simp
            exact le_rfl)
      · exact bot_le
    _ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg hn]
      exact ENNReal.ofReal_lt_top

theorem smooth_test {h : X → ℝ} (hd : ∀ k : ℕ, ContDiff ℝ k h)
    (hc : HasCompactSupport h) :
    MemLp h 2 volume ∧ H h ≠ ⊤ ∧
    Integrable (fun x => (1+Real.log (2+‖x‖))*(h x)^2) volume ∧
    Integrable (fun x => (h x * Real.log (h x))^2) volume := by
  have hh := (hd 1).continuous
  have hi : HasCompactSupport (fun x => (h x)^2) :=
    hc.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  refine ⟨hh.memLp_of_hasCompactSupport hc,finite_H (hd 1) hc,?_,?_⟩
  · have hw : Continuous (fun x : X => 1+Real.log (2+‖x‖)) := by
      exact continuous_const.add (((continuous_const (y := (2:ℝ))).add continuous_norm).log
        (fun x : X => show (2 : ℝ) + ‖x‖ ≠ 0 by positivity))
    exact (hw.mul (hh.pow 2)).integrable_of_hasCompactSupport hi.mul_left
  · have hf : Continuous (fun x => h x * Real.log (h x)) := Real.continuous_mul_log.comp hh
    have hsq : Continuous (fun x => (h x * Real.log (h x))^2) := hf.pow 2
    exact hsq.integrable_of_hasCompactSupport
      (hc.comp_left (g := fun x : ℝ => (x * Real.log x)^2) (by norm_num))

end Smooth082
end

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082
/-- A common box on the support of a two-sided compact perturbation. -/
theorem moment_box {κ t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf : valid f)
    (hm : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2)
    (hr : ∃ g, AntitoneOn g (Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x‖)
    {h : X → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    ∃ (s : Set ℝ) (a b : ℝ), s ∈ 𝓝 0 ∧ 0 < a ∧
      ∀ᵐ x ∂volume, ∀ r ∈ s, h x ≠ 0 → f x + r * h x ∈ Icc a b := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨d, hd, hl⟩ := center_floor ht hf hm hr (|R|+1) (by positivity)
  obtain ⟨g, hg, he⟩ := hr
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  let δ := (d/2) / (|C| + 1)
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨Ioo (-δ) δ, d/2, g 0 + d/2, Ioo_mem_nhds (neg_neg_of_pos hp) hp,
    by positivity, ?_⟩
  filter_upwards [hl, he] with x hx hxe
  intro r hr' hne
  have h1 : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport h hne))
  have h2 := hx (by linarith [le_abs_self R])
  have h3 : f x ≤ g 0 := hxe.le.trans (hg (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg x)) (norm_nonneg x))
  have h4 : |r * h x| ≤ d/2 := by
    rw [abs_mul]
    have hy : |h x| ≤ |C| + 1 := by
      rw [← Real.norm_eq_abs]
      linarith [hC x, le_abs_self C]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg r)).trans
      ((le_div_iff₀ (by positivity : 0 < |C|+1)).mp (abs_lt.mpr hr').le)
  exact ⟨by linarith [(abs_le.mp h4).1], by linarith [(abs_le.mp h4).2]⟩

private theorem perturb_meas {f h : X → ℝ} (hf : valid f) (hc : Continuous h) (r : ℝ) :
    AEMeasurable (fun x => f x + r * h x) volume :=
  hf.1.add (aemeasurable_const.mul hc.aemeasurable)

private theorem compact_derivative {f h : X → ℝ} {a b : ℝ} {s : Set ℝ}
    (hf : valid f) (hc : Continuous h) (hs : HasCompactSupport h)
    (hs0 : s ∈ 𝓝 0) (ha : 0 < a)
    (hb : ∀ᵐ x ∂volume, ∀ r ∈ s, h x ≠ 0 → f x + r * h x ∈ Icc a b)
    {W G : ℝ → ℝ} (hw : Measurable W) (hg : Measurable G)
    (hgc : ContinuousOn G (Icc a b))
    (hd : ∀ y : ℝ, 0 < y → HasDerivAt W (G y) y)
    (hi : Integrable (fun x => W (f x)) volume) :
    Integrable (fun x => G (f x) * h x) volume ∧
    HasDerivAt (fun r : ℝ => ∫ x, W (f x + r * h x)) (∫ x, G (f x) * h x) 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  let F := fun (r : ℝ) (x : X) => W (f x + r * h x)
  let D := fun (r : ℝ) (x : X) => G (f x + r * h x) * h x
  have hfm (r : ℝ) : AEStronglyMeasurable (F r) volume :=
    (hw.comp_aemeasurable (perturb_meas hf hc r)).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (D 0) volume :=
    ((hg.comp_aemeasurable (perturb_meas hf hc 0)).mul hc.aemeasurable).aestronglyMeasurable
  have hfi : Integrable (F 0) volume := by simpa only [F, zero_mul, add_zero] using hi
  have bound : ∀ᵐ x ∂volume, ∀ r ∈ s, ‖D r x‖ ≤ C * ‖h x‖ := by
    filter_upwards [hb] with x hx
    intro r hr
    unfold D
    rw [norm_mul]
    by_cases hn : h x = 0
    · simp [hn]
    exact mul_le_mul_of_nonneg_right (hC _ (hx r hr hn)) (norm_nonneg _)
  have diff : ∀ᵐ x ∂volume, ∀ r ∈ s, HasDerivAt (fun q => F q x) (D r x) r := by
    filter_upwards [hb] with x hx
    intro r hr
    by_cases hn : h x = 0
    · simpa [F, D, hn] using hasDerivAt_const r (W (f x))
    have h1 : HasDerivAt (fun q : ℝ => f x + q * h x) (h x) r := by
      simpa using ((hasDerivAt_id' r).mul_const (h x)).const_add (f x)
    exact (hd _ (ha.trans_le (hx r hr hn).1)).comp r h1
  have hbi : Integrable (fun x => C * ‖h x‖) volume :=
    (hc.integrable_of_hasCompactSupport hs).norm.const_mul _
  have out := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    hs0 (.of_forall hfm) hfi hdm bound hbi diff
  simpa only [F, D, zero_mul, add_zero] using out

private theorem ent_diff (y : ℝ) (hy : 0 < y) :
    HasDerivAt ent (y * (2 * Real.log y + 1)) y := by
  have hx := ((hasDerivAt_id' y).pow 2).mul (Real.hasDerivAt_log hy.ne')
  unfold ent
  convert hx using 1
  norm_num
  field_simp

private theorem mom_diff (y : ℝ) (hy : 0 < y) :
    HasDerivAt mom (2 * y * ((Real.log y)^2 + Real.log y)) y := by
  have hx := ((hasDerivAt_id' y).mul (Real.hasDerivAt_log hy.ne')).pow 2
  unfold mom
  convert hx using 1
  norm_num
  field_simp

private theorem small_perturbation {f h : X → ℝ} {a b : ℝ} {s : Set ℝ}
    (hf : valid f) (hc : Continuous h) (hs : HasCompactSupport h)
    (hs0 : s ∈ 𝓝 0) (ha : 0 < a)
    (hb : ∀ᵐ x ∂volume, ∀ r ∈ s, h x ≠ 0 → f x + r * h x ∈ Icc a b) :
    ∀ᶠ r : ℝ in 𝓝 0, (∀ᵐ x ∂volume, 0 ≤ f x + r * h x) ∧
      Integrable (fun x => mom (f x + r * h x)) volume := by
  have hm : Measurable mom := by unfold mom; fun_prop
  have hm' : ContinuousOn mom (Icc a b) := by
    unfold mom
    have hl : ContinuousOn Real.log (Icc a b) :=
      continuousOn_id.log (fun y hy => (ha.trans_le hy.1).ne')
    exact (continuousOn_id.mul hl).pow 2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hm'
  have hi : Integrable ((tsupport h).indicator (fun _ : X => |C|)) volume :=
    (integrable_indicator_iff (isClosed_tsupport h).measurableSet).mpr
      (integrableOn_const hs.isCompact.measure_lt_top.ne)
  filter_upwards [hs0] with r hr
  constructor
  · filter_upwards [hb, hf.2.1] with x hx hn
    by_cases hz : h x = 0
    · simpa [hz] using hn
    exact ha.le.trans (hx r hr hz).1
  · refine (hf.2.2.2.2.2.2.norm.add hi).mono'
      (hm.comp_aemeasurable (perturb_meas hf hc r)).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Pi.add_apply]
    by_cases hz : h x = 0
    · rw [hz, mul_zero, add_zero]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => abs_nonneg _) _)
    rw [indicator_of_mem (subset_tsupport h hz)]
    exact (hC _ (hx r hr hz)).trans ((le_abs_self C).trans
      (le_add_of_nonneg_left (norm_nonneg _)))

/-- Area/entropy/variance first-variation data and the local admissibility inputs
for a centred maximizer and a continuous compactly supported perturbation. -/
theorem moment_variations {κ t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf : valid f)
    (hm : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2)
    (hr : ∃ g, AntitoneOn g (Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x‖)
    {h : X → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Integrable (fun x => f x * h x) volume ∧
    Integrable (fun x => f x * h x * Real.log (f x)) volume ∧
    Integrable (fun x => f x * h x * (Real.log (f x))^2) volume ∧
    HasDerivAt (fun r => Ent (fun x => f x + r * h x))
      (∫ x, f x * h x * (2 * Real.log (f x) + 1)) 0 ∧
    HasDerivAt (fun r => M (fun x => f x + r * h x))
      (2 * ∫ x, f x * h x * ((Real.log (f x))^2 + Real.log (f x))) 0 ∧
    (∀ᶠ r : ℝ in 𝓝 0, (∀ᵐ x ∂volume, 0 ≤ f x + r * h x) ∧
      Integrable (fun x => mom (f x + r * h x)) volume) := by
  obtain ⟨s, a, b, hs0, ha, hb⟩ := moment_box ht hf hm hr hc hs
  have hl : ContinuousOn Real.log (Icc a b) :=
    continuousOn_id.log (fun y hy => (ha.trans_le hy.1).ne')
  have he : Integrable (fun x => ent (f x)) volume := by
    simpa using (ent_integral hf zero_lt_one).1
  have hec : ContinuousOn (fun y => y * (2 * Real.log y + 1)) (Icc a b) :=
    continuousOn_id.mul ((continuousOn_const.mul hl).add continuousOn_const)
  have hmc : ContinuousOn (fun y => 2 * y * ((Real.log y)^2 + Real.log y)) (Icc a b) :=
    (continuousOn_const.mul continuousOn_id).mul ((hl.pow 2).add hl)
  obtain ⟨_, he'⟩ := compact_derivative hf hc hs hs0 ha hb
    (W := ent) (by unfold ent; fun_prop) (G := fun y => y * (2 * Real.log y + 1))
    (by fun_prop) hec ent_diff he
  obtain ⟨hmi, hm'⟩ := compact_derivative hf hc hs hs0 ha hb
    (W := mom) (by unfold mom; fun_prop) (G := fun y => 2 * y * ((Real.log y)^2 + Real.log y))
    (by fun_prop) hmc mom_diff hf.2.2.2.2.2.2
  have hh : MemLp h 2 volume := hc.memLp_of_hasCompactSupport hs
  have hfl : MemLp (fun x => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.1.mul hf.1.log).aestronglyMeasurable).mpr hf.2.2.2.2.2.2
  have hg1 : Integrable (fun x => f x * h x * Real.log (f x)) volume := by
    exact (hfl.integrable_mul hh).congr (.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  refine ⟨hf.mem.integrable_mul hh, hg1, ?_, ?_, ?_, small_perturbation hf hc hs hs0 ha hb⟩
  · exact ((hmi.const_mul (1/2)).sub hg1).congr
      (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  · convert he' using 1
    · rfl
    · apply integral_congr_ae
      filter_upwards with x
      ring
  · rw [← integral_const_mul]
    convert hm' using 1
    · rfl
    · apply integral_congr_ae
      filter_upwards with x
      ring
end TF082
end

namespace TF082ScalarEuler

noncomputable def normalized (t : ℝ) (B E J M : ℝ → ℝ) (r : ℝ) : ℝ :=
  J r / B r - (Real.log (B r) - 2 * E r / B r) / 3 -
    (t/2) * (M r / B r - (E r / B r)^2)

/-- Differentiate the exact mass- and entropy-restored penalized energy. -/
theorem normalized_deriv {t b e j m : ℝ} {B E J M : ℝ → ℝ}
    (hB0 : B 0 = 1) (hE0 : E 0 = 0)
    (hB : HasDerivAt B b 0) (hE : HasDerivAt E e 0)
    (hJ : HasDerivAt J j 0) (hM : HasDerivAt M m 0) :
    HasDerivAt (normalized t B E J M)
      (j - (J 0 - t * M 0 / 2 + 1/3) * b + (2/3)*e - t*m/2) 0 := by
  have hB' : B 0 ≠ 0 := by simp [hB0]
  have h := ((hJ.div hB hB').sub (((hB.log hB').sub
      ((hE.const_mul 2).div hB hB')).div_const 3)).sub
      (((hM.div hB hB').sub ((hE.div hB hB').pow 2)).const_mul (t/2))
  convert h using 1
  · rfl
  · simp only [hB0, hE0, Pi.div_apply]
    ring

theorem stationary {t b e j m : ℝ} {B E J M : ℝ → ℝ}
    (hB0 : B 0 = 1) (hE0 : E 0 = 0)
    (hB : HasDerivAt B b 0) (hE : HasDerivAt E e 0)
    (hJ : HasDerivAt J j 0) (hM : HasDerivAt M m 0)
    (hmax : IsLocalMax (normalized t B E J M) 0) :
    j = (J 0 - t * M 0 / 2 + 1/3) * b - (2/3)*e + (t/2)*m := by
  have heq := hmax.hasDerivAt_eq_zero (normalized_deriv (t := t) hB0 hE0 hB hE hJ hM)
  linarith only [heq]

/-- The first variation written in terms of the three moment pairings.
The constant contributed by the logarithmic dilation cancels against the
constant part of the entropy derivative. -/
theorem euler {t g0 g1 g2 gJ : ℝ} {B E J M : ℝ → ℝ}
    (hB0 : B 0 = 1) (hE0 : E 0 = 0)
    (hB : HasDerivAt B (2*g0) 0) (hE : HasDerivAt E (2*g1+g0) 0)
    (hJ : HasDerivAt J (2*gJ) 0) (hM : HasDerivAt M (2*g2) 0)
    (hmax : IsLocalMax (normalized t B E J M) 0) :
    gJ = (J 0 - t * M 0/2)*g0 - (2/3)*g1 + t/2*g2 := by
  have h := stationary hB0 hE0 hB hE hJ hM hmax
  linarith only [h]

end TF082ScalarEuler

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF082

open TF086transfer (step Espace)
theorem smooth_space {h : X → ℝ} (hd : ∀ k : ℕ, ContDiff ℝ k h) (hc : HasCompactSupport h) :
    Espace h := by
  obtain ⟨hh,hi,hw,_⟩ := Smooth082.smooth_test hd hc
  refine ⟨hh,(TF086transfer.H_iff hh).mpr hi,?_⟩
  apply hw.congr
  exact .of_forall fun x => mul_comm _ _

theorem euler_moment (f h : X → ℝ) (a t : ℝ)
    (hi : Integrable (fun x => f x*h x) volume)
    (hj : Integrable (fun x => f x*h x*Real.log (f x)) volume)
    (hk : Integrable (fun x => f x*h x*Real.log (f x)^2) volume) :
    a*(∫ x, f x*h x) - (2/3)*(∫ x, f x*h x*Real.log (f x)) +
      t/2*(∫ x, f x*h x*(Real.log (f x)^2 + Real.log (f x))) =
    ∫ x, f x*h x*(a-(2/3)*Real.log (f x)+t/2*(Real.log (f x)^2+Real.log (f x))) := by
  have hv : Integrable (fun x => f x*h x*(Real.log (f x)^2+Real.log (f x))) volume := by
    simp_rw [mul_add]; exact hk.add hj
  have hd : Integrable (fun x => a*(f x*h x) - (2/3)*(f x*h x*Real.log (f x))) volume :=
    (hi.const_mul _).sub (hj.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul (2/3:ℝ),
    ← integral_sub (hi.const_mul a) (hj.const_mul (2/3)),← integral_const_mul,
    ← integral_add hd (hv.const_mul _)]
  apply integral_congr_ae
  exact .of_forall fun x => by ring

theorem stationary_formula {κ t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf : valid f)
    (hm : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2)
    (hr : ∃ g, AntitoneOn g (Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x‖)
    {h : X → ℝ} (hd : ∀ k : ℕ, ContDiff ℝ k h) (hc : HasCompactSupport h) :
    (J κ (fun x => f x+h x)-J κ (fun x => f x-h x))/4 =
    ∫ x, f x*h x*((J κ f-t*M f/2)-(2/3)*Real.log (f x)+
      t/2*(Real.log (f x)^2 + Real.log (f x))) := by
  have he := ((TF086transfer.adm_iff f).mpr hf).1
  have hh := smooth_space hd hc
  obtain ⟨hb,hj⟩ := TF086transfer.step_derivs he hh κ
  obtain ⟨hi,hl,hq,hE,hM,hv⟩ := moment_variations ht hf hm hr (hd 1).continuous hc
  have hz : step f h 0 = f := by ext; simp [step]
  have hA : A (step f h 0) = 1 := by rw [hz]; exact hf.2.2.2.2.1
  have hE0 : Ent (step f h 0) = 0 := by rw [hz]; exact hf.2.2.2.2.2.1
  have hx : (∫ x, f x * h x * (2*Real.log (f x)+1)) =
      2*(∫ x, f x*h x*Real.log (f x)) + ∫ x, f x*h x := by
    rw [← integral_const_mul, ← integral_add (hl.const_mul 2) hi]
    apply integral_congr_ae
    exact .of_forall fun _ => by ring
  rw [hx] at hE
  have hmax : IsLocalMax (TF082ScalarEuler.normalized t (fun r => A (step f h r))
      (fun r => Ent (step f h r)) (fun r => J κ (step f h r)) (fun r => M (step f h r))) 0 := by
    have hp := hb.continuousAt.eventually (lt_mem_nhds (show 0 < A (step f h 0) by rw [hA]; norm_num))
    filter_upwards [hv,hp] with r hvr hpr
    obtain ⟨g,hg,heq⟩ := normalize_value κ t (TF086transfer.step_space he hh r) hvr.1 hvr.2 hpr
    unfold TF082ScalarEuler.normalized
    rw [← heq]
    simp only [hA,hE0,Real.log_one,div_one,mul_zero,zero_div,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    rw [hz]
    linarith only [hm g hg]
  have hu := TF082ScalarEuler.euler (B := fun r => A (step f h r))
    (E := fun r => Ent (step f h r)) (J := fun r => J κ (step f h r))
    (M := fun r => M (step f h r)) hA hE0 hb hE hj hM hmax
  rw [hz] at hu
  exact hu.trans (euler_moment f h _ _ hi hl hq)

theorem supremum {κ t : ℝ} {f : X → ℝ} (hf : valid f)
    (hm : ∀ g, valid g → J κ g - t*M g/2 ≤ J κ f - t*M f/2) :
    sSup {a : ℝ | ∃ g, valid g ∧ a=J κ g - t*M g/2} = J κ f - t*M f/2 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨f,hf,rfl⟩,?_⟩
  rintro a ⟨g,hg,rfl⟩
  exact hm g hg
end TF082
end

theorem TF082.tail_floor_euler : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let σ := 4*Real.pi;
    let ψ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x;
    let κ := -(ψ (3/2)+ψ 1)/2-Real.log 2;
    let W := fun x : X => 1+Real.log (2+‖x‖);
    let H := fun (f : X → ℝ) => ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(3:ℝ))*(∫ x : X, (f (x+z)-f x)^2)) else 0;
    let area := fun (f : X → ℝ) => ∫ x : X, (f x)^2;
    let Ent := fun (f : X → ℝ) => ∫ x : X, (f x)^2*Real.log (f x);
    let M := fun (f : X → ℝ) => ∫ x : X, (f x*Real.log (f x))^2;
    let J := fun (f : X → ℝ) => κ*area f-(H f).toReal/(2*σ) +
      (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(3:ℝ))*(∫ x : X, f x*f (x+z)) else 0)/σ;
    let A := fun (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      H f≠⊤ ∧ MeasureTheory.Integrable (fun x => W x*(f x)^2) MeasureTheory.volume ∧ area f=1 ∧ Ent f=0 ∧
      MeasureTheory.Integrable (fun x => (f x*Real.log (f x))^2) MeasureTheory.volume;
    let F := fun (s : ℝ) (f : X → ℝ) => J f-s*M f/2;
    let S := fun (s : ℝ) => sSup {a : ℝ | ∃ f, A f ∧ a=F s f};
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let G := fun (s : ℝ) (f : X → ℝ) => A f ∧ centered f ∧ (∀ g, A g → F s g ≤ F s f);
    ∀ t : ℝ, 0 < t →
      (∀ f, A f → (∀ g, A g → F t g ≤ F t f) → ∀ b : ℝ, 0 < b → ¬(∀ᵐ x ∂MeasureTheory.volume, b < ‖x‖ → f x=0)) ∧
      (∀ f, G t f → (∀ b : ℝ, 0 < b → ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂MeasureTheory.volume, ‖x‖ ≤ b → d ≤ f x) ∧
        ∀ h : X → ℝ, (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h →
          (J (fun x => f x+h x)-J (fun x => f x-h x))/4 =
          ∫ x : X, f x*h x*(S t-(2/3)*Real.log (f x)+t/2*((Real.log (f x))^2+Real.log (f x))))) := by
  intro X σ ψ κ W H area Ent M J A F S centered G t ht
  constructor
  · intro f hf hm
    exact TF082.tail_exclusion κ t ht.le f hf hm
  · intro f hf
    refine ⟨TF082.center_floor (κ := κ) (f := f) ht.le hf.1 hf.2.2 hf.2.1,?_⟩
    intro h hd hc
    have hs : S t = TF082.J κ f - t*TF082.M f/2 :=
      TF082.supremum (κ := κ) (t := t) (f := f) hf.1 hf.2.2
    rw [hs]
    exact TF082.stationary_formula (κ := κ) (f := f) (h := h) ht.le hf.1 hf.2.2 hf.2.1 hd hc
end

end Tf086LocalProof
