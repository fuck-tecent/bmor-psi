import Mathlib

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace Tf093E

abbrev X := EuclideanSpace ℝ (Fin 3)
def dilation (a L : ℝ) (f : X → ℝ) (x : X) := a * f (L • x)
def kernel (z : X) : ℝ := ‖z‖ ^ (-(3 : ℝ))
def A (f : X → ℝ) := ∫ x, f x ^ 2
def Ent (f : X → ℝ) := ∫ x, f x ^ 2 * Real.log (f x)
def M (f : X → ℝ) := ∫ x, (f x * Real.log (f x)) ^ 2
def inc (f : X → ℝ) (z : X) := ∫ x, (f (x + z) - f x) ^ 2
def corr (f : X → ℝ) (z : X) := ∫ x, f x * f (x + z)
def nr (r : ℝ) (f : X → ℝ) (z : X) := if 0 < ‖z‖ ∧ ‖z‖ < r then kernel z * inc f z else 0
def fr (r : ℝ) (f : X → ℝ) (z : X) := if r < ‖z‖ then kernel z * corr f z else 0
def H (f : X → ℝ) := ∫⁻ z : X, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
    ENNReal.ofReal (‖z‖ ^ (-(3 : ℝ)) * (∫ x : X, (f (x + z) - f x) ^ 2)) else 0
def σ : ℝ := 4 * Real.pi
def J (κ : ℝ) (f : X → ℝ) := κ * A f - (H f).toReal / (2 * σ) + (∫ z, fr 1 f z) / σ
def shell (L : ℝ) : Set X := closedBall (0 : X) L \ ball 0 1
def U := volume.real (ball (0 : X) 1)
def w (L : ℝ) (z : X) := (shell L).indicator (fun _ => (1 : ℝ)) z

theorem swap_scale {L : ℝ} (hL : 0 < L) (f : X → ℝ) :
    (∫ x : X, f (L • x)) = (L ^ 3)⁻¹ * ∫ x, f x := by
  simpa only [X, finrank_euclideanSpace_fin, smul_eq_mul] using
    (volume : Measure X).integral_comp_smul_of_nonneg f L (hR := hL.le)

theorem A_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) :
    A (dilation a L f) = (a ^ 2 / L ^ 3) * A f := by
  unfold A dilation
  simp_rw [mul_pow]
  rw [integral_const_mul, swap_scale hL (fun x => f x ^ 2)]
  ring

theorem inc_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) (z : X) :
    inc (dilation a L f) z = (a ^ 2 / L ^ 3) * inc f (L • z) := by
  unfold inc dilation
  simp_rw [smul_add, ← mul_sub, mul_pow]
  rw [integral_const_mul, swap_scale hL (fun x => (f (x + L • z) - f x) ^ 2)]
  ring

theorem corr_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) (z : X) :
    corr (dilation a L f) z = (a ^ 2 / L ^ 3) * corr f (L • z) := by
  unfold corr dilation
  simp_rw [smul_add, mul_mul_mul_comm a _ a]
  rw [integral_const_mul, swap_scale hL (fun x => f x * f (x + L • z))]
  ring

theorem kernel_eq (z : X) : kernel z = (‖z‖ ^ 3)⁻¹ := by
  rw [kernel, Real.rpow_neg (norm_nonneg _)]
  norm_cast

theorem kernel_dil {L : ℝ} (hL : 0 < L) (z : X) :
    kernel (L • z) = (L ^ 3)⁻¹ * kernel z := by
  rw [kernel_eq, kernel_eq, norm_smul, Real.norm_of_nonneg hL.le, mul_pow, mul_inv]

theorem nr_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) :
    nr 1 (dilation a L f) = fun z => a ^ 2 * nr L f (L • z) := by
  funext z
  have h1 : ‖L • z‖ < L ↔ ‖z‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, mul_lt_iff_lt_one_right hL]
  have h2 : 0 < ‖L • z‖ ↔ 0 < ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, mul_pos_iff_of_pos_left hL]
  simp only [nr, inc_dil hL, kernel_dil hL, h1, h2]
  split <;> ring

theorem fr_dil {L : ℝ} (hL : 0 < L) (a : ℝ) (f : X → ℝ) :
    fr 1 (dilation a L f) = fun z => a ^ 2 * fr L f (L • z) := by
  funext z
  have h1 : L < ‖L • z‖ ↔ 1 < ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, lt_mul_iff_one_lt_right hL]
  simp only [fr, corr_dil hL, kernel_dil hL, h1]
  split <;> ring

theorem nr_meas {f : X → ℝ} (hm : AEStronglyMeasurable f volume) (r : ℝ) :
    AEStronglyMeasurable (nr r f) volume := by
  have ha : AEStronglyMeasurable (fun z : X × X => f (z.1 + z.2)) (volume.prod volume) :=
    hm.comp_snd.comp_quasiMeasurePreserving
      (measurePreserving_prod_add volume volume).quasiMeasurePreserving
  have hb : AEStronglyMeasurable (inc f) volume := by
    unfold inc; simp_rw [add_comm]
    simp only [sq]
    exact ((ha.sub hm.comp_snd).mul (ha.sub hm.comp_snd)).integral_prod_right'
  have hk : Measurable kernel := by unfold kernel; fun_prop
  refine ((hk.aestronglyMeasurable.mul hb).indicator
    (s := {z : X | 0 < ‖z‖ ∧ ‖z‖ < r}) (by measurability)).congr (.of_forall fun z => ?_)
  simp [nr, indicator]

theorem fr_meas {f : X → ℝ} (hm : AEStronglyMeasurable f volume) (r : ℝ) :
    AEStronglyMeasurable (fr r f) volume := by
  have ha : AEStronglyMeasurable (fun z : X × X => f (z.1 + z.2)) (volume.prod volume) :=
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
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (integral_nonneg (nr_nn _ _))⟩

theorem kpos (z : X) : 0 ≤ kernel z := by rw [kernel_eq]; positivity

theorem kle (z : X) (hz : 1 ≤ ‖z‖) : kernel z ≤ 1 := by
  rw [kernel_eq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)

theorem corr_le {f : X → ℝ} (hf : MemLp f 2 volume) (z : X) : |corr f z| ≤ A f := by
  have hz : MemLp (fun x => f (x + z)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume z)
  have hi : Integrable (fun x => f x * f (x + z)) volume := hf.integrable_mul hz
  apply (abs_integral_le_integral_abs).trans
  have hd := hf.integrable_sq
  have he := hd.comp_add_right z
  have hab : Integrable (fun x => f x ^ 2 + f (x + z) ^ 2) volume := hd.add he
  apply (integral_mono hi.abs (hab.div_const 2) ?_).trans_eq
  · change (∫ x, (f x ^ 2 + f (x + z) ^ 2) / 2) = A f
    rw [integral_div, integral_add hd he, integral_add_right_eq_self (fun x => f x ^ 2)]
    unfold A; ring
  · intro x
    change |f x * f (x + z)| ≤ (f x ^ 2 + f (x + z) ^ 2) / 2
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (f x + f (x + z)), sq_nonneg (f x - f (x + z))]

theorem inc_eq {f : X → ℝ} (hf : MemLp f 2 volume) (z : X) :
    inc f z = 2 * A f - 2 * corr f z := by
  have hz : MemLp (fun x => f (x + z)) 2 volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume z)
  have hi : Integrable (fun x => f x * f (x + z)) volume := hf.integrable_mul hz
  have hd := hf.integrable_sq
  have he := hd.comp_add_right z
  have hab : Integrable (fun x => f x ^ 2 + f (x + z) ^ 2) volume := hd.add he
  calc
    _ = ∫ x, (f x ^ 2 + f (x + z) ^ 2) - 2 * (f x * f (x + z)) := by
      apply integral_congr_ae
      exact .of_forall (fun x => by ring)
    _ = _ := by
      rw [integral_sub hab (hi.const_mul _), integral_add hd he,
        integral_add_right_eq_self (fun x => f x ^ 2), integral_const_mul]
      unfold A corr; ring

theorem w_int (L : ℝ) : Integrable (w L) volume := by
  apply (integrable_indicator_iff (measurableSet_closedBall.diff measurableSet_ball)).mpr
  refine integrableOn_const ?_
  exact (measure_mono (sdiff_subset : shell L ⊆ closedBall (0 : X) L)).trans_lt
    measure_closedBall_lt_top |>.ne

theorem w_total {L : ℝ} (hL : 1 ≤ L) : (∫ z, w L z) = (L ^ 3 - 1) * U := by
  unfold w shell U
  rw [integral_indicator (measurableSet_closedBall.diff measurableSet_ball), setIntegral_const,
      measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hL))
        measurableSet_ball measure_closedBall_lt_top.ne,
      Measure.addHaar_real_closedBall _ _ (zero_le_one.trans hL)]
  simp [X, sub_mul]

theorem nr_err {f : X → ℝ} (hf : MemLp f 2 volume) {L : ℝ} (hL : 1 ≤ L) (z : X) :
    |nr L f z - nr 1 f z| ≤ (4 * A f) * w L z := by
  have ha : 0 ≤ A f := integral_nonneg fun x => sq_nonneg _
  have hw : 0 ≤ w L z := by unfold w; simp only [indicator]; split <;> norm_num
  by_cases h1 : ‖z‖ < 1
  · simp only [nr, h1, h1.trans_le hL, sub_self, abs_zero]
    positivity
  by_cases h2 : ‖z‖ < L
  · have hs : z ∈ shell L :=
      ⟨mem_closedBall_zero_iff.mpr h2.le, fun h => h1 (mem_ball_zero_iff.mp h)⟩
    have hi : 0 ≤ inc f z := integral_nonneg fun _ => sq_nonneg _
    have he : inc f z ≤ 4 * A f := by
      rw [inc_eq hf]; linarith [(abs_le.mp (corr_le hf z)).1]
    rw [w, indicator_of_mem hs, mul_one,
      nr, ite_eq_left ⟨zero_lt_one.trans_le (not_lt.mp h1), h2⟩,
      nr, ite_eq_right (fun h => h1 h.2), sub_zero, abs_of_nonneg (mul_nonneg (kpos z) hi)]
    exact (mul_le_of_le_one_left hi (kle z (not_lt.mp h1))).trans he
  · simp only [nr, h1, h2, and_false, ite_false, sub_self, abs_zero]
    positivity

theorem fr_err {f : X → ℝ} (hf : MemLp f 2 volume) {L : ℝ} (hL : 1 ≤ L) (z : X) :
    |fr L f z - fr 1 f z| ≤ A f * w L z := by
  have ha : 0 ≤ A f := integral_nonneg fun x => sq_nonneg _
  have hw : 0 ≤ w L z := by unfold w; simp only [indicator]; split <;> norm_num
  by_cases h2 : L < ‖z‖
  · simp only [fr, h2, hL.trans_lt h2, ite_true, sub_self, abs_zero]
    positivity
  by_cases h1 : 1 < ‖z‖
  · have hs : z ∈ shell L :=
      ⟨mem_closedBall_zero_iff.mpr (not_lt.mp h2), fun h => h1.not_ge (mem_ball_zero_iff.mp h).le⟩
    rw [w, indicator_of_mem hs, mul_one, fr, ite_eq_right h2, fr, ite_eq_left h1,
      zero_sub, abs_neg, abs_mul, abs_of_nonneg (kpos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (kle z h1.le)).trans (corr_le hf z)
  · simp only [fr, h1, h2, ite_false, sub_self, abs_zero]
    positivity

def supp (f : X → ℝ) (R : ℝ) := ∀ᵐ x ∂volume, R < ‖x‖ → f x = 0

theorem corr_zero {f : X → ℝ} {R : ℝ} (hs : supp f R) {z : X} (hz : 2 * R < ‖z‖) :
    corr f z = 0 := by
  unfold corr
  have h : (fun x => f x * f (x + z)) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hs,
      (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hs] with x hx hy
    change R < ‖x + z‖ → f (x + z) = 0 at hy
    by_cases h : R < ‖x‖
    · rw [hx h, zero_mul]
    · have ht := norm_sub_le (x + z) x
      rw [add_sub_cancel_left] at ht
      rw [hy (by linarith), mul_zero]
  rw [integral_congr_ae h, integral_zero]

theorem fr_int {f : X → ℝ} {R : ℝ} (hf : MemLp f 2 volume) (hs : supp f R) :
    Integrable (fr 1 f) volume := by
  have hi : Integrable ((closedBall (0 : X) (2 * R)).indicator (fun _ => A f)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine hi.mono' (fr_meas hf.aestronglyMeasurable _) (.of_forall fun z => ?_)
  by_cases hz : ‖z‖ ≤ 2 * R
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hz), fr, Real.norm_eq_abs]
    split
    · next h =>
      rw [abs_mul, abs_of_nonneg (kpos z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (kle z h.le)).trans (corr_le hf z)
    · rw [abs_zero]; exact integral_nonneg fun _ => sq_nonneg _
  · simp [indicator, hz, fr, corr_zero hs (not_le.mp hz)]

theorem total_err {g h : X → ℝ} {C L : ℝ} (hL : 1 ≤ L) (hi : Integrable h volume)
    (hg : AEStronglyMeasurable g volume) (hb : ∀ z, |g z - h z| ≤ C * w L z) :
    Integrable g volume ∧ |(∫ z, g z) - ∫ z, h z| ≤ C * ((L ^ 3 - 1) * U) := by
  have hd : Integrable (fun z => g z - h z) volume :=
    ((w_int L).const_mul C).mono' (hg.sub hi.aestronglyMeasurable) (.of_forall hb)
  have hi' : Integrable g volume := by
    apply (hd.add hi).congr
    exact .of_forall fun x => by simp
  refine ⟨hi', ?_⟩
  rw [← integral_sub hi' hi]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono hd.abs ((w_int L).const_mul C) hb).trans_eq
  rw [integral_const_mul, w_total hL]

def ent (x : ℝ) := x ^ 2 * Real.log x
def mom (x : ℝ) := (x * Real.log x) ^ 2
def W (x : X) := 1 + Real.log (2 + ‖x‖)
def valid (f : X → ℝ) := AEMeasurable f volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧
      H f ≠ ⊤ ∧ Integrable (fun x => W x * (f x) ^ 2) volume ∧ A f = 1 ∧ Ent f = 0 ∧
      Integrable (fun x => mom (f x)) volume

theorem valid.mem {f : X → ℝ} (hf : valid f) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable]
  by_contra h
  have ha := hf.2.2.2.2.1
  unfold A at ha
  rw [integral_undef h] at ha
  exact zero_ne_one ha

theorem scale_ent {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ent (a * x) = a ^ 2 * (ent x + Real.log a * x ^ 2) := by
  by_cases hx : x = 0
  · simp [hx, ent]
  unfold ent; rw [Real.log_mul ha.ne' hx]; ring

theorem scale_mom {a : ℝ} (ha : 0 < a) (x : ℝ) :
    mom (a * x) = a ^ 2 * (mom x + (2 * Real.log a) * ent x + (Real.log a) ^ 2 * x ^ 2) := by
  by_cases hx : x = 0
  · simp [hx, mom, ent]
  unfold mom ent; rw [Real.log_mul ha.ne' hx]; ring

theorem sphere_factor : 3 * volume.real (ball (0 : X) 1) = σ := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  unfold σ; ring

abbrev μ : Measure (X × X) := (volume : Measure X).prod volume

def far (f g : X → ℝ) (z : X × X) : ℝ :=
  if 1 ≤ ‖z.1 - z.2‖ then f z.1 * g z.2 / ‖z.1 - z.2‖ ^ 3 else 0

def Espace (f : X → ℝ) : Prop :=
  MemLp f 2 volume ∧ Integrable (fun x => (f x) ^ 2 * (1 + Real.log (2 + ‖x‖))) volume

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
  · rw [integral_fun_norm_addHaar volume (rk R), he,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun r hr => notMem_support.mp (mt (@sub r) hr)), integral_add' ha hb, ea, eb]
    simp [X, smul_eq_mul, mul_assoc]

def rwgt (x : X) := 2 + ‖x‖
def Rrow (x y : X) := rk ((rwgt x) ^ 2) ‖x - y‖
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
  · have he : (fun x : X => ∫ y : X, ‖Rmain h (x, y)‖) =
        fun x => 3 * volume.real (ball (0 : X) 1) *
         (2 * (h x ^ 2 * (1 + Real.log (2 + ‖x‖))) - h x ^ 2) := by
      funext x
      have hn : ∀ y : X, 0 ≤ Rmain h (x, y) :=
        fun y => mul_nonneg (sq_nonneg (h x)) (rk_nonneg (rkZ x) (norm_nonneg (x - y)))
      simp_rw [Real.norm_eq_abs, fun y => abs_of_nonneg (hn y)]
      change (∫ y : X, h x ^ 2 * rk (rwgt x ^ 2) ‖x - y‖) = _
      rw [integral_const_mul, integral_sub_left_eq_self (fun z : X => rk (rwgt x ^ 2) ‖z‖)
        volume x, (rk_math (rkZ x)).2, Real.log_pow]
      norm_num [rwgt]
      ring
    rw [he]
    exact (((hh.2.const_mul 2).sub hh.1.integrable_sq).const_mul _)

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
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (norm_nonneg x) hx 4) |>.trans_eq (one_div _) |>
      (one_div _).symm.trans_le

theorem mul_le_add_sq (a b : ℝ) : a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

theorem far_trick {A r : ℝ} (hA : 1 ≤ A) (hr : A ^ 2 < r) (a b : ℝ) :
    |a * b| / r ^ 3 ≤ a ^ 2 * rk (A ^ 2) r + b ^ 2 * (A ^ 4)⁻¹ := by
  have hp : 0 < A := by linarith
  have hq : A ≤ r := by nlinarith
  have hrp := hp.trans_le hq
  rw [abs_mul, show rk (A ^ 2) r = A ^ 2 * (r ^ 4)⁻¹ by simp [rk, indicator, hr, hr.not_ge]]
  calc
    _ = (A * |a| / r ^ 2) * (|b| / (A * r)) := by field_simp
    _ ≤ (A * |a| / r ^ 2) ^ 2 + (|b| / (A * r)) ^ 2 := mul_le_add_sq _ _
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
    (rk_nonneg (rkZ z.1) (norm_nonneg (z.1 - z.2))))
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
      have hx := rk_nonneg (rkZ z.1) (norm_nonneg (z.1 - z.2))
      have hy := rk_nonneg (rkZ z.2) (norm_nonneg (z.1 - z.2))
      simp only [major, Rmain, Rrow, Prod.fst_swap, Prod.snd_swap, rw_inv,
        norm_sub_rev z.2 z.1]
      by_cases ha : rwgt z.1 ^ 2 < ‖z.1 - z.2‖
      · apply (far_trick (rwgt_ge z.1) ha (h z.1) (k z.2)).trans
        have p := mul_nonneg (sq_nonneg (k z.2)) hy
        have u : 0 ≤ (h z.1) ^ 2 * (rwgt z.2 ^ 4)⁻¹ := by positivity
        linarith only [p, u]
      by_cases hb : rwgt z.2 ^ 2 < ‖z.1 - z.2‖
      · rw [mul_comm (h z.1)]
        apply (far_trick (rwgt_ge z.2) hb (k z.2) (h z.1)).trans
        have p := mul_nonneg (sq_nonneg (h z.1)) hx
        have u : 0 ≤ (k z.2) ^ 2 * (rwgt z.1 ^ 4)⁻¹ := by positivity
        linarith only [p, u]
      have he : ∀ R : ℝ, ¬ R < ‖z.1 - z.2‖ → rk R ‖z.1 - z.2‖ = (‖z.1 - z.2‖ ^ 3)⁻¹ :=
        fun R hR => by simp [rk, indicator, hr, le_of_not_gt hR, hR]
      rw [he _ ha, he _ hb, abs_mul, div_eq_mul_inv]
      have hle : |h z.1| * |k z.2| ≤ (h z.1) ^ 2 + (k z.2) ^ 2 := by
        simpa only [sq_abs] using mul_le_add_sq |h z.1| |k z.2|
      apply (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (‖z.1 - z.2‖ ^ 3)⁻¹)).trans
      rw [add_mul]
      exact add_le_add (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity))
  · simpa only [norm_zero] using add_nonneg h0 k0

theorem far_meas {h k : X → ℝ} (hh : AEStronglyMeasurable h volume)
    (hk : AEStronglyMeasurable k volume) : AEStronglyMeasurable (far h k) μ := by
  have hd : Measurable (fun z : X × X => (‖z.1 - z.2‖ ^ 3)⁻¹) := by fun_prop
  unfold far
  simp only [div_eq_mul_inv]
  exact ((hh.comp_fst.mul hk.comp_snd).mul hd.aestronglyMeasurable).indicator
    (s := {z : X × X | 1 ≤ ‖z.1 - z.2‖}) (by measurability)

theorem far_int {h k : X → ℝ} (hh : Espace h) (hk : Espace k) : Integrable (far h k) μ :=
  ((major_int hh).add (integrable_swap_iff.mpr (major_int hk))).mono'
    (far_meas hh.1.aestronglyMeasurable hk.1.aestronglyMeasurable)
    (.of_forall (far_bound h k))

abbrev shear := MeasurableEquiv.shearAddRight X
theorem mp : MeasurePreserving (⇑shear) μ μ := measurePreserving_prod_add volume volume

theorem far_fiber (f : X → ℝ) :
    (fun z => ∫ x, far f f (shear (x, z))) =ᵐ[volume] fr 1 f := by
  have hs : ∀ᵐ z : X ∂volume, ‖z‖ ≠ 1 := by
    rw [ae_iff]
    have he : {z : X | ¬ ‖z‖ ≠ 1} = sphere (0 : X) 1 := by ext z; simp
    rw [he, Measure.addHaar_sphere]
  filter_upwards [hs] with z hz
  change (∫ x, far f f (x, x + z)) = fr 1 f z
  have hn (x : X) : ‖x - (x + z)‖ = ‖z‖ := by rw [show x - (x + z) = -z by abel, norm_neg]
  have he : 1 ≤ ‖z‖ ↔ 1 < ‖z‖ := ⟨fun h => lt_of_le_of_ne h hz.symm, fun h => h.le⟩
  simp only [far, hn, he, fr, corr, kernel_eq]
  by_cases h : 1 < ‖z‖
  · simp only [h, ite_true, div_eq_mul_inv, integral_mul_const]; ring
  · simp only [h, ite_false, integral_zero]

theorem far_eq {f : X → ℝ} (hf : Espace f) :
    (∫ z, far f f z ∂μ) = ∫ z, fr 1 f z := by
  have hi := mp.integrable_comp_of_integrable (far_int hf hf)
  rw [← mp.integral_comp' (far f f)]
  exact (integral_prod_symm _ hi).trans (integral_congr_ae (far_fiber f))

theorem valid.espace {f : X → ℝ} (hf : valid f) : Espace f := by
  refine ⟨hf.mem, ?_⟩
  have hW : (fun x => f x ^ 2 * (1 + Real.log (2 + ‖x‖))) = fun x => W x * f x ^ 2 := by
    funext x; unfold W; ring
  rw [hW]
  exact hf.2.2.2.1

def amp (a : ℝ) := Real.exp |Real.log a|

theorem amp_ge (a : ℝ) : 1 ≤ amp a := Real.one_le_exp (abs_nonneg _)

theorem amp_inv {a : ℝ} (ha : 0 < a) : (amp a ^ 4)⁻¹ ≤ a ^ 2 := by
  have e : a⁻¹ ≤ amp a := by
    calc a⁻¹ = Real.exp (-Real.log a) := by rw [Real.exp_neg, Real.exp_log ha]
         _ ≤ amp a := Real.exp_le_exp.mpr (neg_le_abs _)
  have ha' := amp_ge a
  have hb : a⁻¹ ≤ amp a ^ 2 := e.trans (by nlinarith)
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ (by positivity) ha).mpr hb) _

def fee (a r : ℝ) := a ^ 2 * rk (amp a ^ 2) r

theorem fee_nn (a : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ fee a r :=
  mul_nonneg (sq_nonneg _) (rk_nonneg (one_le_pow₀ (amp_ge a)) hr)

theorem far_one {a b r : ℝ} (ha : 0 ≤ a) (h : b ≤ a) (hr : 1 ≤ r) :
    a * b / r ^ 3 ≤ a ^ 2 * b ^ 2 + fee a r := by
  rcases ha.eq_or_lt with he | hp
  · simp [← he, fee]
  by_cases hl : amp a ^ 2 < r
  · apply (le_trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity : 0 ≤ r ^ 3)))
    apply (far_trick (amp_ge a) hl a b).trans
    rw [add_comm, mul_comm (a ^ 2) (b ^ 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left (amp_inv hp) (sq_nonneg _)) le_rfl
  · have he : rk (amp a ^ 2) r = (r ^ 3)⁻¹ := by simp [rk, indicator, hr, le_of_not_gt hl, hl]
    rw [fee, he, ← div_eq_mul_inv]
    apply le_add_of_nonneg_of_le (by positivity)
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

def row (f : X → ℝ) (z : X × X) := fee (f z.1) ‖z.1 - z.2‖

theorem far_pair (f : X → ℝ) {z : X × X} (hx : 0 ≤ f z.1) (hy : 0 ≤ f z.2) :
    far f f z ≤ f z.1 ^ 2 * f z.2 ^ 2 + row f z + row f z.swap := by
  have hp := fee_nn (f z.1) (norm_nonneg (z.1 - z.2))
  have hq := fee_nn (f z.2) (norm_nonneg (z.1 - z.2))
  simp only [row, far, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2 z.1]
  split
  · next hr =>
    rcases le_total (f z.2) (f z.1) with h | h
    · exact (far_one hx h hr).trans (le_add_of_nonneg_right hq)
    · rw [mul_comm, mul_comm (f z.1 ^ 2), add_right_comm]
      exact (far_one hy h hr).trans (le_add_of_nonneg_right hp)
  · positivity

def entropyCost (a : ℝ) := σ * (2 * |ent a| + a ^ 2)

theorem entropyCost_int {f : X → ℝ} (hf : valid f) :
    Integrable (fun x => entropyCost (f x)) volume := by
  have hmf : MemLp (fun x => f x * Real.log (f x)) 2 volume :=
    (memLp_two_iff_integrable_sq (hf.1.mul hf.1.log).aestronglyMeasurable).mpr hf.2.2.2.2.2.2
  have hi : Integrable (fun x => ent (f x)) volume := by
    apply (hf.mem.integrable_mul hmf).congr
    exact .of_forall fun x => by simp only [ent, Pi.mul_apply]; ring
  exact ((hi.abs.const_mul 2).add hf.mem.integrable_sq).const_mul σ

set_option maxHeartbeats 800000 in
theorem row_fiber (f : X → ℝ) (x : X) :
    Integrable (fun y : X => row f (x, y)) volume ∧
    (∫ y : X, row f (x, y)) = entropyCost (f x) := by
  have hk := rk_math (R := amp (f x) ^ 2) (one_le_pow₀ (amp_ge _))
  constructor
  · exact (hk.1.comp_sub_left x).const_mul (f x ^ 2)
  · change (∫ y : X, f x ^ 2 * rk (amp (f x) ^ 2) ‖x - y‖) = _
    rw [integral_const_mul, integral_sub_left_eq_self
      (fun z : X => rk (amp (f x) ^ 2) ‖z‖) volume x, hk.2, sphere_factor,
      Real.log_pow, amp, Real.log_exp, entropyCost, ent, abs_mul,
      abs_of_nonneg (sq_nonneg (f x))]
    norm_num
    ring

theorem row_int {f : X → ℝ} (hf : valid f) :
    Integrable (row f) μ ∧ (∫ z, row f z ∂μ) = ∫ x, entropyCost (f x) := by
  have hm : Measurable (fun z : ℝ × ℝ => fee z.1 z.2) := by
    unfold fee
    refine Measurable.mul (show Measurable (fun z : ℝ × ℝ => z.1 ^ 2) by fun_prop) ?_
    simp only [amp]
    apply Measurable.add
    · exact Measurable.ite (by measurability) (by fun_prop) measurable_const
    · exact Measurable.ite (by measurability) (by fun_prop) measurable_const
  have hh : AEStronglyMeasurable (row f) μ :=
    (hm.comp_aemeasurable (hf.1.comp_fst.prodMk
      (show AEMeasurable (fun z : X × X => ‖z.1 - z.2‖) μ from by fun_prop))).aestronglyMeasurable
  have hi : Integrable (row f) μ := by
    apply (integrable_prod_iff hh).mpr
    refine ⟨.of_forall (fun x => (row_fiber f x).1), ?_⟩
    have h : (fun x : X => ∫ y : X, ‖row f (x, y)‖) = fun x => entropyCost (f x) := by
      funext x
      have hp (y : X) : 0 ≤ row f (x, y) := fee_nn _ (norm_nonneg _)
      simp_rw [Real.norm_eq_abs, fun y => abs_of_nonneg (hp y)]
      exact (row_fiber f x).2
    rw [h]
    exact entropyCost_int hf
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun x => (row_fiber f x).2)

theorem far_upper {f : X → ℝ} (hf : valid f) :
    (∫ z, fr 1 f z) ≤ 1 + 2 * ∫ x, entropyCost (f x) := by
  have he := hf.espace
  have hq : Integrable (fun z : X × X => f z.1 ^ 2 * f z.2 ^ 2) μ :=
    hf.mem.integrable_sq.mul_prod hf.mem.integrable_sq
  have hr := (row_int hf).1
  have hs : Integrable (fun z => row f z.swap) μ := integrable_swap_iff.mpr hr
  rw [← far_eq he]
  apply (integral_mono_ae (far_int he he) ((hq.add hr).add hs) ?_).trans
  · rw [integral_add' (hq.add hr) hs, integral_add' hq hr, integral_prod_mul
       (fun x => f x ^ 2) (fun x => f x ^ 2), integral_prod_swap, (row_int hf).2]
    change A f * A f + _ + _ ≤ _
    rw [hf.2.2.2.2.1]; linarith
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.2.1,
      Measure.quasiMeasurePreserving_snd.ae hf.2.1] with z hx hy
    exact far_pair f hx hy

theorem cost_bound {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    2 * entropyCost a ≤ σ * ((2 + 4 / δ) * a ^ 2 + δ * mom a) := by
  have h : 4 * |Real.log a| ≤ 4 / δ + δ * Real.log a ^ 2 := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    rw [mul_add, mul_div_cancel₀ _ hδ.ne']
    nlinarith only [sq_nonneg (δ * |Real.log a| - 2),
      show (δ * |Real.log a|) ^ 2 = δ ^ 2 * Real.log a ^ 2 by rw [mul_pow, sq_abs]]
  have hs : 0 < σ := by unfold σ; positivity
  rw [entropyCost, ent, abs_mul, abs_of_nonneg (sq_nonneg a), mom, mul_pow, ← mul_assoc,
    mul_comm 2 σ, mul_assoc σ]
  apply mul_le_mul_of_nonneg_left _ hs.le
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a)]

theorem J_upper {f : X → ℝ} (hf : valid f) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    J κ f + (H f).toReal / (2 * σ) ≤ κ + 1 / σ + 2 + 4 / δ + δ * M f := by
  have hv : Integrable (fun x => mom (f x)) volume := hf.2.2.2.2.2.2
  have hq := hf.mem.integrable_sq.const_mul (2 + 4 / δ)
  have hi := hv.const_mul δ
  have he := integral_mono ((entropyCost_int hf).const_mul 2) ((hq.add hi).const_mul σ)
    (fun x => cost_bound hδ (f x))
  simp only [Pi.add_apply, integral_const_mul] at he
  rw [integral_add hq hi, integral_const_mul, integral_const_mul] at he
  change 2 * (∫ x, entropyCost (f x)) ≤ σ * ((2 + 4 / δ) * A f + δ * M f) at he
  rw [hf.2.2.2.2.1, mul_one] at he
  have hs : 0 < σ := by unfold σ; positivity
  have hl : (∫ z, fr 1 f z) / σ ≤ 1 / σ + (2 + 4 / δ + δ * M f) := by
    apply (div_le_iff₀ hs).mpr
    rw [add_mul, div_mul_cancel₀ _ hs.ne', mul_comm _ σ]
    exact (far_upper hf).trans (add_le_add le_rfl he)
  rw [J, hf.2.2.2.2.1, mul_one]
  linarith only [hl]

theorem coercive {f : X → ℝ} (hf : valid f) (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    J κ f - t * M f / 2 + (H f).toReal / (2 * σ) + (t / 4) * M f ≤ κ + 1 / σ + 2 + 16 / t := by
  have h := J_upper hf κ (show 0 < t / 4 by positivity)
  rw [div_div_eq_mul_div] at h
  norm_num at h ⊢
  linarith only [h]

end Tf093E
