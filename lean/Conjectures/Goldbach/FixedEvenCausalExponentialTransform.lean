import Mathlib
open MeasureTheory Set Filter Complex
open scoped FourierTransform Convolution Topology Real
noncomputable section

namespace Conjectures.Goldbach.FixedEvenCausalExponentialTransform_aux

lemma compactInt {h : ℝ → ℝ} (hm : Measurable h) (hc : HasCompactSupport h)
    (hp : ∀ v, 0 ≤ h v) (hb : ∃ M : ℝ, ∀ v, h v ≤ M) : Integrable h := by
  obtain ⟨M,hM⟩ := hb
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport h) subset_closure).mp
  exact IntegrableOn.of_bound (IsCompact.measure_lt_top hc) hm.aestronglyMeasurable M
    (ae_of_all _ fun v => by simpa [Real.norm_eq_abs, abs_of_nonneg (hp v)] using hM v)

def phase (w t : ℝ) : ℂ := exp (↑(-2 * π * t * w) * I)

lemma phaseNorm (w t : ℝ) : ‖phase w t‖ = 1 := by
  simp [phase, norm_exp]

lemma ft (f : ℝ → ℂ) (w : ℝ) : 𝓕 f w = ∫ t, phase w t * f t := by
  simp only [Real.fourier_real_eq_integral_exp_smul, phase, smul_eq_mul]

def timeKernel (h : ℝ → ℝ) (δ t v : ℝ) : ℂ :=
  (h v : ℂ) * exp ((-↑δ + I * ↑v) * ↑t)

lemma kn (h : ℝ → ℝ) (δ t v : ℝ) :
    ‖timeKernel h δ t v‖ = Real.exp (-δ * t) * ‖h v‖ := by
  simp [timeKernel, norm_exp, mul_comm]

def base (h : ℝ → ℝ) (δ : ℝ) : ℝ → ℂ :=
  (Ioi (0:ℝ)).indicator (fun t => (∫ v, timeKernel h δ t v) / (π:ℂ))

lemma kInt {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h)
    {δ : ℝ} (hd : 0 < δ) : Integrable (fun z : ℝ × ℝ => timeKernel h δ z.1 z.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have he : Integrable (fun x => Real.exp (-δ * x)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) _
  apply (he.mul_prod hi.norm).mono' (by unfold timeKernel; fun_prop)
  exact ae_of_all _ fun z => (kn ..).le

lemma baseInt {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h)
    {δ : ℝ} (hd : 0 < δ) : Integrable (base h δ) :=
  IntegrableOn.integrable_indicator ((kInt hm hi hd).integral_prod_left.div_const _) measurableSet_Ioi

lemma baseBound {h : ℝ → ℝ} (hi : Integrable h) {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    ‖base h δ t‖ ≤ (∫ v, ‖h v‖) / π := by
  by_cases ht : 0 < t
  · rw [base, indicator_of_mem ht, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg (ae_of_all _ fun v => norm_nonneg _) hi.norm
    exact ae_of_all _ fun v => by
      dsimp only
      rw [kn]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  · rw [base, indicator_of_notMem ht, norm_zero]
    positivity

lemma baseFT {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h)
    {δ : ℝ} (hd : 0 < δ) (w : ℝ) :
    𝓕 (base h δ) w =
    (∫ v : ℝ, (h v : ℂ) / ((δ : ℂ) + I * ((2 * π * w - v : ℝ) : ℂ))) / (π : ℂ) := by
  have hk : Integrable (fun z : ℝ × ℝ => phase w z.1 * timeKernel h δ z.1 z.2)
      ((volume.restrict (Ioi 0)).prod volume) :=
    (kInt hm hi hd).bdd_mul (by unfold phase; fun_prop) (ae_of_all _ fun z => (phaseNorm w z.1).le)
  rw [ft, base]
  simp_rw [← Set.indicator_mul_right, integral_indicator measurableSet_Ioi, ← mul_div_assoc,
     integral_div, ← integral_const_mul]
  rw [integral_integral_swap hk]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  let z : ℂ := -(↑δ + I * ↑(2 * π * w - v))
  have hz : z.re < 0 := by simp [z, hd]
  have he (t : ℝ) : phase w t * timeKernel h δ t v = ↑(h v) * exp (z * ↑t) := by
    rw [phase, timeKernel, mul_left_comm, ← exp_add]
    congr 2
    unfold z
    push_cast
    ring
  simp_rw [he, integral_const_mul, integral_exp_mul_complex_Ioi hz]
  simp only [z, ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, mul_one_div]


def iter (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n+1 => iter f n ⋆[ContinuousLinearMap.mul ℂ ℂ] f

lemma itInfo {f : ℝ → ℂ} (hi : Integrable f) (hs : ∀ t, t < 0 → f t = 0)
    (n : ℕ) : Integrable (iter f n) ∧ (∀ t, t < 0 → iter f n t = 0) ∧
      ∀ w, 𝓕 (iter f n) w = 𝓕 f w ^ (n+1) := by
  induction n with
  | zero => exact ⟨hi,hs,fun w => by simp [iter]⟩
  | succ n ih =>
    rw [iter]
    refine ⟨ih.1.integrable_convolution _ hi, ?_, ?_⟩
    · intro t ht
      rw [convolution_mul]
      apply integral_eq_zero_of_ae
      refine ae_of_all _ fun x => ?_
      by_cases hx : x < 0
      · simp [ih.2.1 x hx]
      · simp [hs (t-x) (by linarith)]
    · intro w
      rw [Real.fourier_mul_convolution_eq ih.1 hi, ih.2.2, pow_succ _ (n+1)]

lemma itBounds {f : ℝ → ℂ} (hi : Integrable f) (hs : ∀ t, t < 0 → f t = 0)
    {B : ℝ} (hl : (∫ t, ‖f t‖) ≤ B) (hu : ∀ t, ‖f t‖ ≤ B) (n : ℕ) :
    (∫ t, ‖iter f n t‖) ≤ B ^ (n+1) ∧ ∀ t, ‖iter f n t‖ ≤ B ^ (n+1) := by
  have hb := (norm_nonneg _).trans (hu 0)
  induction n with
  | zero => simpa [iter] using And.intro hl hu
  | succ n ih =>
    have hh := (itInfo hi hs n).1
    rw [iter, pow_succ _ (n+1)]
    constructor
    · let L := ContinuousLinearMap.mul ℝ ℝ
      refine le_trans ?_ (mul_le_mul ih.1 hl (integral_nonneg fun x => norm_nonneg _) (by positivity))
      change _ ≤ L (∫ t, ‖iter f n t‖) (∫ t, ‖f t‖)
      rw [← integral_convolution L hh.norm hi.norm]
      apply integral_mono ((hh.integrable_convolution _ hi).norm) (hh.norm.integrable_convolution L hi.norm)
      intro t
      simp only [L, convolution_mul]
      simpa only [norm_mul] using (norm_integral_le_integral_norm (fun x => iter f n x * f (t-x)))
    · intro t
      rw [convolution_mul]
      apply (norm_integral_le_integral_norm _).trans
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.1 hb)
      rw [← integral_mul_const]
      apply integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (hh.norm.mul_const B)
      exact ae_of_all _ fun x => by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)

lemma sumInt {F : ℕ → ℝ → ℂ} (hi : ∀ i, Integrable (F i))
    (hs : Summable fun i => ∫ t, ‖F i t‖) :
    Integrable (fun t => ∑' i, F i t) := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hi i).1), ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun t => eNorm_tsum_le_tsum_eNorm) ?_
  rw [lintegral_tsum (fun i => (hi i).1.eNorm)]
  have hh (i : ℕ) : ∫⁻ t, ‖F i t‖ₑ = ‖∫ t, ‖F i t‖‖ₑ := by
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (hi i).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg (F i t)))]
    simp only [coe_nnNorm]
  simp_rw [hh]
  exact lt_top_iff_ne_top.mpr (tsum_eNorm_ne_top_iff_summable_norm.mpr hs.abs)


lemma expFT {f : ℝ → ℂ} (hi : Integrable f) (hs : ∀ t, t < 0 → f t = 0)
    {C : ℝ} (hc : ∀ t, ‖f t‖ ≤ C) :
    ∃ a : ℝ → ℂ, Integrable a ∧ Integrable (fun t => ‖a t‖ ^ 2) ∧
      (∀ t, t < 0 → a t = 0) ∧ ∀ w, 𝓕 a w = exp (𝓕 f w) - 1 := by
  let B := max C (∫ t, ‖f t‖)
  let r (n : ℕ) := B ^ (n+1) / ↑(n+1).factorial
  have hr : Summable r := (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial B)
  have hb := itBounds hi hs (le_max_right C _) (fun t => le_trans (hc t) (le_max_left _ _))
  let F (n : ℕ) (t : ℝ) := iter f n t / ↑(n+1).factorial
  have hF (n : ℕ) : Integrable (F n) := (itInfo hi hs n).1.div_const _
  have hN (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖iter f n t‖ / ↑(n+1).factorial := by
    simp only [F, norm_div, norm_natCast]
  have hL : Summable (fun n => ∫ t, ‖F n t‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) _ hr
    intro n
    simp_rw [hN, integral_div]
    exact div_le_div_of_nonneg_right (hb n).1 (by positivity)
  let a (t : ℝ) := ∑' n, F n t
  have ha : Integrable a := sumInt hF hL
  have hu (t : ℝ) : ‖a t‖ ≤ ∑' n, r n := by
    have he (n : ℕ) : ‖F n t‖ ≤ r n := by
      rw [hN]
      exact div_le_div_of_nonneg_right ((hb n).2 t) (by positivity)
    have hq := Summable.of_nonneg_of_le (fun n => norm_nonneg _) he hr
    exact (norm_tsum_le_tsum_norm hq).trans (hq.tsum_le_tsum he hr)
  refine ⟨a,ha,?_,?_,?_⟩
  · simp only [sq]
    exact ha.norm.bdd_mul ha.norm.1 (ae_of_all _ fun t => by simpa using hu t)
  · intro t ht
    simp [a, F, fun n => (itInfo hi hs n).2.1 t ht]
  · intro w
    have hi' (n : ℕ) : Integrable (fun t => phase w t * F n t) :=
      (hF n).bdd_mul (by unfold phase; fun_prop) (ae_of_all _ fun t => (phaseNorm w t).le)
    have hl' : Summable fun n => ∫ t, ‖phase w t * F n t‖ := by
      simpa only [norm_mul, phaseNorm, one_mul] using hL
    rw [ft]
    simp only [a, ← tsum_mul_left]
    rw [← integral_tsum_of_summable_integral_norm hi' hl', Complex.exp_eq_exp_ℂ,
      NormedSpace.exp_eq_tsum_div]
    dsimp only
    rw [(NormedSpace.expSeries_div_summable (𝓕 f w)).tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
    apply tsum_congr
    intro n
    simp only [F, ← mul_div_assoc, integral_div, ← ft, (itInfo hi hs n).2.2]

end Conjectures.Goldbach.FixedEvenCausalExponentialTransform_aux
open Conjectures.Goldbach.FixedEvenCausalExponentialTransform_aux

theorem Conjectures.Goldbach.FixedEvenCausalExponentialTransform : (by
  classical
  exact ∀ (h : ℝ → ℝ), Measurable h → HasCompactSupport h →
    (∀ v, 0 ≤ h v) → (∃ M : ℝ, ∀ v, h v ≤ M) →
    let P : ℝ → ℝ → ℂ := fun δ u =>
      (∫ v : ℝ, (h v : ℂ) / ((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))) / (Real.pi : ℂ)
    let A : ℝ → ℝ → ℂ := fun δ u => Complex.exp (-P δ u)
    ∀ δ : ℝ, 0 < δ → ∃ a : ℝ → ℂ,
      MeasureTheory.Integrable a ∧ MeasureTheory.Integrable (fun t => ‖a t‖ ^ 2) ∧
      (∀ t : ℝ, t < 0 → a t = 0) ∧
      (∀ u : ℝ, A δ u - 1 =
        ∫ t in Set.Ici (0 : ℝ), a t * Complex.exp (-Complex.I * ((u * t : ℝ) : ℂ)))) := by
  intro h hm hc hp hb P A δ hd
  have hi := compactInt hm hc hp hb
  have hs (t : ℝ) (ht : t < 0) : -base h δ t = 0 := by
    simp [base, not_lt.mpr ht.le]
  obtain ⟨a,ha,h2,hz,hf⟩ := expFT (baseInt hm hi hd).fun_neg hs
    (fun t => (norm_neg _).le.trans (baseBound hi hd t))
  refine ⟨a,ha,h2,hz,fun u => ?_⟩
  let w := u / (2 * π)
  have hw : 2 * π * w = u := by unfold w; field_simp
  have hh : 𝓕 (fun t => -base h δ t) w = -P δ u := by
    rw [ft]
    simp_rw [mul_neg, integral_neg, ← ft, baseFT hm hi hd, hw]
    rfl
  change exp (-P δ u) - 1 = _
  rw [← hh, ← hf, ft, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    dsimp only
    rw [mul_comm, phase, ← hw]
    push_cast
    ring_nf
  · intro t ht
    simp [hz t (lt_of_not_ge ht)]

end
