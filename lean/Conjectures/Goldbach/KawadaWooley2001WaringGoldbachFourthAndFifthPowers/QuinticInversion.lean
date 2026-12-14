import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticIntegral
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.Plancherel

namespace KawadaQuinticInversion
open MeasureTheory Set Finset Filter FourierTransform KawadaQuinticIntegral
open scoped Topology
noncomputable section

def cut (R : ℝ) : ℝ → ℂ :=
  (Icc (R^5) ((2*R)^5)).indicator (fun t => (weight t : ℂ))

private lemma cut_measurable (R : ℝ) : Measurable (cut R) := by
  unfold cut weight
  exact (by fun_prop : Measurable (fun t : ℝ => (((t ^ (4/5 : ℝ) * Real.log t)⁻¹ : ℝ) : ℂ))).indicator
    measurableSet_Icc

theorem cut_integrable {R : ℝ} (hR : 1 < R) : Integrable (cut R) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro x hx
  have hx1 := (one_lt_pow₀ hR (by decide : 5 ≠ 0)).trans_le hx.1
  have hx0 : 0 < x := by linarith
  apply ContinuousAt.continuousWithinAt
  unfold weight
  exact Complex.continuous_ofReal.continuousAt.comp <|
    ((continuousAt_id.rpow_const (Or.inl hx0.ne')).mul
      (Real.continuousAt_log hx0.ne')).inv₀ (mul_pos (Real.rpow_pos_of_pos hx0 _)
        (Real.log_pos hx1)).ne'

def tensor (Q : Point) (x : Point) : ℂ := ∏ i, cut (Q i) (x i)
def slice (P : ℝ) (Q : Point) (n : ℝ) (x : Point) : ℂ :=
  cut P (KawadaQuinticIntegral.residual n x) * tensor Q x

theorem physical_eq_slice (P : ℝ) (Q : Point) (n : ℝ) :
    (physicalIntegral P n Q : ℂ) = ∫ x, slice P Q n x := by
  have hm : MeasurableSet (region P n Q) :=
    measurableSet_Icc.inter (measurableSet_Icc.preimage (by unfold KawadaQuinticIntegral.residual; fun_prop))
  rw [physicalIntegral, ← integral_complex_ofReal, ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc (fun i => Q i ^ 5) (fun i => (2 * Q i) ^ 5)
  · have hc (i) : x i ∈ Icc (Q i ^ 5) ((2*Q i)^5) := ⟨hx.1 i, hx.2 i⟩
    by_cases hr : KawadaQuinticIntegral.residual n x ∈ Icc (P^5) ((2*P)^5)
    · simp [region, kernel, slice, tensor, cut, hx, hc, hr]
    · simp [region, slice, cut, hx, hr]
  · have he : ∃ i, x i ∉ Icc (Q i^5) ((2*Q i)^5) := by
      by_contra! h
      exact hx ⟨fun i => (h i).1, fun i => (h i).2⟩
    obtain ⟨i, hi⟩ := he
    have ht : tensor Q x = 0 := prod_eq_zero (mem_univ i) (by simp [cut, hi])
    simp [region, hx, slice, ht]

private lemma tensor_measurable (Q : Point) : Measurable (tensor Q) := by
  unfold tensor
  exact Finset.measurable_prod _ fun i _ => (cut_measurable _).comp (measurable_pi_apply i)

private lemma tensor_integrable (Q : Point) (hQ : ∀ i, 1 < Q i) : Integrable (tensor Q) :=
  Integrable.fintype_prod (fun i => cut_integrable (hQ i))

private lemma slice_measurable (P : ℝ) (Q : Point) :
    Measurable (fun z : ℝ × Point => slice P Q z.1 z.2) := by
  unfold slice KawadaQuinticIntegral.residual
  exact ((cut_measurable _).comp (by fun_prop)).mul ((tensor_measurable Q).comp measurable_snd)

theorem slice_integrable {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) :
    Integrable (fun z : ℝ × Point => slice P Q z.1 z.2) (volume.prod volume) := by
  apply (integrable_prod_iff' (slice_measurable P Q).aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro x
    change Integrable (fun n : ℝ => cut P (n - ∑ i, x i) * tensor Q x)
    exact ((cut_integrable hP).comp_sub_right (∑ i, x i)).mul_const _
  change Integrable (fun x : Point => ∫ n : ℝ, ‖slice P Q n x‖)
  have he (x : Point) : (∫ n : ℝ, ‖slice P Q n x‖) =
      (∫ y : ℝ, ‖cut P y‖) * ‖tensor Q x‖ := by
    simp only [slice, KawadaQuinticIntegral.residual, norm_mul, integral_mul_const]
    rw [integral_sub_right_eq_self (μ := volume) (fun y : ℝ => ‖cut P y‖) (∑ i, x i)]
  simp_rw [he]
  exact (tensor_integrable Q hQ).norm.const_mul _

def phase (b x : ℝ) : ℂ := Real.fourierChar (x*b)

private lemma phase_add (b x y : ℝ) : phase b (x+y) = phase b x * phase b y := by
  simp [phase, add_mul, AddChar.map_add_eq_mul]

private lemma phase_sum (b : ℝ) (x : Point) : phase b (∑ i, x i) = ∏ i, phase b (x i) := by
  have h (s : Finset (Fin 20)) : phase b (∑ i ∈ s, x i) = ∏ i ∈ s, phase b (x i) := by
    induction s using Finset.induction_on with
    | empty => simp [phase]
    | insert i s hi ih => rw [sum_insert hi, prod_insert hi, phase_add, ih]
  exact h univ

private lemma phase_cont (b : ℝ) : Continuous (phase b) := by
  unfold phase
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))

private lemma phase_norm (b x : ℝ) : ‖phase b x‖ = 1 := Circle.norm_coe _

private lemma inv_eq (f : ℝ → ℂ) (b : ℝ) : 𝓕⁻ f b = ∫ x, phase b x * f x := by
  rw [Real.fourierInv_eq]
  simp [phase, RCLike.inner_apply, Circle.smul_def, mul_comm]

theorem transform_physical {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) (b : ℝ) :
    𝓕⁻ (fun n => (physicalIntegral P n Q : ℂ)) b =
      𝓕⁻ (cut P) b * ∏ i, 𝓕⁻ (cut (Q i)) b := by
  simp_rw [inv_eq, physical_eq_slice]
  have hpair : Integrable (fun z : ℝ × Point => phase b z.1 * slice P Q z.1 z.2)
      (volume.prod volume) := by
    apply (slice_integrable Q hP hQ).norm.mono' <|
      (((phase_cont b).measurable.comp measurable_fst).mul (slice_measurable P Q)).aestronglyMeasurable
    exact .of_forall fun _ => by simp [phase_norm]
  simp_rw [← integral_const_mul (phase b _) (fun x => slice P Q _ x)]
  rw [integral_integral_swap (f := fun n x => phase b n * slice P Q n x) hpair]
  have hinner (x : Point) :
      (∫ n, phase b n * slice P Q n x) =
      (∫ n, phase b n * cut P n) * (phase b (∑ i, x i) * tensor Q x) := by
    rw [← integral_mul_const, ← integral_sub_right_eq_self (μ := volume)
      (fun n => phase b n * cut P n * (phase b (∑ i, x i) * tensor Q x)) (∑ i, x i)]
    apply integral_congr_ae
    filter_upwards with n
    have hh := phase_add b (n - ∑ i, x i) (∑ i, x i)
    rw [sub_add_cancel] at hh
    simp only [slice, KawadaQuinticIntegral.residual, hh]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  simp only [phase_sum, tensor, ← prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i x => phase b x * cut (Q i) x)

private lemma cut_bound {R : ℝ} (hR : 1 < R) (x : ℝ) : ‖cut R x‖ ≤ weight (R^5) := by
  have hR4 : 1 < R^5 := one_lt_pow₀ hR (by decide)
  by_cases hx : x ∈ Icc (R^5) ((2*R)^5)
  · simp only [cut, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (weight_pos (hR4.trans_le hx.1))]
    exact weight_anti hR4 hx.1
  · simp [cut, hx, (weight_pos hR4).le]

private lemma transform_cont {R : ℝ} (hR : 1 < R) : Continuous (𝓕⁻ (cut R)) := by
  rw [show (𝓕⁻ (cut R)) = fun b : ℝ => 𝓕 (cut R) (-b) from
    funext (Real.fourierInv_eq_fourier_neg _)]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (cut_integrable hR)).comp continuous_neg

private lemma transform_L2 {R : ℝ} (hR : 1 < R) : MemLp (𝓕⁻ (cut R)) 2 := by
  have hL : MemLp (cut R) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (cut_measurable R).aestronglyMeasurable).mpr
    simpa only [sq] using (cut_integrable hR).norm.mul_bdd
      ((cut_measurable R).norm.aestronglyMeasurable) (.of_forall fun x => by
        simpa only [norm_norm] using cut_bound hR x)
  apply (memLp_two_iff_integrable_sq_norm (transform_cont hR).aestronglyMeasurable).mpr
  simpa only [Real.fourierInv_eq_fourier_neg] using
    (WeightedMoment84.plancherel (cut_integrable hR) hL).1.comp_neg

def spectrum (P : ℝ) (Q : Point) (b : ℝ) : ℂ :=
  𝓕⁻ (cut P) b * ∏ i, 𝓕⁻ (cut (Q i)) b

theorem spectrum_integrable {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) :
    Integrable (spectrum P Q) := by
  let rest (b : ℝ) := ∏ i : Fin 19, 𝓕⁻ (cut (Q i.succ)) b
  have hr : Continuous rest := by
    have hc (i : Fin 19) : Continuous (𝓕⁻ (cut (Q i.succ))) := transform_cont (hQ i.succ)
    unfold rest
    fun_prop
  have hb (b : ℝ) : ‖rest b‖ ≤ ∏ i : Fin 19, ∫ x, ‖cut (Q i.succ) x‖ := by
    simp only [rest, norm_prod]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hfirst := (transform_L2 hP).integrable_mul (transform_L2 (hQ 0))
  convert hfirst.mul_bdd hr.aestronglyMeasurable (.of_forall hb) using 1
  ext b
  simp only [spectrum, Fin.prod_univ_succ, rest, Pi.mul_apply, mul_assoc]

private lemma ae_sum_ne (c : ℝ) : ∀ᵐ x : Point, (∑ i, x i) ≠ c := by
  let S : AffineSubspace ℝ Point :=
    { carrier := {x | (∑ i, x i) = c}
      smul_vsub_vadd_mem' := by
        intro a x y z hx hy hz
        change ∑ i, (a * (x i - y i) + z i) = c
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hx, hy, hz]
        ring }
  have hS : S ≠ ⊤ := by
    intro e
    have hall (x : Point) : ∑ i, x i = c := by
      change x ∈ S
      simp [e]
    have h0 := hall (fun _ => 0)
    have h1 := hall (fun _ => 1)
    simp at h0 h1
    linarith
  rw [ae_iff]
  simp only [not_not]
  have hset : (S : Set Point) = {x | (∑ i, x i) = c} := rfl
  rw [← hset]
  exact Measure.addHaar_affineSubspace volume S hS

theorem continuous_physical {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) :
    Continuous (fun n => (physicalIntegral P n Q : ℂ)) := by
  simp_rw [physical_eq_slice]
  apply continuous_iff_continuousAt.mpr
  intro n
  apply continuousAt_of_dominated (bound := fun x => weight (P^5) * ‖tensor Q x‖)
  · exact .of_forall fun n => ((slice_measurable P Q).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact .of_forall fun t => .of_forall fun x => by
      simpa only [slice, norm_mul] using
        mul_le_mul_of_nonneg_right (cut_bound hP (KawadaQuinticIntegral.residual t x)) (norm_nonneg (tensor Q x))
  · exact (tensor_integrable Q hQ).norm.const_mul _
  · filter_upwards [ae_sum_ne (n-P^5), ae_sum_ne (n-(2*P)^5)] with x hx hy
    have hc : ContinuousAt (cut P) (KawadaQuinticIntegral.residual n x) := by
      apply ContinuousOn.continuousAt_indicator
      · intro t ht
        have ht1 : 1 < t := (one_lt_pow₀ hP (by decide : 5 ≠ 0)).trans_le (interior_subset ht).1
        exact (Complex.continuous_ofReal.continuousAt.comp (weight_cont ht1)).continuousWithinAt
      · have hh : P^5 ≤ (2*P)^5 := by
          gcongr
          linarith
        rw [frontier_Icc hh]
        simp only [mem_insert_iff, mem_singleton_iff, not_or, KawadaQuinticIntegral.residual]
        constructor
        · intro h
          exact hx (by linarith)
        · intro h
          exact hy (by linarith)
    unfold slice
    exact (ContinuousAt.comp (f := fun t : ℝ => t - ∑ i, x i) hc
      (continuousAt_id.sub continuousAt_const)).mul continuousAt_const

/-- Fourier inversion (5.20), expressed through the weighted, compactly supported
densities in fourth-power coordinates. -/
theorem invert_physical {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) (n : ℝ) :
    𝓕 (spectrum P Q) n = (physicalIntegral P n Q : ℂ) := by
  let f (t : ℝ) : ℂ := physicalIntegral P t Q
  have hf : Integrable f := by
    simpa only [f, physical_eq_slice] using (slice_integrable Q hP hQ).integral_prod_left
  have he : 𝓕⁻ f = spectrum P Q := funext (transform_physical Q hP hQ)
  have hs : Integrable (𝓕 f) := by
    have hr : ∀ b, 𝓕 f b = spectrum P Q (-b) := fun b => by
      rw [← he, Real.fourierInv_eq_fourier_neg, neg_neg]
    simpa only [show 𝓕 f = fun b => spectrum P Q (-b) from funext hr] using
      (spectrum_integrable Q hP hQ).comp_neg
  rw [← he]
  exact hf.fourier_fourierInv_eq hs (continuous_physical Q hP hQ).continuousAt

/-- The dyadic logarithmic integral denoted by u_j in (7.24). -/
def dyadicIntegral (R b : ℝ) : ℂ :=
  ∫ x in R..2*R, phase b (x^5) / (Real.log x : ℂ)

theorem transform_cut_eq_dyadic {R : ℝ} (hR : 1 < R) (b : ℝ) :
    𝓕⁻ (cut R) b = dyadicIntegral R b := by
  let g (u : ℝ) := phase b u * (weight u : ℂ)
  have hRle : R ≤ 2*R := by linarith
  have hR4 : R^5 ≤ (2*R)^5 := by gcongr
  have hi : 𝓕⁻ (cut R) b = ∫ u in R^5..(2*R)^5, g u := by
    rw [inv_eq, intervalIntegral.integral_of_le hR4, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with u
    by_cases hu : u ∈ Icc (R^5) ((2*R)^5) <;> simp [cut, g, hu]
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => t^5) (5*x^4) x := by
    simpa using (hasDerivAt_pow 5 x)
  have hg : ContinuousOn g ((fun t : ℝ => t^5) '' uIcc R (2*R)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [uIcc_of_le hRle] at hx
    have hx4 := one_lt_pow₀ (hR.trans_le hx.1) (by decide : 5 ≠ 0)
    exact ((phase_cont b).continuousAt.mul
      (Complex.continuous_ofReal.continuousAt.comp (weight_cont hx4))).continuousWithinAt
  rw [hi, ← intervalIntegral.integral_deriv_smul_comp' (f' := fun x : ℝ => 5*x^4)
    (fun x _ => hder x) (by fun_prop) hg]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hRle] at hx
  have hx1 : 1 < x := hR.trans_le hx.1
  have hx0 : 0 < x := by linarith
  have hxpow : (x^5 : ℝ)^(4/5 : ℝ) = x^4 := by
    rw [← Real.rpow_natCast_mul hx0.le]
    norm_num
  change (5*x^4) • (phase b (x^5) * (weight (x^5) : ℂ)) = _
  rw [weight, hxpow, Real.log_pow, Complex.real_smul]
  push_cast
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hl : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hx1).ne'
  field_simp

theorem fourier_identification {P : ℝ} (Q : Point) (hP : 1 < P) (hQ : ∀ i, 1 < Q i) (n : ℝ) :
    (∫ b : ℝ, phase (-n) b * (dyadicIntegral P b * ∏ i, dyadicIntegral (Q i) b)) =
      (physicalIntegral P n Q : ℂ) := by
  rw [← invert_physical Q hP hQ n, Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with b
  simp only [spectrum, transform_cut_eq_dyadic hP b, fun i => transform_cut_eq_dyadic (hQ i) b,
    phase, mul_neg, Circle.smul_def, smul_eq_mul]

theorem dyadic_cont {R : ℝ} (hR : 1 < R) : Continuous (dyadicIntegral R) := by
  simpa only [show dyadicIntegral R = 𝓕⁻ (cut R) from funext fun b => (transform_cut_eq_dyadic hR b).symm] using transform_cont hR

/-- The Plancherel bound in (7.27), before adjoining the eighteen shorter factors. -/
theorem dyadic_energy {R : ℝ} (hR : 1 < R) :
    Integrable (fun b => ‖dyadicIntegral R b‖^2) ∧
    (∫ b, ‖dyadicIntegral R b‖^2) ≤ 2/(R^3*(Real.log R)^2) := by
  have hr : 0 < R := by linarith
  have hlog := Real.log_pos hR
  have hcap := cut_bound hR
  have hm : AEStronglyMeasurable (cut R) volume := (cut_measurable R).aestronglyMeasurable
  have hcutL2 : MemLp (cut R) 2 := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    simpa only [sq] using (cut_integrable hR).norm.mul_bdd hm.norm (.of_forall fun x => by
      simpa only [norm_norm] using hcap x)
  obtain ⟨hi,he⟩ := WeightedMoment84.plancherel (cut_integrable hR) hcutL2
  have hid (b : ℝ) : dyadicIntegral R b = 𝓕 (cut R) (-b) :=
    (transform_cut_eq_dyadic hR b).symm.trans (Real.fourierInv_eq_fourier_neg _ _)
  simp_rw [hid]
  refine ⟨hi.comp_neg,?_⟩
  rw [integral_neg_eq_self (fun b => ‖𝓕 (cut R) b‖^2),he]
  let A := Icc (R^5) ((2*R)^5)
  have hs : IntegrableOn (fun _ : ℝ => weight (R^5)^2) A :=
    integrableOn_const (hs := isCompact_Icc.measure_ne_top)
  have hh : ∀ x : ℝ, ‖cut R x‖^2 ≤ A.indicator (fun _ => weight (R^5)^2) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcap x) 2
    · simp [A,cut,show x ∉ Icc (R^5) ((2*R)^5) from hx]
  have hle := integral_mono_of_nonneg (ae_of_all _ (fun x => sq_nonneg ‖cut R x‖))
    (hs.integrable_indicator measurableSet_Icc) (.of_forall hh)
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul] at hle
  apply hle.trans
  have hR5 : R^5 ≤ (2*R)^5 := by gcongr <;> linarith
  have hvol : volume.real A = (2*R)^5-R^5 := by
    simp [A,Real.volume_real_Icc_of_le hR5]
  have hW : weight (R^5) = (R^4*(5*Real.log R))⁻¹ := by
    unfold weight
    rw [←Real.rpow_natCast_mul hr.le,show ((5:ℕ):ℝ)*(4/5)=4 by norm_num,Real.log_pow]
    norm_num
  rw [hvol,hW]
  field_simp
  nlinarith only [pow_pos hr 9,pow_pos hlog 2,mul_pos (pow_pos hr 8) (sq_pos_of_pos hlog)]

end
end KawadaQuinticInversion
