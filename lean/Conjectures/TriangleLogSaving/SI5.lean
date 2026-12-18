import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace SI5Aux

private noncomputable def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

private lemma e_eq_cos_sin (x : ℝ) :
    e x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [e, mul_comm, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

private lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  change starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) =
    Complex.exp (Complex.I * ((-x : ℝ) : ℂ))
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_comm]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma continuous_e : Continuous e :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma hasDerivAt_e_mul (a u : ℝ) :
    HasDerivAt (fun t : ℝ => e (a * t)) (Complex.I * (a : ℂ) * e (a * u)) u := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * (a : ℂ) * (t : ℂ))
      (Complex.I * (a : ℂ) * 1) u :=
    (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (a : ℂ))
  have h2 := h1.cexp
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) =
      (fun t : ℝ => e (a * t)) := by
    ext t
    simp only [e, Complex.ofReal_mul, mul_assoc]
  rw [hfun] at h2
  convert h2 using 1
  simp only [e, Complex.ofReal_mul, mul_assoc]
  ring

private lemma integral_e_Icc {h a : ℝ} (ha : a ≠ 0) :
    (∫ u in (-h)..h, e (a * u)) = ((2 * Real.sin (a * h) / a : ℝ) : ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hIa : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero haC
  have hderiv : ∀ u ∈ Set.uIcc (-h) h,
      HasDerivAt (fun t : ℝ => e (a * t) / (Complex.I * (a : ℂ))) (e (a * u)) u := by
    intro u _
    have hd := (hasDerivAt_e_mul a u).div_const (Complex.I * (a : ℂ))
    convert hd using 1
    field_simp [hIa, Complex.I_ne_zero, haC]
  have hint : IntervalIntegrable (fun u : ℝ => e (a * u)) volume (-h) h :=
    (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [show a * (-h) = -(a * h) by ring, e_eq_cos_sin (a * h), e_eq_cos_sin (-(a * h))]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hIa, Complex.I_ne_zero, haC]
  ring

private noncomputable def ψf (h u : ℝ) : ℝ :=
  if |u| ≤ h then Real.cos (Real.pi * u / (2 * h)) else 0

private lemma ψf_eq_clamp {h : ℝ} (hh : 0 < h) (u : ℝ) :
    ψf h u = Real.cos (Real.pi * max (-h) (min h u) / (2 * h)) := by
  unfold ψf
  split_ifs with hu
  · have h1 : -h ≤ u := (abs_le.mp hu).1
    have h2 : u ≤ h := (abs_le.mp hu).2
    rw [min_eq_right h2, max_eq_right h1]
  · have hgt : h < |u| := not_le.mp hu
    rcases lt_abs.mp hgt with hpos | hneg
    · rw [min_eq_left hpos.le, max_eq_right (by linarith)]
      have heq : Real.pi * h / (2 * h) = Real.pi / 2 := by field_simp [hh.ne']
      rw [heq, Real.cos_pi_div_two]
    · have hu_lt : u < -h := by linarith
      rw [min_eq_right (by linarith), max_eq_left hu_lt.le]
      have heq : Real.pi * (-h) / (2 * h) = -(Real.pi / 2) := by field_simp [hh.ne']
      rw [heq, Real.cos_neg, Real.cos_pi_div_two]

private lemma continuous_ψf {h : ℝ} (hh : 0 < h) : Continuous (ψf h) := by
  have heq : ψf h = fun u => Real.cos (Real.pi * max (-h) (min h u) / (2 * h)) :=
    funext (ψf_eq_clamp hh)
  rw [heq]
  exact Real.continuous_cos.comp
    ((continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))).div_const _)

private lemma abs_ψf_le_one (h u : ℝ) : |ψf h u| ≤ 1 := by
  unfold ψf
  split_ifs
  · exact Real.abs_cos_le_one _
  · norm_num

private lemma ψf_eq_zero_of_not_mem_Icc {h u : ℝ} (hu : u ∉ Set.Icc (-h) h) : ψf h u = 0 := by
  unfold ψf
  split_ifs with habs
  · exact False.elim (hu (abs_le.mp habs))
  · rfl

private lemma integrable_of_support_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} {g : ℝ → E} (hg_cont : Continuous g) (hg_supp : ∀ u, u ∉ Set.Icc (-h) h → g u = 0) :
    Integrable g volume := by
  have hcomp : IntegrableOn g (Set.Icc (-h) h) volume :=
    hg_cont.continuousOn.integrableOn_Icc
  rw [← integrableOn_univ]
  have heq : Set.indicator (Set.Icc (-h) h) g = g := by
    ext u
    by_cases hu : u ∈ Set.Icc (-h) h
    · simp [hu]
    · simp [hu, hg_supp u hu]
  rw [← heq]
  exact (integrable_indicator_iff measurableSet_Icc).mpr hcomp |>.integrableOn

private lemma integral_eq_intervalIntegral_of_support_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ} (hh : 0 < h) {g : ℝ → E}
    (hg_supp : ∀ u, u ∉ Set.Icc (-h) h → g u = 0) :
    (∫ u : ℝ, g u) = ∫ u in (-h)..h, g u := by
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hg_supp]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [intervalIntegral.integral_of_le (by linarith)]

private lemma A_eq_intervalIntegral {h : ℝ} (hh : 0 < h) (s : ℝ) :
    (∫ u : ℝ, (ψf h u : ℂ) * e (s * u)) =
      ∫ u in (-h)..h, (Real.cos (Real.pi * u / (2 * h)) : ℂ) * e (s * u) := by
  rw [integral_eq_intervalIntegral_of_support_Icc hh]
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [Set.uIoc_of_le (by linarith : -h ≤ h)] at hu
    have habs : |u| ≤ h := abs_le.mpr ⟨hu.1.le, hu.2⟩
    simp only [ψf, habs, ↓reduceIte]
  · intro u hu
    simp [ψf_eq_zero_of_not_mem_Icc hu]

private lemma norm_A_le_two_mul {h : ℝ} (hh : 0 < h) (s : ℝ) :
    ‖∫ u : ℝ, (ψf h u : ℂ) * e (s * u)‖ ≤ 2 * h := by
  rw [A_eq_intervalIntegral hh s]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := h) (C := 1)
    (f := fun u => (Real.cos (Real.pi * u / (2 * h)) : ℂ) * e (s * u)) (by
      intro u _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
      exact Real.abs_cos_le_one _)
  have habs : |h - -h| = 2 * h := by
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]
    ring
  linarith

private lemma norm_A_le_inv_sq_of_large {h s : ℝ} (hh : 0 < h) (hs : Real.pi / h ≤ |s|) :
    ‖∫ u : ℝ, (ψf h u : ℂ) * e (s * u)‖ ≤ 4 * Real.pi / (3 * h * s ^ 2) := by
  rw [A_eq_intervalIntegral hh s]
  set ω : ℝ := Real.pi / (2 * h) with hω_def
  have hω_pos : 0 < ω := by positivity
  have hs_ge : 2 * ω ≤ |s| := by
    rw [hω_def]
    have : 2 * (Real.pi / (2 * h)) = Real.pi / h := by field_simp [hh.ne']
    linarith
  have hs_pos : 0 < |s| := lt_of_lt_of_le (by linarith) hs_ge
  have hap : s + ω ≠ 0 := by
    intro h0
    have : |s| = ω := by
      have : s = -ω := by linarith
      rw [this, abs_neg, abs_of_pos hω_pos]
    linarith
  have ham : s - ω ≠ 0 := by
    intro h0
    have : |s| = ω := by
      have : s = ω := by linarith
      rw [this, abs_of_pos hω_pos]
    linarith
  have hfun : (fun u : ℝ => (Real.cos (Real.pi * u / (2 * h)) : ℂ) * e (s * u)) =
      fun u => (1 / 2 : ℂ) * (e ((s + ω) * u) + e ((s - ω) * u)) := by
    ext u
    have harg : Real.pi * u / (2 * h) = ω * u := by rw [hω_def]; ring
    rw [harg]
    have hcos : (Real.cos (ω * u) : ℂ) = (1 / 2 : ℂ) * (e (ω * u) + e (-(ω * u))) := by
      rw [e_eq_cos_sin (ω * u), e_eq_cos_sin (-(ω * u))]
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [hcos]
    have h1 : e ((s + ω) * u) = e (ω * u) * e (s * u) := by
      rw [← e_add]; congr 1; ring
    have h2 : e ((s - ω) * u) = e (-(ω * u)) * e (s * u) := by
      rw [← e_add]; congr 1; ring
    rw [h1, h2]
    ring
  have hint1 : IntervalIntegrable (fun u : ℝ => e ((s + ω) * u)) volume (-h) h :=
    (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u : ℝ => e ((s - ω) * u)) volume (-h) h :=
    (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    integral_e_Icc hap, integral_e_Icc ham]
  have hsp : (s + ω) * h = s * h + Real.pi / 2 := by
    rw [hω_def]; field_simp [hh.ne']
  have hsm : (s - ω) * h = s * h - Real.pi / 2 := by
    rw [hω_def]; field_simp [hh.ne']
  rw [hsp, hsm, Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two]
  have hval : (1 / 2 : ℂ) * (((2 * Real.cos (s * h) / (s + ω) : ℝ) : ℂ) +
      ((2 * -Real.cos (s * h) / (s - ω) : ℝ) : ℂ)) =
      ((-(2 * ω * Real.cos (s * h) / (s ^ 2 - ω ^ 2)) : ℝ) : ℂ) := by
    have hsq : s ^ 2 - ω ^ 2 ≠ 0 := by
      have : s ^ 2 - ω ^ 2 = (s + ω) * (s - ω) := by ring
      rw [this]
      exact mul_ne_zero hap ham
    push_cast
    have h1 : (s : ℂ) + (ω : ℂ) ≠ 0 := by exact_mod_cast hap
    have h2 : (s : ℂ) - (ω : ℂ) ≠ 0 := by exact_mod_cast ham
    have h3 : (s : ℂ) ^ 2 - (ω : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hsq
    field_simp [h1, h2, h3]
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_mul]
  have hsq_ge : 3 / 4 * s ^ 2 ≤ s ^ 2 - ω ^ 2 := by
    have h1 : (2 * ω) ^ 2 ≤ |s| ^ 2 := by nlinarith
    rw [sq_abs] at h1
    nlinarith
  have hsq_pos : 0 < s ^ 2 - ω ^ 2 := by
    have : 0 < s ^ 2 := by rw [← sq_abs]; positivity
    linarith
  have h2ω : 2 * ω = Real.pi / h := by rw [hω_def]; field_simp [hh.ne']
  rw [abs_of_pos hsq_pos, abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_pos hω_pos]
  have hnum : 2 * ω * |Real.cos (s * h)| ≤ Real.pi / h := by
    rw [h2ω]
    have hc := Real.abs_cos_le_one (s * h)
    have hpi_h : 0 ≤ Real.pi / h := by positivity
    nlinarith
  have hden : 0 < 3 / 4 * s ^ 2 := by
    have : 0 < s ^ 2 := by rw [← sq_abs]; positivity
    linarith
  calc
    2 * ω * |Real.cos (s * h)| / (s ^ 2 - ω ^ 2)
        ≤ (Real.pi / h) / (3 / 4 * s ^ 2) :=
          div_le_div₀ (by positivity) hnum hden hsq_ge
    _ = 4 * Real.pi / (3 * h * s ^ 2) := by
          field_simp [hh.ne']

private lemma exists_bound_A {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖∫ u : ℝ, (ψf h u : ℂ) * e (s * u)‖ ≤ C * (1 + s ^ 2)⁻¹ := by
  let C1 : ℝ := 2 * h * (1 + (Real.pi / h) ^ 2)
  let C2 : ℝ := 4 * Real.pi / (3 * h) * (1 + (h / Real.pi) ^ 2)
  refine ⟨max C1 C2, le_trans (by positivity : 0 ≤ C1) (le_max_left _ _), fun s => ?_⟩
  have hpos1 : 0 < 1 + s ^ 2 := by positivity
  by_cases hs : |s| ≤ Real.pi / h
  · have h1 := norm_A_le_two_mul hh s
    have hsq : s ^ 2 ≤ (Real.pi / h) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg s]) hs
    have h2 : 2 * h ≤ C1 * (1 + s ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ hpos1]
      dsimp only [C1]
      nlinarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hgt : Real.pi / h ≤ |s| := (not_le.mp hs).le
    have h1 := norm_A_le_inv_sq_of_large hh hgt
    have hpih_pos : 0 < Real.pi / h := by positivity
    have hs_pos : 0 < s ^ 2 := by
      rw [← sq_abs]
      have : 0 < |s| := lt_of_lt_of_le hpih_pos hgt
      positivity
    have hinv_le : (1 : ℝ) ≤ (h / Real.pi) ^ 2 * s ^ 2 := by
      have hsq : (Real.pi / h) ^ 2 ≤ s ^ 2 := by
        have hsq' : (Real.pi / h) ^ 2 ≤ |s| ^ 2 := by nlinarith
        rwa [sq_abs] at hsq'
      have hprod : (h / Real.pi) ^ 2 * (Real.pi / h) ^ 2 = 1 := by
        field_simp [hh.ne', Real.pi_ne_zero]
      nlinarith [show (0 : ℝ) ≤ (h / Real.pi) ^ 2 by positivity]
    have h2 : 4 * Real.pi / (3 * h * s ^ 2) ≤ C2 * (1 + s ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ hpos1]
      dsimp only [C2]
      have hmul : 4 * Real.pi / (3 * h * s ^ 2) * (1 + s ^ 2) =
          4 * Real.pi / (3 * h) * (s ^ 2)⁻¹ * (1 + s ^ 2) := by
        field_simp [hh.ne', hs_pos.ne']
      rw [hmul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_mul_le_iff₀ hs_pos]
      nlinarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

private lemma continuous_A {h : ℝ} (hh : 0 < h) :
    Continuous (fun s : ℝ => ∫ u : ℝ, (ψf h u : ℂ) * e (s * u)) := by
  refine continuous_of_dominated (bound := fun u : ℝ => if u ∈ Set.Icc (-h) h then (1 : ℝ) else 0)
    ?_ ?_ ?_ ?_
  · intro s
    exact ((Complex.continuous_ofReal.comp (continuous_ψf hh)).mul
      (continuous_e.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · intro s
    filter_upwards with u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
    by_cases hu : u ∈ Set.Icc (-h) h
    · simp only [hu, ↓reduceIte]
      exact abs_ψf_le_one h u
    · simp only [hu, ↓reduceIte, ψf_eq_zero_of_not_mem_Icc hu, abs_zero, le_refl]
  · have h_ind : (fun u : ℝ => if u ∈ Set.Icc (-h) h then (1 : ℝ) else 0) =
        Set.indicator (Set.Icc (-h) h) (fun _ => (1 : ℝ)) := by
      ext u; simp [Set.indicator]
    rw [h_ind, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp [Real.volume_Icc])
  · filter_upwards with u
    exact continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const))

private lemma integrable_A {h : ℝ} (hh : 0 < h) :
    Integrable (fun s : ℝ => ∫ u : ℝ, (ψf h u : ℂ) * e (s * u)) volume := by
  obtain ⟨C, _, hC⟩ := exists_bound_A hh
  refine (integrable_inv_one_add_sq.const_mul C).mono' (continuous_A hh).aestronglyMeasurable ?_
  filter_upwards with s
  exact hC s

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj', Complex.ofReal_pow]

private lemma plancherel_of_continuous {G : ℝ → ℂ} (hG_cont : Continuous G)
    (hG_int : Integrable G volume) (hFG_int : Integrable (𝓕 G) volume) :
    (∫ w : ℝ, ‖𝓕 G w‖ ^ 2) = ∫ u : ℝ, ‖G u‖ ^ 2 := by
  have hF_eq : ∀ w : ℝ, 𝓕 G w = ∫ u : ℝ, G u * e (-(2 * Real.pi * w) * u) := by
    intro w
    rw [Real.fourier_eq']
    congr 1
    ext u
    rw [smul_eq_mul, mul_comm, e]
    congr 2
    rw [Real.inner_apply]
    push_cast
    ring
  have hstar_F : ∀ w : ℝ, star (𝓕 G w) = ∫ u : ℝ, star (G u) * e ((2 * Real.pi * w) * u) := by
    intro w
    rw [hF_eq w]
    change starRingEnd ℂ (∫ u : ℝ, G u * e (-(2 * Real.pi * w) * u)) = _
    rw [← integral_conj]
    congr 1
    ext u
    rw [map_mul]
    change star (G u) * star (e (-(2 * Real.pi * w) * u)) = _
    rw [star_e]
    congr 2
    ring
  have hprod_int : Integrable (Function.uncurry fun w u : ℝ =>
      𝓕 G w * (star (G u) * e ((2 * Real.pi * w) * u))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun w u : ℝ =>
        𝓕 G w * (star (G u) * e ((2 * Real.pi * w) * u))) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => 𝓕 G p.1) (volume.prod volume) :=
        hFG_int.aestronglyMeasurable.comp_fst
      have h2 : Continuous (fun p : ℝ × ℝ => star (G p.2) * e ((2 * Real.pi * p.1) * p.2)) :=
        (Complex.conjCLE.continuous.comp (hG_cont.comp continuous_snd)).mul
          (continuous_e.comp ((continuous_const.mul continuous_fst).mul continuous_snd))
      exact h1.mul h2.aestronglyMeasurable
    refine (hFG_int.norm.mul_prod hG_int.norm).mono' hmeas ?_
    filter_upwards with ⟨w, u⟩
    simp only [Function.uncurry_apply_pair, norm_mul, norm_star, norm_e, mul_one, le_refl]
  have hlhs_int : Integrable (fun w : ℝ => ‖𝓕 G w‖ ^ 2) volume := by
    have hM : ∀ w : ℝ, ‖𝓕 G w‖ ≤ ∫ u : ℝ, ‖G u‖ := fun w =>
      Real.norm_fourier_le_integral_norm G w
    refine (hFG_int.norm.const_mul (∫ u : ℝ, ‖G u‖)).mono'
      (hFG_int.norm.aestronglyMeasurable.pow 2) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hM w) (norm_nonneg _)
  have hlhs : ((∫ w : ℝ, ‖𝓕 G w‖ ^ 2 : ℝ) : ℂ) = ∫ w : ℝ, 𝓕 G w * star (𝓕 G w) := by
    rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hlhs_int]
    congr 1
    ext w
    rw [Complex.ofRealCLM_apply, mul_star_eq_norm_sq]
  have hstep1 : (∫ w : ℝ, 𝓕 G w * star (𝓕 G w)) =
      ∫ w : ℝ, ∫ u : ℝ, 𝓕 G w * (star (G u) * e ((2 * Real.pi * w) * u)) := by
    congr 1
    ext w
    rw [hstar_F w, integral_const_mul]
  have hstep2 : (∫ w : ℝ, ∫ u : ℝ, 𝓕 G w * (star (G u) * e ((2 * Real.pi * w) * u))) =
      ∫ u : ℝ, ∫ w : ℝ, 𝓕 G w * (star (G u) * e ((2 * Real.pi * w) * u)) :=
    integral_integral_swap hprod_int
  have hstep3 : (∫ u : ℝ, ∫ w : ℝ, 𝓕 G w * (star (G u) * e ((2 * Real.pi * w) * u))) =
      ∫ u : ℝ, star (G u) * 𝓕⁻ (𝓕 G) u := by
    congr 1
    ext u
    have hre : (fun w : ℝ => 𝓕 G w * (star (G u) * e ((2 * Real.pi * w) * u))) =
        fun w => star (G u) * (Complex.exp ((↑(2 * Real.pi * inner ℝ w u) * Complex.I)) • 𝓕 G w) := by
      ext w
      rw [smul_eq_mul, Real.inner_apply, e]
      have hexp : Complex.exp ((↑(2 * Real.pi * (w * u)) * Complex.I)) =
          Complex.exp (Complex.I * ↑(2 * Real.pi * w * u)) := by
        congr 1; push_cast; ring
      rw [hexp]
      ring
    rw [hre, integral_const_mul, ← Real.fourierInv_eq']
  have hinv : 𝓕⁻ (𝓕 G) = G := hG_cont.fourierInv_fourier_eq hG_int hFG_int
  have hstep4 : (∫ u : ℝ, star (G u) * 𝓕⁻ (𝓕 G) u) = ((∫ u : ℝ, ‖G u‖ ^ 2 : ℝ) : ℂ) := by
    rw [hinv]
    have hrhs_int : Integrable (fun u : ℝ => ‖G u‖ ^ 2) volume := by
      have hG_inv : ∀ u, ‖G u‖ ≤ ∫ w : ℝ, ‖𝓕 G w‖ := by
        intro u
        have h1 : G u = 𝓕⁻ (𝓕 G) u := (congrFun hinv u).symm
        rw [h1, Real.fourierInv_eq_fourier_neg]
        exact Real.norm_fourier_le_integral_norm (𝓕 G) (-u)
      refine (hG_int.norm.const_mul (∫ w : ℝ, ‖𝓕 G w‖)).mono'
        (hG_int.norm.aestronglyMeasurable.pow 2) ?_
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hG_inv u) (norm_nonneg _)
    rw [← Complex.ofRealCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hrhs_int]
    congr 1
    ext u
    rw [Complex.ofRealCLM_apply, mul_comm, mul_star_eq_norm_sq]
  exact Complex.ofReal_injective (hlhs.trans (hstep1.trans (hstep2.trans (hstep3.trans hstep4))))

private lemma norm_sub_unit_star_sq (u₀ z : ℂ) (hu₀ : ‖u₀‖ = 1) :
    ‖z - u₀ * star z‖ ^ 2 = 2 * ‖z‖ ^ 2 - 2 * (star u₀ * z ^ 2).re := by
  have hmul : ((‖z - u₀ * star z‖ ^ 2 : ℝ) : ℂ) = (z - u₀ * star z) * star (z - u₀ * star z) :=
    (mul_star_eq_norm_sq _).symm
  have hnorm_u : u₀ * star u₀ = 1 := by
    rw [mul_star_eq_norm_sq, hu₀]
    norm_num
  have hnorm_z : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := mul_star_eq_norm_sq z
  have hexp : (z - u₀ * star z) * star (z - u₀ * star z) =
      2 * ((‖z‖ ^ 2 : ℝ) : ℂ) - star u₀ * z ^ 2 - star (star u₀ * z ^ 2) := by
    simp only [star_sub, star_mul, star_pow, star_star]
    calc
      (z - u₀ * star z) * (star z - z * star u₀)
          = z * star z + (u₀ * star u₀) * (z * star z) - star u₀ * z ^ 2 -
              (star z) ^ 2 * u₀ := by ring
      _ = 2 * ((‖z‖ ^ 2 : ℝ) : ℂ) - star u₀ * z ^ 2 - (star z) ^ 2 * u₀ := by
          rw [hnorm_u, one_mul, hnorm_z]; ring
  have hre := congrArg Complex.re (hmul.trans hexp)
  have h2re : (2 * ((‖z‖ ^ 2 : ℝ) : ℂ)).re = 2 * ‖z‖ ^ 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [Complex.ofReal_re, Complex.sub_re, Complex.sub_re, h2re] at hre
  have hstar_re : (star (star u₀ * z ^ 2)).re = (star u₀ * z ^ 2).re :=
    Complex.conj_re (star u₀ * z ^ 2)
  linarith

private lemma star_e_arg_mul (Z : ℂ) : star (e (Complex.arg Z)) * Z = (‖Z‖ : ℂ) := by
  conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I Z]
  rw [star_e, e]
  have hexp : Complex.exp (Complex.I * ((-Complex.arg Z : ℝ) : ℂ)) *
      Complex.exp ((Complex.arg Z : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * ((-Complex.arg Z : ℝ) : ℂ) + (Complex.arg Z : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  calc
    Complex.exp (Complex.I * ((-Complex.arg Z : ℝ) : ℂ)) *
        ((‖Z‖ : ℂ) * Complex.exp ((Complex.arg Z : ℂ) * Complex.I))
        = (‖Z‖ : ℂ) * (Complex.exp (Complex.I * ((-Complex.arg Z : ℝ) : ℂ)) *
            Complex.exp ((Complex.arg Z : ℂ) * Complex.I)) := by ring
    _ = (‖Z‖ : ℂ) := by rw [hexp, mul_one]

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun u : ℝ => ∑ i ∈ s, g i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hsum : (fun u : ℝ => ∑ i ∈ insert a s, g i u) =
          fun u => g a u + ∑ i ∈ s, g i u := by
        ext u; exact Finset.sum_insert ha
      rw [hsum]
      exact (hg a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (g : ι → ℝ → E) (hg : ∀ i ∈ s, Integrable (g i) volume) :
    Integrable (fun u : ℝ => ∑ i ∈ s, g i u) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hsum : (fun u : ℝ => ∑ i ∈ insert a s, g i u) =
          fun u => g a u + ∑ i ∈ s, g i u := by
        ext u; exact Finset.sum_insert ha
      rw [hsum]
      exact (hg a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (g : ι → ℝ → E) (hg : ∀ i ∈ s, Integrable (g i) volume) :
    (∫ u : ℝ, ∑ i ∈ s, g i u) = ∑ i ∈ s, ∫ u : ℝ, g i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hsum : (fun u : ℝ => ∑ i ∈ insert a s, g i u) =
          fun u => g a u + ∑ i ∈ s, g i u := by
        ext u; exact Finset.sum_insert ha
      rw [hsum, integral_add (hg a (Finset.mem_insert_self _ _))
        (integrable_finset_sum_aux s g fun i hi => hg i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

end SI5Aux

theorem Conjectures.TriangleLogSaving.SI5 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (n : ℕ) (h d : ℝ) (b : Fin n → ℂ) (ξ : Fin n → ℝ), 0 < h → 0 < d →
let ψ : ℝ → ℝ := fun u => if |u| ≤ h then Real.cos (Real.pi*u/(2*h)) else 0
let f : ℝ → ℂ := fun u => ∑ i, b i*e (ξ i*u)
let M : ℝ := ∫ u : ℝ, (ψ u)^2*‖f u‖^2
let Z : ℂ := ∫ u : ℝ, (ψ u:ℂ)^2*(f u)^2
let A : ℝ → ℂ := fun s => ∫ u : ℝ, (ψ u:ℂ)*e (s*u)
let H : ℝ → ℂ := fun s => ∑ i, b i*A (ξ i-s)
let P := {s : ℝ | ∀ i, d ≤ |ξ i+s|}
let T : ℝ → ℝ := fun s => ∑ i, ‖b i‖*‖A (ξ i+s)‖
(∫ s : ℝ, ‖H s-e (Complex.arg Z)*star (H (-s))‖^2) = 4*Real.pi*(M-‖Z‖) ∧
(∫ s in P, ‖H s‖^2) ≤ 8*Real.pi*(M-‖Z‖)+2*(∫ s in P, T s^2)) := by
  dsimp only
  intro n h d b ξ hh _hd
  set e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ)) with he_def
  set ψ : ℝ → ℝ := fun u => if |u| ≤ h then Real.cos (Real.pi * u / (2 * h)) else 0 with hψ_def
  set f : ℝ → ℂ := fun u => ∑ i, b i * e (ξ i * u) with hf_def
  set M : ℝ := ∫ u : ℝ, (ψ u) ^ 2 * ‖f u‖ ^ 2 with hM_def
  set Z : ℂ := ∫ u : ℝ, (ψ u : ℂ) ^ 2 * (f u) ^ 2 with hZ_def
  set A : ℝ → ℂ := fun s => ∫ u : ℝ, (ψ u : ℂ) * e (s * u) with hA_def
  set H : ℝ → ℂ := fun s => ∑ i, b i * A (ξ i - s) with hH_def
  set P : Set ℝ := {s : ℝ | ∀ i, d ≤ |ξ i + s|} with hP_def
  set T : ℝ → ℝ := fun s => ∑ i, ‖b i‖ * ‖A (ξ i + s)‖ with hT_def
  have he_add : ∀ x y : ℝ, e (x + y) = e x * e y := SI5Aux.e_add
  have hstar_e : ∀ x : ℝ, star (e x) = e (-x) := SI5Aux.star_e
  have hnorm_e : ∀ x : ℝ, ‖e x‖ = 1 := SI5Aux.norm_e
  have hstar_e_arg : star (e (Complex.arg Z)) * Z = (‖Z‖ : ℂ) := SI5Aux.star_e_arg_mul Z
  have hψ_cont : Continuous ψ := SI5Aux.continuous_ψf hh
  have hf_cont : Continuous f :=
    SI5Aux.continuous_finset_sum_aux Finset.univ (fun i u => b i * e (ξ i * u)) fun i _ =>
      continuous_const.mul (SI5Aux.continuous_e.comp (continuous_const.mul continuous_id))
  have hA_int : Integrable A volume := SI5Aux.integrable_A hh
  have hA_bdd : ∀ s : ℝ, ‖A s‖ ≤ 2 * h := SI5Aux.norm_A_le_two_mul hh
  have hH_eq : ∀ s : ℝ, H s = ∫ u : ℝ, (ψ u : ℂ) * f u * e (-s * u) := by
    intro s
    have hsum_int : ∀ i : Fin n,
        Integrable (fun u : ℝ => b i * ((ψ u : ℂ) * e ((ξ i - s) * u))) volume := by
      intro i
      refine SI5Aux.integrable_of_support_Icc (h := h) ?_ ?_
      · exact continuous_const.mul ((Complex.continuous_ofReal.comp hψ_cont).mul
          (SI5Aux.continuous_e.comp (continuous_const.mul continuous_id)))
      · intro u hu
        have h0 : ψ u = 0 := SI5Aux.ψf_eq_zero_of_not_mem_Icc hu
        simp [h0]
    calc
      H s = ∑ i, b i * ∫ u : ℝ, (ψ u : ℂ) * e ((ξ i - s) * u) := rfl
      _ = ∑ i, ∫ u : ℝ, b i * ((ψ u : ℂ) * e ((ξ i - s) * u)) := by
          congr 1; ext i; rw [integral_const_mul]
      _ = ∫ u : ℝ, ∑ i, b i * ((ψ u : ℂ) * e ((ξ i - s) * u)) :=
          (SI5Aux.integral_finset_sum_aux Finset.univ _ fun i _ => hsum_int i).symm
      _ = ∫ u : ℝ, (ψ u : ℂ) * f u * e (-s * u) := by
          congr 1; ext u
          simp only [hf_def, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hexp : e ((ξ i - s) * u) = e (ξ i * u) * e (-s * u) := by
            rw [← he_add]; congr 1; ring
          rw [hexp]; ring
  have hstar_H : ∀ s : ℝ, star (H (-s)) = ∫ u : ℝ, (ψ u : ℂ) * star (f u) * e (-s * u) := by
    intro s
    rw [hH_eq (-s)]
    change starRingEnd ℂ (∫ u : ℝ, (ψ u : ℂ) * f u * e (-(-s) * u)) = _
    rw [← integral_conj]
    congr 1
    ext u
    simp only [map_mul, Complex.conj_ofReal, neg_neg]
    change (ψ u : ℂ) * star (f u) * star (e (s * u)) = _
    rw [hstar_e]
    congr 2
    ring
  set u₀ : ℂ := e (Complex.arg Z) with hu₀_def
  have hu₀_norm : ‖u₀‖ = 1 := hnorm_e (Complex.arg Z)
  set G : ℝ → ℂ := fun u => (ψ u : ℂ) * (f u - u₀ * star (f u)) with hG_def
  set D : ℝ → ℂ := fun s => H s - u₀ * star (H (-s)) with hD_def
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp hψ_cont).mul
      (hf_cont.sub (continuous_const.mul (Complex.conjCLE.continuous.comp hf_cont)))
  have hG_int : Integrable G volume := by
    refine SI5Aux.integrable_of_support_Icc (h := h) hG_cont ?_
    intro u hu
    have h0 : ψ u = 0 := SI5Aux.ψf_eq_zero_of_not_mem_Icc hu
    simp [hG_def, h0]
  have hD_eq : ∀ s : ℝ, D s = ∫ u : ℝ, G u * e (-s * u) := by
    intro s
    have h1_int : Integrable (fun u : ℝ => (ψ u : ℂ) * f u * e (-s * u)) volume := by
      refine SI5Aux.integrable_of_support_Icc (h := h) ?_ ?_
      · exact ((Complex.continuous_ofReal.comp hψ_cont).mul hf_cont).mul
          (SI5Aux.continuous_e.comp (continuous_const.mul continuous_id))
      · intro u hu; have h0 : ψ u = 0 := SI5Aux.ψf_eq_zero_of_not_mem_Icc hu; simp [h0]
    have h2_int : Integrable (fun u : ℝ => u₀ * ((ψ u : ℂ) * star (f u) * e (-s * u))) volume := by
      refine SI5Aux.integrable_of_support_Icc (h := h) ?_ ?_
      · exact continuous_const.mul (((Complex.continuous_ofReal.comp hψ_cont).mul
          (Complex.conjCLE.continuous.comp hf_cont)).mul
          (SI5Aux.continuous_e.comp (continuous_const.mul continuous_id)))
      · intro u hu; have h0 : ψ u = 0 := SI5Aux.ψf_eq_zero_of_not_mem_Icc hu; simp [h0]
    dsimp only [D]
    rw [hH_eq s, hstar_H s, ← integral_const_mul, ← integral_sub h1_int h2_int]
    congr 1; ext u; dsimp only [G]; ring
  have hFG_eq : ∀ w : ℝ, 𝓕 G w = D (2 * Real.pi * w) := by
    intro w
    rw [Real.fourier_eq', hD_eq (2 * Real.pi * w)]
    congr 1; ext u
    rw [smul_eq_mul, mul_comm, Real.inner_apply, he_def]
    congr 2; push_cast; ring
  have hH_int : Integrable H volume := by
    refine SI5Aux.integrable_finset_sum_aux Finset.univ _ fun i _ => ?_
    have hshift : Integrable (fun s : ℝ => A (ξ i - s)) volume := by
      have h1 : Integrable (fun s : ℝ => A (-s)) volume := hA_int.comp_neg
      have h2 : Integrable (fun s : ℝ => A (-(s - ξ i))) volume := h1.comp_sub_right (ξ i)
      refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
      exact congrArg A (by ring)
    exact hshift.const_mul (b i)
  have hD_int : Integrable D volume := by
    have hneg : Integrable (fun s : ℝ => star (H (-s))) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hH_int.comp_neg
    exact hH_int.sub (hneg.const_mul u₀)
  have hFG_int : Integrable (𝓕 G) volume := by
    have heq : 𝓕 G = fun w : ℝ => D (2 * Real.pi * w) := funext hFG_eq
    rw [heq]
    exact hD_int.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hPlanch := SI5Aux.plancherel_of_continuous hG_cont hG_int hFG_int
  have hscale : (∫ s : ℝ, ‖D s‖ ^ 2) = 2 * Real.pi * ∫ u : ℝ, ‖G u‖ ^ 2 := by
    have hcomp := Measure.integral_comp_mul_left (fun s : ℝ => ‖D s‖ ^ 2) (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), smul_eq_mul] at hcomp
    have hlhs : (∫ w : ℝ, ‖D (2 * Real.pi * w)‖ ^ 2) = ∫ w : ℝ, ‖𝓕 G w‖ ^ 2 := by
      congr 1; ext w; rw [hFG_eq w]
    rw [hlhs, hPlanch] at hcomp
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc
      (∫ s : ℝ, ‖D s‖ ^ 2) = 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖D s‖ ^ 2) := by
        field_simp [h2pi]
      _ = 2 * Real.pi * ∫ u : ℝ, ‖G u‖ ^ 2 := by rw [← hcomp]
  have hM_int : Integrable (fun u : ℝ => (ψ u) ^ 2 * ‖f u‖ ^ 2) volume := by
    refine SI5Aux.integrable_of_support_Icc (h := h) ?_ ?_
    · exact (hψ_cont.pow 2).mul (hf_cont.norm.pow 2)
    · intro u hu; have h0 : ψ u = 0 := SI5Aux.ψf_eq_zero_of_not_mem_Icc hu; simp [h0]
  have hZ_int : Integrable (fun u : ℝ => (ψ u : ℂ) ^ 2 * (f u) ^ 2) volume := by
    refine SI5Aux.integrable_of_support_Icc (h := h) ?_ ?_
    · exact ((Complex.continuous_ofReal.comp hψ_cont).pow 2).mul (hf_cont.pow 2)
    · intro u hu; have h0 : ψ u = 0 := SI5Aux.ψf_eq_zero_of_not_mem_Icc hu; simp [h0]
  have hG_sq_eval : (∫ u : ℝ, ‖G u‖ ^ 2) = 2 * (M - ‖Z‖) := by
    have hpt : ∀ u : ℝ, ‖G u‖ ^ 2 =
        2 * ((ψ u) ^ 2 * ‖f u‖ ^ 2) -
          2 * (star u₀ * ((ψ u : ℂ) ^ 2 * (f u) ^ 2)).re := by
      intro u
      have h1 : ‖G u‖ ^ 2 = (ψ u) ^ 2 * ‖f u - u₀ * star (f u)‖ ^ 2 := by
        dsimp only [G]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1, SI5Aux.norm_sub_unit_star_sq u₀ (f u) hu₀_norm]
      have hre_pull : (star u₀ * ((ψ u : ℂ) ^ 2 * (f u) ^ 2)).re =
          (ψ u) ^ 2 * (star u₀ * (f u) ^ 2).re := by
        have hEq : star u₀ * ((ψ u : ℂ) ^ 2 * (f u) ^ 2) =
            (((ψ u) ^ 2 : ℝ) : ℂ) * (star u₀ * (f u) ^ 2) := by
          push_cast; ring
        rw [hEq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre_pull]
      ring
    have hre_int : Integrable (fun u : ℝ => (star u₀ * ((ψ u : ℂ) ^ 2 * (f u) ^ 2)).re) volume :=
      Complex.reCLM.integrable_comp (hZ_int.const_mul (star u₀))
    calc
      (∫ u : ℝ, ‖G u‖ ^ 2)
          = ∫ u : ℝ, (2 * ((ψ u) ^ 2 * ‖f u‖ ^ 2) -
              2 * (star u₀ * ((ψ u : ℂ) ^ 2 * (f u) ^ 2)).re) := by
              congr 1; ext u; exact hpt u
      _ = (∫ u : ℝ, 2 * ((ψ u) ^ 2 * ‖f u‖ ^ 2)) -
            (∫ u : ℝ, 2 * (star u₀ * ((ψ u : ℂ) ^ 2 * (f u) ^ 2)).re) :=
            integral_sub (hM_int.const_mul 2) (hre_int.const_mul 2)
      _ = 2 * M - 2 * (∫ u : ℝ, (star u₀ * ((ψ u : ℂ) ^ 2 * (f u) ^ 2)).re) := by
            rw [integral_const_mul, integral_const_mul]
      _ = 2 * M - 2 * (star u₀ * Z).re := by
            congr 2
            have hcomm := Complex.reCLM.integral_comp_comm (hZ_int.const_mul (star u₀))
            rw [integral_const_mul] at hcomm
            exact hcomm
      _ = 2 * (M - ‖Z‖) := by
            rw [hu₀_def, hstar_e_arg, Complex.ofReal_re]
            ring
  have hpart1 : (∫ s : ℝ, ‖D s‖ ^ 2) = 4 * Real.pi * (M - ‖Z‖) := by
    rw [hscale, hG_sq_eval]
    ring
  refine ⟨hpart1, ?_⟩
  have hH_bdd : ∀ s : ℝ, ‖H s‖ ≤ ∑ i : Fin n, ‖b i‖ * (2 * h) := by
    intro s
    calc
      ‖H s‖ = ‖∑ i, b i * A (ξ i - s)‖ := rfl
      _ ≤ ∑ i, ‖b i * A (ξ i - s)‖ := norm_sum_le _ _
      _ = ∑ i, ‖b i‖ * ‖A (ξ i - s)‖ := by simp only [norm_mul]
      _ ≤ ∑ i, ‖b i‖ * (2 * h) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA_bdd _) (norm_nonneg _)
  set B : ℝ := ∑ i : Fin n, ‖b i‖ * (2 * h) with hB_def
  have hH_sq_int : Integrable (fun s : ℝ => ‖H s‖ ^ 2) volume := by
    refine (hH_int.norm.const_mul B).mono' (hH_int.norm.aestronglyMeasurable.pow 2) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hH_bdd s) (norm_nonneg _)
  have hD_bdd : ∀ s : ℝ, ‖D s‖ ≤ 2 * B := by
    intro s
    have h1 := norm_sub_le (H s) (u₀ * star (H (-s)))
    rw [norm_mul, hu₀_norm, one_mul, norm_star] at h1
    linarith [hH_bdd s, hH_bdd (-s)]
  have hD_sq_int : Integrable (fun s : ℝ => ‖D s‖ ^ 2) volume := by
    refine (hD_int.norm.const_mul (2 * B)).mono' (hD_int.norm.aestronglyMeasurable.pow 2) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hD_bdd s) (norm_nonneg _)
  have hT_int : Integrable T volume := by
    refine SI5Aux.integrable_finset_sum_aux Finset.univ _ fun i _ => ?_
    have hshift : Integrable (fun s : ℝ => ‖A (ξ i + s)‖) volume := by
      have h1 : Integrable (fun s : ℝ => ‖A (s + ξ i)‖) volume := hA_int.norm.comp_add_right (ξ i)
      refine h1.congr (Filter.Eventually.of_forall fun s => ?_)
      exact congrArg (fun x => ‖A x‖) (by ring)
    exact hshift.const_mul ‖b i‖
  have hT_nonneg : ∀ s : ℝ, 0 ≤ T s := fun s =>
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT_bdd : ∀ s : ℝ, T s ≤ B := fun s =>
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA_bdd _) (norm_nonneg _)
  have hT_sq_int : Integrable (fun s : ℝ => T s ^ 2) volume := by
    refine (hT_int.const_mul B).mono' (hT_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hT_bdd s) (hT_nonneg s)
  have hpt_le : ∀ s : ℝ, ‖H s‖ ^ 2 ≤ 2 * ‖D s‖ ^ 2 + 2 * T s ^ 2 := by
    intro s
    have hH_split : H s = D s + u₀ * star (H (-s)) := by dsimp only [D]; ring
    have htri : ‖H s‖ ≤ ‖D s‖ + ‖H (-s)‖ := by
      calc
        ‖H s‖ = ‖D s + u₀ * star (H (-s))‖ := by rw [hH_split]
        _ ≤ ‖D s‖ + ‖u₀ * star (H (-s))‖ := norm_add_le _ _
        _ = ‖D s‖ + ‖H (-s)‖ := by rw [norm_mul, hu₀_norm, one_mul, norm_star]
    have hHm_le_T : ‖H (-s)‖ ≤ T s := by
      calc
        ‖H (-s)‖ = ‖∑ i, b i * A (ξ i - (-s))‖ := rfl
        _ ≤ ∑ i, ‖b i * A (ξ i - (-s))‖ := norm_sum_le _ _
        _ = T s := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, sub_neg_eq_add]
    have hle : ‖H s‖ ≤ ‖D s‖ + T s := by linarith
    have hsq : ‖H s‖ ^ 2 ≤ (‖D s‖ + T s) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (H s), norm_nonneg (D s), hT_nonneg s]) hle
    nlinarith [sq_nonneg (‖D s‖ - T s)]
  have hrhs_int : Integrable (fun s : ℝ => 2 * ‖D s‖ ^ 2 + 2 * T s ^ 2) volume :=
    (hD_sq_int.const_mul 2).add (hT_sq_int.const_mul 2)
  calc
    (∫ s in P, ‖H s‖ ^ 2)
        ≤ ∫ s in P, (2 * ‖D s‖ ^ 2 + 2 * T s ^ 2) :=
          integral_mono hH_sq_int.integrableOn hrhs_int.integrableOn hpt_le
    _ = 2 * (∫ s in P, ‖D s‖ ^ 2) + 2 * (∫ s in P, T s ^ 2) := by
          rw [integral_add (hD_sq_int.const_mul 2).integrableOn (hT_sq_int.const_mul 2).integrableOn,
            integral_const_mul, integral_const_mul]
    _ ≤ 2 * (∫ s : ℝ, ‖D s‖ ^ 2) + 2 * (∫ s in P, T s ^ 2) := by
          have hset : (∫ s in P, ‖D s‖ ^ 2) ≤ ∫ s : ℝ, ‖D s‖ ^ 2 :=
            setIntegral_le_integral hD_sq_int (Filter.Eventually.of_forall fun s => sq_nonneg _)
          linarith
    _ = 8 * Real.pi * (M - ‖Z‖) + 2 * (∫ s in P, T s ^ 2) := by
          rw [hpart1]
          ring
