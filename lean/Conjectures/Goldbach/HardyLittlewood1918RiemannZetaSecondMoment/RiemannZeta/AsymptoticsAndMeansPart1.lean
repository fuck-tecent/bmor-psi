import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.Transforms
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.Summation.EulerMaclaurin
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.DirichletSeries.VerticalOrder
open Complex Real Filter MeasureTheory Set Asymptotics
open scoped Topology Nat ComplexConjugate
open AnalyticNumberTheory.AnalyticTools
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.RiemannZeta

section Helpers

lemma smAM_isPathConnected_re_gt_sdiff_one' {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    IsPathConnected {s : ℂ | σ₀ < s.re ∧ s ≠ 1} := by
  let U : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s ≠ 1}
  have h2 : (2 : ℂ) ∈ U := ⟨by norm_num; linarith, by norm_num⟩
  refine ⟨(2 : ℂ), h2, fun {z} hz ↦ ?_⟩
  have hz_re : σ₀ < z.re := hz.1
  have hz_ne : z ≠ 1 := hz.2
  by_cases him : z.im ≠ 0
  · let γ : unitInterval → ℂ := fun t ↦ ((1 - (t : ℝ) : ℝ) : ℂ) * 2 + ((t : ℝ) : ℂ) * z
    refine ⟨⟨⟨γ, by fun_prop⟩, by simp [γ], by simp [γ]⟩, fun t ↦ ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨?_, ?_⟩
    · change σ₀ < (γ t).re
      simp only [γ, add_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, sub_zero,
        zero_mul]
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · rw [← ht_zero]; linarith
      · have h1 : (1 - (t : ℝ)) * σ₀ ≤ (1 - (t : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2' : (t : ℝ) * σ₀ < (t : ℝ) * z.re := mul_lt_mul_of_pos_left hz_re ht_pos
        linarith
    · intro hEq
      have hEq' : γ t = 1 := hEq
      have hIm : (γ t).im = (1 : ℂ).im := congrArg Complex.im hEq'
      simp only [γ, add_im, mul_im, ofReal_re, ofReal_im, im_ofNat, mul_zero, zero_mul, add_zero,
        one_im, zero_add, mul_eq_zero] at hIm
      rcases hIm with ht_zero | him_zero
      · have h21 : (2 : ℂ) = 1 := calc
          (2 : ℂ) = γ t := by simp [γ, ht_zero]
          _ = 1 := hEq'
        exact absurd h21 (by norm_num)
      · exact him him_zero
  · push Not at him
    let mid : ℂ := (2 : ℂ) + I
    have hpath1 : JoinedIn U (2 : ℂ) mid := by
      refine ⟨⟨⟨fun t : unitInterval ↦ (2 : ℂ) + ((t : ℝ) : ℂ) * I, by fun_prop⟩,
        by simp, by simp [mid]⟩, fun t ↦ ?_⟩
      refine ⟨by simp; linarith, ?_⟩
      intro hEq
      have hRe := congrArg Complex.re hEq
      simp at hRe
    have hpath2 : JoinedIn U mid z := by
      let γ : unitInterval → ℂ := fun t ↦ ((1 - (t : ℝ) : ℝ) : ℂ) * mid + ((t : ℝ) : ℂ) * z
      refine ⟨⟨⟨γ, by fun_prop⟩, by simp [γ], by simp [γ]⟩, fun t ↦ ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      refine ⟨?_, ?_⟩
      · change σ₀ < (γ t).re
        simp only [γ, mid, add_re, mul_re, ofReal_re, ofReal_im, re_ofNat, I_re, add_zero,
          zero_mul, sub_zero]
        rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
        · rw [← ht_zero]; linarith
        · have h1 : (1 - (t : ℝ)) * σ₀ ≤ (1 - (t : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have h2' : (t : ℝ) * σ₀ < (t : ℝ) * z.re := mul_lt_mul_of_pos_left hz_re ht_pos
          linarith
      · intro hEq
        have hEq' : γ t = 1 := hEq
        rcases eq_or_lt_of_le ht1 with ht_one | ht_lt
        · have hEnd : γ t = z := by simp [γ, ht_one]
          exact hz_ne (hEnd ▸ hEq')
        · have hIm : (γ t).im = (1 : ℂ).im := congrArg Complex.im hEq'
          simp [γ, mid, him] at hIm
          linarith
    exact hpath1.trans hpath2

lemma cpow_shift_hasDerivAt {t a : ℝ} (hta : 0 < t + a) (c : ℂ) :
    HasDerivAt (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ c) (c * ((t + a : ℝ) : ℂ) ^ (c - 1)) t := by
  have hmem : ((t + a : ℝ) : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hta
  have hc : HasDerivAt (fun z : ℂ ↦ z ^ c) (c * ((t + a : ℝ) : ℂ) ^ (c - 1)) ((t + a : ℝ) : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const hmem).hasDerivAt
  have hr : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ c) (c * ((t + a : ℝ) : ℂ) ^ (c - 1)) (t + a) :=
    hc.comp_ofReal
  have hres := hr.scomp t ((hasDerivAt_id t).add_const a)
  rw [one_smul] at hres
  exact hres

lemma smAM_cpow_shift_continuousOn {a₀ b c₀ : ℝ} (hpos : 0 < a₀ + c₀) (z : ℂ) :
    ContinuousOn (fun u : ℝ ↦ ((u + c₀ : ℝ) : ℂ) ^ z) (Set.Icc a₀ b) := by
  refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
  exact (cpow_shift_hasDerivAt (by linarith [hu.1]) z).continuousAt

lemma smAM_integral_cpow_shift_ofReal_eq {a₀ b c₀ : ℝ} (hpos : 0 < a₀ + c₀) (hab : a₀ ≤ b)
    {s : ℂ} (hs : s ≠ 1) :
    ∫ u in a₀..b, ((u + c₀ : ℝ) : ℂ) ^ (-s) =
      (((b + c₀ : ℝ) : ℂ) ^ (1 - s) - ((a₀ + c₀ : ℝ) : ℂ) ^ (1 - s)) / (1 - s) := by
  have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hderiv : ∀ u ∈ Set.uIcc a₀ b,
      HasDerivAt (fun x : ℝ ↦ ((x + c₀ : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        (((u + c₀ : ℝ) : ℂ) ^ (-s)) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hd := (cpow_shift_hasDerivAt (t := u) (a := c₀) (by linarith [hu.1, hpos]) (1 - s)).div_const (1 - s)
    rw [show (1 - s) - 1 = -s by ring, mul_div_cancel_left₀ _ hne] at hd
    exact hd
  have hint : IntervalIntegrable (fun u : ℝ ↦ ((u + c₀ : ℝ) : ℂ) ^ (-s)) volume a₀ b :=
    (smAM_cpow_shift_continuousOn hpos (-s)).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

lemma smAM_euler_maclaurin_Icc_complex {M N : ℕ} (hMN : M ≤ N)
    {f f' : ℝ → ℂ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Icc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f M + f N) / 2 +
        ∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t := by
  have hle : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
  have hre_em := euler_maclaurin_first_order_Icc hMN
    (fun t ht ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht))
    (Complex.continuous_re.comp_continuousOn hf')
  have him_em := euler_maclaurin_first_order_Icc hMN
    (fun t ht ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht))
    (Complex.continuous_im.comp_continuousOn hf')
  have hf_cont : ContinuousOn f (Set.Icc (M : ℝ) N) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume (M : ℝ) N := hf_cont.intervalIntegrable_of_Icc hle
  have hsaw_int : IntervalIntegrable (fun t ↦ (sawtooth t : ℂ) * f' t) volume (M : ℝ) N := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    refine Integrable.mono' (hf'.norm.integrableOn_Icc.const_mul (1 / 2)) ?_ ?_
    · exact ((Complex.continuous_ofReal.aestronglyMeasurable.comp_measurable
        (measurable_fract.sub_const _)).mul (hf'.aestronglyMeasurable measurableSet_Icc))
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (sawtooth_abs_le t) (norm_nonneg _)
  have hint_re1 := Complex.reCLM.intervalIntegral_comp_comm hf_int
  have hint_im1 := Complex.imCLM.intervalIntegral_comp_comm hf_int
  have hint_re2 := Complex.reCLM.intervalIntegral_comp_comm hsaw_int
  have hint_im2 := Complex.imCLM.intervalIntegral_comp_comm hsaw_int
  apply Complex.ext
  · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.re_sum]
    have h1 : (∫ t in (M : ℝ)..N, f t).re = Complex.reCLM (∫ t in (M : ℝ)..N, f t) := rfl
    have h2 : (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t).re =
        Complex.reCLM (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t) := rfl
    rw [h1, h2, ← hint_re1, ← hint_re2]
    simpa [Complex.reCLM_apply] using hre_em
  · simp only [Complex.add_im, Complex.div_ofNat_im, Complex.im_sum]
    have h1 : (∫ t in (M : ℝ)..N, f t).im = Complex.imCLM (∫ t in (M : ℝ)..N, f t) := rfl
    have h2 : (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t).im =
        Complex.imCLM (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t) := rfl
    rw [h1, h2, ← hint_im1, ← hint_im2]
    simpa [Complex.imCLM_apply] using him_em

lemma smAM_euler_maclaurin_Ioc_complex' {M N : ℕ} (hMN : M ≤ N)
    {f f' : ℝ → ℂ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (M : ℝ) N)) :
    ∑ n ∈ Finset.Ioc M N, f (n : ℝ) =
      (∫ t in (M : ℝ)..N, f t) + (f N - f M) / 2 +
        ∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * f' t := by
  have h := smAM_euler_maclaurin_Icc_complex hMN hf hf'
  rw [Finset.Icc_eq_cons_Ioc hMN, Finset.sum_cons] at h
  linear_combination h

lemma smAM_integral_bernoulliKernel_one_mul_eq_sub_complex'' {M N : ℕ} (hMN : M ≤ N)
    {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc (M : ℝ) N)) :
    ∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t =
      ((1 / 12 : ℂ) * g N - (1 / 12 : ℂ) * g M) -
        ∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t := by
  have hle : (M : ℝ) ≤ N := Nat.cast_le.mpr hMN
  have hre_deriv : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt (fun x ↦ (g x).re) (g' t).re t :=
    fun t ht ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht)
  have him_deriv : ∀ t ∈ Set.Icc (M : ℝ) N, HasDerivAt (fun x ↦ (g x).im) (g' t).im t :=
    fun t ht ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht)
  have hre_cont : ContinuousOn (fun x ↦ (g' x).re) (Set.Icc (M : ℝ) N) :=
    Complex.continuous_re.comp_continuousOn hg'
  have him_cont : ContinuousOn (fun x ↦ (g' x).im) (Set.Icc (M : ℝ) N) :=
    Complex.continuous_im.comp_continuousOn hg'
  have hre_ibp := integral_bernoulliKernel_mul_eq_sub (j := 1) le_rfl hle hre_deriv hre_cont
  have him_ibp := integral_bernoulliKernel_mul_eq_sub (j := 1) le_rfl hle him_deriv him_cont
  simp only [bernoulliKernel_one] at hre_ibp him_ibp
  have hg_cont : ContinuousOn g (Set.Icc (M : ℝ) N) :=
    fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have h_int1 : IntervalIntegrable (fun t ↦ (sawtooth t : ℂ) * g t) volume (M : ℝ) N := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    refine Integrable.mono' (hg_cont.norm.integrableOn_Icc.const_mul (1 / 2)) ?_ ?_
    · exact ((Complex.continuous_ofReal.aestronglyMeasurable.comp_measurable
        (measurable_fract.sub_const _)).mul (hg_cont.aestronglyMeasurable measurableSet_Icc))
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (sawtooth_abs_le t) (norm_nonneg _)
  have h_int2 : IntervalIntegrable (fun t ↦ (bernoulliKernel 2 t : ℂ) * g' t) volume (M : ℝ) N := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    exact (Complex.continuous_ofReal.comp (continuous_bernoulliKernel (by norm_num))).continuousOn.mul hg'
  have hint_re1 := Complex.reCLM.intervalIntegral_comp_comm h_int1
  have hint_im1 := Complex.imCLM.intervalIntegral_comp_comm h_int1
  have hint_re2 := Complex.reCLM.intervalIntegral_comp_comm h_int2
  have hint_im2 := Complex.imCLM.intervalIntegral_comp_comm h_int2
  apply Complex.ext
  · have h1 : (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t).re =
        Complex.reCLM (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t) := rfl
    have h2 : (∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t).re =
        Complex.reCLM (∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t) := rfl
    rw [h1, ← hint_re1]
    simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero]
    rw [h2, ← hint_re2]
    simpa [Complex.reCLM_apply] using hre_ibp
  · have h1 : (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t).im =
        Complex.imCLM (∫ t in (M : ℝ)..N, (sawtooth t : ℂ) * g t) := rfl
    have h2 : (∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t).im =
        Complex.imCLM (∫ t in (M : ℝ)..N, (bernoulliKernel 2 t : ℂ) * g' t) := rfl
    rw [h1, ← hint_im1]
    simp only [Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, add_zero]
    rw [h2, ← hint_im2]
    simpa [Complex.imCLM_apply] using him_ibp

lemma smAM_integrableOn_shift_rpow_Ioi {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 < a) {r : ℝ}
    (hr : r < -1) :
    IntegrableOn (fun u : ℝ ↦ (u + a) ^ r) (Set.Ioi a₀) := by
  let b : ℝ := max a₀ 1
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have ha0_le_b : a₀ ≤ b := le_max_left _ _
  have h1 : IntegrableOn (fun u : ℝ ↦ (u + a) ^ r) (Set.Ioc a₀ b) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ (u + a) ^ r) (Set.Icc a₀ b) := by
      refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
      have hpos : 0 < u + a := by linarith [hu.1]
      exact (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hpos.ne')
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ (u + a) ^ r) (Set.Ioi b) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ u ^ r) (Set.Ioi b) := integrableOn_Ioi_rpow_of_lt hr hb_pos
    refine Integrable.mono' hdom ?_ ?_
    · refine (continuousOn_of_forall_continuousAt fun u hu ↦ ?_).aestronglyMeasurable measurableSet_Ioi
      have hbu : b < u := hu
      have hpos : 0 < u + a := by linarith
      exact (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hpos.ne')
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hbu : b < u := hu
      have hu_pos : 0 < u := lt_trans hb_pos hbu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) (by linarith : r ≤ 0)
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha0_le_b]
  exact h1.union h2

lemma smAM_integral_shift_rpow_Ioi {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 < a) {r : ℝ}
    (hr : 1 < r) :
    ∫ u in Set.Ioi a₀, (u + a) ^ (-r) = (a₀ + a) ^ (1 - r) / (r - 1) := by
  have hint := smAM_integrableOn_shift_rpow_Ioi ha₀ ha (by linarith : -r < -1)
  have htend : Tendsto (fun R : ℝ ↦ ∫ u in a₀..R, (u + a) ^ (-r)) atTop
      (𝓝 (∫ u in Set.Ioi a₀, (u + a) ^ (-r))) :=
    intervalIntegral_tendsto_integral_Ioi a₀ hint tendsto_id
  have hcalc : ∀ R : ℝ, a₀ ≤ R →
      ∫ u in a₀..R, (u + a) ^ (-r) =
        ((a₀ + a) ^ (1 - r) - (R + a) ^ (1 - r)) / (r - 1) := by
    intro R hR
    rw [intervalIntegral.integral_comp_add_right (fun v : ℝ ↦ v ^ (-r)) a]
    rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
      rw [Set.uIcc_of_le (by linarith : a₀ + a ≤ R + a)] at h
      linarith [h.1]⟩)]
    have hexp : -r + 1 = 1 - r := by ring
    rw [hexp]
    field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]
    ring
  have hlim : Tendsto (fun R : ℝ ↦ ((a₀ + a) ^ (1 - r) - (R + a) ^ (1 - r)) / (r - 1))
      atTop (𝓝 ((a₀ + a) ^ (1 - r) / (r - 1))) := by
    have hadd : Tendsto (fun R : ℝ ↦ R + a) atTop atTop :=
      tendsto_atTop_add_const_right atTop a tendsto_id
    have hr' : Tendsto (fun R : ℝ ↦ (R + a) ^ (1 - r)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < r - 1)).comp hadd).congr fun R ↦ by
        dsimp; rw [show -(r - 1) = 1 - r by ring]
    simpa using (tendsto_const_nhds (x := (a₀ + a) ^ (1 - r)).sub hr').div_const (r - 1)
  exact tendsto_nhds_unique htend (hlim.congr' (by
    filter_upwards [eventually_ge_atTop a₀] with R hR; exact (hcalc R hR).symm))

lemma smAM_integrableOn_sawtooth_shift_cpow_Ioi {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 < a)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) (Set.Ioi a₀) := by
  have hpow_int : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * (u + a) ^ (-s.re - 1)) (Set.Ioi a₀) :=
    (smAM_integrableOn_shift_rpow_Ioi ha₀ ha (by linarith)).const_mul (1 / 2)
  refine Integrable.mono' hpow_int ?_ ?_
  · have hmeas_saw : Measurable fun u : ℝ ↦ (sawtooth u : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (measurable_fract.sub_const _)
    have hcont_pow : ContinuousOn (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s - 1)) (Set.Ioi a₀) :=
      continuousOn_of_forall_continuousAt fun u hu ↦ by
        have hu_gt : a₀ < u := hu
        exact (cpow_shift_hasDerivAt (by linarith) (-s - 1)).continuousAt
    exact (hmeas_saw.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
      (hcont_pow.aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt : a₀ < u := hu
    have hu_pos : 0 < u + a := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_mul (sawtooth_abs_le u) le_rfl (by positivity) (by positivity)

lemma integrableOn_bernoulliKernel_two_shift_cpow_Ioi {a₀ a : ℝ} (ha₀ : 0 ≤ a₀) (ha : 0 < a)
    {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2))
      (Set.Ioi a₀) := by
  have hpow_int : IntegrableOn (fun u : ℝ ↦ (1 / 12 : ℝ) * (u + a) ^ (-s.re - 2)) (Set.Ioi a₀) :=
    (smAM_integrableOn_shift_rpow_Ioi ha₀ ha (by linarith)).const_mul (1 / 12)
  refine Integrable.mono' hpow_int ?_ ?_
  · have hcont_b2 : Continuous fun u : ℝ ↦ (bernoulliKernel 2 u : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_bernoulliKernel (by norm_num))
    have hcont_pow : ContinuousOn (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s - 2)) (Set.Ioi a₀) :=
      continuousOn_of_forall_continuousAt fun u hu ↦ by
        have hu_gt : a₀ < u := hu
        exact (cpow_shift_hasDerivAt (by linarith) (-s - 2)).continuousAt
    exact (hcont_b2.continuousOn.mul hcont_pow).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_gt : a₀ < u := hu
    have hu_pos : 0 < u + a := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul (bernoulliKernel_two_abs_le u) le_rfl (by positivity) (by positivity)

lemma smAM_shift_Ioi_integral_sawtooth {N : ℕ} {a : ℝ} (z : ℂ) :
    ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1) =
      ∫ v in Set.Ioi ((N : ℝ) + a), (sawtooth (v - a) : ℂ) * (v : ℂ) ^ (-z - 1) := by
  have hmp : MeasurePreserving (fun v : ℝ ↦ v - a) volume volume :=
    measurePreserving_sub_right volume a
  have hset : (fun v : ℝ ↦ v - a) ⁻¹' Set.Ioi (N : ℝ) = Set.Ioi ((N : ℝ) + a) := by
    ext v; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  rw [← hset]
  simpa [sub_add_cancel] using (MeasurePreserving.setIntegral_preimage_emb hmp
    (measurableEmbedding_subRight a)
    (fun u : ℝ ↦ (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1))
    (Set.Ioi (N : ℝ))).symm

lemma smAM_shift_Ioi_integral_bernoulliKernel_two {N : ℕ} {a : ℝ} (z : ℂ) :
    ∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2) =
      ∫ v in Set.Ioi ((N : ℝ) + a), (bernoulliKernel 2 (v - a) : ℂ) * (v : ℂ) ^ (-z - 2) := by
  have hmp : MeasurePreserving (fun v : ℝ ↦ v - a) volume volume :=
    measurePreserving_sub_right volume a
  have hset : (fun v : ℝ ↦ v - a) ⁻¹' Set.Ioi (N : ℝ) = Set.Ioi ((N : ℝ) + a) := by
    ext v; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
  rw [← hset]
  simpa [sub_add_cancel] using (MeasurePreserving.setIntegral_preimage_emb hmp
    (measurableEmbedding_subRight a)
    (fun u : ℝ ↦ (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2))
    (Set.Ioi (N : ℝ))).symm

lemma smAM_differentiableOn_integral_sawtooth_shift (N : ℕ) {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))
      {s : ℂ | 0 < s.re} := by
  have hNa_pos : (0 : ℝ) < (N : ℝ) + a := by positivity
  let f : ℝ → ℂ := Set.indicator (Set.Ioi ((N : ℝ) + a)) (fun v : ℝ ↦ (sawtooth (v - a) : ℂ))
  have hf_loc : LocallyIntegrableOn f (Set.Ioi 0) := by
    have hm : Measurable f :=
      Measurable.indicator (Complex.continuous_ofReal.measurable.comp
        ((measurable_fract.sub_const _).comp (measurable_id.sub_const a))) measurableSet_Ioi
    have hloc : LocallyIntegrable f volume := by
      refine (locallyIntegrable_const (1 / 2 : ℝ)).mono hm.aestronglyMeasurable
        (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (by norm_num)]
      by_cases hv : (N : ℝ) + a < v
      · simpa [f, hv, Complex.norm_real, Real.norm_eq_abs] using sawtooth_abs_le (v - a)
      · simp [f, hv]
    exact hloc.locallyIntegrableOn _
  have hf_top : f =O[atTop] (fun u : ℝ ↦ u ^ (0 : ℝ)) := by
    refine IsBigO.of_bound (1 / 2) ?_
    filter_upwards [eventually_gt_atTop ((N : ℝ) + a)] with v hv
    simpa [f, hv, Complex.norm_real, Real.norm_eq_abs] using sawtooth_abs_le (v - a)
  intro s hs
  let b : ℝ := -(s.re + 1)
  have hf_bot : f =O[𝓝[>] 0] (fun u : ℝ ↦ u ^ (-b)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT hNa_pos] with v hv
    have hvNa : ¬ (N : ℝ) + a < v := not_lt.mpr hv.2.le
    simp [f, hvNa]
  have hmel := mellin_differentiableOn_strip (a := 0) (b := b) hf_loc hf_top hf_bot
  have hstrip : -s ∈ {z : ℂ | b < z.re ∧ z.re < 0} := by
    have hs_gt : 0 < s.re := hs
    simp only [Set.mem_ofPred_eq, neg_re, b]
    exact ⟨by linarith, by linarith⟩
  have hdiff := (hmel (-s) hstrip).differentiableAt (by
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hstrip)
  have hcomp : DifferentiableAt ℂ (fun z : ℂ ↦ mellin f (-z)) s :=
    DifferentiableAt.comp (g := mellin f) (f := fun z : ℂ ↦ -z) s hdiff (hasDerivAt_neg s).differentiableAt
  have heq :
      (fun z : ℂ ↦ ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1)) =
        fun z : ℂ ↦ mellin f (-z) := by
    ext z
    rw [smAM_shift_Ioi_integral_sawtooth z, mellin]
    have hcongr : Set.EqOn
        (fun v : ℝ ↦ (v : ℂ) ^ (-z - 1) • f v)
        (Set.indicator (Set.Ioi ((N : ℝ) + a))
          (fun v : ℝ ↦ (sawtooth (v - a) : ℂ) * (v : ℂ) ^ (-z - 1)))
        (Set.Ioi (0 : ℝ)) := by
      intro v _
      by_cases hv : (N : ℝ) + a < v
      · simp [f, Set.mem_Ioi, hv, smul_eq_mul, mul_comm]
      · simp [f, Set.mem_Ioi, hv]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hNa_pos.le)]
  rw [heq]
  exact hcomp.differentiableWithinAt

lemma smAM_differentiableOn_integral_bernoulliKernel_two_shift (N : ℕ) {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦
        ∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2))
      {s : ℂ | -1 < s.re} := by
  have hNa_pos : (0 : ℝ) < (N : ℝ) + a := by positivity
  let f : ℝ → ℂ := Set.indicator (Set.Ioi ((N : ℝ) + a)) (fun v : ℝ ↦ (bernoulliKernel 2 (v - a) : ℂ))
  have hf_loc : LocallyIntegrableOn f (Set.Ioi 0) := by
    have hcont : Continuous (fun v : ℝ ↦ (bernoulliKernel 2 (v - a) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_bernoulliKernel (by norm_num)).comp (continuous_sub_right a))
    have hloc : LocallyIntegrable f volume := by
      refine (locallyIntegrable_const (1 / 12 : ℝ)).mono
        (hcont.measurable.indicator measurableSet_Ioi).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (by norm_num)]
      by_cases hv : (N : ℝ) + a < v
      · simpa [f, hv, Complex.norm_real, Real.norm_eq_abs] using bernoulliKernel_two_abs_le (v - a)
      · simp [f, hv]
    exact hloc.locallyIntegrableOn _
  have hf_top : f =O[atTop] (fun u : ℝ ↦ u ^ (0 : ℝ)) := by
    refine IsBigO.of_bound (1 / 12) ?_
    filter_upwards [eventually_gt_atTop ((N : ℝ) + a)] with v hv
    simpa [f, hv, Complex.norm_real, Real.norm_eq_abs] using bernoulliKernel_two_abs_le (v - a)
  intro s hs
  let b : ℝ := -(s.re + 2)
  have hf_bot : f =O[𝓝[>] 0] (fun u : ℝ ↦ u ^ (-b)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT hNa_pos] with v hv
    have hvNa : ¬ (N : ℝ) + a < v := not_lt.mpr hv.2.le
    simp [f, hvNa]
  have hmel := mellin_differentiableOn_strip (a := 0) (b := b) hf_loc hf_top hf_bot
  have hstrip : -s - 1 ∈ {z : ℂ | b < z.re ∧ z.re < 0} := by
    have hs_gt : -1 < s.re := hs
    simp only [Set.mem_ofPred_eq, sub_re, neg_re, one_re, b]
    exact ⟨by linarith, by linarith⟩
  have hdiff := (hmel (-s - 1) hstrip).differentiableAt (by
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hstrip)
  have hcomp : DifferentiableAt ℂ (fun z : ℂ ↦ mellin f (-z - 1)) s :=
    DifferentiableAt.comp (g := mellin f) (f := fun z : ℂ ↦ -z - 1) s hdiff
      ((hasDerivAt_neg s).differentiableAt.sub_const 1)
  have heq :
      (fun z : ℂ ↦
        ∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2)) =
        fun z : ℂ ↦ mellin f (-z - 1) := by
    ext z
    rw [smAM_shift_Ioi_integral_bernoulliKernel_two z, mellin]
    have hcongr : Set.EqOn
        (fun v : ℝ ↦ (v : ℂ) ^ ((-z - 1) - 1) • f v)
        (Set.indicator (Set.Ioi ((N : ℝ) + a))
          (fun v : ℝ ↦ (bernoulliKernel 2 (v - a) : ℂ) * (v : ℂ) ^ (-z - 2)))
        (Set.Ioi (0 : ℝ)) := by
      intro v _
      have hexp : (-z - 1) - 1 = -z - 2 := by ring
      by_cases hv : (N : ℝ) + a < v
      · simp [f, Set.mem_Ioi, hv, smul_eq_mul, mul_comm, hexp]
      · simp [f, Set.mem_Ioi, hv]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hNa_pos.le)]
  rw [heq]
  exact hcomp.differentiableWithinAt

end Helpers

section HurwitzEulerMaclaurin

theorem hurwitzZeta_eq_eulerMaclaurin_of_re_pos {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      (a : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (a : ℂ) ^ (-s) -
        s * ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  let L : ℂ → ℂ := HurwitzZeta.hurwitzZeta (a : UnitAddCircle)
  let R : ℂ → ℂ := fun z ↦ (a : ℂ) ^ (1 - z) / (z - 1) + (1 / 2 : ℂ) * (a : ℂ) ^ (-z) -
    z * ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1)
  have ha_pos : 0 < a := ha.1
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hL_diff : DifferentiableOn ℂ L U := fun z hz ↦
    (HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) hz.2).differentiableWithinAt
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re : IsOpen {z : ℂ | (0 : ℝ) < z.re}).inter
      (isOpen_ne : IsOpen {z : ℂ | z ≠ 1})
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ R U := by
    intro z hz
    have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (a : ℂ) ^ (1 - w) / (w - 1)) z := by
      fun_prop (disch := first | exact hne | exact Or.inl ha_ne)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) * (a : ℂ) ^ (-w)) z :=
      (differentiableAt_id.neg.const_cpow (Or.inl ha_ne)).const_mul _
    have hint : DifferentiableAt ℂ
        (fun w : ℂ ↦ ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-w - 1)) z :=
      (smAM_differentiableOn_integral_sawtooth_shift 0 ha_pos z hz.1).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1)
    have h3 : DifferentiableAt ℂ
        (fun w : ℂ ↦ w * ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-w - 1))
        z := differentiableAt_id.mul hint
    exact ((h1.add h2).sub h3).differentiableWithinAt
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h_gt_one : ∀ {z : ℂ}, 1 < z.re → L z = R z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hz0 : 0 < z.re := lt_trans zero_lt_one hz
    have hem (M : ℕ) :
        ∑ n ∈ Finset.Icc 0 M, ((n : ℂ) + a) ^ (-z) =
          (((M : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (1 - z) - (a : ℂ) ^ (1 - z) / (1 - z) +
            ((a : ℂ) ^ (-z) + (((M : ℝ) + a : ℝ) : ℂ) ^ (-z)) / 2 -
            z * ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1) := by
      have hf : ∀ t ∈ Set.Icc ((0 : ℕ) : ℝ) M,
          HasDerivAt (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-z))
            (-z * ((t + a : ℝ) : ℂ) ^ (-z - 1)) t := by
        intro t ht
        simp only [Nat.cast_zero] at ht
        exact cpow_shift_hasDerivAt (by linarith [ht.1]) (-z)
      have hf' : ContinuousOn (fun u : ℝ ↦ -z * ((u + a : ℝ) : ℂ) ^ (-z - 1))
          (Set.Icc ((0 : ℕ) : ℝ) M) := by
        simp only [Nat.cast_zero]
        exact continuousOn_const.mul (smAM_cpow_shift_continuousOn (by linarith) (-z - 1))
      have h_em := smAM_euler_maclaurin_Icc_complex (Nat.zero_le M) hf hf'
      simp only [Nat.cast_zero, zero_add] at h_em
      rw [smAM_integral_cpow_shift_ofReal_eq (by linarith) (Nat.cast_nonneg M) hz1] at h_em
      simp only [zero_add] at h_em
      have hpull : ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * (-z * ((t + a : ℝ) : ℂ) ^ (-z - 1)) =
          -z * ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1) := by
        have hcongr : (fun t : ℝ ↦ (sawtooth t : ℂ) * (-z * ((t + a : ℝ) : ℂ) ^ (-z - 1))) =
            fun t : ℝ ↦ (-z) * ((sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1)) := by
          ext t; ring
        rw [hcongr, intervalIntegral.integral_const_mul]
      rw [hpull] at h_em
      have hcast_sum : ∑ n ∈ Finset.Icc 0 M, (((n : ℝ) + a : ℝ) : ℂ) ^ (-z) =
          ∑ n ∈ Finset.Icc 0 M, ((n : ℂ) + a) ^ (-z) :=
        Finset.sum_congr rfl fun n _ ↦ by push_cast; rfl
      rw [hcast_sum] at h_em
      linear_combination h_em
    have hsum_lim : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 0 M, ((n : ℂ) + a) ^ (-z))
        atTop (𝓝 (HurwitzZeta.hurwitzZeta (a : UnitAddCircle) z)) := by
      have hhas := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le, ha.2⟩ hz
      refine (hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun M ↦ ?_
      have hrg : Finset.Icc 0 M = Finset.range (M + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [Function.comp_apply, hrg]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_div, cpow_neg]
    have hpow1 : Tendsto (fun M : ℕ ↦ (((M : ℝ) + a : ℝ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hadd : Tendsto (fun M : ℕ ↦ (M : ℝ) + a) atTop atTop :=
        tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
      have hreal : Tendsto (fun M : ℕ ↦ ((M : ℝ) + a) ^ (1 - z.re)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp hadd).congr fun M ↦ by
          dsimp; rw [show -(z.re - 1) = 1 - z.re by ring]
      refine hreal.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with M _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, one_re]
    have hpow2 : Tendsto (fun M : ℕ ↦ (((M : ℝ) + a : ℝ) : ℂ) ^ (-z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hadd : Tendsto (fun M : ℕ ↦ (M : ℝ) + a) atTop atTop :=
        tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
      have hreal : Tendsto (fun M : ℕ ↦ ((M : ℝ) + a) ^ (-z.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hz0).comp hadd
      refine hreal.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with M _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    have hint_lim : Tendsto
        (fun M : ℕ ↦ ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1))
        atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1))) :=
      (intervalIntegral_tendsto_integral_Ioi 0
        (smAM_integrableOn_sawtooth_shift_cpow_Ioi le_rfl ha_pos hz0) tendsto_id).comp
        tendsto_natCast_atTop_atTop
    have hrhs_lim : Tendsto (fun M : ℕ ↦
        (((M : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (1 - z) - (a : ℂ) ^ (1 - z) / (1 - z) +
          ((a : ℂ) ^ (-z) + (((M : ℝ) + a : ℝ) : ℂ) ^ (-z)) / 2 -
          z * ∫ t in (0 : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1))
        atTop (𝓝 (R z)) := by
      have hlim1 : Tendsto (fun M : ℕ ↦
          (((M : ℝ) + a : ℝ) : ℂ) ^ (1 - z) / (1 - z) - (a : ℂ) ^ (1 - z) / (1 - z) +
            ((a : ℂ) ^ (-z) + (((M : ℝ) + a : ℝ) : ℂ) ^ (-z)) / 2)
          atTop (𝓝 (0 / (1 - z) - (a : ℂ) ^ (1 - z) / (1 - z) + ((a : ℂ) ^ (-z) + 0) / 2)) :=
        ((hpow1.div_const (1 - z)).sub_const _).add ((tendsto_const_nhds.add hpow2).div_const 2)
      have hlim2 := hlim1.sub (hint_lim.const_mul z)
      refine hlim2.trans_eq (congrArg 𝓝 ?_)
      dsimp only [R]
      have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
      have hne' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hne, hne']
      ring
    exact tendsto_nhds_unique hsum_lim (hrhs_lim.congr fun M ↦ (hem M).symm)
  have h2mem : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hopen] with z hz
    exact h_gt_one hz
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
    (smAM_isPathConnected_re_gt_sdiff_one' (by norm_num : (0 : ℝ) < 1)).isConnected.isPreconnected
    h2mem hev ⟨hs, hs1⟩

theorem hurwitzZeta_eq_eulerMaclaurin_Icc_of_re_pos {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) (N : ℕ)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) -
        ((N : ℂ) + a) ^ (1 - s) / (1 - s) - (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) -
        s * ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
  have ha_pos : 0 < a := ha.1
  have h0 := hurwitzZeta_eq_eulerMaclaurin_of_re_pos ha hs hs1
  have hint_full := smAM_integrableOn_sawtooth_shift_cpow_Ioi le_rfl ha_pos hs
  have hIoi_split : ∫ u in Set.Ioi (0 : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) =
      (∫ u in (0 : ℝ)..N, (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) +
        ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) := by
    have hle : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hint_tail := hint_full.mono_set (Set.Ioi_subset_Ioi hle)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hle, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint_full.mono_set Set.Ioc_subset_Ioi_self) hint_tail,
      intervalIntegral.integral_of_le hle]
  have hf : ∀ t ∈ Set.Icc ((0 : ℕ) : ℝ) N,
      HasDerivAt (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s))
        (-s * ((t + a : ℝ) : ℂ) ^ (-s - 1)) t := by
    intro t ht
    simp only [Nat.cast_zero] at ht
    exact cpow_shift_hasDerivAt (by linarith [ht.1]) (-s)
  have hf' : ContinuousOn (fun u : ℝ ↦ -s * ((u + a : ℝ) : ℂ) ^ (-s - 1))
      (Set.Icc ((0 : ℕ) : ℝ) N) := by
    simp only [Nat.cast_zero]
    exact continuousOn_const.mul (smAM_cpow_shift_continuousOn (by linarith [ha_pos] : 0 < (0 : ℝ) + a) (-s - 1))
  have h_em := smAM_euler_maclaurin_Ioc_complex' (Nat.zero_le N) hf hf'
  simp only [Nat.cast_zero, zero_add] at h_em
  rw [smAM_integral_cpow_shift_ofReal_eq (by linarith [ha_pos] : 0 < (0 : ℝ) + a)
    (Nat.cast_nonneg N) hs1] at h_em
  simp only [zero_add] at h_em
  have hpull : ∫ t in (0 : ℝ)..N, (sawtooth t : ℂ) * (-s * ((t + a : ℝ) : ℂ) ^ (-s - 1)) =
      -s * ∫ t in (0 : ℝ)..N, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-s - 1) := by
    have hcongr : (fun t : ℝ ↦ (sawtooth t : ℂ) * (-s * ((t + a : ℝ) : ℂ) ^ (-s - 1))) =
        fun t : ℝ ↦ (-s) * ((sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-s - 1)) := by
      ext t; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [hpull] at h_em
  have hIcc : ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) =
      (a : ℂ) ^ (-s) + ∑ n ∈ Finset.Ioc 0 N, ((n : ℂ) + a) ^ (-s) := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons]
    simp
  rw [h0, hIoi_split, hIcc]
  have hne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hne' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrecip : (a : ℂ) ^ (1 - s) / (s - 1) = -((a : ℂ) ^ (1 - s) / (1 - s)) := by
    field_simp [hne, hne']
    ring
  rw [hrecip]
  have hcast : ((N + a : ℝ) : ℂ) = (N : ℂ) + (a : ℂ) := by push_cast; rfl
  have hsum_cast : (∑ n ∈ Finset.Ioc 0 N, (((n : ℝ) + a : ℝ) : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Ioc 0 N, ((n : ℂ) + a) ^ (-s) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; rfl
  rw [hcast, hsum_cast] at h_em
  linear_combination -h_em

theorem hurwitzZeta_eq_eulerMaclaurin_second_order_of_re_gt_neg_one
    {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) (N : ℕ) {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) -
        ((N : ℂ) + a) ^ (1 - s) / (1 - s) - (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) +
        (1 / 12 : ℂ) * s * ((N : ℂ) + a) ^ (-s - 1) -
        s * (s + 1) * ∫ u in Set.Ioi (N : ℝ),
          (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2) := by
  let U : Set ℂ := {z : ℂ | -1 < z.re ∧ z ≠ 1}
  let L : ℂ → ℂ := HurwitzZeta.hurwitzZeta (a : UnitAddCircle)
  let R : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-z) -
    ((N : ℂ) + a) ^ (1 - z) / (1 - z) - (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-z) +
    (1 / 12 : ℂ) * z * ((N : ℂ) + a) ^ (-z - 1) -
    z * (z + 1) * ∫ u in Set.Ioi (N : ℝ),
      (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2)
  have ha_pos : 0 < a := ha.1
  have hNa_pos : (0 : ℝ) < (N : ℝ) + a := by positivity
  have hNa_ne : ((N : ℂ) + a) ≠ 0 := by
    have : ((N : ℂ) + a) = (((N : ℝ) + a : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.ofReal_ne_zero.mpr hNa_pos.ne'
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re : IsOpen {z : ℂ | (-1 : ℝ) < z.re}).inter
      (isOpen_ne : IsOpen {z : ℂ | z ≠ 1})
  have hL_diff : DifferentiableOn ℂ L U := fun z hz ↦
    (HurwitzZeta.differentiableAt_hurwitzZeta (a : UnitAddCircle) hz.2).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ R U := by
    intro z hz
    have hsum : DifferentiableAt ℂ
        (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-w)) z := by
      refine DifferentiableAt.fun_sum fun n _ ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) + a := by positivity
      have hne : ((n : ℂ) + a) ≠ 0 := by
        rw [show ((n : ℂ) + a) = (((n : ℝ) + a : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr hn_pos.ne'
      exact differentiableAt_id.neg.const_cpow (Or.inl hne)
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ ((N : ℂ) + a) ^ (1 - w) / (1 - w)) z := by
      have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.symm
      fun_prop (disch := first | exact hne | exact Or.inl hNa_ne)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-w)) z :=
      (differentiableAt_id.neg.const_cpow (Or.inl hNa_ne)).const_mul _
    have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 12 : ℂ) * w * ((N : ℂ) + a) ^ (-w - 1)) z :=
      (differentiableAt_id.const_mul _).mul
        ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl hNa_ne))
    have hint : DifferentiableAt ℂ
        (fun w : ℂ ↦ ∫ u in Set.Ioi (N : ℝ),
          (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-w - 2)) z :=
      (smAM_differentiableOn_integral_bernoulliKernel_two_shift N ha_pos z hz.1).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1)
    have h4 : DifferentiableAt ℂ
        (fun w : ℂ ↦ w * (w + 1) * ∫ u in Set.Ioi (N : ℝ),
          (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-w - 2)) z :=
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul hint
    exact ((((hsum.sub h1).sub h2).add h3).sub h4).differentiableWithinAt
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h_pos : ∀ {z : ℂ}, 0 < z.re → z ≠ 1 → L z = R z := by
    intro z hz hz1
    have h1 := hurwitzZeta_eq_eulerMaclaurin_Icc_of_re_pos ha N hz hz1
    have hibp (M : ℕ) (hNM : N ≤ M) :
        ∫ t in (N : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1) =
          ((1 / 12 : ℂ) * (((M : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) -
            (1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1)) +
            (z + 1) * ∫ t in (N : ℝ)..M,
              (bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2) := by
      have hg : ∀ t ∈ Set.Icc (N : ℝ) M,
          HasDerivAt (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-z - 1))
            ((-z - 1) * ((t + a : ℝ) : ℂ) ^ (-z - 2)) t := by
        intro t ht
        have hd := cpow_shift_hasDerivAt (t := t) (a := a)
          (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) N, ha_pos]) (-z - 1)
        rw [show (-z - 1) - 1 = -z - 2 by ring] at hd
        exact hd
      have hg' : ContinuousOn (fun u : ℝ ↦ (-z - 1) * ((u + a : ℝ) : ℂ) ^ (-z - 2))
          (Set.Icc (N : ℝ) M) :=
        continuousOn_const.mul (smAM_cpow_shift_continuousOn hNa_pos (-z - 2))
      have hres := smAM_integral_bernoulliKernel_one_mul_eq_sub_complex'' hNM hg hg'
      have hpull : ∫ t in (N : ℝ)..M,
          (bernoulliKernel 2 t : ℂ) * ((-z - 1) * ((t + a : ℝ) : ℂ) ^ (-z - 2)) =
          (-z - 1) * ∫ t in (N : ℝ)..M,
            (bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2) := by
        have hcongr :
            (fun t : ℝ ↦ (bernoulliKernel 2 t : ℂ) * ((-z - 1) * ((t + a : ℝ) : ℂ) ^ (-z - 2))) =
              fun t : ℝ ↦ (-z - 1) * ((bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2)) := by
          ext t; ring
        rw [hcongr, intervalIntegral.integral_const_mul]
      rw [hpull] at hres
      linear_combination hres
    have hint1 :
        Tendsto (fun M : ℕ ↦ ∫ t in (N : ℝ)..M, (sawtooth t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 1))
          atTop (𝓝 (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1))) :=
      (intervalIntegral_tendsto_integral_Ioi N
        (smAM_integrableOn_sawtooth_shift_cpow_Ioi (Nat.cast_nonneg N) ha_pos hz) tendsto_id).comp
        tendsto_natCast_atTop_atTop
    have hint2 : Tendsto (fun M : ℕ ↦
        ∫ t in (N : ℝ)..M, (bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2))
        atTop (𝓝 (∫ u in Set.Ioi (N : ℝ),
          (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2))) :=
      (intervalIntegral_tendsto_integral_Ioi N
        (integrableOn_bernoulliKernel_two_shift_cpow_Ioi (Nat.cast_nonneg N) ha_pos (by linarith))
        tendsto_id).comp tendsto_natCast_atTop_atTop
    have hpowM : Tendsto (fun M : ℕ ↦ (((M : ℝ) + a : ℝ) : ℂ) ^ (-z - 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hadd : Tendsto (fun M : ℕ ↦ (M : ℝ) + a) atTop atTop :=
        tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
      have hreal : Tendsto (fun M : ℕ ↦ ((M : ℝ) + a) ^ (-z.re - 1)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re + 1)).comp hadd).congr fun M ↦ by
          dsimp; rw [show -(z.re + 1) = -z.re - 1 by ring]
      refine hreal.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with M _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, neg_re, one_re]
    have hlim_rhs : Tendsto (fun M : ℕ ↦
        ((1 / 12 : ℂ) * (((M : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) -
          (1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1)) +
          (z + 1) * ∫ t in (N : ℝ)..M,
            (bernoulliKernel 2 t : ℂ) * ((t + a : ℝ) : ℂ) ^ (-z - 2))
        atTop (𝓝 (-(1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) +
          (z + 1) * ∫ u in Set.Ioi (N : ℝ),
            (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2))) := by
      have hsub : Tendsto (fun M : ℕ ↦
          (1 / 12 : ℂ) * (((M : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) -
            (1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1))
          atTop (𝓝 (0 - (1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1))) := by
        simpa using (hpowM.const_mul (1 / 12 : ℂ)).sub_const
          ((1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1))
      have hres := hsub.add (hint2.const_mul (z + 1))
      refine hres.trans_eq (congrArg 𝓝 ?_)
      ring
    have heq_tail :
        ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 1) =
          -(1 / 12 : ℂ) * (((N : ℝ) + a : ℝ) : ℂ) ^ (-z - 1) +
            (z + 1) * ∫ u in Set.Ioi (N : ℝ),
              (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-z - 2) :=
      tendsto_nhds_unique hint1 (hlim_rhs.congr' (by
        filter_upwards [eventually_ge_atTop N] with M hNM; exact (hibp M hNM).symm))
    dsimp only [L, R]
    rw [h1, heq_tail]
    have hcast : ((N + a : ℝ) : ℂ) = (N : ℂ) + (a : ℂ) := by push_cast; rfl
    rw [hcast]
    ring
  have h2mem : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hev : L =ᶠ[𝓝 (2 : ℂ)] R := by
    have hopen : {z : ℂ | 0 < z.re ∧ z ≠ 1} ∈ 𝓝 (2 : ℂ) :=
      ((isOpen_lt continuous_const Complex.continuous_re : IsOpen {z : ℂ | (0 : ℝ) < z.re}).inter
        (isOpen_ne : IsOpen {z : ℂ | z ≠ 1})).mem_nhds ⟨by norm_num, by norm_num⟩
    filter_upwards [hopen] with z hz
    exact h_pos hz.1 hz.2
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an
    (smAM_isPathConnected_re_gt_sdiff_one' (by norm_num : (-1 : ℝ) < 1)).isConnected.isPreconnected
    h2mem hev ⟨hs, hs1⟩

end HurwitzEulerMaclaurin

section ApproximateDirichletPolynomial

lemma smAM_bernoulli_two_eval_real (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x ^ 2 - x + 1 / 6 := by
  have hpoly : Polynomial.bernoulli 2 =
      Polynomial.C (1 / 6 : ℚ) - Polynomial.X + Polynomial.X ^ 2 := by
    simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [bernoulli_one, bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
    ext k
    rcases k with _ | _ | _ | k <;>
      simp [Polynomial.coeff_monomial, Polynomial.coeff_X, Polynomial.coeff_C, Nat.choose]
  rw [hpoly]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, eq_ratCast]
  norm_num
  ring

lemma smAM_bernoulliKernel_two_hasSum_cos (u : ℝ) :
    HasSum (fun m : ℕ ↦ (1 / (2 * Real.pi ^ 2)) *
        ((1 / ((m : ℝ) + 1) ^ 2) * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * u)))
      (bernoulliKernel 2 u) := by
  have hfx : Int.fract u ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have hraw := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hfx
  simp only [mul_one, Nat.factorial_two, Nat.cast_ofNat] at hraw
  rw [smAM_bernoulli_two_eval_real] at hraw
  have hsum_val :
      (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ 2 / 2 / 2 * (Int.fract u ^ 2 - Int.fract u + 1 / 6) =
        (2 * Real.pi ^ 2) * bernoulliKernel 2 u := by
    rw [bernoulliKernel_two]
    norm_num
    ring
  rw [hsum_val] at hraw
  have hshift := (hasSum_nat_add_iff' 1).mpr hraw
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, zero_mul, sub_zero] at hshift
  have hscaled := hshift.mul_left (1 / (2 * Real.pi ^ 2))
  have h2pi_ne : 2 * Real.pi ^ 2 ≠ 0 := by positivity
  rw [← mul_assoc, one_div_mul_cancel h2pi_ne, one_mul] at hscaled
  refine hscaled.congr_fun fun m ↦ ?_
  have hcos : Real.cos (2 * Real.pi * ((m : ℝ) + 1) * Int.fract u) =
      Real.cos (2 * Real.pi * ((m : ℝ) + 1) * u) := by
    rw [Int.fract]
    have harg : 2 * Real.pi * ((m : ℝ) + 1) * u =
        2 * Real.pi * ((m : ℝ) + 1) * (u - ⌊u⌋) +
          ((⌊u⌋ * ((m : ℤ) + 1) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [Nat.cast_add, Nat.cast_one, hcos]

theorem hasSum_bernoulliKernel_two_exp (u : ℝ) : HasSum (fun m : ℕ ↦
      ((1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) *
        (Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
          Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)))
      (bernoulliKernel 2 u : ℂ) := by
  have hhas := (Complex.ofRealCLM.hasSum (smAM_bernoulliKernel_two_hasSum_cos u))
  refine hhas.congr_fun fun m ↦ ?_
  simp only [Complex.ofRealCLM_apply]
  have hcos_c : ((Real.cos (2 * Real.pi * ((m : ℝ) + 1) * u) : ℝ) : ℂ) =
      (Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
        Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  have h12 : ((1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ((1 / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) / 2 := by
    push_cast; field_simp; ring
  conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_mul, hcos_c]
  rw [h12]
  ring

theorem bernoulliKernel_two_eq_tsum_exp (u : ℝ) :
    (bernoulliKernel 2 u : ℂ) =
      ∑' m : ℕ, ((1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) *
        (Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
          Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)) := by
  exact (hasSum_bernoulliKernel_two_exp u).tsum_eq.symm

lemma smAM_oscillatory_integral_bound {N : ℕ} {a σ t ω : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hω_gt : 0 < |ω| - |t| / ((N : ℝ) + a)) :
    ‖∫ u in Set.Ioi (N : ℝ), ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) *
        Complex.exp ((ω * u : ℝ) * I)‖ ≤
      ((N : ℝ) + a) ^ (-σ - 2) / (|ω| - |t| / ((N : ℝ) + a)) +
        ((N : ℝ) + a) ^ (-σ - 2) / (|ω| - |t| / ((N : ℝ) + a)) +
        |t| * ((N : ℝ) + a) ^ (-σ - 3) / (3 * (|ω| - |t| / ((N : ℝ) + a)) ^ 2) := by
  let M : ℝ := (N : ℝ) + a
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := |ω| - |t| / M
  have hδ_pos : 0 < δ := hω_gt
  let psi : ℝ → ℝ := fun u ↦ ω - t / (u + a)
  have hpsi_lb : ∀ u : ℝ, (N : ℝ) ≤ u → δ ≤ |psi u| := by
    intro u hu
    have hua : M ≤ u + a := by dsimp [M]; linarith
    have ht_le : |t / (u + a)| ≤ |t| / M := by
      have hua_pos : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha]
      rw [abs_div, abs_of_pos hua_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg t) hM_pos hua
    calc
      δ = |ω| - |t| / M := rfl
      _ ≤ |ω| - |t / (u + a)| := sub_le_sub_left ht_le |ω|
      _ ≤ |ω - t / (u + a)| := abs_sub_abs_le_abs_sub ω (t / (u + a))
  have hpsi_ne : ∀ u : ℝ, (N : ℝ) ≤ u → psi u ≠ 0 := fun u hu h0 ↦ by
    have h := hpsi_lb u hu
    rw [h0, abs_zero] at h
    linarith
  have hpsi_deriv : ∀ u : ℝ, (N : ℝ) ≤ u →
      HasDerivAt psi (t / (u + a) ^ 2) u := by
    intro u hu
    have hua : u + a ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) N, ha]
    have h1 : HasDerivAt (fun x : ℝ ↦ t / (x + a)) (-t / (u + a) ^ 2) u := by
      have hden : HasDerivAt (fun x : ℝ ↦ x + a) 1 u := by
        simpa using (hasDerivAt_id u).add_const a
      have hd := (hasDerivAt_const u t).div hden hua
      change HasDerivAt (fun x : ℝ ↦ t / (x + a)) _ u at hd
      simpa using hd
    have hsub := (hasDerivAt_const u ω).sub h1
    rw [zero_sub, neg_div, neg_neg] at hsub
    exact hsub
  let F_r : ℝ → ℝ := fun u ↦ (u + a) ^ (-σ - 2) / psi u
  let F'_r : ℝ → ℝ := fun u ↦
    ((-σ - 2) * (u + a) ^ (-σ - 3) * psi u - (u + a) ^ (-σ - 2) * (t / (u + a) ^ 2)) / (psi u) ^ 2
  have hF_deriv : ∀ u : ℝ, (N : ℝ) ≤ u → HasDerivAt F_r (F'_r u) u := by
    intro u hu
    have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha]
    have hnum : HasDerivAt (fun x : ℝ ↦ (x + a) ^ (-σ - 2))
        ((-σ - 2) * (u + a) ^ (-σ - 3)) u := by
      have hadd : HasDerivAt (fun x : ℝ ↦ x + a) 1 u := (hasDerivAt_id u).add_const a
      have hd : HasDerivAt (fun x : ℝ ↦ (x + a) ^ (-σ - 2))
          (1 * (-σ - 2) * (u + a) ^ ((-σ - 2) - 1)) u := hadd.rpow_const (Or.inl hua.ne')
      rw [one_mul, show (-σ - 2) - 1 = -σ - 3 by ring] at hd
      exact hd
    exact hnum.div (hpsi_deriv u hu) (hpsi_ne u hu)
  let θ : ℝ → ℝ := fun u ↦ ω * u - t * Real.log (u + a)
  let E : ℝ → ℂ := fun u ↦ Complex.exp ((θ u : ℝ) * I)
  have hE_deriv : ∀ u : ℝ, (N : ℝ) ≤ u → HasDerivAt E ((I * (psi u : ℂ)) * E u) u := by
    intro u hu
    have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha]
    have hθ : HasDerivAt θ (psi u) u := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ ω * x) ω u := by
        simpa using (hasDerivAt_id u).const_mul ω
      have hd2 : HasDerivAt (fun x : ℝ ↦ t * Real.log (x + a)) (t * (u + a)⁻¹) u := by
        simpa [one_div] using (((hasDerivAt_id u).add_const a).log hua.ne').const_mul t
      convert hd1.sub hd2 using 1
      simp [psi, div_eq_mul_inv]
    have hθc : HasDerivAt (fun x : ℝ ↦ ((θ x : ℝ) : ℂ) * I) ((psi u : ℂ) * I) u :=
      hθ.ofReal_comp.mul_const I
    convert hθc.cexp using 1
    ring
  have hibp (K : ℕ) (hNK : N ≤ K) :
      ∫ u in (N : ℝ)..K, ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) *
          Complex.exp ((ω * u : ℝ) * I) =
        (-I) * (((F_r K : ℂ) * E K - (F_r N : ℂ) * E N) -
          ∫ u in (N : ℝ)..K, (F'_r u : ℂ) * E u) := by
    have hle : (N : ℝ) ≤ K := Nat.cast_le.mpr hNK
    have hF_c : ∀ u ∈ Set.uIcc (N : ℝ) K,
        HasDerivAt (fun x : ℝ ↦ (F_r x : ℂ)) (F'_r u : ℂ) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hF_deriv u hu.1)
    have hE_c : ∀ u ∈ Set.uIcc (N : ℝ) K, HasDerivAt E ((I * (psi u : ℂ)) * E u) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      exact hE_deriv u hu.1
    have hF'_cont : ContinuousOn (fun u : ℝ ↦ (F'_r u : ℂ)) (Set.Icc (N : ℝ) K) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
      have hua : 0 < u + a := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) N, ha]
      have hpsi_c : ContinuousAt psi u :=
        continuousAt_const.sub (continuousAt_const.div (continuousAt_id.add continuousAt_const) hua.ne')
      have hpow1 : ContinuousAt (fun x : ℝ ↦ (x + a) ^ (-σ - 3)) u :=
        (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hua.ne')
      have hpow2 : ContinuousAt (fun x : ℝ ↦ (x + a) ^ (-σ - 2)) u :=
        (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hua.ne')
      refine (((continuousAt_const.mul hpow1).mul hpsi_c).sub
        (hpow2.mul (continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
          (pow_ne_zero 2 hua.ne')))).div (hpsi_c.pow 2) (pow_ne_zero 2 (hpsi_ne u hu.1))
    have hE'_cont : ContinuousOn (fun u : ℝ ↦ (I * (psi u : ℂ)) * E u) (Set.Icc (N : ℝ) K) := by
      refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
      have hua : 0 < u + a := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) N, ha]
      have hpsi_c : ContinuousAt psi u :=
        continuousAt_const.sub (continuousAt_const.div (continuousAt_id.add continuousAt_const) hua.ne')
      have hθ_c : ContinuousAt θ u :=
        (continuousAt_const.mul continuousAt_id).sub
          (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log hua.ne'))
      exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hpsi_c)).mul
        (Complex.continuous_exp.continuousAt.comp
          ((Complex.continuous_ofReal.continuousAt.comp hθ_c).mul continuousAt_const))
    have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF_c hE_c
      (hF'_cont.intervalIntegrable_of_Icc hle) (hE'_cont.intervalIntegrable_of_Icc hle)
    have hid : ∀ u ∈ Set.Icc (N : ℝ) K,
        (F_r u : ℂ) * ((I * (psi u : ℂ)) * E u) =
          I * (((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) *
            Complex.exp ((ω * u : ℝ) * I)) := by
      intro u hu
      have hua : 0 < u + a := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) N, ha]
      have hpsi_nz : (psi u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpsi_ne u hu.1)
      have hcpow : ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) =
          (((u + a) ^ (-σ - 2) : ℝ) : ℂ) * Complex.exp (-(t * Real.log (u + a) : ℝ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hua.ne'),
          ← Complex.ofReal_log hua.le, Real.rpow_def_of_pos hua, Complex.ofReal_exp]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp only [F_r, E, θ]
      rw [hcpow, Complex.ofReal_div]
      have hid1 : (((u + a) ^ (-σ - 2) : ℝ) : ℂ) / (psi u : ℂ) * (I * (psi u : ℂ)) =
          I * (((u + a) ^ (-σ - 2) : ℝ) : ℂ) := by
        field_simp [hpsi_nz]
      have hexp_split : Complex.exp (((ω * u - t * Real.log (u + a) : ℝ) : ℂ) * I) =
          Complex.exp (-(t * Real.log (u + a) : ℝ) * I) * Complex.exp ((ω * u : ℝ) * I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        (((u + a) ^ (-σ - 2) : ℝ) : ℂ) / (psi u : ℂ) *
            ((I * (psi u : ℂ)) * Complex.exp (((ω * u - t * Real.log (u + a) : ℝ) : ℂ) * I))
            = ((((u + a) ^ (-σ - 2) : ℝ) : ℂ) / (psi u : ℂ) * (I * (psi u : ℂ))) *
                Complex.exp (((ω * u - t * Real.log (u + a) : ℝ) : ℂ) * I) := by ring
        _ = (I * (((u + a) ^ (-σ - 2) : ℝ) : ℂ)) *
              (Complex.exp (-(t * Real.log (u + a) : ℝ) * I) * Complex.exp ((ω * u : ℝ) * I)) := by
            rw [hid1, hexp_split]
        _ = I * ((((u + a) ^ (-σ - 2) : ℝ) : ℂ) *
              Complex.exp (-(t * Real.log (u + a) : ℝ) * I) * Complex.exp ((ω * u : ℝ) * I)) := by
            ring
    have hid' : ∀ u ∈ Set.uIcc (N : ℝ) K,
        (F_r u : ℂ) * ((I * (psi u : ℂ)) * E u) =
          I * (((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) *
            Complex.exp ((ω * u : ℝ) * I)) := by
      intro u hu; rw [Set.uIcc_of_le hle] at hu; exact hid u hu
    have hcongr : ∫ u in (N : ℝ)..K, (F_r u : ℂ) * ((I * (psi u : ℂ)) * E u) =
        I * ∫ u in (N : ℝ)..K, ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) *
          Complex.exp ((ω * u : ℝ) * I) := by
      rw [intervalIntegral.integral_congr hid', intervalIntegral.integral_const_mul]
    rw [hcongr] at hmul
    have hii : (-I) * I = 1 := by
      calc (-I) * I = -(I * I) := by ring
        _ = -(-1) := by rw [I_mul_I]
        _ = 1 := by ring
    calc
      ∫ u in (N : ℝ)..K, ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) *
          Complex.exp ((ω * u : ℝ) * I)
          = (-I) * (I * ∫ u in (N : ℝ)..K,
              ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) *
                Complex.exp ((ω * u : ℝ) * I)) := by
        rw [← mul_assoc, hii, one_mul]
      _ = (-I) * (((F_r K : ℂ) * E K - (F_r N : ℂ) * E N) -
            ∫ u in (N : ℝ)..K, (F'_r u : ℂ) * E u) := by
        rw [hmul]
  have hint_lhs : IntegrableOn (fun u : ℝ ↦
      ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) * Complex.exp ((ω * u : ℝ) * I))
      (Set.Ioi (N : ℝ)) := by
    have hdom := (smAM_integrableOn_shift_rpow_Ioi (Nat.cast_nonneg N) ha (by linarith : -σ - 2 < -1))
    refine Integrable.mono' hdom ?_ ?_
    · have hc1 : ContinuousOn (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2))
          (Set.Ioi (N : ℝ)) :=
        continuousOn_of_forall_continuousAt fun u hu ↦ by
          have hu_gt : (N : ℝ) < u := hu
          exact (cpow_shift_hasDerivAt (by linarith [Nat.cast_nonneg (α := ℝ) N, ha]) _).continuousAt
      have hc2 : Continuous (fun u : ℝ ↦ Complex.exp ((ω * u : ℝ) * I)) := by fun_prop
      exact (hc1.mul hc2.continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_gt : (N : ℝ) < u := hu
      have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hua, Complex.norm_exp_ofReal_mul_I, mul_one]
      simp [sub_re, neg_re, re_ofNat]
  have hF'_dom : ∀ u ∈ Set.Ioi (N : ℝ),
      ‖(F'_r u : ℂ) * E u‖ ≤
        ((σ + 2) / δ) * (u + a) ^ (-σ - 3) + (|t| / δ ^ 2) * (u + a) ^ (-σ - 4) := by
    intro u hu
    have hu_gt : (N : ℝ) < u := hu
    have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha]
    have hpsiu : δ ≤ |psi u| := hpsi_lb u (le_of_lt hu)
    have hE_norm : ‖E u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsplit : F'_r u =
        (-σ - 2) * (u + a) ^ (-σ - 3) / psi u -
          t * (u + a) ^ (-σ - 4) / (psi u) ^ 2 := by
      dsimp only [F'_r]
      have hpow_eq : (u + a) ^ (-σ - 2) / (u + a) ^ 2 = (u + a) ^ (-σ - 4) := by
        rw [← Real.rpow_natCast (u + a) 2, ← Real.rpow_sub hua]
        congr 1; ring
      have hpsi_ne' := hpsi_ne u (le_of_lt hu)
      calc
        ((-σ - 2) * (u + a) ^ (-σ - 3) * psi u - (u + a) ^ (-σ - 2) * (t / (u + a) ^ 2)) / (psi u) ^ 2
            = (-σ - 2) * (u + a) ^ (-σ - 3) / psi u -
                t * ((u + a) ^ (-σ - 2) / (u + a) ^ 2) / (psi u) ^ 2 := by
          field_simp [hpsi_ne']
        _ = (-σ - 2) * (u + a) ^ (-σ - 3) / psi u - t * (u + a) ^ (-σ - 4) / (psi u) ^ 2 := by
          rw [hpow_eq]
    rw [hsplit]
    have h1 : |(-σ - 2) * (u + a) ^ (-σ - 3) / psi u| ≤ ((σ + 2) / δ) * (u + a) ^ (-σ - 3) := by
      rw [abs_div, abs_mul, abs_of_neg (by linarith : -σ - 2 < 0),
        abs_of_pos (Real.rpow_pos_of_pos hua _), show -(-σ - 2) = σ + 2 by ring]
      calc
        (σ + 2) * (u + a) ^ (-σ - 3) / |psi u|
            ≤ (σ + 2) * (u + a) ^ (-σ - 3) / δ := div_le_div_of_nonneg_left (by positivity) hδ_pos hpsiu
        _ = ((σ + 2) / δ) * (u + a) ^ (-σ - 3) := by ring
    have h2 : |t * (u + a) ^ (-σ - 4) / (psi u) ^ 2| ≤ (|t| / δ ^ 2) * (u + a) ^ (-σ - 4) := by
      rw [abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hua _), abs_pow]
      have hsq : δ ^ 2 ≤ |psi u| ^ 2 := sq_le_sq' (by linarith) hpsiu
      calc
        |t| * (u + a) ^ (-σ - 4) / |psi u| ^ 2
            ≤ |t| * (u + a) ^ (-σ - 4) / δ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ_pos) hsq
        _ = (|t| / δ ^ 2) * (u + a) ^ (-σ - 4) := by ring
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hint_F'_dom : IntegrableOn
      (fun u : ℝ ↦ ((σ + 2) / δ) * (u + a) ^ (-σ - 3) + (|t| / δ ^ 2) * (u + a) ^ (-σ - 4))
      (Set.Ioi (N : ℝ)) :=
    ((smAM_integrableOn_shift_rpow_Ioi (Nat.cast_nonneg N) ha (by linarith : -σ - 3 < -1)).const_mul _).add
      ((smAM_integrableOn_shift_rpow_Ioi (Nat.cast_nonneg N) ha (by linarith : -σ - 4 < -1)).const_mul _)
  have hint_F' : IntegrableOn (fun u : ℝ ↦ (F'_r u : ℂ) * E u) (Set.Ioi (N : ℝ)) := by
    refine Integrable.mono' hint_F'_dom ?_ ?_
    · have hc1 : ContinuousOn (fun u : ℝ ↦ (F'_r u : ℂ)) (Set.Ioi (N : ℝ)) := by
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
        have hu_gt : (N : ℝ) < u := hu
        have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha]
        have hpsi_c : ContinuousAt psi u :=
          continuousAt_const.sub (continuousAt_const.div (continuousAt_id.add continuousAt_const) hua.ne')
        have hpow1 : ContinuousAt (fun x : ℝ ↦ (x + a) ^ (-σ - 3)) u :=
          (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hua.ne')
        have hpow2 : ContinuousAt (fun x : ℝ ↦ (x + a) ^ (-σ - 2)) u :=
          (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hua.ne')
        refine (((continuousAt_const.mul hpow1).mul hpsi_c).sub
          (hpow2.mul (continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow 2)
            (pow_ne_zero 2 hua.ne')))).div (hpsi_c.pow 2) (pow_ne_zero 2 (hpsi_ne u (le_of_lt hu)))
      have hc2 : ContinuousOn E (Set.Ioi (N : ℝ)) := by
        refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
        have hu_gt : (N : ℝ) < u := hu
        have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha]
        have hθ_c : ContinuousAt θ u :=
          (continuousAt_const.mul continuousAt_id).sub
            (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).log hua.ne'))
        exact Complex.continuous_exp.continuousAt.comp
          ((Complex.continuous_ofReal.continuousAt.comp hθ_c).mul continuousAt_const)
      exact (hc1.mul hc2).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hF'_dom u hu
  have hint_lhs_lim :
      Tendsto (fun K : ℕ ↦ ∫ u in (N : ℝ)..K,
          ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) * Complex.exp ((ω * u : ℝ) * I))
        atTop (𝓝 (∫ u in Set.Ioi (N : ℝ),
          ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) * Complex.exp ((ω * u : ℝ) * I))) :=
    (intervalIntegral_tendsto_integral_Ioi N hint_lhs tendsto_id).comp tendsto_natCast_atTop_atTop
  have hint_F'_lim :
      Tendsto (fun K : ℕ ↦ ∫ u in (N : ℝ)..K, (F'_r u : ℂ) * E u)
        atTop (𝓝 (∫ u in Set.Ioi (N : ℝ), (F'_r u : ℂ) * E u)) :=
    (intervalIntegral_tendsto_integral_Ioi N hint_F' tendsto_id).comp tendsto_natCast_atTop_atTop
  have hFE_lim : Tendsto (fun K : ℕ ↦ (F_r K : ℂ) * E K) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hadd : Tendsto (fun K : ℕ ↦ (K : ℝ) + a) atTop atTop :=
      tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun K : ℕ ↦ ((K : ℝ) + a) ^ (-σ - 2) / δ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun K : ℕ ↦ ((K : ℝ) + a) ^ (-σ - 2)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < σ + 2)).comp hadd).congr fun K ↦ by
          dsimp; rw [show -(σ + 2) = -σ - 2 by ring]
      simpa using h0.div_const δ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow
    filter_upwards [eventually_ge_atTop N] with K hNK
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hKa : 0 < (K : ℝ) + a := by positivity
    have hpsiK : δ ≤ |psi K| := hpsi_lb K (Nat.cast_le.mpr hNK)
    dsimp only [F_r]
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hKa _)]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hKa.le _) hδ_pos hpsiK
  have hrhs_lim :
      Tendsto (fun K : ℕ ↦ (-I) * (((F_r K : ℂ) * E K - (F_r N : ℂ) * E N) -
          ∫ u in (N : ℝ)..K, (F'_r u : ℂ) * E u))
        atTop (𝓝 ((-I) * ((0 - (F_r N : ℂ) * E N) -
          ∫ u in Set.Ioi (N : ℝ), (F'_r u : ℂ) * E u))) :=
    ((hFE_lim.sub_const _).sub hint_F'_lim).const_mul (-I)
  have heq_int :
      ∫ u in Set.Ioi (N : ℝ),
          ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2) * Complex.exp ((ω * u : ℝ) * I) =
        (-I) * (-(F_r N : ℂ) * E N - ∫ u in Set.Ioi (N : ℝ), (F'_r u : ℂ) * E u) := by
    have hlim' := hrhs_lim.congr' (by
      filter_upwards [eventually_ge_atTop N] with K hNK; exact (hibp K hNK).symm)
    simpa only [zero_sub, neg_mul] using tendsto_nhds_unique hint_lhs_lim hlim'
  have hFN_bd : ‖(F_r N : ℂ) * E N‖ ≤ M ^ (-σ - 2) / δ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [F_r]
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hM_pos _)]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hM_pos.le _) hδ_pos (hpsi_lb N le_rfl)
  have hF'_int_bd :
      ‖∫ u in Set.Ioi (N : ℝ), (F'_r u : ℂ) * E u‖ ≤
        M ^ (-σ - 2) / δ + |t| * M ^ (-σ - 3) / (3 * δ ^ 2) := by
    have h1 := smAM_integral_shift_rpow_Ioi (Nat.cast_nonneg N) ha (by linarith : 1 < σ + 3)
    have h2 := smAM_integral_shift_rpow_Ioi (Nat.cast_nonneg N) ha (by linarith : 1 < σ + 4)
    have hdom_eval :
        ∫ u in Set.Ioi (N : ℝ),
            (((σ + 2) / δ) * (u + a) ^ (-σ - 3) + (|t| / δ ^ 2) * (u + a) ^ (-σ - 4)) =
          ((σ + 2) / δ) * (M ^ (-σ - 2) / (σ + 2)) +
            (|t| / δ ^ 2) * (M ^ (-σ - 3) / (σ + 3)) := by
      rw [integral_add
        ((smAM_integrableOn_shift_rpow_Ioi (Nat.cast_nonneg N) ha (by linarith : -σ - 3 < -1)).const_mul _)
        ((smAM_integrableOn_shift_rpow_Ioi (Nat.cast_nonneg N) ha (by linarith : -σ - 4 < -1)).const_mul _),
        integral_const_mul, integral_const_mul]
      have ha3 : ∫ u in Set.Ioi (N : ℝ), (u + a) ^ (-σ - 3) = M ^ (-σ - 2) / (σ + 2) := by
        simpa [show -(σ + 3) = -σ - 3 by ring, show 1 - (σ + 3) = -σ - 2 by ring,
          show (σ + 3) - 1 = σ + 2 by ring] using h1
      have ha4 : ∫ u in Set.Ioi (N : ℝ), (u + a) ^ (-σ - 4) = M ^ (-σ - 3) / (σ + 3) := by
        simpa [show -(σ + 4) = -σ - 4 by ring, show 1 - (σ + 4) = -σ - 3 by ring,
          show (σ + 4) - 1 = σ + 3 by ring] using h2
      rw [ha3, ha4]
    calc
      ‖∫ u in Set.Ioi (N : ℝ), (F'_r u : ℂ) * E u‖
          ≤ ∫ u in Set.Ioi (N : ℝ), ‖(F'_r u : ℂ) * E u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (N : ℝ),
            (((σ + 2) / δ) * (u + a) ^ (-σ - 3) + (|t| / δ ^ 2) * (u + a) ^ (-σ - 4)) :=
          setIntegral_mono_on hint_F'.norm hint_F'_dom measurableSet_Ioi fun u hu ↦ hF'_dom u hu
      _ = ((σ + 2) / δ) * (M ^ (-σ - 2) / (σ + 2)) +
            (|t| / δ ^ 2) * (M ^ (-σ - 3) / (σ + 3)) := hdom_eval
      _ = M ^ (-σ - 2) / δ + (|t| / δ ^ 2) * (M ^ (-σ - 3) / (σ + 3)) := by
          rw [show ((σ + 2) / δ) * (M ^ (-σ - 2) / (σ + 2)) = M ^ (-σ - 2) / δ by
            field_simp [show σ + 2 ≠ 0 by linarith, hδ_pos.ne']]
      _ ≤ M ^ (-σ - 2) / δ + (|t| / δ ^ 2) * (M ^ (-σ - 3) / 3) := by
          gcongr
          linarith
      _ = M ^ (-σ - 2) / δ + |t| * M ^ (-σ - 3) / (3 * δ ^ 2) := by ring
  rw [heq_int, norm_mul, norm_neg, Complex.norm_I, one_mul]
  calc
    ‖-(F_r N : ℂ) * E N - ∫ u in Set.Ioi (N : ℝ), (F'_r u : ℂ) * E u‖
        ≤ ‖-(F_r N : ℂ) * E N‖ + ‖∫ u in Set.Ioi (N : ℝ), (F'_r u : ℂ) * E u‖ := norm_sub_le _ _
    _ = ‖(F_r N : ℂ) * E N‖ + ‖∫ u in Set.Ioi (N : ℝ), (F'_r u : ℂ) * E u‖ := by
        rw [show -(F_r N : ℂ) * E N = -((F_r N : ℂ) * E N) by ring, norm_neg]
    _ ≤ M ^ (-σ - 2) / δ + (M ^ (-σ - 2) / δ + |t| * M ^ (-σ - 3) / (3 * δ ^ 2)) :=
        id <| add_le_add hFN_bd hF'_int_bd
    _ = M ^ (-σ - 2) / δ + M ^ (-σ - 2) / δ + |t| * M ^ (-σ - 3) / (3 * δ ^ 2) := by ring

lemma smAM_tsum_one_div_nat_add_one_cube_summable :
    Summable fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 3 := by
  have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
  refine (summable_nat_add_iff 1).mpr h |>.congr fun m ↦ ?_
  simp [Nat.cast_add, Nat.cast_one]

noncomputable def hurwitzBernoulliMode (a : ℝ) (s : ℂ) (m : ℕ) (u : ℝ) : ℂ :=
    ((1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) *
      ((Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
        Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)) *
          ((u + a : ℝ) : ℂ) ^ (-s - 2))

theorem hasSum_hurwitzBernoulliMode {a σ t : ℝ} (ha_pos : 0 < a) (hσ : 0 < σ) {N : ℝ} (hN : 0≤N) :
    let s := (σ:ℂ)+(t:ℂ)*I
    HasSum (fun m : ℕ => ∫ u in Set.Ioi (N:ℝ), hurwitzBernoulliMode a s m u)
      (∫ u in Set.Ioi (N:ℝ), (bernoulliKernel 2 u:ℂ)*((u+a:ℝ):ℂ)^(-s-2)) := by
  intro s
  let M : ℝ := (N:ℝ)+a
  let term := hurwitzBernoulliMode a s
  have hterm_eq : ∀ u : ℝ,
      (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2) = ∑' m : ℕ, term m u := by
    intro u
    rw [bernoulliKernel_two_eq_tsum_exp u, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    dsimp only [term,hurwitzBernoulliMode]
    ring
  have hint_term : ∀ m : ℕ, IntegrableOn (term m) (Set.Ioi (N : ℝ)) := by
    intro m
    have hdom : IntegrableOn (fun u : ℝ ↦
        (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * (u + a) ^ (-σ - 2)) (Set.Ioi (N : ℝ)) :=
      (smAM_integrableOn_shift_rpow_Ioi hN ha_pos (by linarith)).const_mul _
    refine Integrable.mono' hdom ?_ ?_
    · have hc_pow : ContinuousOn (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s - 2)) (Set.Ioi (N : ℝ)) :=
        continuousOn_of_forall_continuousAt fun u hu ↦ by
          have hu_gt : (N : ℝ) < u := hu
          exact (cpow_shift_hasDerivAt (by linarith [hN, ha_pos])
            (-s - 2)).continuousAt
      have hc_exp : Continuous (fun u : ℝ ↦
          ((1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
              Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I))) := by fun_prop
      have hreord : term m = fun u : ℝ ↦
          (((1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
              Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I))) *
            ((u + a : ℝ) : ℂ) ^ (-s - 2) := by
        ext u; dsimp [term,hurwitzBernoulliMode]; ring
      rw [hreord]
      exact (hc_exp.continuousOn.mul hc_pow).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_gt : (N : ℝ) < u := hu
      have hua : 0 < u + a := by linarith [hN, ha_pos]
      dsimp only [term,hurwitzBernoulliMode]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_cpow_eq_rpow_re_of_pos hua, show (-s - 2).re = -σ - 2 by simp [s]]
      have hexp2 :
          ‖Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
              Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)‖ ≤ 2 := by
        have h1 : ‖Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)‖ = 1 :=
          Complex.norm_exp_ofReal_mul_I _
        have h2 : ‖Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)‖ = 1 := by
          simpa using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * ((m : ℝ) + 1) * u))
        exact (norm_add_le _ _).trans (by linarith)
      calc
        1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) *
            (‖Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
              Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)‖ * (u + a) ^ (-σ - 2))
            ≤ 1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) * (2 * (u + a) ^ (-σ - 2)) := by
          gcongr
        _ = 1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) * (u + a) ^ (-σ - 2) := by
          field_simp; ring
  have hnorm_int_le : ∀ m : ℕ,
      ∫ u in Set.Ioi (N : ℝ), ‖term m u‖ ≤
        (M ^ (-σ - 1) / (2 * Real.pi ^ 2 * (σ + 1))) * (1 / ((m : ℝ) + 1) ^ 2) := by
    intro m
    have hdom : IntegrableOn (fun u : ℝ ↦
        (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * (u + a) ^ (-σ - 2)) (Set.Ioi (N : ℝ)) :=
      (smAM_integrableOn_shift_rpow_Ioi hN ha_pos (by linarith)).const_mul _
    calc
      ∫ u in Set.Ioi (N : ℝ), ‖term m u‖
          ≤ ∫ u in Set.Ioi (N : ℝ),
              (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * (u + a) ^ (-σ - 2) := by
        refine setIntegral_mono_on (hint_term m).norm hdom measurableSet_Ioi fun u hu ↦ ?_
        have hu_gt : (N : ℝ) < u := hu
        have hua : 0 < u + a := by linarith [hN, ha_pos]
        dsimp only [term,hurwitzBernoulliMode]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_cpow_eq_rpow_re_of_pos hua, show (-s - 2).re = -σ - 2 by simp [s]]
        have hexp2 :
            ‖Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
                Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)‖ ≤ 2 := by
          have h1 := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((m : ℝ) + 1) * u)
          have h2 : ‖Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)‖ = 1 := by
            simpa using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * ((m : ℝ) + 1) * u))
          exact (norm_add_le _ _).trans (by linarith)
        calc
          1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) *
              (‖Complex.exp ((2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I) +
                Complex.exp (-(2 * Real.pi * ((m : ℝ) + 1) * u : ℝ) * I)‖ * (u + a) ^ (-σ - 2))
              ≤ 1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) * (2 * (u + a) ^ (-σ - 2)) := by
            gcongr
          _ = 1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) * (u + a) ^ (-σ - 2) := by
            field_simp; ring
      _ = (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) *
            ∫ u in Set.Ioi (N : ℝ), (u + a) ^ (-σ - 2) := integral_const_mul _ _
      _ = (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * (M ^ (-σ - 1) / (σ + 1)) := by
          have hint_val := smAM_integral_shift_rpow_Ioi hN ha_pos (by linarith : 1 < σ + 2)
          rw [show -(σ + 2) = -σ - 2 by ring, show 1 - (σ + 2) = -σ - 1 by ring,
            show (σ + 2) - 1 = σ + 1 by ring] at hint_val
          rw [hint_val]
      _ = (M ^ (-σ - 1) / (2 * Real.pi ^ 2 * (σ + 1))) * (1 / ((m : ℝ) + 1) ^ 2) := by
          field_simp
  have hsumm_norms : Summable fun m : ℕ ↦ ∫ u in Set.Ioi (N : ℝ), ‖term m u‖ := by
    have h2 : Summable fun m : ℕ ↦
        (M ^ (-σ - 1) / (2 * Real.pi ^ 2 * (σ + 1))) * (1 / ((m : ℝ) + 1) ^ 2) := by
      have hraw := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left
        (M ^ (-σ - 1) / (2 * Real.pi ^ 2 * (σ + 1)))
      have hshift := (summable_nat_add_iff 1).mpr hraw
      refine hshift.congr fun m ↦ ?_
      simp [Nat.cast_add, Nat.cast_one]
    exact Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun u ↦ norm_nonneg _)
      hnorm_int_le h2
  convert hasSum_integral_of_summable_integral_norm hint_term hsumm_norms using 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => hterm_eq u

lemma smAM_bernoulliKernel_two_oscillatory_tail_bound {c : ℝ} (hc0 : 0 < c)
    (hc2pi : c < 2 * Real.pi) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ ⦃N : ℕ⦄ ⦃a σ t : ℝ⦄, a ∈ Set.Ioc (0 : ℝ) 1 → 0 < σ →
      |t| ≤ c * ((N : ℝ) + a) →
        ‖(t : ℂ) ^ 2 * ∫ u in Set.Ioi (N : ℝ),
            (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I) - 2)‖ ≤
          C_b * ((N : ℝ) + a) ^ (-σ) := by
  let S3 : ℝ := ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 3
  have hS3_pos : 0 < S3 := by
    have h0 := smAM_tsum_one_div_nat_add_one_cube_summable.le_tsum 0 fun m _ ↦ by positivity
    simp only [Nat.cast_zero, zero_add, one_pow, div_one] at h0
    linarith
  let gap : ℝ := 2 * Real.pi - c
  have hgap_pos : 0 < gap := sub_pos.mpr hc2pi
  let C_b : ℝ := S3 * (c ^ 2 / (Real.pi ^ 2 * gap) + c ^ 3 / (6 * Real.pi ^ 2 * gap ^ 2))
  have hCb_pos : 0 < C_b := by positivity
  refine ⟨C_b, hCb_pos, fun N a σ t ha hσ ht_le ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  let M : ℝ := (N : ℝ) + a
  have ha_pos : 0 < a := ha.1
  have hM_pos : 0 < M := by positivity
  let term := hurwitzBernoulliMode a s
  have hint_tsum := (hasSum_hurwitzBernoulliMode (t:=t) ha_pos hσ (Nat.cast_nonneg N)).tsum_eq.symm
  have hterm_bd : ∀ m : ℕ,
      ‖(t : ℂ) ^ 2 * ∫ u in Set.Ioi (N : ℝ), term m u‖ ≤
        (c ^ 2 / (Real.pi ^ 2 * gap) + c ^ 3 / (6 * Real.pi ^ 2 * gap ^ 2)) *
          M ^ (-σ) * (1 / ((m : ℝ) + 1) ^ 3) := by
    intro m
    let ω : ℝ := 2 * Real.pi * ((m : ℝ) + 1)
    have hω_pos : 0 < ω := by positivity
    have hgap_m : ((m : ℝ) + 1) * gap ≤ ω - |t| / M := by
      have htM : |t| / M ≤ c := (div_le_iff₀ hM_pos).mpr ht_le
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      calc
        ((m : ℝ) + 1) * gap = 2 * Real.pi * ((m : ℝ) + 1) - ((m : ℝ) + 1) * c := by
          dsimp [gap, ω]; ring
        _ ≤ 2 * Real.pi * ((m : ℝ) + 1) - 1 * c := by gcongr
        _ = ω - c := by ring
        _ ≤ ω - |t| / M := by linarith
    have hδ_pos : 0 < ω - |t| / M := lt_of_lt_of_le (mul_pos (by positivity) hgap_pos) hgap_m
    have hδ_pos' : 0 < |-ω| - |t| / M := by simpa [abs_neg, abs_of_pos hω_pos] using hδ_pos
    have hosc_pos := smAM_oscillatory_integral_bound (N := N) (a := a) (σ := σ) (t := t) (ω := ω)
      ha_pos hσ (by simpa [abs_of_pos hω_pos] using hδ_pos)
    have hosc_neg := smAM_oscillatory_integral_bound (N := N) (a := a) (σ := σ) (t := t) (ω := -ω)
      ha_pos hσ hδ_pos'
    simp only [abs_neg, abs_of_pos hω_pos] at hosc_pos hosc_neg
    have hint1 : IntegrableOn
        (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((ω * u : ℝ) * I))
        (Set.Ioi (N : ℝ)) := by
      have hdom := smAM_integrableOn_shift_rpow_Ioi (Nat.cast_nonneg N) ha_pos (by linarith : -σ - 2 < -1)
      refine Integrable.mono' hdom ?_ ?_
      · have hc1 : ContinuousOn (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s - 2)) (Set.Ioi (N : ℝ)) :=
          continuousOn_of_forall_continuousAt fun u hu ↦ by
            have hu_gt : (N : ℝ) < u := hu
            exact (cpow_shift_hasDerivAt (by linarith [Nat.cast_nonneg (α := ℝ) N, ha_pos])
              (-s - 2)).continuousAt
        exact (hc1.mul (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp ((ω * u : ℝ) * I)).continuousOn).aestronglyMeasurable
          measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_gt : (N : ℝ) < u := hu
        have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha_pos]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hua, Complex.norm_exp_ofReal_mul_I, mul_one]
        simp [s, sub_re, neg_re, re_ofNat]
    have hint2 : IntegrableOn
        (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((-ω * u : ℝ) * I))
        (Set.Ioi (N : ℝ)) := by
      have hdom := smAM_integrableOn_shift_rpow_Ioi (Nat.cast_nonneg N) ha_pos (by linarith : -σ - 2 < -1)
      refine Integrable.mono' hdom ?_ ?_
      · have hc1 : ContinuousOn (fun u : ℝ ↦ ((u + a : ℝ) : ℂ) ^ (-s - 2)) (Set.Ioi (N : ℝ)) :=
          continuousOn_of_forall_continuousAt fun u hu ↦ by
            have hu_gt : (N : ℝ) < u := hu
            exact (cpow_shift_hasDerivAt (by linarith [Nat.cast_nonneg (α := ℝ) N, ha_pos])
              (-s - 2)).continuousAt
        exact (hc1.mul (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp ((-ω * u : ℝ) * I)).continuousOn).aestronglyMeasurable
          measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_gt : (N : ℝ) < u := hu
        have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha_pos]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hua, Complex.norm_exp_ofReal_mul_I, mul_one]
        simp [s, sub_re, neg_re, re_ofNat]
    have hsplit_int : ∫ u in Set.Ioi (N : ℝ), term m u =
        ((1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) *
          ((∫ u in Set.Ioi (N : ℝ), ((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((ω * u : ℝ) * I)) +
            ∫ u in Set.Ioi (N : ℝ), ((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((-ω * u : ℝ) * I)) := by
      have h1 : (fun u : ℝ ↦ term m u) = fun u : ℝ ↦
          ((1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) *
            (((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((ω * u : ℝ) * I) +
              ((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((-ω * u : ℝ) * I)) := by
        ext u; dsimp [term, hurwitzBernoulliMode, ω]; push_cast; ring
      rw [h1, integral_const_mul, integral_add hint1 hint2]
    rw [hsplit_int, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hosc_pos' : ‖∫ u in Set.Ioi (N : ℝ), ((u + a : ℝ) : ℂ) ^ (-s - 2) *
        Complex.exp ((ω * u : ℝ) * I)‖ ≤
        M ^ (-σ - 2) / (ω - |t| / M) + M ^ (-σ - 2) / (ω - |t| / M) +
          |t| * M ^ (-σ - 3) / (3 * (ω - |t| / M) ^ 2) := hosc_pos
    have hosc_neg' : ‖∫ u in Set.Ioi (N : ℝ), ((u + a : ℝ) : ℂ) ^ (-s - 2) *
        Complex.exp ((-ω * u : ℝ) * I)‖ ≤
        M ^ (-σ - 2) / (ω - |t| / M) + M ^ (-σ - 2) / (ω - |t| / M) +
          |t| * M ^ (-σ - 3) / (3 * (ω - |t| / M) ^ 2) := hosc_neg
    have hsum_osc :
        ‖(∫ u in Set.Ioi (N : ℝ), ((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((ω * u : ℝ) * I)) +
            ∫ u in Set.Ioi (N : ℝ), ((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((-ω * u : ℝ) * I)‖ ≤
          4 * M ^ (-σ - 2) / (ω - |t| / M) + 2 * |t| * M ^ (-σ - 3) / (3 * (ω - |t| / M) ^ 2) := by
      refine (norm_add_le _ _).trans ?_
      have hsum := add_le_add hosc_pos' hosc_neg'
      exact hsum.trans_eq (by ring)
    have hinv1 : (ω - |t| / M)⁻¹ ≤ (((m : ℝ) + 1) * gap)⁻¹ :=
      inv_anti₀ (mul_pos (by positivity) hgap_pos) hgap_m
    have hinv2 : ((ω - |t| / M) ^ 2)⁻¹ ≤ ((((m : ℝ) + 1) * gap) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos (mul_pos (by positivity) hgap_pos))
        (sq_le_sq' (by linarith [mul_pos (by positivity : 0 < (m : ℝ) + 1) hgap_pos]) hgap_m)
    have ht_sq : t ^ 2 ≤ c ^ 2 * M ^ 2 := by
      rw [← sq_abs t]
      exact (pow_le_pow_left₀ (abs_nonneg t) ht_le 2).trans_eq (by ring)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1_term :
        t ^ 2 * (1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) *
            (4 * M ^ (-σ - 2) / (ω - |t| / M)) ≤
          (c ^ 2 / (Real.pi ^ 2 * gap)) * M ^ (-σ) * (1 / ((m : ℝ) + 1) ^ 3) := by
      have hpowM : M ^ 2 * M ^ (-σ - 2) = M ^ (-σ) := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]
        congr 1; ring
      calc
        t ^ 2 * (1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * (4 * M ^ (-σ - 2) / (ω - |t| / M))
            = (t ^ 2 * M ^ (-σ - 2)) * (1 / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * (ω - |t| / M)⁻¹ := by
          field_simp
        _ ≤ (c ^ 2 * M ^ 2 * M ^ (-σ - 2)) * (1 / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) *
              (((m : ℝ) + 1) * gap)⁻¹ := by gcongr
        _ = (c ^ 2 / (Real.pi ^ 2 * gap)) * (M ^ 2 * M ^ (-σ - 2)) * (1 / ((m : ℝ) + 1) ^ 3) := by
          field_simp
        _ = (c ^ 2 / (Real.pi ^ 2 * gap)) * M ^ (-σ) * (1 / ((m : ℝ) + 1) ^ 3) := by rw [hpowM]
    have h2_term :
        t ^ 2 * (1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) *
            (2 * |t| * M ^ (-σ - 3) / (3 * (ω - |t| / M) ^ 2)) ≤
          (c ^ 3 / (6 * Real.pi ^ 2 * gap ^ 2)) * M ^ (-σ) * (1 / ((m : ℝ) + 1) ^ 3) := by
      have hpowM : M ^ 3 * M ^ (-σ - 3) = M ^ (-σ) := by
        rw [← Real.rpow_natCast M 3, ← Real.rpow_add hM_pos]
        congr 1; ring
      have ht_cube : t ^ 2 * |t| ≤ c ^ 3 * M ^ 3 := by
        have ht_le' : |t| ≤ c * M := ht_le
        calc
          t ^ 2 * |t| ≤ (c ^ 2 * M ^ 2) * (c * M) :=
            mul_le_mul ht_sq ht_le' (abs_nonneg t) (by positivity)
          _ = c ^ 3 * M ^ 3 := by ring
      have hm4 : (1 / ((m : ℝ) + 1) ^ 4) ≤ 1 / ((m : ℝ) + 1) ^ 3 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hm1 (by norm_num : 3 ≤ 4))
      calc
        t ^ 2 * (1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) *
              (2 * |t| * M ^ (-σ - 3) / (3 * (ω - |t| / M) ^ 2))
            = (t ^ 2 * |t| * M ^ (-σ - 3)) * (1 / (6 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) *
                ((ω - |t| / M) ^ 2)⁻¹ := by
          field_simp; ring
        _ ≤ (c ^ 3 * M ^ 3 * M ^ (-σ - 3)) * (1 / (6 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) *
              ((((m : ℝ) + 1) * gap) ^ 2)⁻¹ := by gcongr
        _ = (c ^ 3 / (6 * Real.pi ^ 2 * gap ^ 2)) * (M ^ 3 * M ^ (-σ - 3)) *
              (1 / ((m : ℝ) + 1) ^ 4) := by
          field_simp
        _ ≤ (c ^ 3 / (6 * Real.pi ^ 2 * gap ^ 2)) * M ^ (-σ) * (1 / ((m : ℝ) + 1) ^ 3) := by
          rw [hpowM]; gcongr
    calc
      t ^ 2 * (1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) *
          ‖(∫ u in Set.Ioi (N : ℝ), ((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((ω * u : ℝ) * I)) +
            ∫ u in Set.Ioi (N : ℝ), ((u + a : ℝ) : ℂ) ^ (-s - 2) * Complex.exp ((-ω * u : ℝ) * I)‖)
          ≤ t ^ 2 * (1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) *
              (4 * M ^ (-σ - 2) / (ω - |t| / M) + 2 * |t| * M ^ (-σ - 3) / (3 * (ω - |t| / M) ^ 2)) := by
        rw [← mul_assoc]
        gcongr
      _ = t ^ 2 * (1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) * (4 * M ^ (-σ - 2) / (ω - |t| / M)) +
            t ^ 2 * (1 / (4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) *
              (2 * |t| * M ^ (-σ - 3) / (3 * (ω - |t| / M) ^ 2)) := by ring
      _ ≤ (c ^ 2 / (Real.pi ^ 2 * gap) + c ^ 3 / (6 * Real.pi ^ 2 * gap ^ 2)) *
            M ^ (-σ) * (1 / ((m : ℝ) + 1) ^ 3) := by
        linarith [h1_term, h2_term]
  have hsumm_final : Summable fun m : ℕ ↦ ‖(t : ℂ) ^ 2 * ∫ u in Set.Ioi (N : ℝ), term m u‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd ?_
    exact smAM_tsum_one_div_nat_add_one_cube_summable.mul_left _
  rw [hint_tsum, ← tsum_mul_left]
  calc
    ‖∑' m : ℕ, (t : ℂ) ^ 2 * ∫ u in Set.Ioi (N : ℝ), term m u‖
        ≤ ∑' m : ℕ, ‖(t : ℂ) ^ 2 * ∫ u in Set.Ioi (N : ℝ), term m u‖ :=
      norm_tsum_le_tsum_norm hsumm_final
    _ ≤ ∑' m : ℕ, ((c ^ 2 / (Real.pi ^ 2 * gap) + c ^ 3 / (6 * Real.pi ^ 2 * gap ^ 2)) *
          M ^ (-σ) * (1 / ((m : ℝ) + 1) ^ 3)) :=
      hsumm_final.tsum_le_tsum hterm_bd (smAM_tsum_one_div_nat_add_one_cube_summable.mul_left _)
    _ = C_b * M ^ (-σ) := by
      rw [tsum_mul_left]
      dsimp only [C_b, S3]
      ring

theorem hurwitzZeta_approx_dirichletPoly {c : ℝ} (hc0 : 0 < c) (hc2pi : c < 2 * Real.pi) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃a : ℝ⦄, a ∈ Set.Ioc (0 : ℝ) 1 → ∀ ⦃N : ℕ⦄, ∀ ⦃σ t : ℝ⦄,
      0 < σ → ((σ : ℂ) + (t : ℂ) * I) ≠ 1 → |t| ≤ c * ((N : ℝ) + a) →
        ‖HurwitzZeta.hurwitzZeta (a : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) -
          (∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-((σ : ℂ) + (t : ℂ) * I)) -
            ((N : ℂ) + a) ^ (1 - ((σ : ℂ) + (t : ℂ) * I)) /
              (1 - ((σ : ℂ) + (t : ℂ) * I)))‖ ≤
          K * ((N : ℝ) + a) ^ (-σ) := by
  obtain ⟨C_b, hCb_pos, hosc⟩ := smAM_bernoulliKernel_two_oscillatory_tail_bound hc0 hc2pi
  let K : ℝ := 1 + c / 6 + C_b
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun a ha N σ t hσ hs1 ht_le ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  let M : ℝ := (N : ℝ) + a
  have ha_pos : 0 < a := ha.1
  have hM_pos : 0 < M := by positivity
  have hs_re : 0 < s.re := by simp [s, hσ]
  have h1 := hurwitzZeta_eq_eulerMaclaurin_Icc_of_re_pos ha N hs_re hs1
  have h2 := hurwitzZeta_eq_eulerMaclaurin_second_order_of_re_gt_neg_one ha N
    (by linarith : -1 < s.re) hs1
  have hibp_tail :
      ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1) =
        -(1 / 12 : ℂ) * ((N : ℂ) + a) ^ (-s - 1) +
          (s + 1) * (∫ u in Set.Ioi (N : ℝ),
            (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)) := by
    have hdiff_eq := congrArg (· - ∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) +
      ((N : ℂ) + a) ^ (1 - s) / (1 - s) + (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s)) (h1.symm.trans h2)
    have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_re
    have hmul_eq : s * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) =
        s * (-(1 / 12 : ℂ) * ((N : ℂ) + a) ^ (-s - 1) +
          (s + 1) * (∫ u in Set.Ioi (N : ℝ),
            (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2))) := by
      linear_combination -hdiff_eq
    exact mul_left_cancel₀ hs_ne hmul_eq
  have hexp_diff :
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s -
          (∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) - ((N : ℂ) + a) ^ (1 - s) / (1 - s)) =
        -(1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) -
          (σ : ℂ) * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) +
          (1 / 12 : ℂ) * ((t : ℂ) * I) * ((N : ℂ) + a) ^ (-s - 1) -
          ((t : ℂ) * I * ((σ + 1 : ℝ) : ℂ)) *
            (∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)) +
          (t : ℂ) ^ 2 *
            (∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)) := by
    have hs_decomp : s = (σ : ℂ) + (t : ℂ) * I := rfl
    have hs1_decomp : s + 1 = ((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      dsimp only [s]; push_cast; ring
    have hii : ((t : ℂ) * I) * ((t : ℂ) * I) = -((t : ℂ) ^ 2) := by
      calc ((t : ℂ) * I) * ((t : ℂ) * I) = (t : ℂ) ^ 2 * (I * I) := by ring
        _ = (t : ℂ) ^ 2 * (-1) := by rw [I_mul_I]
        _ = -((t : ℂ) ^ 2) := by ring
    have hs_int : s * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) =
        (σ : ℂ) * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) +
          ((t : ℂ) * I) *
            (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) := by
      rw [hs_decomp, add_mul]
    have hmul_I :
        ((t : ℂ) * I) * (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I) =
          ((t : ℂ) * I * ((σ + 1 : ℝ) : ℂ)) - (t : ℂ) ^ 2 := by
      linear_combination hii
    rw [h1]
    calc
      (∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) - ((N : ℂ) + a) ^ (1 - s) / (1 - s) -
          (1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) -
          s * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1))) -
          (∑ n ∈ Finset.Icc 0 N, ((n : ℂ) + a) ^ (-s) - ((N : ℂ) + a) ^ (1 - s) / (1 - s))
          = -(1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) -
              (σ : ℂ) * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) -
              ((t : ℂ) * I) *
                (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) := by
        rw [hs_int]; ring
      _ = -(1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) -
            (σ : ℂ) * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) -
            ((t : ℂ) * I) * (-(1 / 12 : ℂ) * ((N : ℂ) + a) ^ (-s - 1) +
              (((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I) * (∫ u in Set.Ioi (N : ℝ),
                (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2))) := by
        rw [hibp_tail, hs1_decomp]
      _ = _ := by
        have h2' : ((t : ℂ) * I) * ((((σ + 1 : ℝ) : ℂ) + (t : ℂ) * I) *
            (∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2))) =
            (((t : ℂ) * I * ((σ + 1 : ℝ) : ℂ)) - (t : ℂ) ^ 2) *
              (∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)) := by
          rw [← mul_assoc, hmul_I]
        rw [mul_add, h2']
        ring
  have hcast : ((N : ℂ) + (a : ℂ)) = ((M : ℝ) : ℂ) := by dsimp [M]; push_cast; rfl
  have h_bd1 : ‖-(1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s)‖ = (1 / 2) * M ^ (-σ) := by
    rw [hcast, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos hM_pos, show (-s).re = -σ by simp [s]]
  have h_bd2 :
      ‖(σ : ℂ) * ∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)‖ ≤
        (1 / 2) * M ^ (-σ) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * (u + a) ^ (-σ - 1)) (Set.Ioi (N : ℝ)) :=
      (smAM_integrableOn_shift_rpow_Ioi (Nat.cast_nonneg N) ha_pos (by linarith)).const_mul (1 / 2)
    have h_int := smAM_integrableOn_sawtooth_shift_cpow_Ioi (Nat.cast_nonneg N) ha_pos hs_re
    have hint_eval := smAM_integral_shift_rpow_Ioi (Nat.cast_nonneg N) ha_pos (by linarith : 1 < σ + 1)
    have hint_norm :
        ‖∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)‖ ≤
          M ^ (-σ) / (2 * σ) := by
      calc
        ‖∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)‖
            ≤ ∫ u in Set.Ioi (N : ℝ), ‖(sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ u in Set.Ioi (N : ℝ), (1 / 2 : ℝ) * (u + a) ^ (-σ - 1) := by
          refine setIntegral_mono_on h_int.norm hdom measurableSet_Ioi fun u hu ↦ ?_
          have hu_gt : (N : ℝ) < u := hu
          have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha_pos]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos hua, show (-s - 1).re = -σ - 1 by simp [s]]
          exact mul_le_mul (sawtooth_abs_le u) le_rfl (by positivity) (by positivity)
        _ = (1 / 2) * ∫ u in Set.Ioi (N : ℝ), (u + a) ^ (-σ - 1) := integral_const_mul _ _
        _ = (1 / 2) * (M ^ (-σ) / σ) := by
          rw [show -(σ + 1) = -σ - 1 by ring, show 1 - (σ + 1) = -σ by ring,
            show (σ + 1) - 1 = σ by ring] at hint_eval
          rw [hint_eval]
        _ = M ^ (-σ) / (2 * σ) := by ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    calc
      σ * ‖∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)‖
          ≤ σ * (M ^ (-σ) / (2 * σ)) := by gcongr
      _ = (1 / 2) * M ^ (-σ) := by field_simp [hσ.ne']
  have h_bd3 : ‖(1 / 12 : ℂ) * ((t : ℂ) * I) * ((N : ℂ) + a) ^ (-s - 1)‖ ≤ (c / 12) * M ^ (-σ) := by
    rw [hcast, norm_mul, norm_mul, show ‖(1 / 12 : ℂ)‖ = 1 / 12 by norm_num, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hM_pos, show (-s - 1).re = -σ - 1 by simp [s]]
    have hpow : M * M ^ (-σ - 1) = M ^ (-σ) := by
      nth_rw 1 [← Real.rpow_one M]
      rw [← Real.rpow_add hM_pos]
      congr 1; ring
    calc
      1 / 12 * |t| * M ^ (-σ - 1) ≤ 1 / 12 * (c * M) * M ^ (-σ - 1) := by gcongr
      _ = (c / 12) * (M * M ^ (-σ - 1)) := by ring
      _ = (c / 12) * M ^ (-σ) := by rw [hpow]
  have h_bd4 :
      ‖((t : ℂ) * I * ((σ + 1 : ℝ) : ℂ)) *
          ∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)‖ ≤
        (c / 12) * M ^ (-σ) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ (1 / 12 : ℝ) * (u + a) ^ (-σ - 2)) (Set.Ioi (N : ℝ)) :=
      (smAM_integrableOn_shift_rpow_Ioi (Nat.cast_nonneg N) ha_pos (by linarith)).const_mul (1 / 12)
    have h_int := integrableOn_bernoulliKernel_two_shift_cpow_Ioi (Nat.cast_nonneg N) ha_pos
      (by linarith : -1 < s.re)
    have hint_eval := smAM_integral_shift_rpow_Ioi (Nat.cast_nonneg N) ha_pos (by linarith : 1 < σ + 2)
    have hint_norm :
        ‖∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)‖ ≤
          M ^ (-σ - 1) / (12 * (σ + 1)) := by
      calc
        ‖∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)‖
            ≤ ∫ u in Set.Ioi (N : ℝ),
                ‖(bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ u in Set.Ioi (N : ℝ), (1 / 12 : ℝ) * (u + a) ^ (-σ - 2) := by
          refine setIntegral_mono_on h_int.norm hdom measurableSet_Ioi fun u hu ↦ ?_
          have hu_gt : (N : ℝ) < u := hu
          have hua : 0 < u + a := by linarith [Nat.cast_nonneg (α := ℝ) N, ha_pos]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos hua, show (-s - 2).re = -σ - 2 by simp [s]]
          exact mul_le_mul (bernoulliKernel_two_abs_le u) le_rfl (by positivity) (by positivity)
        _ = (1 / 12) * ∫ u in Set.Ioi (N : ℝ), (u + a) ^ (-σ - 2) := integral_const_mul _ _
        _ = (1 / 12) * (M ^ (-σ - 1) / (σ + 1)) := by
          rw [show -(σ + 2) = -σ - 2 by ring, show 1 - (σ + 2) = -σ - 1 by ring,
            show (σ + 2) - 1 = σ + 1 by ring] at hint_eval
          rw [hint_eval]
        _ = M ^ (-σ - 1) / (12 * (σ + 1)) := by field_simp
    have hpow : M * M ^ (-σ - 1) = M ^ (-σ) := by
      nth_rw 1 [← Real.rpow_one M]
      rw [← Real.rpow_add hM_pos]
      congr 1; ring
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc
      |t| * (σ + 1) *
          ‖∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)‖
          ≤ (c * M) * (σ + 1) * (M ^ (-σ - 1) / (12 * (σ + 1))) := by gcongr
      _ = (c / 12) * (M * M ^ (-σ - 1)) := by field_simp [show σ + 1 ≠ 0 by linarith]
      _ = (c / 12) * M ^ (-σ) := by rw [hpow]
  have h_bd5 : ‖(t : ℂ) ^ 2 * ∫ u in Set.Ioi (N : ℝ),
      (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)‖ ≤ C_b * ((N : ℝ) + a) ^ (-σ) :=
    hosc ha hσ ht_le
  rw [hexp_diff]
  have htri1 := norm_add_le
    (-(1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) -
      (σ : ℂ) * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) +
      (1 / 12 : ℂ) * ((t : ℂ) * I) * ((N : ℂ) + a) ^ (-s - 1) -
      ((t : ℂ) * I * ((σ + 1 : ℝ) : ℂ)) *
        (∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)))
    ((t : ℂ) ^ 2 * (∫ u in Set.Ioi (N : ℝ),
      (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)))
  have htri2 := norm_sub_le
    (-(1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) -
      (σ : ℂ) * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)) +
      (1 / 12 : ℂ) * ((t : ℂ) * I) * ((N : ℂ) + a) ^ (-s - 1))
    (((t : ℂ) * I * ((σ + 1 : ℝ) : ℂ)) *
      (∫ u in Set.Ioi (N : ℝ), (bernoulliKernel 2 u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 2)))
  have htri3 := norm_add_le
    (-(1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s) -
      (σ : ℂ) * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)))
    ((1 / 12 : ℂ) * ((t : ℂ) * I) * ((N : ℂ) + a) ^ (-s - 1))
  have htri4 := norm_sub_le
    (-(1 / 2 : ℂ) * ((N : ℂ) + a) ^ (-s))
    ((σ : ℂ) * (∫ u in Set.Ioi (N : ℝ), (sawtooth u : ℂ) * ((u + a : ℝ) : ℂ) ^ (-s - 1)))
  dsimp only [K, M] at *
  linarith

theorem riemannZeta_approx_dirichletPoly {c : ℝ} (hc0 : 0 < c) (hc2pi : c < 2 * Real.pi) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃N : ℕ⦄, 1 ≤ N → ∀ ⦃σ t : ℝ⦄, 0 < σ → ((σ : ℂ) + (t : ℂ) * I) ≠ 1 →
      |t| ≤ c * (N : ℝ) →
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
          (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) -
            (N : ℂ) ^ (1 - ((σ : ℂ) + (t : ℂ) * I)) /
              (1 - ((σ : ℂ) + (t : ℂ) * I)))‖ ≤
          K * (N : ℝ) ^ (-σ) := by
  obtain ⟨K, hK_pos, hbd⟩ := hurwitzZeta_approx_dirichletPoly hc0 hc2pi
  refine ⟨K, hK_pos, fun N hN σ t hσ hs1 ht_le ↦ ?_⟩
  have ha1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hcast_N : ((N - 1 : ℕ) : ℝ) + (1 : ℝ) = (N : ℝ) := by
    rw [Nat.cast_sub hN, Nat.cast_one]
    ring
  have hcast_Nc : ((N - 1 : ℕ) : ℂ) + (1 : ℂ) = (N : ℂ) := by
    rw [Nat.cast_sub hN, Nat.cast_one]
    ring
  have hsum_eq : ∑ n ∈ Finset.Icc 0 (N - 1), ((n : ℂ) + 1) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) := by
    refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro a _ b _ h; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb; exact ⟨b - 1, by simp; omega, by omega⟩
    · intro n _; rw [Nat.cast_add, Nat.cast_one]
  have hhz_eq : HurwitzZeta.hurwitzZeta ((1 : ℝ) : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I) =
      riemannZeta ((σ : ℂ) + (t : ℂ) * I) := by
    have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
    rw [h1, HurwitzZeta.hurwitzZeta_zero]
  have hres := hbd ha1 (N := N - 1) hσ hs1 (by simpa [hcast_N] using ht_le)
  simp only [Complex.ofReal_one] at hres
  rw [hhz_eq, hsum_eq, hcast_Nc, hcast_N] at hres
  exact hres

theorem riemannZeta_approx_dirichletPoly_sub_bound {c : ℝ} (hc0 : 0 < c)
    (hc2pi : c < 2 * Real.pi) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃N : ℕ⦄, 1 ≤ N → ∀ ⦃σ t : ℝ⦄, 0 < σ → 1 ≤ |t| →
      |t| ≤ c * (N : ℝ) →
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
          dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          (N : ℝ) ^ (1 - σ) / |t| + K * (N : ℝ) ^ (-σ) := by
  obtain ⟨K, hK_pos, hbd⟩ := riemannZeta_approx_dirichletPoly hc0 hc2pi
  refine ⟨K, hK_pos, fun N hN σ t hσ ht1 ht_le ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := fun h ↦ by
    have him := congrArg Complex.im h
    simp [s] at him
    rw [him, abs_zero] at ht1
    linarith
  have hdir : dirichletPoly (fun _ ↦ 1) N s = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) := by
    simp [dirichletPoly]
  have hterm : ‖(N : ℂ) ^ (1 - s) / (1 - s)‖ ≤ (N : ℝ) ^ (1 - σ) / |t| := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hN, show (1 - s).re = 1 - σ by simp [s]]
    have h1s : |t| ≤ ‖1 - s‖ := by
      have him : (1 - s).im = -t := by simp [s]
      calc |t| = |(-t)| := (abs_neg t).symm
        _ = |(1 - s).im| := by rw [him]
        _ ≤ ‖1 - s‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by linarith) h1s
  have htri : ‖riemannZeta s - dirichletPoly (fun _ ↦ 1) N s‖ ≤
      ‖riemannZeta s - (dirichletPoly (fun _ ↦ 1) N s - (N : ℂ) ^ (1 - s) / (1 - s))‖ +
        ‖(N : ℂ) ^ (1 - s) / (1 - s)‖ := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      norm_add_le (riemannZeta s - (dirichletPoly (fun _ ↦ 1) N s - (N : ℂ) ^ (1 - s) / (1 - s)))
        (-( (N : ℂ) ^ (1 - s) / (1 - s)))
  have hmain := hbd hN hσ hs1 ht_le
  rw [← hdir] at hmain
  linarith

end ApproximateDirichletPolynomial

end AnalyticNumberTheory.RiemannZeta
