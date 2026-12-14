import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealPrimeTheorem
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMSiegelTaylor

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardHeckeBoundary

open NumberField Filter Topology Complex CMGold MaynardIdealAnalytic
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

def RealTwist (ξ : Ideal (𝓞 K) →*₀ ℂ) : Prop :=
  ∀ J, ξ J ≠ 0 → ξ J ^ 2 = 1

omit [NumberField K] in
theorem RealTwist.values (hq : RealTwist ξ) (J : Ideal (𝓞 K)) :
    ξ J = 0 ∨ ξ J = 1 ∨ ξ J = -1 := by
  by_cases h : ξ J = 0
  · exact Or.inl h
  exact Or.inr (sq_eq_one_iff.mp (hq J h))

omit [NumberField K] in
theorem RealTwist.norm_bound (hq : RealTwist ξ) (J : Ideal (𝓞 K)) : ‖ξ J‖ ≤ 1 := by
  rcases hq.values J with h | h | h <;> simp [h]

theorem RealTwist.square (hq : RealTwist ξ) (J : Ideal (𝓞 K)) (h : ξ J ≠ 0) :
    idealOne K J = ξ J ^ 2 := by
  rw [hq J h, idealOne_apply (show J ≠ 0 by intro hz; exact h (hz ▸ map_zero ξ))]

theorem quadratic_continuation_nonzero (hq : RealTwist ξ) {t : ℝ} (ht : t ≠ 0)
    {F : ℂ → ℂ} (hF : DifferentiableAt ℂ F (1 + I * t))
    (hf : ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s) :
    F (1 + I * t) ≠ 0 := by
  apply nonzero_of_scaled_continuation hq.norm_bound norm_idealOne_le_one hq.square t hF
    (G := dedekindZeta K) _ hf
  · intro s _
    rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_dedekindZeta]
  · have h := tendsto_sub_one_mul_zeta_vertical K (t:=2*t) (mul_ne_zero two_ne_zero ht)
    rw [show 2*I*t = ((2*t:ℝ):ℂ)*I by push_cast; ring]
    exact h

theorem quadratic_nonzero (hq : RealTwist ξ)
    {δ D : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    {t : ℝ} (ht : t ≠ 0) : qLFunction ξ (1+I*t) ≠ 0 :=
  quadratic_continuation_nonzero hq ht
    (qLFunction_differentiableAt hδ hu hD hb (by simp [hδ]))
    (fun _ hs => qLFunction_eq_LSeries hq.norm_bound hs)

theorem quadratic_nonzero_closed (hq : RealTwist ξ)
    {δ D : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    {s : ℂ} (hs : 1 ≤ s.re) (hne : s ≠ 1) : qLFunction ξ s ≠ 0 := by
  rcases hs.eq_or_lt with he | hl
  · have h : s = 1 + I*s.im := by apply Complex.ext <;> simp [← he]
    have ht : s.im ≠ 0 := by intro hz; exact hne (by simpa [hz] using h)
    rw [h]
    exact quadratic_nonzero hq hδ hu hD hb ht
  rw [qLFunction_eq_LSeries hq.norm_bound hl]
  exact LSeries_qDirCoeff_ne_zero hq.norm_bound hl

theorem quadratic_lower_right (hq : RealTwist ξ) {σ : ℝ} (hσ : 1 < σ) :
    1 ≤ ‖dedekindZeta K σ‖ * ‖qLFunction ξ σ‖ := by
  have h := qLSeries_three_four_one hq.norm_bound norm_idealOne_le_one hq.square hσ 0
  simp only [ofReal_zero, mul_zero, add_zero, qDirCoeff_idealOne, LSeries_qRepCount_eq_dedekindZeta] at h
  rw [qLFunction_eq_LSeries hq.norm_bound hσ]
  by_contra! hlt
  exact (pow_lt_one₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hlt
    (by decide : 4 ≠ 0)).not_ge (h.trans_eq (by ring))

theorem quadratic_derivative_lower (hq : RealTwist ξ)
    {δ D : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hz : qLFunction ξ 1 = 0) :
    1 ≤ dedekindZeta_residue K * ‖deriv (qLFunction ξ) 1‖ := by
  have hf := qLFunction_differentiableAt hδ hu hD hb (s := 1) (by simp [hδ])
  have hcast : Tendsto (fun σ : ℝ => (σ:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_one] using
        (Complex.continuous_ofReal.continuousWithinAt (x := (1:ℝ)) (s := Set.Ioi 1)).tendsto
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    change (σ:ℂ) ≠ 1
    exact_mod_cast (show (1:ℝ) < σ from hσ).ne'
  have hslope : Tendsto (fun σ : ℝ => qLFunction ξ σ / ((σ:ℂ) - 1)) (𝓝[>] 1)
      (𝓝 (deriv (qLFunction ξ) 1)) := by
    simpa only [Function.comp_def, slope_def_field, hz, sub_zero] using
      hf.hasDerivAt.tendsto_slope.comp hcast
  have hlimit := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm.mul hslope.norm
  rw [Complex.norm_real, Real.norm_of_nonneg (dedekindZeta_residue_pos K).le] at hlimit
  apply ge_of_tendsto hlimit
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hn : ‖(σ:ℂ)-1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by
    exact_mod_cast (show (1:ℝ) < σ from hσ).ne'))
  refine (quadratic_lower_right hq hσ).trans_eq ?_
  simp only [norm_mul, norm_div]
  field_simp

theorem quadratic_simple_zero (hq : RealTwist ξ)
    {δ D : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hz : qLFunction ξ 1 = 0) : analyticOrderAt (qLFunction ξ) 1 = 1 := by
  have hf := qLFunction_analyticAt hδ hu hD hb (s := 1) (by simp [hδ])
  apply hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
  intro h
  have hle := quadratic_derivative_lower hq hδ hu hD hb hz
  rw [h, norm_zero, mul_zero] at hle
  exact zero_lt_one.not_ge hle

theorem quadratic_average_of_nonzero (hq : RealTwist ξ)
    {δ D : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hz : qLFunction ξ 1 ≠ 0) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊, (vm J : ℂ) * ξ J) / (x:ℂ)) atTop (𝓝 0) := by
  have hline (t : ℝ) : qLFunction ξ (1+I*t) ≠ 0 := by
    by_cases ht : t = 0
    · simpa [ht] using hz
    exact quadratic_nonzero hq hδ hu hD hb ht
  obtain ⟨ha,he⟩ := log_deriv_extension hq.norm_bound hline hδ hu hD hb
  exact twisted_average_of_log_extension hq.norm_bound
    (fun s hs => (ha s hs).continuousAt.continuousWithinAt) he

private theorem remove_zero {F : ℂ → ℂ} {s : ℂ} (hF : AnalyticAt ℂ F s)
    (hz : F 1 = 0) (hs : s ≠ 1) (hn : F s ≠ 0) :
    -deriv (dslope F 1) s / dslope F 1 s = -deriv F s / F s + 1/(s-1) := by
  have h0 := sub_ne_zero.mpr hs
  have he : dslope F 1 =ᶠ[𝓝 s] (fun z => F z / (z-1)) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z h
    rw [dslope_of_ne F h, slope_def_field, hz, sub_zero]
  have hd := hF.differentiableAt.hasDerivAt.fun_div ((hasDerivAt_id' s).sub_const (1:ℂ)) h0
  rw [he.deriv_eq, he.eq_of_nhds, hd.deriv]
  field_simp
  ring

theorem quadratic_log_regular (hq : RealTwist ξ)
    {δ D : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hz : qLFunction ξ 1 = 0) :
    let L := dslope (qLFunction ξ) 1
    let H := fun s => -deriv L s / L s
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ H s) ∧
      ∀ s : ℂ, 1 < s.re → H s = LSeries (qPrimeCoeff ξ) s + 1/(s-1) := by
  have ha (s : ℂ) (hs : 1 ≤ s.re) :=
    qLFunction_analyticAt hδ hu hD hb (s:=s) (by linarith)
  have hn (s : ℂ) (hs : 1 ≤ s.re) : dslope (qLFunction ξ) 1 s ≠ 0 := by
    by_cases h : s = 1
    · subst s
      rw [dslope_same]
      intro h
      have he := quadratic_derivative_lower hq hδ hu hD hb hz
      rw [h,norm_zero,mul_zero] at he
      exact zero_lt_one.not_ge he
    rw [dslope_of_ne _ h, slope_def_field, hz,sub_zero]
    exact div_ne_zero (quadratic_nonzero_closed hq hδ hu hD hb hs h) (sub_ne_zero.mpr h)
  constructor
  · intro s hs
    have hd := (ha s hs).dslope 1
    exact hd.deriv.neg.div hd (hn s hs)
  intro s hs
  have he : qLFunction ξ =ᶠ[𝓝 s] LSeries (qDirCoeff ξ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {z : ℂ | 1 < z.re} from hs)] with z hh
    exact qLFunction_eq_LSeries hq.norm_bound hh
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  change -deriv (dslope (qLFunction ξ) 1) s / dslope (qLFunction ξ) 1 s = _
  rw [remove_zero (ha s hs.le) hz hne (quadratic_nonzero_closed hq hδ hu hD hb hs.le hne),
    he.deriv_eq, he.eq_of_nhds, LSeries_qPrimeCoeff_eq_neg_logDeriv hq.norm_bound hs]

open Finset
open scoped ArithmeticFunction.vonMangoldt

theorem quadratic_average_of_zero (hq : RealTwist ξ)
    {δ D : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hz : qLFunction ξ 1 = 0) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊, (vm J : ℂ) * ξ J) / (x:ℂ)) atTop (𝓝 (-1)) := by
  let L := dslope (qLFunction ξ) 1
  let G := fun s => -deriv L s / L s + regularLogDerivative K s
  let f := qPrimeCoeff ξ + lambdaCoeff K
  obtain ⟨ha,he⟩ := quadratic_log_regular hq hδ hu hD hb hz
  have hcont : ContinuousOn G {s : ℂ | 1 ≤ s.re} :=
    fun s hs => ((ha s hs).add (regularLogDerivative_analytic K s hs)).continuousAt.continuousWithinAt
  have hsum (s : ℂ) (hs : 1 < s.re) : LSeriesHasSum f s (G s) := by
    have h := (LSeriesSummable_qPrimeCoeff hq.norm_bound hs).LSeriesHasSum.add
      (lambda_summable K hs).LSeriesHasSum
    have hG : G s = LSeries (qPrimeCoeff ξ) s + LSeries (lambdaCoeff K) s := by
      have hd : -deriv L s / L s = LSeries (qPrimeCoeff ξ) s + 1 / (s-1) := he s hs
      dsimp only [G]
      rw [hd,regularLogDerivative_eq K hs]
      ring
    rw [hG]
    exact h
  have hf (n : ℕ) : ‖f n‖ ≤ 2*(Module.finrank ℚ K:ℝ) * Λ n := by
    have h := (norm_add_le (qPrimeCoeff ξ n) (lambdaCoeff K n)).trans
      (add_le_add (norm_prime_coeff_le hq.norm_bound n) (norm_lambdaCoeff_le K n))
    exact h.trans_eq (by ring)
  have h := MaynardTwistedIkehara.complex_average (by positivity) hf hcont hsum
  have hl := h.sub (lambdaReal_mean K).ofReal
  rw [Complex.ofReal_one, zero_sub] at hl
  apply hl.congr
  intro x
  rw [Complex.ofReal_div, Complex.ofReal_sum, ← sub_div]
  simp only [f, Pi.add_apply, sum_add_distrib, ← lambdaCoeff_eq_ofReal, add_sub_cancel_right]
  rw [sum_idealBall_eq_sum_norm, show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc _ _,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), qPrimeCoeff_zero, zero_add]
  rfl

theorem quadratic_average (hq : RealTwist ξ)
    {δ D : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ idealBall K ⌊x⌋₊, (vm J : ℂ) * ξ J) / (x:ℂ)) atTop
        (𝓝 (if qLFunction ξ 1 = 0 then -1 else 0)) := by
  split
  · exact quadratic_average_of_zero hq hδ hu hD hb (by assumption)
  · exact quadratic_average_of_nonzero hq hδ hu hD hb (by assumption)

variable {η : Ideal (𝓞 K) →*₀ ℂ}

omit [NumberField K] in
theorem RealTwist.mul (hq : RealTwist ξ) (hr : RealTwist η) : RealTwist (ξ * η) := by
  intro J h
  change ξ J * η J ≠ 0 at h
  change (ξ J * η J) ^ 2 = 1
  rw [mul_pow, hq J (left_ne_zero_of_mul h), hr J (right_ne_zero_of_mul h), one_mul]

private theorem positivity_four (hq : RealTwist ξ) (hr : RealTwist η)
    (J : Ideal (𝓞 K)) :
    0 ≤ vm J + ((vm J : ℂ) * ξ J).re + ((vm J : ℂ) * η J).re +
      ((vm J : ℂ) * (ξ * η) J).re := by
  change 0 ≤ vm J + ((vm J : ℂ) * ξ J).re + ((vm J : ℂ) * η J).re +
    ((vm J : ℂ) * (ξ J * η J)).re
  have hpos := vm_nonneg J
  rcases hq.values J with a|a|a <;> rcases hr.values J with b|b|b <;>
    simp [a,b] <;> linarith only [hpos]

theorem quadratic_pair_nonzero (hq : RealTwist ξ) (hr : RealTwist η)
    {δ D δ' D' δp Dp : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ 1/2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    (hδ' : 0 < δ') (hu' : δ' ≤ 1/2) (hD' : 1 ≤ D') (hb' : DirBound η δ' D')
    (hδp : 0 < δp) (hup : δp ≤ 1/2) (hDp : 1 ≤ Dp) (hbp : DirBound (ξ*η) δp Dp) :
    qLFunction ξ 1 ≠ 0 ∨ qLFunction η 1 ≠ 0 := by
  by_contra! hz
  have hξ := Complex.continuous_re.continuousAt.tendsto.comp
    (quadratic_average_of_zero hq hδ hu hD hb hz.1)
  have hη := Complex.continuous_re.continuousAt.tendsto.comp
    (quadratic_average_of_zero hr hδ' hu' hD' hb' hz.2)
  have hξη := Complex.continuous_re.continuousAt.tendsto.comp
    (quadratic_average (hq.mul hr) hδp hup hDp hbp)
  have h := (((prime_ideal_theorem K).add hξ).add hη).add hξη
  have hi : (0:ℝ) ≤ 1 + (-1:ℂ).re + (-1:ℂ).re +
      (if qLFunction (ξ*η) 1 = 0 then (-1:ℂ) else 0).re := by
    apply ge_of_tendsto h
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply, Complex.div_ofReal_re, Complex.re_sum, ← add_div,
      ← sum_add_distrib]
    exact div_nonneg (sum_nonneg fun J _ => positivity_four hq hr J) hx.le
  split_ifs at hi <;> norm_num at hi

end MaynardHeckeBoundary

namespace MaynardHeckeBoundary

open NumberField Filter Topology Finset CMGold
open scoped Classical

open scoped ComplexOrder in
private theorem landau_series_half_bound {b : ℕ → ℂ} (hb_nn : ∀ n : ℕ, 0 ≤ b n)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s)) :
    ∃ M : ℝ, ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M := by
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_nn hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  have hF_coeff_ge : ∀ m : ℕ,
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m ≤
        OAI.LargePrimeGaps.signedTaylorCoeff F m := by
    intro m
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff F m =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) m := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hF_exp.iteratedDeriv_eq]
    rw [heq]
    exact hexp_ge.2.2 m
  have hF_coeff_nn : ∀ m : ℕ, 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff F m := fun m =>
    (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_nn hb_absc m).trans (hF_coeff_ge m)
  have hball_sub : Metric.ball (2 : ℂ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hdist : ‖s - 2‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    show 0 < s.re
    linarith only [h, hdist]
  have hhasSum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum
    (hF_diff.mono hball_sub) (z := (3 / 2 : ℝ)) (by norm_num)
  have hval_bound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, OAI.LargePrimeGaps.signedTaylorCoeff F m * (3 / 2 : ℝ) ^ m ≤
        (F ((2 - 3 / 2 : ℝ) : ℂ)).re := fun M =>
    (hhasSum.summable.sum_le_tsum _ fun m _ =>
      mul_nonneg (hF_coeff_nn m) (by positivity)).trans_eq hhasSum.tsum_eq
  have hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
    intro S hS0
    have hstep : ∀ M : ℕ,
        ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) ≤
          (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
      intro M
      have hswap : ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
            (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.range M,
            (∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)) *
              (3 / 2 : ℝ) ^ m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by
          have : n ≠ 0 := fun h => hS0 (h ▸ hn)
          exact_mod_cast Nat.pos_of_ne_zero this
        rw [mul_pow, show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]]
        ring
      rw [hswap]
      refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
        ((finite_sum_le_signedTaylorCoeff_LSeries hb_nn hb_absc m S hS0).trans (hF_coeff_ge m))
        (by positivity)).trans (hval_bound M)
    have htend : Tendsto (fun M : ℕ => ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 (∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      refine tendsto_sum_finset S fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by
        have : n ≠ 0 := fun h => hS0 (h ▸ hn)
        exact_mod_cast Nat.pos_of_ne_zero this
      have hexp_n : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M,
            ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ))
          atTop (𝓝 (Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ)))) := by
        have hhs := NormedSpace.expSeries_div_hasSum_exp ((3 / 2 : ℝ) * Real.log (n : ℝ))
        rw [Real.exp_eq_exp_ℝ]
        exact hhs.tendsto_sum_nat
      have hmul := hexp_n.const_mul ((b n).re * (n : ℝ) ^ (-2 : ℝ))
      convert hmul using 2
      rw [mul_comm (3 / 2 : ℝ), ← Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; ring
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  exact ⟨_,hS_bound⟩

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

private theorem vm_square_ge (I : Ideal (𝓞 K)) : vm I ≤ vm (I ^ 2) := by
  by_cases h : IsPrimePow I
  · obtain ⟨P,k,hp,hk,rfl⟩ := h
    rw [← pow_mul, vm_prime_pow hp hk, vm_prime_pow hp (Nat.mul_pos hk (by decide))]
  · rw [vm, dite_eq_right h]
    exact vm_nonneg _

private theorem qLogCoeff_idealOne_eq {n : ℕ} (hn : 1 < n) :
    qLogCoeff (idealOne K) n =
      (((∑ I ∈ idealLayer K n, vm I) / Real.log (n : ℝ) : ℝ) : ℂ) := by
  rw [qLogCoeff, ite_eq_right hn.not_ge, qPrimeCoeff, Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun I hI => by rw [idealOne_apply (mem_idealLayer.mp hI).1, mul_one]

private theorem qLogCoeff_pair_eq (hq : RealTwist ξ)
    {n : ℕ} (hn : 1 < n) :
    (qLogCoeff (idealOne K) + qLogCoeff ξ) n =
      (((∑ I ∈ idealLayer K n, vm I * (1 + (ξ I).re)) / Real.log (n : ℝ) : ℝ) : ℂ) := by
  rw [Pi.add_apply, qLogCoeff, qLogCoeff, ite_eq_right hn.not_ge, ite_eq_right hn.not_ge,
    ← add_div, qPrimeCoeff, qPrimeCoeff, ← Finset.sum_add_distrib,
    Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [idealOne_apply (mem_idealLayer.mp hI).1, ← mul_add, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one]
  rcases hq.values I with h | h | h <;> simp [h]

private theorem vm_pair_nonneg (hq : RealTwist ξ)
    (I : Ideal (𝓞 K)) : 0 ≤ vm I * (1 + (ξ I).re) := by
  refine mul_nonneg (vm_nonneg _) ?_
  rcases hq.values I with h | h | h <;> simp [h]

open scoped ComplexOrder in
private theorem qLogCoeff_pair_nonneg (hq : RealTwist ξ)
    (n : ℕ) : 0 ≤ (qLogCoeff (idealOne K) + qLogCoeff ξ) n := by
  by_cases hn : 1 < n
  · rw [qLogCoeff_pair_eq hq hn, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_nonneg (sum_nonneg fun I _ => vm_pair_nonneg hq I)
      (Real.log_nonneg (by exact_mod_cast hn.le)), rfl⟩
  · simp [qLogCoeff, le_of_not_gt hn]

private theorem square_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective (fun I : Ideal (𝓞 K) => I ^ 2) := by
  intro I J h
  exact dvd_antisymm
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp (dvd_of_eq h))
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp (dvd_of_eq h.symm))

private theorem vm_layer_square_le (hq : RealTwist ξ) (n : ℕ) :
    ∑ I ∈ idealLayer K n, vm I ≤
      ∑ J ∈ idealLayer K (n ^ 2), vm J * (1 + (ξ J).re) := by
  have hsub : (idealLayer K n).image (fun I => I ^ 2) ⊆ idealLayer K (n ^ 2) := by
    intro J hJ
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hi,hn⟩ := mem_idealLayer.mp hI
    exact mem_idealLayer.mpr ⟨pow_ne_zero _ hi, by rw [map_pow,hn]⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun I _ _ => vm_pair_nonneg hq I))
  rw [Finset.sum_image (square_injective K).injOn]
  refine Finset.sum_le_sum fun I _ => (vm_square_ge I).trans ?_
  refine le_mul_of_one_le_right (vm_nonneg _) ?_
  rw [map_pow]
  rcases hq.values I with h | h | h <;> simp [h]

private theorem qLogCoeff_square_le (hq : RealTwist ξ) (n : ℕ) :
    ‖qLogCoeff (idealOne K) n‖ ≤
      2 * ((qLogCoeff (idealOne K) + qLogCoeff ξ) (n ^ 2)).re := by
  by_cases hn : 1 < n
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    rw [qLogCoeff_idealOne_eq hn,
      Complex.norm_of_nonneg (div_nonneg (sum_nonneg fun I _ => vm_nonneg I) hlog.le),
      qLogCoeff_pair_eq hq (one_lt_pow₀ hn (by decide)), Complex.ofReal_re,
      Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    refine (div_le_div_of_nonneg_right (vm_layer_square_le hq n) hlog.le).trans_eq ?_
    field_simp
  · have h := (Complex.nonneg_iff.mp (qLogCoeff_pair_nonneg hq (n ^ 2))).1
    rw [qLogCoeff, ite_eq_left (le_of_not_gt hn), norm_zero]
    exact mul_nonneg (by norm_num) h

private theorem term_square_le (hq : RealTwist ξ)
    {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : n ≠ 0) :
    ‖LSeries.term (qLogCoeff (idealOne K)) s n‖ ≤
      2 * (((qLogCoeff (idealOne K) + qLogCoeff ξ) (n ^ 2)).re *
        ((n ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hs.le
  rw [LSeries.norm_term_eq, ite_eq_right hn, Nat.cast_pow, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (zero_lt_one.trans_le hn') hpow).trans
    (div_le_div_of_nonneg_right (qLogCoeff_square_le hq n) (Nat.cast_nonneg _))

private theorem zeta_log_bound (hq : RealTwist ξ)
    {M : ℝ} (hM : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, ((qLogCoeff (idealOne K) + qLogCoeff ξ) n).re *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M)
    {s : ℂ} (hs : 1 < s.re) : ‖LSeries (qLogCoeff (idealOne K)) s‖ ≤ 2 * M := by
  have hsum := (LSeriesSummable_qLogCoeff (norm_idealOne_le_one (K := K)) hs).norm
  refine (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_of_sum_le fun S => ?_)
  have hzero : ‖LSeries.term (qLogCoeff (idealOne K)) s 0‖ = 0 := by
    rw [LSeries.term_zero,norm_zero]
  rw [← Finset.sum_erase S hzero]
  have hS : 0 ∉ (S.erase 0).image (fun n => n ^ 2) := by
    intro h
    obtain ⟨n,hn,hne⟩ := Finset.mem_image.mp h
    exact pow_ne_zero 2 (Finset.mem_erase.mp hn).1 hne
  have h := hM _ hS
  rw [Finset.sum_image (Nat.pow_left_injective (by decide : 2 ≠ 0)).injOn] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ hn => term_square_le hq hs (Finset.mem_erase.mp hn).1

theorem landau_product_impossible (hq : RealTwist ξ)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H {s : ℂ | 0 < s.re})
    (he : ∀ s : ℂ, 1 < s.re → H s = dedekindZeta K s * LSeries (qDirCoeff ξ) s) : False := by
  let b := qLogCoeff (idealOne K) + qLogCoeff ξ
  have hone := norm_idealOne_le_one (K:=K)
  have hc : LSeries.abscissaOfAbsConv b < (2:ℝ) := by
    have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
      apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      intro s hs
      exact (LSeriesSummable_qLogCoeff hone (s:=s) hs).add
        (LSeriesSummable_qLogCoeff hq.norm_bound (s:=s) hs)
    exact hle.trans_lt (by exact_mod_cast (by norm_num : (1:ℝ) < 2))
  have hz (s : ℂ) : dedekindZeta K s = LSeries (qDirCoeff (idealOne K)) s := by
    rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_dedekindZeta]
  have hexp : H =ᶠ[𝓝 (2:ℂ)] fun s => Complex.exp (LSeries b s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
    rw [he s hs,hz,LSeries_qDirCoeff_eq_exp_qLogCoeff hone hs,
      LSeries_qDirCoeff_eq_exp_qLogCoeff hq.norm_bound hs, ← Complex.exp_add]
    exact congrArg Complex.exp ((LSeries_add (LSeriesSummable_qLogCoeff hone hs)
      (LSeriesSummable_qLogCoeff hq.norm_bound hs)).symm)
  obtain ⟨M,hM⟩ := landau_series_half_bound (qLogCoeff_pair_nonneg hq) hc hH hexp
  have hbound (s : ℂ) (hs : 1 < s.re) : ‖dedekindZeta K s‖ ≤ Real.exp (2*M) := by
    rw [hz, LSeries_qDirCoeff_eq_exp_qLogCoeff hone hs, Complex.norm_exp,Real.exp_le_exp]
    exact (Complex.re_le_norm _).trans (zeta_log_bound hq hM hs)
  have hright : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (x:=1) (s:=Set.Ioi 1)).tendsto
  have hr := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have ht := (hright.sub_const 1).norm.mul_const (Real.exp (2*M))
  rw [sub_self,norm_zero,zero_mul] at ht
  apply (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))).not_ge
  apply le_of_tendsto_of_tendsto hr ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound x hx) (norm_nonneg _)

theorem quadratic_at_one_of_continuation (hq : RealTwist ξ) {Z F : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z {s : ℂ | 0 < s.re})
    (hF : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hzeta : ∀ s : ℂ, 1 < s.re → Z s = (s-1)*dedekindZeta K s)
    (hseries : ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s) : F 1 ≠ 0 := by
  intro hzero
  have hneigh : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hd := (Complex.differentiableOn_dslope hneigh).mpr hF
  apply landau_product_impossible hq (hZ.mul hd)
  intro s hs
  have hcancel := sub_smul_dslope F 1 s
  rw [smul_eq_mul,hzero,sub_zero,hseries s hs] at hcancel
  rw [Pi.mul_apply,hzeta s hs,←hcancel]
  ring

theorem quadratic_qLFunction_nonzero (hq : RealTwist ξ) {Z F : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z {s : ℂ | 0 < s.re})
    (hF : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hzeta : ∀ s : ℂ, 1 < s.re → Z s = (s-1)*dedekindZeta K s)
    (hseries : ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s)
    (h1 : ContinuousAt (qLFunction ξ) 1) : qLFunction ξ 1 ≠ 0 := by
  have hright : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (x:=1) (s:=Set.Ioi 1)).tendsto
  have hneigh : {s : ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hf1 := (hF.differentiableAt hneigh).continuousAt
  have hsame : qLFunction ξ 1 = F 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq (h1.tendsto.comp hright) (hf1.tendsto.comp hright)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (qLFunction_eq_LSeries hq.norm_bound (s:=x) hx).trans (hseries x hx).symm
  rw [hsame]
  exact quadratic_at_one_of_continuation hq hZ hF hzeta hseries

end MaynardHeckeBoundary
