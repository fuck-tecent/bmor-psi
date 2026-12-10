import Mathlib
import Conjectures.TwinPrimes.LeeZetaLogDerivativeMixedMean
import Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint.MellinShiftRH
import Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint.SingularInversion

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace LeeRatiosPrimeCountEndpoint

/-! ### Ratios moment formula (Proposition 4.2 + Proposition 5.3) -/

/-! #### Conjugation identities and bridge to `LeeMixed` -/

lemma logDeriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    logDeriv riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv riemannZeta s) := by
  have hreq : (starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ) = riemannZeta := by
    funext z; simp [Function.comp_apply]
  have hd : deriv riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (deriv riemannZeta s) := by
    have h1 := ((differentiableAt_riemannZeta hs).hasDerivAt).conj_conj
    rw [hreq] at h1
    exact h1.deriv
  rw [logDeriv_apply, logDeriv_apply, map_div₀, hd, riemannZeta_conj]

lemma mellinW_conj {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 1 < lam) (s : ℂ) :
    mellinW M lam (starRingEnd ℂ s) = starRingEnd ℂ (mellinW M lam s) := by
  unfold mellinW
  rw [intervalIntegral.integral_of_le hlam.le, intervalIntegral.integral_of_le hlam.le]
  have hint : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * (polyW M lam u : ℂ))
      (Set.Ioc 1 lam) volume := by
    have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * (polyW M lam u : ℂ)) (Set.Icc 1 lam) := by
      refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.comp (continuous_polyW hM hlam.le)).continuousOn
      intro u hu
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Or.inl (by simp; linarith [hu.1]))).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  change _ = Complex.conjCLE.toContinuousLinearMap (∫ u in Set.Ioc 1 lam, (u : ℂ) ^ (s - 1) * (polyW M lam u : ℂ))
  rw [← hcomm]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu0 : 0 < u := lt_trans zero_lt_one hu.1
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  change (u : ℂ) ^ (starRingEnd ℂ s - 1) * (polyW M lam u : ℂ) =
    starRingEnd ℂ ((u : ℂ) ^ (s - 1) * (polyW M lam u : ℂ))
  rw [map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero huC,
    Complex.cpow_def_of_ne_zero huC, ← Complex.exp_conj, map_mul,
    ← Complex.ofReal_log hu0.le, Complex.conj_ofReal, map_sub, map_one]

lemma cpow_ofReal_conj {x : ℝ} (hx : 0 < x) (s : ℂ) :
    starRingEnd ℂ ((x : ℂ) ^ s) = (x : ℂ) ^ (starRingEnd ℂ s) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hxC,
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hx.le, Complex.conj_ofReal]

lemma Qfun_integrable_tau {M : ℕ} (hM : 3 ≤ M) {lam x : ℝ} (hlam : 1 < lam) (hx : 0 < x) (t : ℝ) :
    Integrable (fun τ : ℝ =>
      logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
        (x : ℂ) ^ ((1 / 16 : ℂ) + (τ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)) volume := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam (1 / 16) (1 / 16)
  have hcont : Continuous (fun τ : ℝ =>
      logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
        (x : ℂ) ^ ((1 / 16 : ℂ) + (τ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)) := by
    have hline : Continuous (fun τ : ℝ => (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)
    have hld : Continuous (fun τ : ℝ => logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro τ
      have hne : (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      exact ContinuousAt.comp (f := fun τ : ℝ => (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I)
        (g := logDeriv riemannZeta)
        (analyticAt_logDeriv_riemannZeta (by simp; norm_num) hne).continuousAt hline.continuousAt
    have hpow : Continuous (fun τ : ℝ => (x : ℂ) ^ ((1 / 16 : ℂ) + (τ : ℂ) * I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    have hm : Continuous (fun τ : ℝ => mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)) :=
      (differentiable_mellinW hM1 hlam).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    exact (hld.mul hpow).mul hm
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogt_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  set A : ℝ := C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * x ^ (1 / 16 : ℝ) * C_M * 2
  refine (integrable_inv_one_add_sq.const_mul A).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : ((1 / 16 : ℂ) + (τ : ℂ) * I).re = 1 / 16 := by simp
  rw [hre]
  have hld := norm_logDeriv_riemannZeta_re_eq_nine_sixteenths
    (s := (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) (by simp)
  have him_tt : ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I).im = t + τ := by simp
  rw [him_tt] at hld
  have hlog1 : Real.log (2 + |t + τ|) ≤ (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |τ|) :=
    (log_two_add_abs_add_le t τ).trans
      (mul_le_mul_of_nonneg_left (log_two_add_le_one_add (abs_nonneg τ)) (by positivity))
  have hld2 : ‖logDeriv riemannZeta _‖ ≤ C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |τ|) :=
    hld.trans ((mul_le_mul_of_nonneg_left hlog1 C_LD_pos.le).trans (by ring_nf; exact le_rfl))
  have hm := hbdM ((1 / 16 : ℂ) + (τ : ℂ) * I) (by simp) (by simp)
  have him_tau : ((1 / 16 : ℂ) + (τ : ℂ) * I).im = τ := by simp
  rw [him_tau] at hm
  have hdec := one_add_abs_div_pow_le hM τ
  have hpos0 : 0 ≤ C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * x ^ (1 / 16 : ℝ) * C_M := by
    have := C_LD_pos; positivity
  calc ‖logDeriv riemannZeta _‖ * x ^ (1 / 16 : ℝ) * ‖mellinW M lam _‖
      ≤ (C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |τ|)) *
          x ^ (1 / 16 : ℝ) * (C_M / (1 + |τ|) ^ M) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hld2 (by positivity)) hm (norm_nonneg _)
          (by have := C_LD_pos; positivity)
    _ = (C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * x ^ (1 / 16 : ℝ) * C_M) *
          ((1 + |τ|) / (1 + |τ|) ^ M) := by ring
    _ ≤ (C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * x ^ (1 / 16 : ℝ) * C_M) *
          (2 * (1 + τ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hdec hpos0
    _ = A * (1 + τ ^ 2)⁻¹ := by dsimp only [A]; ring

/-- Double-Mellin representation of `‖Qfun M lam x t‖²` matching `LeeMixed.LD`. -/
lemma Qfun_norm_sq_eq_double_integral {M : ℕ} (hM : 3 ≤ M) {lam x : ℝ} (hlam : 1 < lam)
    (hx : 0 < x) (t : ℝ) :
    ((‖Qfun M lam x t‖ ^ 2 : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ)) ^ 2) *
        ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
          LeeMixed.LD ((1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + (t : ℂ) * I) *
            LeeMixed.LD ((1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) - (t : ℂ) * I) *
            (x : ℂ) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
            mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
            mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) := by
  have hM1 : 1 ≤ M := by omega
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsq : ((‖Qfun M lam x t‖ ^ 2 : ℝ) : ℂ) = Qfun M lam x t * starRingEnd ℂ (Qfun M lam x t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq]
  have hint := Qfun_integrable_tau hM hlam hx t
  have hconj_int : starRingEnd ℂ (∫ τ : ℝ,
        logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
          (x : ℂ) ^ ((1 / 16 : ℂ) + (τ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)) =
      ∫ τ₂ : ℝ,
        LeeMixed.LD ((1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) - (t : ℂ) * I) *
          (x : ℂ) ^ ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) := by
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
    change Complex.conjCLE.toContinuousLinearMap (∫ τ : ℝ, _) = _
    rw [← hcomm, ← MeasureTheory.integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ₂ => ?_)
    change starRingEnd ℂ (logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + -τ₂ : ℝ) : ℂ) * I) *
        (x : ℂ) ^ ((1 / 16 : ℂ) + ((-τ₂ : ℝ) : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + ((-τ₂ : ℝ) : ℂ) * I)) = _
    have hne : (9 / 16 : ℂ) + ((t + -τ₂ : ℝ) : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [map_mul, map_mul, ← logDeriv_riemannZeta_conj hne, cpow_ofReal_conj hx,
      ← mellinW_conj hM1 hlam]
    have harg1 : starRingEnd ℂ ((9 / 16 : ℂ) + ((t + -τ₂ : ℝ) : ℂ) * I) =
        (1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) - (t : ℂ) * I := by
      simp only [map_add, map_div₀, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have harg2 : starRingEnd ℂ ((1 / 16 : ℂ) + ((-τ₂ : ℝ) : ℂ) * I) = (1 / 16 : ℂ) + (τ₂ : ℂ) * I := by
      simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [harg1, harg2, logDeriv_apply]; rfl
  have hQ_rew : ∫ τ : ℝ,
        logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
          (x : ℂ) ^ ((1 / 16 : ℂ) + (τ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I) =
      ∫ τ₁ : ℝ,
        LeeMixed.LD ((1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + (t : ℂ) * I) *
          (x : ℂ) ^ ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ₁ => ?_)
    dsimp only
    have harg : (9 / 16 : ℂ) + ((t + τ₁ : ℝ) : ℂ) * I =
        (1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + (t : ℂ) * I := by
      push_cast; ring
    rw [harg, logDeriv_apply]; rfl
  unfold Qfun
  rw [map_mul, map_neg, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal,
    hconj_int, hQ_rew]
  have hcoeff : -(1 / (2 * (Real.pi : ℂ))) * (∫ τ₁ : ℝ,
        LeeMixed.LD ((1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + (t : ℂ) * I) *
          (x : ℂ) ^ ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I)) *
      (-(1 / (2 * (Real.pi : ℂ))) * (∫ τ₂ : ℝ,
        LeeMixed.LD ((1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) - (t : ℂ) * I) *
          (x : ℂ) ^ ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I))) =
      (1 / (2 * (Real.pi : ℂ)) ^ 2) *
        ((∫ τ₁ : ℝ,
          LeeMixed.LD ((1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + (t : ℂ) * I) *
            (x : ℂ) ^ ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I)) *
        (∫ τ₂ : ℝ,
          LeeMixed.LD ((1 / 2 : ℂ) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) - (t : ℂ) * I) *
            (x : ℂ) ^ ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I))) := by
    ring
  rw [hcoeff]
  congr 1
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ₁ => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ₂ => ?_)
  dsimp only
  rw [Complex.cpow_add ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) hxC]
  ring

/-! #### Bounds for `LeeMixed.D`, `Gfun`, and logarithmic growth helpers -/

lemma real_log_two_add_le_two_sqrt {u : ℝ} (hu : 0 ≤ u) :
    Real.log (2 + u) ≤ 2 * Real.sqrt (2 + u) := by
  have hpos : 0 < 2 + u := by linarith
  have hs : 0 < Real.sqrt (2 + u) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (2 + u) ^ 2 = 2 + u := Real.sq_sqrt hpos.le
  have hlog : Real.log (2 + u) = 2 * Real.log (Real.sqrt (2 + u)) := by
    rw [← hsq, Real.log_pow]; norm_num
  rw [hlog]
  have h1 := Real.log_le_sub_one_of_pos hs
  linarith

lemma summable_vonMangoldt_sq_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2) s := by
  have hf := LSeriesSummable_logMul_of_lt_re (f := LSeries.logMul 1)
    (s := s) (by rw [LSeries.abscissaOfAbsConv_logMul, LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)
  rw [LSeriesSummable, ← summable_norm_iff] at hf ⊢
  refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => LSeries.norm_term_le (n := n) s ?_)
  change ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2‖ ≤ ‖Complex.log n * (Complex.log n * 1)‖
  simp only [norm_pow, mul_one, norm_mul]
  have hh : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤ ‖Complex.log n‖ := by
    simpa [abs_of_nonneg, ArithmeticFunction.vonMangoldt_nonneg, ← Complex.natCast_log,
      Real.log_natCast_nonneg] using (ArithmeticFunction.vonMangoldt_le_log (n := n))
  nlinarith [norm_nonneg ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ), norm_nonneg (Complex.log n)]

lemma LeeMixed_D_eq_LSeries (z : ℂ) :
    LeeMixed.D z = LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2) (1 + z) := by
  unfold LeeMixed.D LSeries
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp [LSeries.term, hn]

lemma norm_LeeMixed_D_le {z : ℂ} (hz : 1 / 8 ≤ z.re) :
    ‖LeeMixed.D z‖ ≤ ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2) (9 / 8 : ℂ) n‖ := by
  rw [LeeMixed_D_eq_LSeries]
  have hre : 1 < (1 + z).re := by simp; linarith
  have hs1 : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2) (1 + z) n‖) :=
    (summable_vonMangoldt_sq_LSeries hre).norm
  have hs2 : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2) (9 / 8 : ℂ) n‖) :=
    (summable_vonMangoldt_sq_LSeries (by norm_num)).norm
  refine (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum (fun n => ?_) hs2)
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    simp only [LSeries.term, hn, ↓reduceIte, norm_div, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    have hre1 : (9 / 8 : ℂ).re ≤ (1 + z).re := by simp; linarith
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn1 hre1)

lemma continuous_LeeMixed_D_line :
    Continuous (fun τ : ℝ => LeeMixed.D ((1 / 8 : ℂ) + (τ : ℂ) * I)) := by
  have heq : (fun τ : ℝ => LeeMixed.D ((1 / 8 : ℂ) + (τ : ℂ) * I)) =
      fun τ : ℝ => ∑' n : ℕ, LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2)
        ((9 / 8 : ℂ) + (τ : ℂ) * I) n := by
    ext τ
    rw [LeeMixed_D_eq_LSeries, LSeries]
    refine tsum_congr fun n => ?_
    have hadd : (1 : ℂ) + ((1 / 8 : ℂ) + (τ : ℂ) * I) = (9 / 8 : ℂ) + (τ : ℂ) * I := by ring
    rw [hadd]
  rw [heq]
  have hs : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2) (9 / 8 : ℂ) n‖) :=
    (summable_vonMangoldt_sq_LSeries (by norm_num)).norm
  refine continuous_tsum (fun n => ?_) hs fun n τ => ?_
  · by_cases hn : n = 0
    · subst hn; simp [LSeries.term]; exact continuous_const
    · have hfn : (fun τ : ℝ => LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) ^ 2)
          ((9 / 8 : ℂ) + (τ : ℂ) * I) n) =
        fun τ : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 /
          (n : ℂ) ^ ((9 / 8 : ℂ) + (τ : ℂ) * I) := by
        ext τ; simp [LSeries.term, hn]
      rw [hfn]
      exact continuous_const.div
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
          (Or.inl (Nat.cast_ne_zero.mpr hn)))
        (fun τ => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))
  · by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, norm_div, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      have hre1 : ((9 / 8 : ℂ) + (τ : ℂ) * I).re = 9 / 8 := by simp
      have hre2 : (9 / 8 : ℂ).re = 9 / 8 := by simp
      rw [hre1, hre2]

lemma integrableOn_gFun_rpow_neg_eighth {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    IntegrableOn (fun t : ℝ => gFun h sgn t * t ^ (-(1 / 8 : ℝ))) (Set.Ioi 0) volume := by
  have hcont : ContinuousOn (fun t : ℝ => gFun h sgn t * t ^ (-(1 / 8 : ℝ))) (Set.Ioi 0) :=
    (continuous_gFun h sgn).continuousOn.mul
      (fun t ht => (Real.continuousAt_rpow_const t (-(1 / 8 : ℝ)) (Or.inl (ne_of_gt ht))).continuousWithinAt)
  refine (integrable_inv_one_add_sq.const_mul 200).integrableOn.mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gFun_nonneg hsgn t) (Real.rpow_nonneg ht0.le _))]
  by_cases ht1 : t ≤ 1
  · have hpow : t ^ (2 : ℝ) * t ^ (-(1 / 8 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add ht0]
      exact Real.rpow_le_one ht0.le ht1 (by norm_num)
    have hg := gFun_le_sq (h := h) hsgn t
    have hinv : (1 / 2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]; nlinarith
    calc gFun h sgn t * t ^ (-(1 / 8 : ℝ))
        ≤ (2 * t ^ 2) * t ^ (-(1 / 8 : ℝ)) := mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg ht0.le _)
      _ = 2 * (t ^ (2 : ℝ) * t ^ (-(1 / 8 : ℝ))) := by norm_cast; ring
      _ ≤ 2 * 1 := by linarith
      _ ≤ 200 * (1 + t ^ 2)⁻¹ := by linarith
  · push Not at ht1
    have hpow : t ^ (-(1 / 8 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
    have hg := gFun_le_quartic (h := h) hsgn t
    have hge1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
    have hsq : (1 + t ^ 2)⁻¹ ^ 2 ≤ (1 + t ^ 2)⁻¹ := by
      have := inv_le_one_of_one_le₀ hge1
      nlinarith [inv_nonneg.mpr (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity)]
    calc gFun h sgn t * t ^ (-(1 / 8 : ℝ))
        ≤ (200 / (1 + t ^ 2) ^ 2) * 1 := mul_le_mul hg hpow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = 200 * (1 + t ^ 2)⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow, mul_one]
      _ ≤ 200 * (1 + t ^ 2)⁻¹ := by linarith

lemma norm_Gfun_one_sub_le {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) {z : ℂ} (hz : z.re = 1 / 8) :
    ‖Gfun h sgn (1 - z)‖ ≤ ∫ t in Set.Ioi (0 : ℝ), gFun h sgn t * t ^ (-(1 / 8 : ℝ)) := by
  unfold Gfun
  refine MeasureTheory.norm_integral_le_of_norm_le (integrableOn_gFun_rpow_neg_eighth hsgn) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn t),
    Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have hre : (1 - z - 1).re = -(1 / 8 : ℝ) := by simp [hz]
  rw [hre]

lemma continuous_Gfun_one_sub_line {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    Continuous (fun τ : ℝ => Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I))) := by
  unfold Gfun
  refine MeasureTheory.continuous_of_dominated (bound := fun t : ℝ => gFun h sgn t * t ^ (-(1 / 8 : ℝ)))
    ?_ ?_ (integrableOn_gFun_rpow_neg_eighth hsgn) ?_
  · intro τ
    have hc : ContinuousOn (fun t : ℝ => (gFun h sgn t : ℂ) * (t : ℂ) ^ (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I) - 1))
        (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp (continuous_gFun h sgn)).continuousOn.mul
        (fun t ht => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
          (Or.inl (by simp [show 0 < t from ht]))).continuousWithinAt)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · intro τ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn t),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I) - 1).re = -(1 / 8 : ℝ) := by simp
    rw [hre]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    exact continuous_const.mul
      ((continuous_const.sub (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).sub continuous_const |>.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr ht0.ne')))

lemma Gfun_one_eq {h : ℕ} (hh : 0 < h) {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    Gfun h sgn 1 = ((HFun 0 / 2 : ℝ) : ℂ) := by
  unfold Gfun
  have heq : (fun t : ℝ => (gFun h sgn t : ℂ) * (t : ℂ) ^ ((1 : ℂ) - 1)) =
      fun t => (gFun h sgn t : ℂ) := by
    ext t; simp
  have hio : ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn t : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ), gFun h sgn t : ℝ) : ℂ) := integral_ofReal
  rw [heq, hio]
  have hcos := integral_Ioi_gFun_cos (h := h) hsgn 0
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one] at hcos
  rw [hcos, phiFun_zero (by omega : 1 ≤ h) sgn]
  push_cast; ring

/-! #### Integration by parts for the uniform ratios error (Section 4.1) -/

lemma integrableOn_gFunDeriv_rpow {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IntegrableOn (fun v : ℝ => |gFunDeriv h sgn v| * v ^ α) (Set.Ioi 0) volume := by
  set C_g : ℝ := 1400 + 200 * Real.pi * (h : ℝ)
  have hCg_pos : 0 < C_g := by positivity
  have hcont : ContinuousOn (fun v : ℝ => |gFunDeriv h sgn v| * v ^ α) (Set.Ioi 0) :=
    (continuous_gFunDeriv h sgn).abs.continuousOn.mul
      (fun v hv => (Real.continuousAt_rpow_const v α (Or.inl (ne_of_gt hv))).continuousWithinAt)
  refine (integrable_inv_one_add_sq.const_mul (2 * C_g)).integrableOn.mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 < v := hv
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv0.le _))]
  have hgd := abs_gFunDeriv_le_quartic (h := h) hsgn v
  have hv_le : v ^ α ≤ 1 + v ^ 2 := by
    by_cases hv1 : v ≤ 1
    · have := Real.rpow_le_one hv0.le hv1 hα0; nlinarith
    · push Not at hv1
      have h1 : v ^ α ≤ v ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)
      norm_cast at h1; linarith
  have hpos : (0 : ℝ) < 1 + v ^ 2 := by positivity
  calc |gFunDeriv h sgn v| * v ^ α
      ≤ (C_g / (1 + v ^ 2) ^ 2) * (1 + v ^ 2) :=
        mul_le_mul hgd hv_le (Real.rpow_nonneg hv0.le _) (by positivity)
    _ = C_g * (1 + v ^ 2)⁻¹ := by field_simp [hpos.ne']
    _ ≤ 2 * C_g * (1 + v ^ 2)⁻¹ := by nlinarith [inv_pos.mpr hpos]

/-- Exact integration-by-parts identity for the ratios error on `(0, ∞)`. -/
lemma ibp_ratios_error {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1)
    {T θ ε E_const U₀ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ) (hε : 0 < ε) (hθε : θ + ε < 1)
    (hE_pos : 0 < E_const) (hU₀ : 2 ≤ U₀)
    {a b : ℂ} (ha : a.re = 1 / 16) (hb : b.re = 1 / 16)
    (hE_bd : ∀ U : ℝ, U₀ ≤ U →
      ‖(∫ t in (0 : ℝ)..U, LeeMixed.LD ((1 / 2 : ℂ) + a + (t : ℂ) * I) *
          LeeMixed.LD ((1 / 2 : ℂ) + b - (t : ℂ) * I)) -
        (U : ℂ) * LeeMixed.D (a + b) -
        (2 * (Real.pi : ℂ)) ^ (a + b) * C0fun (a + b) * (U : ℂ) ^ (1 - (a + b)) / (1 - (a + b))‖ ≤
        E_const * U ^ (θ + ε)) :
    let z := a + b
    let F_ab (t : ℝ) : ℂ :=
      LeeMixed.LD ((1 / 2 : ℂ) + a + (t : ℂ) * I) * LeeMixed.LD ((1 / 2 : ℂ) + b - (t : ℂ) * I)
    let M_ab (t : ℝ) : ℂ :=
      LeeMixed.D z + (2 * (Real.pi : ℂ)) ^ z * C0fun z * (t : ℂ) ^ (-z)
    let E_ab (U : ℝ) : ℂ :=
      (∫ t in (0 : ℝ)..U, F_ab t) - (U : ℂ) * LeeMixed.D z -
        (2 * (Real.pi : ℂ)) ^ z * C0fun z * (U : ℂ) ^ (1 - z) / (1 - z)
    IntegrableOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * (F_ab t - M_ab t)) (Set.Ioi 0) volume ∧
    IntegrableOn (fun U : ℝ => (gFunDeriv h sgn (U / T) : ℂ) * E_ab U) (Set.Ioi 0) volume ∧
    ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (F_ab t - M_ab t) =
      -(1 / (T : ℂ)) * ∫ U in Set.Ioi (0 : ℝ), (gFunDeriv h sgn (U / T) : ℂ) * E_ab U := by
  intro z F_ab M_ab E_ab
  have hz_re : z.re = 1 / 8 := by simp [z, ha, hb]; norm_num
  have h1mz_re : (1 - z).re = 7 / 8 := by simp [hz_re]; norm_num
  have h1mz_ne : (1 - z) ≠ 0 := by intro h; have := congrArg Complex.re h; rw [h1mz_re] at this; norm_num at this
  -- Continuity of F_ab on ℝ
  have hF_cont : Continuous F_ab := by
    have h1 : Continuous (fun t : ℝ => LeeMixed.LD ((1 / 2 : ℂ) + a + (t : ℂ) * I)) := by
      have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + a + (t : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      rw [continuous_iff_continuousAt]
      intro t
      have hre : ((1 / 2 : ℂ) + a + (t : ℂ) * I).re = 9 / 16 := by simp [ha]; norm_num
      have hne : (1 / 2 : ℂ) + a + (t : ℂ) * I ≠ 1 := by
        intro h; rw [h, Complex.one_re] at hre; norm_num at hre
      have hld : ∀ w : ℂ, LeeMixed.LD w = logDeriv riemannZeta w := fun w => (logDeriv_apply riemannZeta w).symm
      simp_rw [hld]
      exact ContinuousAt.comp (f := fun t : ℝ => (1 / 2 : ℂ) + a + (t : ℂ) * I)
        (g := logDeriv riemannZeta)
        (analyticAt_logDeriv_riemannZeta (by linarith) hne).continuousAt hline.continuousAt
    have h2 : Continuous (fun t : ℝ => LeeMixed.LD ((1 / 2 : ℂ) + b - (t : ℂ) * I)) := by
      have hline : Continuous (fun t : ℝ => (1 / 2 : ℂ) + b - (t : ℂ) * I) :=
        continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
      rw [continuous_iff_continuousAt]
      intro t
      have hre : ((1 / 2 : ℂ) + b - (t : ℂ) * I).re = 9 / 16 := by simp [hb]; norm_num
      have hne : (1 / 2 : ℂ) + b - (t : ℂ) * I ≠ 1 := by
        intro h; rw [h, Complex.one_re] at hre; norm_num at hre
      have hld : ∀ w : ℂ, LeeMixed.LD w = logDeriv riemannZeta w := fun w => (logDeriv_apply riemannZeta w).symm
      simp_rw [hld]
      exact ContinuousAt.comp (f := fun t : ℝ => (1 / 2 : ℂ) + b - (t : ℂ) * I)
        (g := logDeriv riemannZeta)
        (analyticAt_logDeriv_riemannZeta (by linarith) hne).continuousAt hline.continuousAt
    exact h1.mul h2
  -- Continuity of E_ab on [0, ∞)
  have hpow_cont : ContinuousOn (fun U : ℝ => (U : ℂ) ^ (1 - z)) (Set.Ici 0) := by
    intro U hU
    by_cases hU0 : U = 0
    · subst hU0
      rw [ContinuousWithinAt, Complex.ofReal_zero, Complex.zero_cpow h1mz_ne]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      refine ⟨min 1 (δ ^ (8 / 7 : ℝ)), lt_min zero_lt_one (Real.rpow_pos_of_pos hδ _), fun u hu hdist => ?_⟩
      have hu_nn : 0 ≤ u := hu
      have hu_lt1 : u < min 1 (δ ^ (8 / 7 : ℝ)) := by
        simpa [Real.dist_eq, abs_of_nonneg hu_nn] using hdist
      rw [dist_zero_right]
      by_cases huz : u = 0
      · subst huz; simpa [Complex.zero_cpow h1mz_ne] using hδ
      · have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm huz)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, h1mz_re]
        have hu_lt_d : u < δ ^ (8 / 7 : ℝ) := lt_of_lt_of_le hu_lt1 (min_le_right _ _)
        calc u ^ (7 / 8 : ℝ) < (δ ^ (8 / 7 : ℝ)) ^ (7 / 8 : ℝ) :=
              Real.rpow_lt_rpow hu_pos.le hu_lt_d (by norm_num)
          _ = δ := by rw [← Real.rpow_mul hδ.le]; norm_num
    · have hU_pos : 0 < U := lt_of_le_of_ne hU (Ne.symm hU0)
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Or.inl (by simp [hU_pos]))).continuousWithinAt
  have hE_cont : ContinuousOn E_ab (Set.Ici 0) := by
    have h1 : Continuous (fun U : ℝ => ∫ t in (0 : ℝ)..U, F_ab t) :=
      intervalIntegral.continuous_primitive (fun a' b' => hF_cont.intervalIntegrable a' b') 0
    have h2 : Continuous (fun U : ℝ => (U : ℂ) * LeeMixed.D z) :=
      Complex.continuous_ofReal.mul continuous_const
    exact (h1.sub h2).continuousOn.sub ((continuousOn_const.mul hpow_cont).div_const _)
  have hE_zero : E_ab 0 = 0 := by
    dsimp only [E_ab]
    rw [intervalIntegral.integral_same, Complex.ofReal_zero, zero_mul, sub_zero,
      Complex.zero_cpow h1mz_ne, mul_zero, zero_div, sub_zero]
  -- Derivative of E_ab on (0, ∞)
  have hE_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt E_ab (F_ab t - M_ab t) t := by
    have h1 : HasDerivAt (fun U : ℝ => ∫ s in (0 : ℝ)..U, F_ab s) (F_ab t) t :=
      intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
        (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt
    have h2 : HasDerivAt (fun U : ℝ => (U : ℂ) * LeeMixed.D z) (LeeMixed.D z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (LeeMixed.D z)
    have h3 : HasDerivAt (fun U : ℝ => (U : ℂ) ^ (1 - z)) ((1 - z) * (t : ℂ) ^ (-z)) t := by
      have hc := ((hasDerivAt_id (t : ℂ)).cpow_const (c := 1 - z) (Or.inl (by simp [ht]))).comp_ofReal
      have hexp : (1 - z) - 1 = -z := by ring
      simpa [hexp] using hc
    have h4 : HasDerivAt (fun U : ℝ => (2 * (Real.pi : ℂ)) ^ z * C0fun z * (U : ℂ) ^ (1 - z) / (1 - z))
        ((2 * (Real.pi : ℂ)) ^ z * C0fun z * (t : ℂ) ^ (-z)) t := by
      have hmul := (h3.const_mul ((2 * (Real.pi : ℂ)) ^ z * C0fun z)).div_const (1 - z)
      refine hmul.congr_deriv ?_
      field_simp [h1mz_ne]
    exact ((h1.sub h2).sub h4).congr_deriv (by dsimp only [M_ab]; ring)
  -- Integrability of gFun(t/T) * (F_ab t - M_ab t) on Ioi 0
  have hint_LHS : IntegrableOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * (F_ab t - M_ab t))
      (Set.Ioi 0) volume := by
    have hF_bd (t : ℝ) (ht : 0 < t) : ‖F_ab t‖ ≤ C_LD ^ 2 * (2 + |a.im| + t) * (2 + |b.im| + t) := by
      dsimp only [F_ab]
      rw [norm_mul]
      have hld1 : ‖LeeMixed.LD ((1 / 2 : ℂ) + a + (t : ℂ) * I)‖ ≤ C_LD * (2 + |a.im| + t) := by
        have hre : ((1 / 2 : ℂ) + a + (t : ℂ) * I).re = 9 / 16 := by simp [ha]; norm_num
        have him : ((1 / 2 : ℂ) + a + (t : ℂ) * I).im = a.im + t := by simp
        have h0 := norm_logDeriv_riemannZeta_re_eq_nine_sixteenths hre
        rw [logDeriv_apply] at h0
        rw [him] at h0
        have hlog : Real.log (2 + |a.im + t|) ≤ 2 + |a.im| + t := by
          have h1 := log_two_add_le_one_add (abs_nonneg (a.im + t))
          have h2 : |a.im + t| ≤ |a.im| + t := by
            calc |a.im + t| ≤ |a.im| + |t| := abs_add_le _ _
              _ = |a.im| + t := by rw [abs_of_pos ht]
          linarith
        exact h0.trans (mul_le_mul_of_nonneg_left hlog C_LD_pos.le)
      have hld2 : ‖LeeMixed.LD ((1 / 2 : ℂ) + b - (t : ℂ) * I)‖ ≤ C_LD * (2 + |b.im| + t) := by
        have hre : ((1 / 2 : ℂ) + b - (t : ℂ) * I).re = 9 / 16 := by simp [hb]; norm_num
        have him : ((1 / 2 : ℂ) + b - (t : ℂ) * I).im = b.im - t := by simp
        have h0 := norm_logDeriv_riemannZeta_re_eq_nine_sixteenths hre
        rw [logDeriv_apply] at h0
        rw [him] at h0
        have hlog : Real.log (2 + |b.im - t|) ≤ 2 + |b.im| + t := by
          have h1 := log_two_add_le_one_add (abs_nonneg (b.im - t))
          have h2 : |b.im - t| ≤ |b.im| + t := by
            calc |b.im - t| ≤ |b.im| + |t| := abs_sub _ _
              _ = |b.im| + t := by rw [abs_of_pos ht]
          linarith
        exact h0.trans (mul_le_mul_of_nonneg_left hlog C_LD_pos.le)
      calc ‖LeeMixed.LD _‖ * ‖LeeMixed.LD _‖
          ≤ (C_LD * (2 + |a.im| + t)) * (C_LD * (2 + |b.im| + t)) :=
            mul_le_mul hld1 hld2 (norm_nonneg _) (by have := C_LD_pos; positivity)
        _ = C_LD ^ 2 * (2 + |a.im| + t) * (2 + |b.im| + t) := by ring
    have h1 : IntegrableOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * F_ab t) (Set.Ioi 0) volume := by
      set B : ℝ := 200 * C_LD ^ 2 * ((2 + |a.im|) * (2 + |b.im|) + (2 + |a.im| + (2 + |b.im|)) * (1 + T) + 2 * (1 + T ^ 2))
      have hdom : IntegrableOn (fun t : ℝ => B * (1 + (t / T) ^ 2)⁻¹) (Set.Ioi 0) volume := by
        have hi : Integrable (fun t : ℝ => (1 + (t / T) ^ 2)⁻¹) volume := by
          have := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hT.ne')
          simpa [div_eq_inv_mul] using this
        exact (hi.const_mul B).integrableOn
      have hcont : Continuous (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * F_ab t) :=
        (Complex.continuous_ofReal.comp ((continuous_gFun h sgn).comp (continuous_id.div_const T))).mul hF_cont
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn _)]
      have hg := gFun_le_quartic (h := h) hsgn (t / T)
      have hF := hF_bd t ht0
      have hquad : (2 + |a.im| + t) * (2 + |b.im| + t) ≤
          ((2 + |a.im|) * (2 + |b.im|) + (2 + |a.im| + (2 + |b.im|)) * (1 + T) + 2 * (1 + T ^ 2)) *
            (1 + (t / T) ^ 2) := by
        have ht1 : t ≤ (1 + T) * (1 + (t / T) ^ 2) := by
          have hsq : t / T ≤ 1 + (t / T) ^ 2 := by nlinarith [sq_nonneg (t / T - 1)]
          have h2 : t = T * (t / T) := by field_simp [hT.ne']
          nlinarith [sq_nonneg (t / T)]
        have ht2 : t ^ 2 ≤ (1 + T ^ 2) * (1 + (t / T) ^ 2) := by
          have h2 : t ^ 2 = T ^ 2 * (t / T) ^ 2 := by field_simp [hT.ne']
          nlinarith [sq_nonneg (t / T), sq_nonneg T]
        have hpos1 : (1 : ℝ) ≤ 1 + (t / T) ^ 2 := by nlinarith
        have hA : 0 ≤ 2 + |a.im| := by positivity
        have hB : 0 ≤ 2 + |b.im| := by positivity
        nlinarith [mul_nonneg hA hB]
      have hpos : (0 : ℝ) < 1 + (t / T) ^ 2 := by positivity
      calc gFun h sgn (t / T) * ‖F_ab t‖
          ≤ (200 / (1 + (t / T) ^ 2) ^ 2) * (C_LD ^ 2 * ((2 + |a.im| + t) * (2 + |b.im| + t))) := by
            refine mul_le_mul hg (by linarith) (norm_nonneg _) (by positivity)
        _ ≤ (200 / (1 + (t / T) ^ 2) ^ 2) *
              (C_LD ^ 2 * (((2 + |a.im|) * (2 + |b.im|) + (2 + |a.im| + (2 + |b.im|)) * (1 + T) +
                2 * (1 + T ^ 2)) * (1 + (t / T) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad (by positivity)) (by positivity)
        _ = B * (1 + (t / T) ^ 2)⁻¹ := by dsimp only [B]; field_simp [hpos.ne']
    have h2 : IntegrableOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * M_ab t) (Set.Ioi 0) volume := by
      have h2a : IntegrableOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * LeeMixed.D z) (Set.Ioi 0) volume := by
        have hg : Integrable (fun t : ℝ => gFun h sgn (t / T)) volume := by
          have := (integrable_gFun (h := h) hsgn).comp_mul_left' (inv_ne_zero hT.ne')
          simpa [div_eq_inv_mul] using this
        exact ((Complex.ofRealCLM.integrable_comp hg).mul_const _).integrableOn
      have h2b : IntegrableOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * ((2 * (Real.pi : ℂ)) ^ z * C0fun z * (t : ℂ) ^ (-z)))
          (Set.Ioi 0) volume := by
        have hsc := (integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ => gFun h sgn u * u ^ (-(1 / 8 : ℝ))) (c := 0) (inv_pos.mpr hT)).mpr
          (by simpa [mul_zero] using integrableOn_gFun_rpow_neg_eighth (h := h) hsgn)
        have hdom := hsc.const_mul (‖(2 * (Real.pi : ℂ)) ^ z * C0fun z‖ * T ^ (-(1 / 8 : ℝ)))
        have hcont : ContinuousOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ) *
              ((2 * (Real.pi : ℂ)) ^ z * C0fun z * (t : ℂ) ^ (-z))) (Set.Ioi 0) :=
          (Complex.continuous_ofReal.comp ((continuous_gFun h sgn).comp (continuous_id.div_const T))).continuousOn.mul
            (continuousOn_const.mul (fun t ht =>
              (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
                (Or.inl (by simp [show 0 < t from ht]))).continuousWithinAt))
        refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn _),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, hz_re]
        rw [div_eq_inv_mul, Real.mul_rpow (inv_pos.mpr hT).le ht0.le, Real.inv_rpow hT.le]
        have hcancel : T ^ (-(1 / 8 : ℝ)) * (T ^ (-(1 / 8 : ℝ)))⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hT _).ne'
        have hmul_eq : ‖(2 * (Real.pi : ℂ)) ^ z * C0fun z‖ * T ^ (-(1 / 8 : ℝ)) *
              (gFun h sgn (T⁻¹ * t) * ((T ^ (-(1 / 8 : ℝ)))⁻¹ * t ^ (-(1 / 8 : ℝ)))) =
            gFun h sgn (T⁻¹ * t) * (‖(2 * (Real.pi : ℂ)) ^ z * C0fun z‖ * t ^ (-(1 / 8 : ℝ))) := by
          linear_combination (‖(2 * (Real.pi : ℂ)) ^ z * C0fun z‖ * gFun h sgn (T⁻¹ * t) * t ^ (-(1 / 8 : ℝ))) * hcancel
        rw [hmul_eq]
      have hrew : (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * M_ab t) =
          fun t => (gFun h sgn (t / T) : ℂ) * LeeMixed.D z +
            (gFun h sgn (t / T) : ℂ) * ((2 * (Real.pi : ℂ)) ^ z * C0fun z * (t : ℂ) ^ (-z)) := by
        ext t; dsimp only [M_ab]; ring
      rw [hrew]; exact h2a.add h2b
    have hrew : (fun t : ℝ => (gFun h sgn (t / T) : ℂ) * (F_ab t - M_ab t)) =
        fun t => (gFun h sgn (t / T) : ℂ) * F_ab t - (gFun h sgn (t / T) : ℂ) * M_ab t := by
      ext t; ring
    rw [hrew]; exact h1.sub h2
  -- Integrability of gFunDeriv(U/T) * E_ab U on Ioi 0
  have hint_RHS : IntegrableOn (fun U : ℝ => (gFunDeriv h sgn (U / T) : ℂ) * E_ab U)
      (Set.Ioi 0) volume := by
    have hcont : ContinuousOn (fun U : ℝ => (gFunDeriv h sgn (U / T) : ℂ) * E_ab U) (Set.Ici 0) :=
      (Complex.continuous_ofReal.comp ((continuous_gFunDeriv h sgn).comp (continuous_id.div_const T))).continuousOn.mul hE_cont
    have hIoc : IntegrableOn (fun U : ℝ => (gFunDeriv h sgn (U / T) : ℂ) * E_ab U) (Set.Ioc 0 U₀) volume :=
      (hcont.mono (show Set.Icc (0 : ℝ) U₀ ⊆ Set.Ici 0 from fun u hu => hu.1)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hIoi : IntegrableOn (fun U : ℝ => (gFunDeriv h sgn (U / T) : ℂ) * E_ab U) (Set.Ioi U₀) volume := by
      have hsc := (integrableOn_Ioi_comp_mul_left_iff
        (fun v : ℝ => |gFunDeriv h sgn v| * v ^ (θ + ε)) (c := 0) (inv_pos.mpr hT)).mpr
        (by simpa [mul_zero] using integrableOn_gFunDeriv_rpow (h := h) hsgn (by linarith) hθε)
      have hdom := (hsc.mono_set (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ U₀))).const_mul
        (E_const * T ^ (θ + ε))
      refine hdom.mono' ((hcont.mono (fun u hu => le_of_lt (lt_trans (by linarith : (0 : ℝ) < U₀) hu))).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with U hU
      have hU0 : 0 < U := lt_trans (by linarith) hU
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hbd := hE_bd U hU.le
      rw [div_eq_inv_mul, Real.mul_rpow (inv_pos.mpr hT).le hU0.le, Real.inv_rpow hT.le]
      have hcancel : T ^ (θ + ε) * (T ^ (θ + ε))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hT _).ne'
      calc |gFunDeriv h sgn (T⁻¹ * U)| * ‖E_ab U‖
          ≤ |gFunDeriv h sgn (T⁻¹ * U)| * (E_const * U ^ (θ + ε)) :=
            mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = E_const * T ^ (θ + ε) * (|gFunDeriv h sgn (T⁻¹ * U)| * ((T ^ (θ + ε))⁻¹ * U ^ (θ + ε))) := by
            linear_combination -(E_const * |gFunDeriv h sgn (T⁻¹ * U)| * U ^ (θ + ε)) * hcancel
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 U₀ ∪ Set.Ioi U₀ := (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hunion]
    exact hIoc.union hIoi
  refine ⟨hint_LHS, hint_RHS, ?_⟩
  -- IBP on [0, R] for every R ≥ U₀ and take R → ∞
  have hibp (R : ℝ) (hR : U₀ ≤ R) :
      ∫ t in (0 : ℝ)..R, (gFun h sgn (t / T) : ℂ) * (F_ab t - M_ab t) =
        (gFun h sgn (R / T) : ℂ) * E_ab R -
          (1 / (T : ℂ)) * ∫ U in (0 : ℝ)..R, (gFunDeriv h sgn (U / T) : ℂ) * E_ab U := by
    have hR0 : 0 ≤ R := by linarith
    have hu_cont : ContinuousOn (fun t : ℝ => (gFun h sgn (t / T) : ℂ)) (Set.uIcc 0 R) :=
      (Complex.continuous_ofReal.comp ((continuous_gFun h sgn).comp (continuous_id.div_const T))).continuousOn
    have hv_cont : ContinuousOn E_ab (Set.uIcc 0 R) := by
      rw [Set.uIcc_of_le hR0]
      exact hE_cont.mono (fun t ht => ht.1)
    have hu_deriv : ∀ t ∈ Set.Ioo (min 0 R) (max 0 R),
        HasDerivAt (fun s : ℝ => (gFun h sgn (s / T) : ℂ)) ((gFunDeriv h sgn (t / T) / T : ℝ) : ℂ) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ => gFun h sgn (s / T)) (gFunDeriv h sgn (t / T) * (1 / T)) t := by
        simpa [Function.comp_def] using (hasDerivAt_gFun h sgn (t / T)).comp t ((hasDerivAt_id t).div_const T)
      have hd2 : HasDerivAt (fun s : ℝ => (gFun h sgn (s / T) : ℂ))
          ((gFunDeriv h sgn (t / T) * (1 / T)) • Complex.ofRealCLM 1) t :=
        Complex.ofRealCLM.hasDerivAt.scomp t hd1
      refine hd2.congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.real_smul, mul_one]
      push_cast; ring
    have hv_deriv : ∀ t ∈ Set.Ioo (min 0 R) (max 0 R), HasDerivAt E_ab (F_ab t - M_ab t) t := by
      intro t ht
      rw [min_eq_left hR0] at ht
      exact hE_deriv t ht.1
    have hu'_int : IntervalIntegrable (fun t : ℝ => ((gFunDeriv h sgn (t / T) / T : ℝ) : ℂ)) volume 0 R :=
      (Complex.continuous_ofReal.comp (((continuous_gFunDeriv h sgn).comp (continuous_id.div_const T)).div_const T)).intervalIntegrable 0 R
    have hv'_int : IntervalIntegrable (fun t : ℝ => F_ab t - M_ab t) volume 0 R := by
      have h1 : IntervalIntegrable F_ab volume 0 R := hF_cont.intervalIntegrable 0 R
      have h2 : IntervalIntegrable (fun _ : ℝ => LeeMixed.D z) volume 0 R := intervalIntegrable_const
      have h3 : IntervalIntegrable (fun t : ℝ => (2 * (Real.pi : ℂ)) ^ z * C0fun z * (t : ℂ) ^ (-z)) volume 0 R := by
        have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 8 : ℝ))) volume 0 R :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        refine (hrpow.const_mul ‖(2 * (Real.pi : ℂ)) ^ z * C0fun z‖).mono_fun' ?_ ?_
        · rw [Set.uIoc_of_le hR0]
          have hc : ContinuousOn (fun t : ℝ => (2 * (Real.pi : ℂ)) ^ z * C0fun z * (t : ℂ) ^ (-z)) (Set.Ioc 0 R) :=
            continuousOn_const.mul (fun t ht =>
              (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
                (Or.inl (by simp [show 0 < t from ht.1]))).continuousWithinAt)
          exact hc.aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [Set.uIoc_of_le hR0] at ht
          have ht0 : 0 < t := ht.1
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, hz_re]
      exact h1.sub (h2.add h3)
    have hmain := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hsub : ∫ x in (0 : ℝ)..R, ((gFunDeriv h sgn (x / T) / T : ℝ) : ℂ) * E_ab x =
        (1 / (T : ℂ)) * ∫ U in (0 : ℝ)..R, (gFunDeriv h sgn (U / T) : ℂ) * E_ab U := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      push_cast; ring
    rw [hmain, hE_zero, mul_zero, sub_zero, hsub]
  have hlim_L : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (gFun h sgn (t / T) : ℂ) * (F_ab t - M_ab t))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (F_ab t - M_ab t))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_LHS tendsto_id
  have hlim_bdry : Tendsto (fun R : ℝ => (gFun h sgn (R / T) : ℂ) * E_ab R) atTop (𝓝 0) := by
    have hbd : ∀ᶠ R : ℝ in atTop, ‖(gFun h sgn (R / T) : ℂ) * E_ab R‖ ≤ (200 * T ^ 4 * E_const) * R ^ (θ + ε - 4) := by
      filter_upwards [Filter.eventually_ge_atTop U₀] with R hR
      have hRpos : 0 < R := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn _)]
      have hg : gFun h sgn (R / T) ≤ 200 * T ^ 4 / R ^ 4 := by
        have h1 := gFun_le_quartic (h := h) hsgn (R / T)
        have hden : (R / T) ^ 4 ≤ (1 + (R / T) ^ 2) ^ 2 := by
          have : (R / T) ^ 2 ≤ 1 + (R / T) ^ 2 := by linarith
          calc (R / T) ^ 4 = ((R / T) ^ 2) ^ 2 := by ring
            _ ≤ (1 + (R / T) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        calc gFun h sgn (R / T) ≤ 200 / (1 + (R / T) ^ 2) ^ 2 := h1
          _ ≤ 200 / (R / T) ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          _ = 200 * T ^ 4 / R ^ 4 := by field_simp [hT.ne', hRpos.ne']
      have hE := hE_bd R hR
      have hpow : R ^ (θ + ε) / R ^ 4 = R ^ (θ + ε - 4) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast R 4, ← Real.rpow_neg hRpos.le,
          ← Real.rpow_add hRpos, sub_eq_add_neg]; norm_cast
      calc gFun h sgn (R / T) * ‖E_ab R‖
          ≤ (200 * T ^ 4 / R ^ 4) * (E_const * R ^ (θ + ε)) :=
            mul_le_mul hg hE (norm_nonneg _) (by positivity)
        _ = (200 * T ^ 4 * E_const) * (R ^ (θ + ε) / R ^ 4) := by ring
        _ = (200 * T ^ 4 * E_const) * R ^ (θ + ε - 4) := by rw [hpow]
    have hzero : Tendsto (fun R : ℝ => (200 * T ^ 4 * E_const) * R ^ (θ + ε - 4)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(θ + ε - 4))).const_mul (200 * T ^ 4 * E_const)
    exact squeeze_zero_norm' hbd hzero
  have hlim_R_int : Tendsto (fun R : ℝ => (1 / (T : ℂ)) * ∫ U in (0 : ℝ)..R, (gFunDeriv h sgn (U / T) : ℂ) * E_ab U)
      atTop (𝓝 ((1 / (T : ℂ)) * ∫ U in Set.Ioi (0 : ℝ), (gFunDeriv h sgn (U / T) : ℂ) * E_ab U)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_RHS tendsto_id).const_mul _
  have hlim_R : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (gFun h sgn (t / T) : ℂ) * (F_ab t - M_ab t))
      atTop (𝓝 (-(1 / (T : ℂ)) * ∫ U in Set.Ioi (0 : ℝ), (gFunDeriv h sgn (U / T) : ℂ) * E_ab U)) := by
    have hsub := hlim_bdry.sub hlim_R_int
    rw [zero_sub, ← neg_mul] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop U₀] with R hR
    exact (hibp R hR).symm
  exact tendsto_nhds_unique hlim_L hlim_R

/-! #### Evaluating the two main terms after Mellin inversion (Section 4.2) -/

/-- First main term equals `Dfun M lam x`. -/
lemma first_main_term_eq {h M : ℕ} (hh : 0 < h) (hM : 3 ≤ M) {lam sgn x : ℝ}
    (hlam : 1 < lam) (hsgn : |sgn| ≤ 1) (hx : 0 < x) :
    ((2 * Real.pi * x : ℝ) : ℂ) * Gfun h sgn 1 * (1 / (2 * (Real.pi : ℂ)) ^ 2) *
      ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
        (x : ℂ) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
          mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) *
          LeeMixed.D (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) =
      (Dfun M lam x : ℂ) := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Gfun_one_eq hh hsgn]
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam (1 / 16) (1 / 16)
  have hm_int : Integrable (fun τ : ℝ => ‖mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)‖) volume := by
    have hv := verticalIntegrable_mellinW hM2 hlam (1 / 16)
    have h16 : ((1 / 16 : ℝ) : ℂ) = (1 / 16 : ℂ) := by push_cast; rfl
    have heq : (fun τ : ℝ => ‖mellin (fun u : ℝ => (polyW M lam u : ℂ)) (((1 / 16 : ℝ) : ℂ) + (τ : ℂ) * I)‖) =
        fun τ : ℝ => ‖mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)‖ := by
      ext τ; rw [h16, mellin_polyW_eq hM1 hlam]
    rw [← heq]; exact hv.norm
  -- Swap ∑'_n with the double integral over (τ₁, τ₂)
  let W2 (p : ℝ × ℝ) : ℂ :=
    (x : ℂ) ^ (((1 / 16 : ℂ) + (p.1 : ℂ) * I) + ((1 / 16 : ℂ) + (p.2 : ℂ) * I)) *
      mellinW M lam ((1 / 16 : ℂ) + (p.1 : ℂ) * I) *
      mellinW M lam ((1 / 16 : ℂ) + (p.2 : ℂ) * I)
  let a : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2
  let F (n : ℕ) (p : ℝ × ℝ) : ℂ :=
    W2 p * LSeries.term a ((9 / 8 : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * I) n
  have hW2_cont : Continuous W2 := by
    have h1 : Continuous (fun p : ℝ × ℝ => ((1 / 16 : ℂ) + (p.1 : ℂ) * I) + ((1 / 16 : ℂ) + (p.2 : ℂ) * I)) :=
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).add
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have h2 : Continuous (fun p : ℝ × ℝ => mellinW M lam ((1 / 16 : ℂ) + (p.1 : ℂ) * I)) :=
      (differentiable_mellinW hM1 hlam).continuous.comp
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
    have h3 : Continuous (fun p : ℝ × ℝ => mellinW M lam ((1 / 16 : ℂ) + (p.2 : ℂ) * I)) :=
      (differentiable_mellinW hM1 hlam).continuous.comp
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    exact ((h1.const_cpow (Or.inl hxC)).mul h2).mul h3
  have hW2_int : Integrable (fun p : ℝ × ℝ => ‖W2 p‖) (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ =>
        (x ^ (1 / 8 : ℝ) * ‖mellinW M lam ((1 / 16 : ℂ) + (p.1 : ℂ) * I)‖) *
          ‖mellinW M lam ((1 / 16 : ℂ) + (p.2 : ℂ) * I)‖) (volume.prod volume) :=
      (hm_int.const_mul (x ^ (1 / 8 : ℝ))).mul_prod hm_int
    refine hdom.mono' hW2_cont.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    dsimp only [W2]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre : (((1 / 16 : ℂ) + (p.1 : ℂ) * I) + ((1 / 16 : ℂ) + (p.2 : ℂ) * I)).re = 1 / 8 := by
      simp; norm_num
    rw [hre]
  have hF_norm (n : ℕ) (p : ℝ × ℝ) : ‖F n p‖ = ‖LSeries.term a (9 / 8 : ℂ) n‖ * ‖W2 p‖ := by
    have hterm : ‖LSeries.term a ((9 / 8 : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * I) n‖ = ‖LSeries.term a (9 / 8 : ℂ) n‖ := by
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        simp only [LSeries.term, hn, ↓reduceIte, norm_div, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn0]
        have hre1 : ((9 / 8 : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * I).re = 9 / 8 := by simp
        have hre2 : (9 / 8 : ℂ).re = 9 / 8 := by simp
        rw [hre1, hre2]
    dsimp only [F]
    rw [norm_mul, mul_comm, hterm]
  have hF_int (n : ℕ) : Integrable (F n) (volume.prod volume) := by
    have hcont : Continuous (F n) := by
      dsimp only [F]
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]; exact continuous_const
      · have hfn : ∀ p : ℝ × ℝ, LSeries.term a ((9 / 8 : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * I) n =
            a n / (n : ℂ) ^ ((9 / 8 : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * I) := fun p => by
          simp [LSeries.term, hn]
        simp_rw [hfn]
        refine hW2_cont.mul (continuous_const.div ?_ (fun p =>
          Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))))
        exact (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_fst.add continuous_snd)).mul continuous_const)).const_cpow
          (Or.inl (Nat.cast_ne_zero.mpr hn))
    refine (hW2_int.const_mul ‖LSeries.term a (9 / 8 : ℂ) n‖).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (hF_norm n p).le)
  have hF_sum : Summable (fun n : ℕ => ∫ p : ℝ × ℝ, ‖F n p‖ ∂(volume.prod volume)) := by
    have heq : (fun n : ℕ => ∫ p : ℝ × ℝ, ‖F n p‖ ∂(volume.prod volume)) =
        fun n => ‖LSeries.term a (9 / 8 : ℂ) n‖ * (∫ p : ℝ × ℝ, ‖W2 p‖ ∂(volume.prod volume)) := by
      ext n; simp_rw [hF_norm n, integral_const_mul]
    rw [heq]
    exact (summable_vonMangoldt_sq_LSeries (by norm_num)).norm.mul_right _
  have hswap := (MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum).mul_left
    (1 / (2 * (Real.pi : ℂ)) ^ 2)
  -- Identify the double integral with ∫_p ∑'_n F n p
  have hjoint_total : Integrable (fun p : ℝ × ℝ => ∑' n : ℕ, F n p) (volume.prod volume) := by
    set M_D : ℝ := ∑' n : ℕ, ‖LSeries.term a (9 / 8 : ℂ) n‖
    have hpt : (fun p : ℝ × ℝ => ∑' n : ℕ, F n p) = fun p =>
        W2 p * LeeMixed.D (((1 / 16 : ℂ) + (p.1 : ℂ) * I) + ((1 / 16 : ℂ) + (p.2 : ℂ) * I)) := by
      ext p
      dsimp only [F]
      have hsum : ∑' n : ℕ, LSeries.term a ((9 / 8 : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * I) n =
          ∑' n : ℕ, LSeries.term a (1 + (((1 / 16 : ℂ) + (p.1 : ℂ) * I) + ((1 / 16 : ℂ) + (p.2 : ℂ) * I))) n :=
        tsum_congr fun n => by
          have heq : (1 : ℂ) + (((1 / 16 : ℂ) + (p.1 : ℂ) * I) + ((1 / 16 : ℂ) + (p.2 : ℂ) * I)) =
              (9 / 8 : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * I := by push_cast; ring
          rw [heq]
      rw [tsum_mul_left, LeeMixed_D_eq_LSeries, LSeries, hsum]
    rw [hpt]
    have hD_cont : Continuous (fun p : ℝ × ℝ =>
        LeeMixed.D (((1 / 16 : ℂ) + (p.1 : ℂ) * I) + ((1 / 16 : ℂ) + (p.2 : ℂ) * I))) := by
      have heq : (fun p : ℝ × ℝ => LeeMixed.D (((1 / 16 : ℂ) + (p.1 : ℂ) * I) + ((1 / 16 : ℂ) + (p.2 : ℂ) * I))) =
          fun p => LeeMixed.D ((1 / 8 : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * I) := by
        ext p; congr 1; push_cast; ring
      rw [heq]
      exact continuous_LeeMixed_D_line.comp (continuous_fst.add continuous_snd)
    refine (hW2_int.const_mul M_D).mono' (hW2_cont.mul hD_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact norm_LeeMixed_D_le (by simp; norm_num)
  have hprod_eq : ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
        (x : ℂ) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
          mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) *
          LeeMixed.D (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) =
      ∫ p : ℝ × ℝ, ∑' n : ℕ, F n p ∂(volume.prod volume) := by
    rw [MeasureTheory.integral_prod _ hjoint_total]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ₁ => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ₂ => ?_)
    dsimp only [F, W2]
    have hsum : ∑' n : ℕ, LSeries.term a ((9 / 8 : ℂ) + ((τ₁ + τ₂ : ℝ) : ℂ) * I) n =
        ∑' n : ℕ, LSeries.term a (1 + (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I))) n :=
      tsum_congr fun n => by
        have heq : (1 : ℂ) + (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) =
            (9 / 8 : ℂ) + ((τ₁ + τ₂ : ℝ) : ℂ) * I := by push_cast; ring
        rw [heq]
    rw [tsum_mul_left, LeeMixed_D_eq_LSeries, LSeries, hsum]
  -- Evaluate each n-th term by Mellin inversion twice
  have hterm (n : ℕ) : (1 / (2 * (Real.pi : ℂ)) ^ 2) * ∫ p : ℝ × ℝ, F n p ∂(volume.prod volume) =
      if n = 0 then 0 else
        (((ArithmeticFunction.vonMangoldt n) ^ 2 / (n : ℝ) * (polyW M lam ((n : ℝ) / x)) ^ 2 : ℝ) : ℂ) := by
    by_cases hn : n = 0
    · subst hn; simp [F, LSeries.term]
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [MeasureTheory.integral_prod _ (hF_int n)]
      have hfactor : ∀ τ₁ τ₂ : ℝ, F n (τ₁, τ₂) =
          (a n / (n : ℂ)) *
            (mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) * (((n : ℝ) / x : ℝ) : ℂ) ^ (-((1 / 16 : ℂ) + (τ₁ : ℂ) * I))) *
            (mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) * (((n : ℝ) / x : ℝ) : ℂ) ^ (-((1 / 16 : ℂ) + (τ₂ : ℂ) * I))) := by
        intro τ₁ τ₂
        dsimp only [F, W2]
        simp only [LSeries.term, hn, ↓reduceIte]
        have hnx_pos : 0 < (n : ℝ) / x := div_pos hn_pos hx
        have hnxC : (((n : ℝ) / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx_pos.ne'
        have hsplit (s : ℂ) : (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * (x : ℂ) ^ s := by
          rw [Complex.cpow_def_of_ne_zero hnxC, Complex.cpow_def_of_ne_zero hnC,
            Complex.cpow_def_of_ne_zero hxC, ← Complex.exp_add, ← Complex.ofReal_log hnx_pos.le,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hx.le,
            Real.log_div hn_pos.ne' hx.ne']
          congr 1; push_cast; ring
        have h98 : (n : ℂ) ^ ((9 / 8 : ℂ) + ((τ₁ + τ₂ : ℝ) : ℂ) * I) =
            (n : ℂ) * (n : ℂ) ^ ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) * (n : ℂ) ^ ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) := by
          calc (n : ℂ) ^ ((9 / 8 : ℂ) + ((τ₁ + τ₂ : ℝ) : ℂ) * I)
              = (n : ℂ) ^ (((1 : ℂ) + ((1 / 16 : ℂ) + (τ₁ : ℂ) * I)) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) := by
                  congr 1; push_cast; ring
            _ = (n : ℂ) * (n : ℂ) ^ ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) * (n : ℂ) ^ ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) := by
                  rw [Complex.cpow_add _ _ hnC, Complex.cpow_add _ _ hnC, Complex.cpow_one]
        have hxadd : (x : ℂ) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) =
            (x : ℂ) ^ ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) * (x : ℂ) ^ ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) :=
          Complex.cpow_add _ _ hxC
        rw [hsplit, hsplit, h98, hxadd, Complex.cpow_neg, Complex.cpow_neg]
        have hne1 : (n : ℂ) ^ ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) ≠ 0 :=
          Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
        have hne2 : (n : ℂ) ^ ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) ≠ 0 :=
          Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
        field_simp [hnC, hne1, hne2]
      simp_rw [hfactor, integral_const_mul, integral_mul_const]
      rw [integral_const_mul]
      have hinv := mellinW_inversion hM2 hlam (1 / 16) (div_pos hn_pos hx)
      have h16 : ((1 / 16 : ℝ) : ℂ) = (1 / 16 : ℂ) := by push_cast; rfl
      simp only [h16] at hinv
      have hrearr : (1 / (2 * (Real.pi : ℂ)) ^ 2) *
          ((a n / (n : ℂ)) *
            (∫ τ₁ : ℝ, mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
              (((n : ℝ) / x : ℝ) : ℂ) ^ (-((1 / 16 : ℂ) + (τ₁ : ℂ) * I))) *
            (∫ τ₂ : ℝ, mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) *
              (((n : ℝ) / x : ℝ) : ℂ) ^ (-((1 / 16 : ℂ) + (τ₂ : ℂ) * I)))) =
          (a n / (n : ℂ)) *
            ((1 / (2 * (Real.pi : ℂ))) * ∫ τ₁ : ℝ, mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
              (((n : ℝ) / x : ℝ) : ℂ) ^ (-((1 / 16 : ℂ) + (τ₁ : ℂ) * I))) *
            ((1 / (2 * (Real.pi : ℂ))) * ∫ τ₂ : ℝ, mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) *
              (((n : ℝ) / x : ℝ) : ℂ) ^ (-((1 / 16 : ℂ) + (τ₂ : ℂ) * I))) := by ring
      rw [hrearr, hinv]
      dsimp only [a]; push_cast; ring
  have hsum_eq := hswap.tsum_eq
  simp_rw [hterm] at hsum_eq
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊lam * x⌋₊)] at hsum_eq
  · rw [mul_assoc (((2 * Real.pi * x : ℝ) : ℂ) * ((HFun 0 / 2 : ℝ) : ℂ)), hprod_eq, ← hsum_eq]
    unfold Dfun
    push_cast
    have hcoeff : ((2 : ℂ) * (Real.pi : ℂ) * (x : ℂ)) * ((HFun 0 : ℂ) / 2) =
        (Real.pi : ℂ) * (x : ℂ) * (HFun 0 : ℂ) := by ring
    rw [hcoeff]
    refine congrArg ((Real.pi : ℂ) * (x : ℂ) * (HFun 0 : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp only [hn1, ↓reduceIte]
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hgt : ⌊lam * x⌋₊ < n := by
        rw [Finset.mem_Icc, not_and_or] at hn
        rcases hn with h1 | h2
        · omega
        · exact not_le.mp h2
      have hlam_le : lam ≤ (n : ℝ) / x := by
        rw [le_div_iff₀ hx]
        exact (Nat.lt_of_floor_lt hgt).le
      rw [polyW_eq_zero_of_ge_lam hM1 hlam_le]
      simp

/-- Second main term equals `T * sgn * S_even h * KWa h M lam`. -/
lemma second_main_term_eq {h M : ℕ} (hh : 0 < h) (hM : 4 ≤ M) {lam sgn x : ℝ}
    (hlam1 : 1 < lam) (hlam2 : lam < kappaH h) (hsgn : |sgn| ≤ 1) (hx : 0 < x) :
    (1 / (2 * (Real.pi : ℂ)) ^ 2) *
      ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
        (x : ℂ) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
          mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) *
          (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / (2 * Real.pi * x)) : ℂ) *
            ((2 * (Real.pi : ℂ)) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
              C0fun (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
              (t : ℂ) ^ (-(((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I))))) =
      ((2 * Real.pi * x * sgn * S_even h * KWa h M lam : ℝ) : ℂ) := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  set T : ℝ := 2 * Real.pi * x
  have hT0 : 0 < T := by positivity
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT0.ne'
  -- Step 1: Evaluate the inner t-integral using substitution t = T * v
  have hinner_t (τ₁ τ₂ : ℝ) :
      (x : ℂ) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
        (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
          ((2 * (Real.pi : ℂ)) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
            C0fun (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
            (t : ℂ) ^ (-(((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I))))) =
      (T : ℂ) * C0fun (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
        Gfun h sgn (1 - (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I))) := by
    set z : ℂ := ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => (gFun h sgn (u / T) : ℂ) * (u : ℂ) ^ (-z)) (0 : ℝ) hT0
    simp only [mul_zero] at hsub
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * ((2 * (Real.pi : ℂ)) ^ z * C0fun z * (t : ℂ) ^ (-z)) =
        ((2 * (Real.pi : ℂ)) ^ z * C0fun z) * ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (t : ℂ) ^ (-z) := by
      rw [← integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_; ring
    have hscale : ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) * (t : ℂ) ^ (-z) =
        (T : ℂ) * (T : ℂ) ^ (-z) * Gfun h sgn (1 - z) := by
      have h1 : ∫ v in Set.Ioi (0 : ℝ), (gFun h sgn (T * v / T) : ℂ) * ((T * v : ℝ) : ℂ) ^ (-z) =
          (T : ℂ) ^ (-z) * Gfun h sgn (1 - z) := by
        unfold Gfun
        rw [← integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        have hv0 : 0 < v := hv
        rw [mul_div_cancel_left₀ v hT0.ne', Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hT0.le hv0.le]
        have hexp : (-z : ℂ) = (1 - z) - 1 := by ring
        rw [hexp]; ring
      rw [Complex.real_smul] at hsub
      have h2 := congrArg ((T : ℂ) * ·) hsub
      have hcancel : (T : ℂ) * ((T⁻¹ : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_inv, mul_inv_cancel₀ hTC]
      rw [← mul_assoc, hcancel, one_mul, h1] at h2
      rw [← h2]; ring
    have hTpow : (x : ℂ) ^ z * (2 * (Real.pi : ℂ)) ^ z * (T : ℂ) ^ (-z) = 1 := by
      have hTeq : (T : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * (x : ℂ) := by dsimp only [T]; push_cast; ring
      have h2pi_eq : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi_eq, ← Complex.mul_cpow_ofReal_nonneg hx.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        mul_comm (x : ℂ), ← hTeq, ← Complex.cpow_add _ _ hTC, add_neg_cancel, Complex.cpow_zero]
    rw [hcongr, hscale]
    linear_combination ((T : ℂ) * C0fun z * Gfun h sgn (1 - z)) * hTpow
  have hstep1 : ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
        (x : ℂ) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
          mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam ((1 / 16 : ℂ) + (τ₂ : ℂ) * I) *
          (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
            ((2 * (Real.pi : ℂ)) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
              C0fun (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I)) *
              (t : ℂ) ^ (-(((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + (τ₂ : ℂ) * I))))) =
      (T : ℂ) * ∫ τ₁ : ℝ, ∫ τ : ℝ,
        mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam (((1 / 8 : ℂ) + (τ : ℂ) * I) - ((1 / 16 : ℂ) + (τ₁ : ℂ) * I)) *
          C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ₁ => ?_)
    dsimp only
    rw [← integral_const_mul, ← MeasureTheory.integral_sub_right_eq_self _ τ₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only
    have hsum : ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I) =
        (1 / 8 : ℂ) + (τ : ℂ) * I := by push_cast; ring
    have hdiff : (1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I =
        ((1 / 8 : ℂ) + (τ : ℂ) * I) - ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) := by push_cast; ring
    have hpull := hinner_t τ₁ (τ - τ₁)
    rw [hsum] at hpull
    have hrew : (x : ℂ) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I)) *
          mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I) *
          (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
            ((2 * (Real.pi : ℂ)) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I)) *
              C0fun (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I)) *
              (t : ℂ) ^ (-(((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I))))) =
        mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I) *
          ((x : ℂ) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I)) *
            ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn (t / T) : ℂ) *
              ((2 * (Real.pi : ℂ)) ^ (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I)) *
                C0fun (((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I)) *
                (t : ℂ) ^ (-(((1 / 16 : ℂ) + (τ₁ : ℂ) * I) + ((1 / 16 : ℂ) + ((τ - τ₁ : ℝ) : ℂ) * I))))) := by ring
    rw [hrew, hsum, hpull, hdiff]; ring
  rw [hstep1]
  -- Step 2: Swap ∫ τ₁ and ∫ τ (Fubini using M ≥ 4, C0 = O((1+|τ|)^2), Gfun = O(1))
  have hFub : Integrable (Function.uncurry fun τ₁ τ : ℝ =>
      mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
        mellinW M lam (((1 / 8 : ℂ) + (τ : ℂ) * I) - ((1 / 16 : ℂ) + (τ₁ : ℂ) * I)) *
        C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I)))
      (volume.prod volume) := by
    obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam1 (1 / 16) (1 / 16)
    obtain ⟨C_C0, hCC0, hbdC0⟩ := norm_C0fun_re_one_eighth
    set C_G : ℝ := ∫ t in Set.Ioi (0 : ℝ), gFun h sgn t * t ^ (-(1 / 8 : ℝ))
    have hCG_nn : 0 ≤ C_G := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (gFun_nonneg hsgn t) (Real.rpow_nonneg ht.le _)
    have hcont : Continuous (fun p : ℝ × ℝ =>
        mellinW M lam ((1 / 16 : ℂ) + (p.1 : ℂ) * I) *
          mellinW M lam (((1 / 8 : ℂ) + (p.2 : ℂ) * I) - ((1 / 16 : ℂ) + (p.1 : ℂ) * I)) *
          C0fun ((1 / 8 : ℂ) + (p.2 : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (p.2 : ℂ) * I))) := by
      have hm1 : Continuous (fun p : ℝ × ℝ => mellinW M lam ((1 / 16 : ℂ) + (p.1 : ℂ) * I)) :=
        (differentiable_mellinW hM1 hlam1).continuous.comp
          (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
      have hm2 : Continuous (fun p : ℝ × ℝ => mellinW M lam (((1 / 8 : ℂ) + (p.2 : ℂ) * I) - ((1 / 16 : ℂ) + (p.1 : ℂ) * I))) :=
        (differentiable_mellinW hM1 hlam1).continuous.comp
          ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).sub
            (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))
      have hC0 : Continuous (fun p : ℝ × ℝ => C0fun ((1 / 8 : ℂ) + (p.2 : ℂ) * I)) := by
        have hline : Continuous (fun τ : ℝ => (1 / 8 : ℂ) + (τ : ℂ) * I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hc1 : Continuous (fun τ : ℝ => riemannZeta (1 + ((1 / 8 : ℂ) + (τ : ℂ) * I))) := by
          rw [continuous_iff_continuousAt]; intro τ
          have hne : 1 + ((1 / 8 : ℂ) + (τ : ℂ) * I) ≠ 1 := by
            intro h; have := congrArg Complex.re h; simp at this
          exact ContinuousAt.comp (f := fun τ : ℝ => 1 + ((1 / 8 : ℂ) + (τ : ℂ) * I))
            (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
            (continuous_const.add hline).continuousAt
        have hc2 : Continuous (fun τ : ℝ => riemannZeta (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I))) := by
          rw [continuous_iff_continuousAt]; intro τ
          have hne : 1 - ((1 / 8 : ℂ) + (τ : ℂ) * I) ≠ 1 := by
            intro h; have := congrArg Complex.re h; simp at this
          exact ContinuousAt.comp (f := fun τ : ℝ => 1 - ((1 / 8 : ℂ) + (τ : ℂ) * I))
            (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
            (continuous_const.sub hline).continuousAt
        have hc3 : Continuous (fun τ : ℝ => A0fun ((1 / 8 : ℂ) + (τ : ℂ) * I)) :=
          differentiableOn_A0fun.continuousOn.comp_continuous hline (fun τ => by simp)
        exact ((hc1.mul hc2).mul hc3).comp continuous_snd
      have hG : Continuous (fun p : ℝ × ℝ => Gfun h sgn (1 - ((1 / 8 : ℂ) + (p.2 : ℂ) * I))) :=
        (continuous_Gfun_one_sub_line hsgn).comp continuous_snd
      exact ((hm1.mul hm2).mul hC0).mul hG
    set B : ℝ := 4 * C_M ^ 2 * C_C0 * C_G
    have hdom_shift : Integrable (fun p : ℝ × ℝ => B * ((1 + p.1 ^ 2)⁻¹ * (1 + (p.2 - p.1) ^ 2)⁻¹))
        (volume.prod volume) := by
      have hbase : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + (p.2 - p.1) ^ 2)⁻¹)
          (volume.prod volume) := by
        have hc : Continuous (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + (p.2 - p.1) ^ 2)⁻¹) :=
          (((continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ)).add (continuous_fst.pow 2)).inv₀
            (fun p => ne_of_gt (by positivity : (0 : ℝ) < 1 + p.1 ^ 2))).mul
            (((continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ)).add ((continuous_snd.sub continuous_fst).pow 2)).inv₀
              (fun p => ne_of_gt (by positivity : (0 : ℝ) < 1 + (p.2 - p.1) ^ 2)))
        rw [MeasureTheory.integrable_prod_iff hc.aestronglyMeasurable]
        refine ⟨Filter.Eventually.of_forall fun τ₁ =>
            (integrable_inv_one_add_sq.comp_sub_right τ₁).const_mul _, ?_⟩
        have heq : (fun τ₁ : ℝ => ∫ τ : ℝ, ‖(1 + τ₁ ^ 2)⁻¹ * (1 + (τ - τ₁) ^ 2)⁻¹‖) =
            fun τ₁ : ℝ => (1 + τ₁ ^ 2)⁻¹ * (∫ u : ℝ, (1 + u ^ 2)⁻¹) := by
          ext τ₁
          have h1 : (fun τ : ℝ => ‖(1 + τ₁ ^ 2)⁻¹ * (1 + (τ - τ₁) ^ 2)⁻¹‖) =
              fun τ => (1 + τ₁ ^ 2)⁻¹ * (1 + (τ - τ₁) ^ 2)⁻¹ := by
            ext τ; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rw [h1, integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => (1 + u ^ 2)⁻¹) τ₁]
        rw [heq]
        exact integrable_inv_one_add_sq.mul_const _
      exact hbase.const_mul B
    refine hdom_shift.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    change ‖mellinW M lam ((1 / 16 : ℂ) + (p.1 : ℂ) * I) *
        mellinW M lam (((1 / 8 : ℂ) + (p.2 : ℂ) * I) - ((1 / 16 : ℂ) + (p.1 : ℂ) * I)) *
        C0fun ((1 / 8 : ℂ) + (p.2 : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (p.2 : ℂ) * I))‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul]
    have hm1 := hbdM ((1 / 16 : ℂ) + (p.1 : ℂ) * I) (by simp) (by simp)
    have hm2 := hbdM (((1 / 8 : ℂ) + (p.2 : ℂ) * I) - ((1 / 16 : ℂ) + (p.1 : ℂ) * I))
      (by simp; norm_num) (by simp; norm_num)
    have him1 : ((1 / 16 : ℂ) + (p.1 : ℂ) * I).im = p.1 := by simp
    have him2 : (((1 / 8 : ℂ) + (p.2 : ℂ) * I) - ((1 / 16 : ℂ) + (p.1 : ℂ) * I)).im = p.2 - p.1 := by simp
    rw [him1] at hm1; rw [him2] at hm2
    have hC0 := hbdC0 ((1 / 8 : ℂ) + (p.2 : ℂ) * I) (by simp)
    have him3 : ((1 / 8 : ℂ) + (p.2 : ℂ) * I).im = p.2 := by simp
    rw [him3] at hC0
    have hG := norm_Gfun_one_sub_le (h := h) hsgn (z := (1 / 8 : ℂ) + (p.2 : ℂ) * I) (by simp)
    have htri : 1 + |p.2| ≤ (1 + |p.1|) * (1 + |p.2 - p.1|) := by
      have h1 : |p.2| ≤ |p.1| + |p.2 - p.1| := by
        have := abs_add_le p.1 (p.2 - p.1); rwa [add_sub_cancel] at this
      nlinarith [abs_nonneg p.1, abs_nonneg (p.2 - p.1)]
    have hsq : (1 + |p.2|) ^ 2 ≤ (1 + |p.1|) ^ 2 * (1 + |p.2 - p.1|) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri 2
    have hpow4 (u : ℝ) : (1 + |u|) ^ 4 ≤ (1 + |u|) ^ M :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg u)) hM
    have hinv2 (u : ℝ) : (1 + |u|) ^ 2 / (1 + |u|) ^ M ≤ 2 * (1 + u ^ 2)⁻¹ := by
      have h1 : (1 + |u|) ^ 2 * (1 + u ^ 2) ≤ 2 * (1 + |u|) ^ M := by
        have h2 : 1 + u ^ 2 ≤ 2 * (1 + |u|) ^ 2 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
        calc (1 + |u|) ^ 2 * (1 + u ^ 2) ≤ (1 + |u|) ^ 2 * (2 * (1 + |u|) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * (1 + |u|) ^ 4 := by ring
          _ ≤ 2 * (1 + |u|) ^ M := by linarith [hpow4 u]
      rw [div_le_iff₀ (by positivity)]
      calc (1 + |u|) ^ 2 = (1 + |u|) ^ 2 * (1 + u ^ 2) * (1 + u ^ 2)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        _ ≤ (2 * (1 + |u|) ^ M) * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * (1 + u ^ 2)⁻¹ * (1 + |u|) ^ M := by ring
    have hprod1 : ‖mellinW M lam ((1 / 16 : ℂ) + (p.1 : ℂ) * I)‖ *
          ‖mellinW M lam (((1 / 8 : ℂ) + (p.2 : ℂ) * I) - ((1 / 16 : ℂ) + (p.1 : ℂ) * I))‖ *
          ‖C0fun ((1 / 8 : ℂ) + (p.2 : ℂ) * I)‖ * ‖Gfun h sgn (1 - ((1 / 8 : ℂ) + (p.2 : ℂ) * I))‖ ≤
        (C_M / (1 + |p.1|) ^ M) * (C_M / (1 + |p.2 - p.1|) ^ M) * (C_C0 * (1 + |p.2|) ^ 2) * C_G := by
      refine mul_le_mul (mul_le_mul (mul_le_mul hm1 hm2 (norm_nonneg _) (by positivity))
        hC0 (norm_nonneg _) (by positivity)) hG (norm_nonneg _) (by positivity)
    have hprod2 : (C_M / (1 + |p.1|) ^ M) * (C_M / (1 + |p.2 - p.1|) ^ M) * (C_C0 * (1 + |p.2|) ^ 2) * C_G ≤
        C_M ^ 2 * C_C0 * C_G * (((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2 - p.1|) ^ 2 / (1 + |p.2 - p.1|) ^ M)) := by
      have heq : (C_M / (1 + |p.1|) ^ M) * (C_M / (1 + |p.2 - p.1|) ^ M) * (C_C0 * (1 + |p.2|) ^ 2) * C_G =
          (C_M ^ 2 * C_C0 * C_G / ((1 + |p.1|) ^ M * (1 + |p.2 - p.1|) ^ M)) * (1 + |p.2|) ^ 2 := by ring
      have heq2 : C_M ^ 2 * C_C0 * C_G * (((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2 - p.1|) ^ 2 / (1 + |p.2 - p.1|) ^ M)) =
          (C_M ^ 2 * C_C0 * C_G / ((1 + |p.1|) ^ M * (1 + |p.2 - p.1|) ^ M)) * ((1 + |p.1|) ^ 2 * (1 + |p.2 - p.1|) ^ 2) := by ring
      rw [heq, heq2]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hprod3 : ((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2 - p.1|) ^ 2 / (1 + |p.2 - p.1|) ^ M) ≤
        (2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + (p.2 - p.1) ^ 2)⁻¹) :=
      mul_le_mul (hinv2 p.1) (hinv2 (p.2 - p.1)) (by positivity) (by positivity)
    calc ‖mellinW M lam ((1 / 16 : ℂ) + (p.1 : ℂ) * I)‖ *
          ‖mellinW M lam (((1 / 8 : ℂ) + (p.2 : ℂ) * I) - ((1 / 16 : ℂ) + (p.1 : ℂ) * I))‖ *
          ‖C0fun ((1 / 8 : ℂ) + (p.2 : ℂ) * I)‖ * ‖Gfun h sgn (1 - ((1 / 8 : ℂ) + (p.2 : ℂ) * I))‖
        ≤ C_M ^ 2 * C_C0 * C_G * (((1 + |p.1|) ^ 2 / (1 + |p.1|) ^ M) * ((1 + |p.2 - p.1|) ^ 2 / (1 + |p.2 - p.1|) ^ M)) :=
          hprod1.trans hprod2
      _ ≤ C_M ^ 2 * C_C0 * C_G * ((2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + (p.2 - p.1) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left hprod3 (by positivity)
      _ = B * ((1 + p.1 ^ 2)⁻¹ * (1 + (p.2 - p.1) ^ 2)⁻¹) := by dsimp only [B]; ring
  rw [MeasureTheory.integral_integral_swap hFub]
  -- Step 3: Apply `mellinW_convolution` and `singular_vertical_integral_eq`!
  have hconv : (1 / (2 * (Real.pi : ℂ)) ^ 2) * ((T : ℂ) * ∫ τ : ℝ, ∫ τ₁ : ℝ,
        mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam (((1 / 8 : ℂ) + (τ : ℂ) * I) - ((1 / 16 : ℂ) + (τ₁ : ℂ) * I)) *
          C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I))) =
      (T : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ∫ τ : ℝ,
        mellinW (2 * M) lam ((1 / 8 : ℂ) + (τ : ℂ) * I) *
          C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I))) := by
    have hsplit : (1 / (2 * (Real.pi : ℂ)) ^ 2) * ((T : ℂ) * ∫ τ : ℝ, ∫ τ₁ : ℝ,
          mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
            mellinW M lam (((1 / 8 : ℂ) + (τ : ℂ) * I) - ((1 / 16 : ℂ) + (τ₁ : ℂ) * I)) *
            C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I))) =
        (T : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ((1 / (2 * (Real.pi : ℂ))) * ∫ τ : ℝ, ∫ τ₁ : ℝ,
          mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
            mellinW M lam (((1 / 8 : ℂ) + (τ : ℂ) * I) - ((1 / 16 : ℂ) + (τ₁ : ℂ) * I)) *
            C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I)))) := by ring
    rw [hsplit]
    congr 2
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only
    have hpull : (fun τ₁ : ℝ => mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam (((1 / 8 : ℂ) + (τ : ℂ) * I) - ((1 / 16 : ℂ) + (τ₁ : ℂ) * I)) *
          C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I))) =
        fun τ₁ : ℝ => (mellinW M lam ((1 / 16 : ℂ) + (τ₁ : ℂ) * I) *
          mellinW M lam (((1 / 8 : ℂ) + (τ : ℂ) * I) - ((1 / 16 : ℂ) + (τ₁ : ℂ) * I))) *
          (C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I))) := by
      ext τ₁; ring
    rw [hpull, integral_mul_const, ← mul_assoc]
    have hmc := mellinW_convolution hM2 hlam1 (1 / 16) ((1 / 8 : ℂ) + (τ : ℂ) * I)
    have h16 : ((1 / 16 : ℝ) : ℂ) = (1 / 16 : ℂ) := by push_cast; rfl
    simp only [h16] at hmc
    rw [hmc]; ring
  rw [hconv, singular_vertical_integral_eq hh hM3 hlam1 hlam2 hsgn]
  dsimp only [T]; push_cast; ring

end LeeRatiosPrimeCountEndpoint
