import Mathlib

open MeasureTheory intervalIntegral
open scoped BigOperators


namespace Conjectures.Goldbach

noncomputable section

/-- The Fourier phase `exp(2πikx)` used in the statement. -/
private def KcPhase (k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

/-- The Fourier phase with integer frequency. -/
private def KcPhaseZ (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))

/-- The smoothed von Mangoldt coefficient `Λ k · exp(-k/N)` (complex form). -/
private def KcCoef (N : ℝ) (k : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N)

/-- The smoothed von Mangoldt coefficient, as a real number. -/
private def KcRealCoeff (N : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt k : ℝ) * Real.exp (-(k : ℝ) / N)

/-- The smoothed Mangoldt exponential sum `F` of the statement. -/
private def KcFun (N : ℝ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, KcCoef N k * KcPhase k x

private lemma h01 : (0 : ℝ) < 1 := by norm_num

private lemma KcFun_goal (N : ℝ) :
    KcFun N = fun x : ℝ => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) :=
  rfl

private lemma KcCoef_eq (N : ℝ) (k : ℕ) : KcCoef N k = ((KcRealCoeff N k : ℝ) : ℂ) := by
  simp [KcCoef, KcRealCoeff, Complex.ofReal_mul]

private lemma KcRealCoeff_nonneg (N : ℝ) (k : ℕ) : 0 ≤ KcRealCoeff N k :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_nonneg _)

private lemma norm_KcCoef (N : ℝ) (k : ℕ) : ‖KcCoef N k‖ = KcRealCoeff N k := by
  rw [KcCoef_eq]
  exact (RCLike.norm_ofReal (K := ℂ) (KcRealCoeff N k)).trans (abs_of_nonneg (KcRealCoeff_nonneg N k))

private lemma KcPhase_eq (k : ℕ) (x : ℝ) :
    KcPhase k x = Complex.exp (((2 * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
  unfold KcPhase
  congr 1
  push_cast
  ring

private lemma norm_KcPhase (k : ℕ) (x : ℝ) : ‖KcPhase k x‖ = 1 := by
  rw [KcPhase_eq, Complex.norm_exp_ofReal_mul_I]

private lemma KcPhaseZ_eq (n : ℤ) (x : ℝ) :
    KcPhaseZ n x = Complex.exp (((2 * Real.pi * ((n : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
  unfold KcPhaseZ
  congr 1
  push_cast
  ring

private lemma norm_KcPhaseZ (n : ℤ) (x : ℝ) : ‖KcPhaseZ n x‖ = 1 := by
  rw [KcPhaseZ_eq, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_KcPhase (k : ℕ) : Continuous (KcPhase k) := by
  unfold KcPhase
  fun_prop

private lemma continuous_KcPhaseZ (n : ℤ) : Continuous (KcPhaseZ n) := by
  unfold KcPhaseZ
  fun_prop

/-- Summability of the smoothed coefficients. -/
private lemma summable_KcRealCoeff {N : ℝ} (hN : 0 < N) :
    Summable (fun k : ℕ => KcRealCoeff N k) := by
  have hr1 : ‖Real.exp (-(1 / N))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    rw [Real.exp_lt_one_iff]
    have : 0 < 1 / N := by positivity
    linarith
  have hgeom : Summable (fun k : ℕ => (k : ℝ) * Real.exp (-(1 / N)) ^ k) := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr1
    simpa using this
  refine Summable.of_nonneg_of_le (fun k => KcRealCoeff_nonneg N k) (fun k => ?_) hgeom
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [KcRealCoeff]
  · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hexp : Real.exp (-(k : ℝ) / N) = Real.exp (-(1 / N)) ^ k := by
      have h1 : -(k : ℝ) / N = (k : ℝ) * -(1 / N) := by
        field_simp
      rw [h1, Real.exp_nat_mul]
    have hlog : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ (k : ℝ) := by
      refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
      have h := Real.log_le_sub_one_of_pos hkpos
      linarith
    rw [KcRealCoeff, hexp]
    exact mul_le_mul_of_nonneg_right hlog (pow_nonneg (Real.exp_nonneg _) k)

private lemma summable_KcCoef {N : ℝ} (hN : 0 < N) : Summable (fun k : ℕ => KcCoef N k) := by
  refine Summable.of_norm_bounded (summable_KcRealCoeff (N := N) hN) (fun k => ?_)
  rw [norm_KcCoef]

/-- `F` is continuous. -/
private lemma continuous_KcFun {N : ℝ} (hN : 0 < N) : Continuous (KcFun N) :=
  continuous_tsum (u := fun k : ℕ => ‖KcCoef N k‖)
    (f := fun k x => KcCoef N k * KcPhase k x)
    (fun k => continuous_const.mul (continuous_KcPhase k)) (summable_KcCoef hN).norm
    (fun k x => by rw [norm_mul, norm_KcPhase, mul_one])

/-- The `L²` bound for `F` on `(0,1]`. -/
private lemma norm_KcFun_le {N : ℝ} (hN : 0 < N) (x : ℝ) :
    ‖KcFun N x‖ ≤ ∑' k : ℕ, ‖KcCoef N k‖ := by
  have hsum : Summable (fun k : ℕ => ‖KcCoef N k * KcPhase k x‖) := by
    simpa only [norm_mul, norm_KcPhase, mul_one] using (summable_KcCoef (N := N) hN).norm
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
  exact tsum_congr (fun k => by rw [norm_mul, norm_KcPhase, mul_one])

/-- The interval `(0,1]` is a finite measure space. -/
private instance instFiniteMeasureKc : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩

/-- Parseval: the `L²` norm of `F` on `[0,1]` is the sum of the squares of the Fourier
coefficients. -/
private lemma integral_norm_sq_KcFun {N : ℝ} (hN : 0 < N) :
    ∫ x in (0 : ℝ)..1, ‖KcFun N x‖ ^ 2
      = ∑' i : ℤ, ‖fourierCoeffOn (a := (0 : ℝ)) (b := 1) h01 (KcFun N) i‖ ^ 2 := by
  have hmem : MemLp (KcFun N) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    MemLp.of_bound (continuous_KcFun hN).aestronglyMeasurable _
      (Filter.Eventually.of_forall (fun x => norm_KcFun_le hN x))
  have h := (tsum_sq_fourierCoeffOn (f := KcFun N) (a := (0 : ℝ)) (b := 1) h01 hmem).symm
  simpa using h

/-- Integral of the phases over a period: orthogonality. -/
private lemma integral_KcPhaseZ (m : ℤ) :
    ∫ x in (0 : ℝ)..1, KcPhaseZ m x = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    have h : ∀ x : ℝ, KcPhaseZ 0 x = 1 := by
      intro x; unfold KcPhaseZ; simp
    simp only [h, ite_true]
    rw [intervalIntegral.integral_const]
    norm_num
  · rw [ite_eq_right (by simpa using hm)]
    have hc : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) ≠ 0 := by
      have hm' : ((m : ℤ) : ℂ) ≠ 0 := by
        simpa using hm
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hm'
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => KcPhaseZ m y / (2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ)))
          (KcPhaseZ m x) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => (2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ)) * (y : ℂ))
          (2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ)) x := by
        have h0 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        simpa using h0.const_mul (2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ))
      have h2 : HasDerivAt
          (fun y : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ)) * (y : ℂ)))
          (Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ)) * (x : ℂ)) *
            (2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ))) x :=
        (Complex.hasDerivAt_exp _).comp x h1
      have h3 := h2.div_const (2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ))
      rw [mul_div_cancel_right₀ _ hc] at h3
      exact h3
    have hint : IntervalIntegrable (KcPhaseZ m) volume (0 : ℝ) 1 :=
      (continuous_KcPhaseZ m).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : KcPhaseZ m 1 = 1 := by
      unfold KcPhaseZ
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ)
          = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by { push_cast; ring }]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have h0 : KcPhaseZ m 0 = 1 := by
      unfold KcPhaseZ; simp
    rw [h1, h0, sub_self]

/-- The product of two phases is a phase with the summed frequency. -/
private lemma phase_mul (k : ℕ) (i : ℤ) (x : ℝ) :
    KcPhaseZ (-i) x * KcPhase k x = KcPhaseZ ((k : ℤ) - i) x := by
  unfold KcPhaseZ KcPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The integrand of the `i`-th Fourier coefficient, unfolded into a series. -/
private lemma KcFun_mul_phase (N : ℝ) (i : ℤ) (x : ℝ) :
    KcPhaseZ (-i) x * KcFun N x
      = ∑' k : ℕ, KcCoef N k * (KcPhaseZ (-i) x * KcPhase k x) := by
  rw [KcFun, ← tsum_mul_left]
  exact tsum_congr (fun k => by ring)

/-- The `i`-th Fourier coefficient of `F` as a series. -/
private lemma fourierCoeffOn_KcFun {N : ℝ} (hN : 0 < N) (i : ℤ) :
    fourierCoeffOn (a := (0 : ℝ)) (b := 1) h01 (KcFun N) i
      = ∑' k : ℕ, KcCoef N k * (if ((k : ℤ) = i) then 1 else 0) := by
  have hstep1 : fourierCoeffOn (a := (0 : ℝ)) (b := 1) h01 (KcFun N) i
      = ∫ x in (0 : ℝ)..1, KcPhaseZ (-i) x * KcFun N x := by
    rw [fourierCoeffOn_eq_integral]
    have hsm : (1 / ((1 : ℝ) - 0)) = 1 := by norm_num
    rw [hsm, one_smul]
    apply intervalIntegral.integral_congr
    intro x _
    show (fourier (-i)) (x : AddCircle ((1 : ℝ) - 0)) • KcFun N x = KcPhaseZ (-i) x * KcFun N x
    rw [fourier_coe_apply, smul_eq_mul]
    have hT : ((1 : ℝ) - 0) = 1 := by norm_num
    rw [hT]
    simp only [Complex.ofReal_one, div_one]
    rfl
  rw [hstep1]
  rw [intervalIntegral.integral_of_le (le_of_lt h01)]
  have hint : ∀ k : ℕ,
      Integrable (fun x : ℝ => KcCoef N k * (KcPhaseZ (-i) x * KcPhase k x))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k
    refine Integrable.of_bound ?_ ‖KcCoef N k‖ (Filter.Eventually.of_forall (fun x => ?_))
    · exact (continuous_const.mul ((continuous_KcPhaseZ (-i)).mul (continuous_KcPhase k))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_KcPhaseZ, norm_KcPhase, mul_one, mul_one]
  have hGnorm : ∀ k : ℕ,
      (∫ x : ℝ, ‖KcCoef N k * (KcPhaseZ (-i) x * KcPhase k x)‖
        ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) = ‖KcCoef N k‖ := by
    intro k
    have h1 : (fun x : ℝ => ‖KcCoef N k * (KcPhaseZ (-i) x * KcPhase k x)‖)
        = (fun _ => ‖KcCoef N k‖) := by
      funext x
      rw [norm_mul, norm_mul, norm_KcPhaseZ, norm_KcPhase, mul_one, mul_one]
    rw [h1, ← intervalIntegral.integral_of_le (le_of_lt h01), intervalIntegral.integral_const]
    norm_num
  have hsumm : Summable (fun k : ℕ => ∫ x : ℝ,
      ‖KcCoef N k * (KcPhaseZ (-i) x * KcPhase k x)‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    simpa only [hGnorm] using (summable_KcCoef (N := N) hN).norm
  have hmain := hasSum_integral_of_summable_integral_norm hint hsumm
  have hval : ∀ k : ℕ,
      (∫ x : ℝ, KcCoef N k * (KcPhaseZ (-i) x * KcPhase k x)
        ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
        = KcCoef N k * (if ((k : ℤ) = i) then 1 else 0) := by
    intro k
    have h1 : (fun x : ℝ => KcCoef N k * (KcPhaseZ (-i) x * KcPhase k x))
        = (fun x => KcCoef N k * KcPhaseZ ((k : ℤ) - i) x) := by
      funext x; rw [phase_mul]
    rw [h1, MeasureTheory.integral_const_mul]
    congr 1
    rw [show (∫ x : ℝ, KcPhaseZ ((k : ℤ) - i) x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
        = ∫ x in (0 : ℝ)..1, KcPhaseZ ((k : ℤ) - i) x from
      (intervalIntegral.integral_of_le (le_of_lt h01)).symm, integral_KcPhaseZ]
    simp only [sub_eq_zero]
  have hG : ∀ x : ℝ, KcPhaseZ (-i) x * KcFun N x
      = ∑' k : ℕ, KcCoef N k * (KcPhaseZ (-i) x * KcPhase k x) := KcFun_mul_phase N i
  rw [show (∫ x : ℝ, KcPhaseZ (-i) x * KcFun N x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
      = ∫ x : ℝ, (∑' k : ℕ, KcCoef N k * (KcPhaseZ (-i) x * KcPhase k x))
          ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) from
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hG)]
  rw [← hmain.tsum_eq]
  exact tsum_congr hval

/-- The explicit value of the `i`-th Fourier coefficient of `F`. -/
private lemma fourierCoeffOn_KcFun_val {N : ℝ} (hN : 0 < N) (i : ℤ) :
    fourierCoeffOn (a := (0 : ℝ)) (b := 1) h01 (KcFun N) i
      = if 0 ≤ i then KcCoef N i.toNat else 0 := by
  rw [fourierCoeffOn_KcFun hN i]
  by_cases hi : 0 ≤ i
  · rw [ite_eq_left hi]
    have hterm : ∀ k : ℕ, KcCoef N k * (if ((k : ℤ) = i) then 1 else 0)
        = if k = i.toNat then KcCoef N i.toNat else 0 := by
      intro k
      by_cases hk : k = i.toNat
      · subst hk
        rw [ite_eq_left (Int.toNat_of_nonneg hi), mul_one, ite_eq_left rfl]
      · have hki : ¬ ((k : ℤ) = i) := by
          intro h
          apply hk
          have h2 : ((k : ℤ)) = ((i.toNat : ℕ) : ℤ) := by
            rw [Int.toNat_of_nonneg hi]; exact h
          exact_mod_cast h2
        rw [ite_eq_right hki, mul_zero, ite_eq_right hk]
    rw [tsum_congr hterm, tsum_ite_eq]
  · rw [ite_eq_right hi]
    have hzero : ∀ k : ℕ, KcCoef N k * (if ((k : ℤ) = i) then 1 else 0) = 0 := by
      intro k
      have hki : ¬ ((k : ℤ) = i) := by
        intro h
        have h0 : (0 : ℤ) ≤ i := by rw [← h]; exact Int.natCast_nonneg k
        omega
      rw [ite_eq_right hki, mul_zero]
    rw [tsum_congr hzero, tsum_zero]

/-- Parseval rewritten as a sum over `ℕ`: the Parseval sum of `F` is the series in the
statement. -/
private lemma tsum_sq_fourierCoeffOn_KcFun {N : ℝ} (hN : 0 < N) :
    ∑' i : ℤ, ‖fourierCoeffOn (a := (0 : ℝ)) (b := 1) h01 (KcFun N) i‖ ^ 2
      = ∑' k : ℕ, KcRealCoeff N k ^ 2 := by
  set g : ℤ → ℝ := fun i => ‖fourierCoeffOn (a := (0 : ℝ)) (b := 1) h01 (KcFun N) i‖ ^ 2 with hg
  have hsupp : Function.support g ⊆ Set.range ((↑) : ℕ → ℤ) := by
    intro i hi
    rw [Function.mem_support] at hi
    have hge : 0 ≤ i := by
      by_contra h
      apply hi
      show ‖fourierCoeffOn (a := (0 : ℝ)) (b := 1) h01 (KcFun N) i‖ ^ 2 = 0
      rw [fourierCoeffOn_KcFun_val hN i, ite_eq_right h]
      simp
    exact ⟨i.toNat, Int.toNat_of_nonneg hge⟩
  have h1 : ∑' i : ℤ, g i = ∑' i : ↥(Set.range ((↑) : ℕ → ℤ)), g ↑i :=
    (tsum_subtype_eq_of_support_subset hsupp).symm
  have h2 : ∑' i : ↥(Set.range ((↑) : ℕ → ℤ)), g ↑i = ∑' k : ℕ, g ↑k := by
    rw [← Equiv.tsum_eq (Equiv.ofInjective (fun k : ℕ => ((k : ℤ))) Nat.cast_injective)
      (fun i : ↥(Set.range ((↑) : ℕ → ℤ)) => g ↑i)]
    exact tsum_congr (fun k => rfl)
  have h3 : ∀ k : ℕ, g (k : ℤ) = KcRealCoeff N k ^ 2 := by
    intro k
    have hk : (0 : ℤ) ≤ ((k : ℤ)) := Int.natCast_nonneg k
    show ‖fourierCoeffOn (a := (0 : ℝ)) (b := 1) h01 (KcFun N) ((k : ℤ))‖ ^ 2 = KcRealCoeff N k ^ 2
    rw [fourierCoeffOn_KcFun_val hN ((k : ℤ)), ite_eq_left hk, Int.toNat_natCast, norm_KcCoef]
  rw [h1, h2]
  exact tsum_congr h3

/-- The square of the smoothed coefficient in the form of the statement. -/
private lemma KcRealCoeff_sq (N : ℝ) (k : ℕ) :
    KcRealCoeff N k ^ 2
      = (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N) := by
  unfold KcRealCoeff
  rw [mul_pow]
  congr 1
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-! ### Part 2: the Chebyshev-type bound -/

/-- The dyadic-type block index `⌊k/N⌋` of `k`. -/
private def Jf (N : ℝ) (k : ℕ) : ℕ := ⌊(k : ℝ) / N⌋₊

/-- The summand of the estimate. -/
private def KcA (N : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N)

private lemma KcA_nonneg (N : ℝ) (k : ℕ) : 0 ≤ KcA N k :=
  mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)

private lemma Jf_le {N : ℝ} (hN : 0 < N) (k : ℕ) : (Jf N k : ℝ) ≤ (k : ℝ) / N :=
  Nat.floor_le (by positivity)

private lemma Jf_lt (N : ℝ) (k : ℕ) : (k : ℝ) / N < (Jf N k : ℝ) + 1 :=
  Nat.lt_floor_add_one _

/-- Summability of the summand (crude geometric comparison). -/
private lemma summable_KcA {N : ℝ} (hN : 0 < N) : Summable (fun k : ℕ => KcA N k) := by
  have hr1 : ‖Real.exp (-(2 / N))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    have : 0 < 2 / N := by positivity
    linarith
  have hgeom : Summable (fun k : ℕ => (k : ℝ) ^ 2 * Real.exp (-(2 / N)) ^ k) := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hr1
    simpa using this
  refine Summable.of_nonneg_of_le (fun k => KcA_nonneg N k) (fun k => ?_) hgeom
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [KcA]
  · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hexp : Real.exp (-(2 * (k : ℝ)) / N) = Real.exp (-(2 / N)) ^ k := by
      have h1 : -(2 * (k : ℝ)) / N = (k : ℝ) * -(2 / N) := by
        field_simp
      rw [h1, Real.exp_nat_mul]
    have hlog : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ (k : ℝ) := by
      refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
      have h := Real.log_le_sub_one_of_pos hkpos
      linarith
    have hsq : (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := k), hlog]
    rw [KcA, hexp]
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg (Real.exp_nonneg _) k)

/-- The pointwise block estimate. -/
private lemma KcA_le_block {N : ℝ} (hN : 3 ≤ N) (j k : ℕ) (hjk : Jf N k = j) :
    KcA N k
      ≤ Real.exp (-(2 * (j : ℝ))) * Real.log (((j : ℝ) + 1) * N)
        * (ArithmeticFunction.vonMangoldt k : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hprod1 : (1 : ℝ) ≤ ((j : ℝ) + 1) * N := by nlinarith
  have hkle : (k : ℝ) ≤ ((j : ℝ) + 1) * N := by
    have h := Jf_lt N k
    rw [hjk] at h
    have hkN : ((k : ℝ) / N) * N = (k : ℝ) := by field_simp
    have hmul := mul_lt_mul_of_pos_right h hNpos
    rw [hkN] at hmul
    exact le_of_lt hmul
  have hlog : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ Real.log (((j : ℝ) + 1) * N) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have hΛ0 : (ArithmeticFunction.vonMangoldt 0 : ℝ) = 0 := by
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right (not_isPrimePow_zero (R := ℕ))]
      rw [hΛ0]
      exact Real.log_nonneg hprod1
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h1 : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ Real.log (k : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have h2 : Real.log (k : ℝ) ≤ Real.log (((j : ℝ) + 1) * N) := Real.log_le_log hkpos hkle
      linarith
  have hexp : Real.exp (-(2 * (k : ℝ)) / N) ≤ Real.exp (-(2 * (j : ℝ))) := by
    rw [Real.exp_le_exp]
    have h1 : (j : ℝ) ≤ (k : ℝ) / N := by
      rw [← hjk]
      exact Jf_le hNpos k
    have h3 : -(2 * (k : ℝ)) / N = -2 * ((k : ℝ) / N) := by
      field_simp
    linarith
  have hsq : (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2
      ≤ (ArithmeticFunction.vonMangoldt k : ℝ) * Real.log (((j : ℝ) + 1) * N) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hlog ArithmeticFunction.vonMangoldt_nonneg
  have hB : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt k : ℝ) * Real.log (((j : ℝ) + 1) * N) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg hprod1)
  calc KcA N k
      = (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N) := rfl
    _ ≤ ((ArithmeticFunction.vonMangoldt k : ℝ) * Real.log (((j : ℝ) + 1) * N))
          * Real.exp (-(2 * (j : ℝ))) := mul_le_mul hsq hexp (Real.exp_nonneg _) hB
    _ = Real.exp (-(2 * (j : ℝ))) * Real.log (((j : ℝ) + 1) * N)
          * (ArithmeticFunction.vonMangoldt k : ℝ) := by ring

/-- The sum over one block, bounded via Chebyshev's estimate. -/
private lemma KcA_block_sum {N : ℝ} (hN : 3 ≤ N) (j K : ℕ) :
    (∑ k ∈ (Finset.range K).filter (fun k => Jf N k = j), KcA N k)
      ≤ Real.exp (-(2 * (j : ℝ))) * Real.log (((j : ℝ) + 1) * N)
        * (2 * (Real.log 4 + 4) * ((j : ℝ) + 1) * N) := by
  have hNpos : 0 < N := by linarith
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hprod1 : (1 : ℝ) ≤ ((j : ℝ) + 1) * N := by nlinarith
  have hpw : ∀ k ∈ (Finset.range K).filter (fun k => Jf N k = j), KcA N k
      ≤ Real.exp (-(2 * (j : ℝ))) * Real.log (((j : ℝ) + 1) * N)
        * (ArithmeticFunction.vonMangoldt k : ℝ) := by
    intro k hk
    exact KcA_le_block hN j k (Finset.mem_filter.mp hk).2
  have hfac : (∑ k ∈ (Finset.range K).filter (fun k => Jf N k = j),
      Real.exp (-(2 * (j : ℝ))) * Real.log (((j : ℝ) + 1) * N)
        * (ArithmeticFunction.vonMangoldt k : ℝ))
      = Real.exp (-(2 * (j : ℝ))) * Real.log (((j : ℝ) + 1) * N)
        * (∑ k ∈ (Finset.range K).filter (fun k => Jf N k = j),
            (ArithmeticFunction.vonMangoldt k : ℝ)) := by
    rw [Finset.mul_sum]
  have hstep1 := Finset.sum_le_sum hpw
  rw [hfac] at hstep1
  have hsub : (Finset.range K).filter (fun k => Jf N k = j)
      ⊆ Finset.range (⌊((j : ℝ) + 1) * N⌋₊ + 1) := by
    intro k hk
    rw [Finset.mem_range]
    have hkj : Jf N k = j := (Finset.mem_filter.mp hk).2
    have h := Jf_lt N k
    rw [hkj] at h
    have hkN : ((k : ℝ) / N) * N = (k : ℝ) := by field_simp
    have hmul := mul_lt_mul_of_pos_right h hNpos
    rw [hkN] at hmul
    have hle : k ≤ ⌊((j : ℝ) + 1) * N⌋₊ := Nat.le_floor (le_of_lt hmul)
    omega
  have hmono : Monotone (fun s : Finset ℕ => ∑ k ∈ s, (ArithmeticFunction.vonMangoldt k : ℝ)) :=
    Finset.sum_mono_set_of_nonneg (fun k => ArithmeticFunction.vonMangoldt_nonneg)
  have hstep2 : (∑ k ∈ (Finset.range K).filter (fun k => Jf N k = j),
        (ArithmeticFunction.vonMangoldt k : ℝ))
      ≤ ∑ k ∈ Finset.range (⌊((j : ℝ) + 1) * N⌋₊ + 1),
          (ArithmeticFunction.vonMangoldt k : ℝ) := hmono hsub
  have hcheb : (∑ k ∈ Finset.range (⌊((j : ℝ) + 1) * N⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt k : ℝ))
      ≤ 2 * (Real.log 4 + 4) * ((j : ℝ) + 1) * N := by
    have h := Chebyshev.sum_range_vonMangoldt_le (⌊((j : ℝ) + 1) * N⌋₊ + 1)
    have hcast : ((⌊((j : ℝ) + 1) * N⌋₊ + 1 : ℕ) : ℝ)
        = (⌊((j : ℝ) + 1) * N⌋₊ : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h
    have hfloor : (⌊((j : ℝ) + 1) * N⌋₊ : ℝ) + 1 ≤ 2 * (((j : ℝ) + 1) * N) := by
      have h1 : (⌊((j : ℝ) + 1) * N⌋₊ : ℝ) ≤ ((j : ℝ) + 1) * N := Nat.floor_le (by positivity)
      linarith
    have hpos : (0 : ℝ) ≤ Real.log 4 + 4 := by positivity
    calc (∑ k ∈ Finset.range (⌊((j : ℝ) + 1) * N⌋₊ + 1),
          (ArithmeticFunction.vonMangoldt k : ℝ))
        ≤ (Real.log 4 + 4) * ((⌊((j : ℝ) + 1) * N⌋₊ : ℝ) + 1) := h
      _ ≤ (Real.log 4 + 4) * (2 * (((j : ℝ) + 1) * N)) :=
          mul_le_mul_of_nonneg_left hfloor hpos
      _ = 2 * (Real.log 4 + 4) * ((j : ℝ) + 1) * N := by ring
  have hE : (0 : ℝ) ≤ Real.exp (-(2 * (j : ℝ))) := Real.exp_nonneg _
  have hL : (0 : ℝ) ≤ Real.log (((j : ℝ) + 1) * N) := Real.log_nonneg hprod1
  calc (∑ k ∈ (Finset.range K).filter (fun k => Jf N k = j), KcA N k)
      ≤ Real.exp (-(2 * (j : ℝ))) * Real.log (((j : ℝ) + 1) * N)
          * (∑ k ∈ (Finset.range K).filter (fun k => Jf N k = j),
              (ArithmeticFunction.vonMangoldt k : ℝ)) := hstep1
    _ ≤ Real.exp (-(2 * (j : ℝ))) * Real.log (((j : ℝ) + 1) * N)
          * (2 * (Real.log 4 + 4) * ((j : ℝ) + 1) * N) :=
        mul_le_mul_of_nonneg_left (le_trans hstep2 hcheb) (mul_nonneg hE hL)

/-- Nonnegativity of the geometric majorant. -/
private lemma KcT_nonneg (j : ℕ) : 0 ≤ Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2 :=
  mul_nonneg (Real.exp_nonneg _) (by positivity)

/-- Summability of the geometric majorant. -/
private lemma summable_KcT :
    Summable (fun j : ℕ => Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2) := by
  have hr1 : ‖Real.exp (-2)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    norm_num
  have hexp : ∀ j : ℕ, Real.exp (-(2 * (j : ℝ))) = Real.exp (-2) ^ j := by
    intro j
    have h1 : -(2 * (j : ℝ)) = (j : ℝ) * (-2) := by ring
    rw [h1, Real.exp_nat_mul]
  have h1 : Summable (fun j : ℕ => (j : ℝ) ^ 2 * Real.exp (-2) ^ j) := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hr1
    simpa using this
  have h2 : Summable (fun j : ℕ => Real.exp (-2) ^ j) := summable_geometric_of_norm_lt_one hr1
  have hcomp : Summable (fun j : ℕ =>
      4 * ((j : ℝ) ^ 2 * Real.exp (-2) ^ j) + 4 * Real.exp (-2) ^ j) :=
    (h1.mul_left 4).add (h2.mul_left 4)
  have hshape : (fun j : ℕ => Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2)
      = (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * Real.exp (-2) ^ j) := by
    funext j
    rw [hexp j]
    ring
  rw [hshape]
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hcomp
  have hr : (0 : ℝ) ≤ Real.exp (-2) ^ j := pow_nonneg (Real.exp_nonneg _) j
  have hsq : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 + 4 := by
    nlinarith [sq_nonneg (3 * (j : ℝ) - 1)]
  calc ((j : ℝ) + 1) ^ 2 * Real.exp (-2) ^ j
      ≤ (4 * (j : ℝ) ^ 2 + 4) * Real.exp (-2) ^ j := mul_le_mul_of_nonneg_right hsq hr
    _ = 4 * ((j : ℝ) ^ 2 * Real.exp (-2) ^ j) + 4 * Real.exp (-2) ^ j := by ring

/-- Bound for the truncated sums. -/
private lemma KcA_partial_sum_le {N : ℝ} (hN : 3 ≤ N) (K : ℕ) :
    (∑ k ∈ Finset.range K, KcA N k)
      ≤ 4 * (Real.log 4 + 4) * N * Real.log (3 * N)
        * (∑' j : ℕ, Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2) := by
  have hNpos : 0 < N := by linarith
  have hl3N : 1 ≤ Real.log (3 * N) := by
    have h1 : Real.exp 1 ≤ 3 * N := by
      have h := Real.exp_one_lt_three
      nlinarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hmap : ∀ k ∈ Finset.range K, Jf N k ∈ Finset.range K := by
    intro k hk
    rw [Finset.mem_range] at *
    have h1 : Jf N k ≤ k := by
      have h2 : ((Jf N k : ℕ) : ℝ) ≤ (k : ℝ) := by
        refine le_trans (Jf_le hNpos k) ?_
        rw [div_le_iff₀ hNpos]
        nlinarith
      exact_mod_cast h2
    omega
  have hblock : ∀ j ∈ Finset.range K,
      (∑ k ∈ (Finset.range K).filter (fun k => Jf N k = j), KcA N k)
        ≤ 4 * (Real.log 4 + 4) * N * Real.log (3 * N)
          * (Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2) := by
    intro j _
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have h : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hprod1 : (1 : ℝ) ≤ ((j : ℝ) + 1) * N := by nlinarith
    have hlogbound : Real.log (((j : ℝ) + 1) * N) ≤ 2 * ((j : ℝ) + 1) * Real.log (3 * N) := by
      have h1 : Real.log (((j : ℝ) + 1) * N) = Real.log ((j : ℝ) + 1) + Real.log N :=
        Real.log_mul (by positivity) (by linarith)
      have h2 : Real.log ((j : ℝ) + 1) ≤ (j : ℝ) + 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (j : ℝ) + 1 by positivity)
        linarith
      have h3 : Real.log N ≤ Real.log (3 * N) := Real.log_le_log hNpos (by linarith)
      have hl3Nnn : (0 : ℝ) ≤ Real.log (3 * N) := by linarith
      have h4 : ((j : ℝ) + 1) ≤ ((j : ℝ) + 1) * Real.log (3 * N) := by
        nth_rewrite 1 [← mul_one ((j : ℝ) + 1)]
        exact mul_le_mul_of_nonneg_left hl3N (by positivity)
      have h5 : Real.log (3 * N) ≤ ((j : ℝ) + 1) * Real.log (3 * N) := by
        nth_rewrite 1 [← one_mul (Real.log (3 * N))]
        exact mul_le_mul_of_nonneg_right hj1 hl3Nnn
      calc Real.log (((j : ℝ) + 1) * N) = Real.log ((j : ℝ) + 1) + Real.log N := h1
        _ ≤ ((j : ℝ) + 1) + Real.log (3 * N) := by linarith
        _ ≤ ((j : ℝ) + 1) * Real.log (3 * N) + ((j : ℝ) + 1) * Real.log (3 * N) := by
            linarith
        _ = 2 * ((j : ℝ) + 1) * Real.log (3 * N) := by ring
    have hE : (0 : ℝ) ≤ Real.exp (-(2 * (j : ℝ))) := Real.exp_nonneg _
    have hlogN : (0 : ℝ) ≤ Real.log (((j : ℝ) + 1) * N) := Real.log_nonneg hprod1
    have hR : (0 : ℝ) ≤ 2 * (Real.log 4 + 4) * ((j : ℝ) + 1) * N := by
      have : (0 : ℝ) ≤ Real.log 4 + 4 := by positivity
      positivity
    refine (KcA_block_sum hN j K).trans ?_
    calc Real.exp (-(2 * (j : ℝ))) * Real.log (((j : ℝ) + 1) * N)
          * (2 * (Real.log 4 + 4) * ((j : ℝ) + 1) * N)
        ≤ Real.exp (-(2 * (j : ℝ))) * (2 * ((j : ℝ) + 1) * Real.log (3 * N))
            * (2 * (Real.log 4 + 4) * ((j : ℝ) + 1) * N) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogbound hE) hR
      _ = 4 * (Real.log 4 + 4) * N * Real.log (3 * N)
            * (Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2) := by ring
  calc (∑ k ∈ Finset.range K, KcA N k)
      = ∑ j ∈ Finset.range K,
          ∑ k ∈ (Finset.range K).filter (fun k => Jf N k = j), KcA N k :=
        (Finset.sum_fiberwise_of_maps_to hmap (fun k => KcA N k)).symm
    _ ≤ ∑ j ∈ Finset.range K, 4 * (Real.log 4 + 4) * N * Real.log (3 * N)
          * (Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2) := Finset.sum_le_sum hblock
    _ = 4 * (Real.log 4 + 4) * N * Real.log (3 * N)
          * (∑ j ∈ Finset.range K, Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * (Real.log 4 + 4) * N * Real.log (3 * N)
          * (∑' j : ℕ, Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2) := by
        have hle : (∑ j ∈ Finset.range K, Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2)
            ≤ ∑' j : ℕ, Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2 :=
          Summable.sum_le_tsum (Finset.range K) (fun i _ => KcT_nonneg i) summable_KcT
        have hc : (0 : ℝ) ≤ 4 * (Real.log 4 + 4) * N * Real.log (3 * N) := by
          have h1 : (0 : ℝ) ≤ Real.log (3 * N) := by linarith
          have h3 : (0 : ℝ) ≤ Real.log 4 + 4 := by positivity
          positivity
        exact mul_le_mul_of_nonneg_left hle hc

/-- The estimate for the full series. -/
private lemma KcA_tsum_le {N : ℝ} (hN : 3 ≤ N) :
    (∑' k : ℕ, KcA N k)
      ≤ (4 * (Real.log 4 + 4) * (∑' j : ℕ, Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2))
        * (N * Real.log (3 * N)) := by
  have hsum : Summable (fun k : ℕ => KcA N k) := summable_KcA (by linarith)
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall (fun K : ℕ => ?_))
  refine (KcA_partial_sum_le hN K).trans (le_of_eq ?_)
  ring

/-- **Main theorem.** The smoothed von Mangoldt exponential sum has `L²` norm on a period equal
to the explicitly given series, and that series is `O(N log N)`. -/
theorem KcDeviationSmoothedMangoldtL2 : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), 3 ≤ N → let F := fun x : ℝ => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)); (∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2) = (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N)) ∧ (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N)) ≤ C * N * Real.log (3 * N)
) := by
  classical
  set T : ℝ := ∑' j : ℕ, Real.exp (-(2 * (j : ℝ))) * ((j : ℝ) + 1) ^ 2 with hT
  have hTnn : 0 ≤ T := by
    rw [hT]
    exact tsum_nonneg KcT_nonneg
  have hlog4 : (0 : ℝ) ≤ Real.log 4 + 4 := by
    have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  refine ⟨4 * (Real.log 4 + 4) * T + 1, ?_, ?_⟩
  · nlinarith
  · intro N hN
    dsimp only
    constructor
    · have hparse : (∫ x in (0 : ℝ)..1, ‖KcFun N x‖ ^ 2)
          = ∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N) := by
        rw [integral_norm_sq_KcFun (N := N) (by linarith),
          tsum_sq_fourierCoeffOn_KcFun (N := N) (by linarith)]
        exact tsum_congr (fun k => KcRealCoeff_sq N k)
      exact hparse
    · have hb : (∑' k : ℕ, KcA N k)
          ≤ (4 * (Real.log 4 + 4) * T) * (N * Real.log (3 * N)) := by
        rw [hT]
        exact KcA_tsum_le hN
      have hNlog : (0 : ℝ) ≤ N * Real.log (3 * N) := by
        have h1 : (0 : ℝ) ≤ Real.log (3 * N) := by
          apply Real.log_nonneg
          linarith
        positivity
      calc (∑' k : ℕ, (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * Real.exp (-(2 * (k : ℝ)) / N))
          = ∑' k : ℕ, KcA N k := rfl
        _ ≤ (4 * (Real.log 4 + 4) * T) * (N * Real.log (3 * N)) := hb
        _ ≤ (4 * (Real.log 4 + 4) * T) * (N * Real.log (3 * N)) + (N * Real.log (3 * N)) :=
            le_add_of_nonneg_right hNlog
        _ = (4 * (Real.log 4 + 4) * T + 1) * N * Real.log (3 * N) := by ring

end

end Conjectures.Goldbach
