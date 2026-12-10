import Conjectures.Goldbach.KcDeviationFirstPrimeShort.MajorArcShifted
import Conjectures.Goldbach.KcDeviationProgressionThreshold.MomentAndThreshold

/-!
# Weighted Sobolev Grid Energy Bound and Shifted Cross-Term Estimates

Generalizes `sobolev_grid_energy_bound` from unweighted indicators `∑_{n ∈ B'} e(-nx)` to
arbitrary bounded-coefficient trigonometric polynomials `∑_{n ∈ B'} c_n e(-nx)` (`‖c_n‖ ≤ 1`),
and derives the shifted Cauchy-Schwarz bounds for `E(x+y)J(x)`, `J(x+y)E(x)`, and `E(x+y)E(x)`
against such polynomials.
-/

namespace KcFirstPrimeShort

open scoped BigOperators
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Parseval on `[0, 1 / k]` for a `1 / k`-periodic trigonometric polynomial `g(t) = ∑ n ∈ B, c n * e(-2π i (n - n0) t)`. -/
lemma trig_poly_parseval_period (B : Finset ℕ) (n0 k : ℕ) (hk : 1 ≤ k)
    (hge : ∀ n ∈ B, n0 ≤ n) (hdvd : ∀ n ∈ B, k ∣ (n - n0)) (c : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
      ‖∑ n ∈ B, c n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 =
    ((k : ℝ))⁻¹ * ∑ n ∈ B, ‖c n‖ ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- Prove complex identity and take real part
  have hterm_cont (n m : ℕ) : Continuous (fun t : ℝ =>
      (c n * starRingEnd ℂ (c m)) *
      Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact continuous_const.mul Complex.continuous_ofReal
  have horth (n m : ℕ) (hn : n ∈ B) (hm : m ∈ B) :
      ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
      if n = m then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 := by
    by_cases hnm : n = m
    · subst hnm
      simp [intervalIntegral.integral_const, smul_eq_mul]
    · rw [ite_eq_right hnm]
      set dZ : ℤ := ((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ)
      have hdZ_ne : dZ ≠ 0 := by
        intro h0
        have h1 : m - n0 = n - n0 := by omega
        have h2 := hge n hn
        have h3 := hge m hm
        exact hnm (by omega)
      obtain ⟨qn, hqn⟩ := hdvd n hn
      obtain ⟨qm, hqm⟩ := hdvd m hm
      have hdZ_div : dZ = ((qm : ℤ) - (qn : ℤ)) * (k : ℤ) := by
        dsimp only [dZ]
        rw [hqm, hqn]
        push_cast; ring
      set α : ℂ := 2 * Real.pi * Complex.I * (dZ : ℂ)
      have hα_ne : α ≠ 0 := by
        dsimp only [α]
        have h1 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        have h2 : (dZ : ℂ) ≠ 0 := by exact_mod_cast hdZ_ne
        exact mul_ne_zero (mul_ne_zero h1 Complex.I_ne_zero) h2
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / (k : ℝ)),
          HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α) (Complex.exp (α * (t : ℂ))) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
        have h2 : HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ))) (Complex.exp (α * (t : ℂ)) * α) t :=
          h1.cexp
        have h3 := h2.div_const α
        simpa [mul_div_cancel_right₀ _ hα_ne] using h3
      have hcont : Continuous (fun t : ℝ => Complex.exp (α * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable (μ := volume) 0 (1 / (k : ℝ)))
      change ∫ t in (0 : ℝ)..(1 / (k : ℝ)), Complex.exp (α * (t : ℂ)) = 0
      rw [hftc]
      have hexp1 : Complex.exp (α * ((1 / (k : ℝ) : ℝ) : ℂ)) = 1 := by
        have harg : α * ((1 / (k : ℝ) : ℝ) : ℂ) = (((qm : ℤ) - (qn : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [α]
          have hdZ_c : (dZ : ℂ) = (((qm : ℤ) - (qn : ℤ) : ℤ) : ℂ) * (k : ℂ) := by exact_mod_cast hdZ_div
          have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
          rw [hdZ_c]
          push_cast
          field_simp [hk_ne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
  have hnorm_expand (t : ℝ) :
      ((‖∑ n ∈ B, c n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ B, ∑ m ∈ B,
        (c n * starRingEnd ℂ (c m)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-2 * Real.pi * Complex.I * (((m - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) =
        2 * Real.pi * Complex.I * (((m - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ) := by
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    calc c n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (c m) * Complex.exp (2 * Real.pi * Complex.I * (((m - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)))
        = (c n * starRingEnd ℂ (c m)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) *
           Complex.exp (2 * Real.pi * Complex.I * (((m - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))) := by ring
      _ = (c n * starRingEnd ℂ (c m)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast; ring
  have hC_int :
      ((∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        ‖∑ n ∈ B, c n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ((((k : ℝ))⁻¹ * ∑ n ∈ B, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hnorm_expand]
    have hsum_int : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ),
        (∀ i ∈ s, Continuous (f i)) →
        ∫ t in (0 : ℝ)..(1 / (k : ℝ)), (∑ i ∈ s, f i t) =
        ∑ i ∈ s, ∫ t in (0 : ℝ)..(1 / (k : ℝ)), f i t := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        have h1 := (hf i (Finset.mem_insert_self i s)).intervalIntegrable (μ := volume) 0 (1 / (k : ℝ))
        have h2 : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume 0 (1 / (k : ℝ)) := by
          have hgen_c : ∀ (u : Finset ℕ), (∀ j ∈ u, Continuous (f j)) →
              Continuous (fun t => ∑ j ∈ u, f j t) := by
            intro u
            induction u using Finset.induction_on with
            | empty => intro _; simp [continuous_const]
            | @insert a t ha iht =>
              intro hu
              simp_rw [Finset.sum_insert ha]
              exact (hu a (Finset.mem_insert_self a t)).add
                (iht (fun j hj => hu j (Finset.mem_insert_of_mem hj)))
          exact (hgen_c s (fun j hj => hf j (Finset.mem_insert_of_mem hj))).intervalIntegrable (μ := volume) 0 (1 / (k : ℝ))
        rw [intervalIntegral.integral_add h1 h2, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    have hcont_inner (n : ℕ) : Continuous (fun t : ℝ => ∑ m ∈ B,
        (c n * starRingEnd ℂ (c m)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
      have hgen_c : ∀ (u : Finset ℕ), Continuous (fun t : ℝ => ∑ m ∈ u,
          (c n * starRingEnd ℂ (c m)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a t ha iht =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm_cont n a).add iht
      exact hgen_c B
    rw [hsum_int B _ (fun n _ => hcont_inner n)]
    have hinner_eq (n : ℕ) (hn : n ∈ B) :
        (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ∑ m ∈ B,
          (c n * starRingEnd ℂ (c m)) *
          Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
        ((1 / (k : ℝ) : ℝ) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsum_int B _ (fun m _ => hterm_cont n m)]
      have hterm_int (m : ℕ) (hm : m ∈ B) :
          (∫ t in (0 : ℝ)..(1 / (k : ℝ)),
            (c n * starRingEnd ℂ (c m)) *
            Complex.exp (2 * Real.pi * Complex.I * ((((m - n0 : ℕ) : ℤ) - ((n - n0 : ℕ) : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
          if n = m then ((1 / (k : ℝ) : ℝ) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := by
        rw [intervalIntegral.integral_const_mul, horth n m hn hm]
        split_ifs with hnm
        · subst hnm
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; ring
        · simp
      rw [Finset.sum_congr rfl hterm_int]
      simp [hn]
    rw [Finset.sum_congr rfl hinner_eq, ← Finset.mul_sum]
    push_cast
    simp_rw [← Complex.ofReal_pow]
    ring
  exact Complex.ofReal_injective hC_int

/-- Elementary Cauchy-Schwarz for nonnegative integrable functions on a measure space. -/
lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (g x) ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  have hB : 0 ≤ B := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  have hC : 0 ≤ C := MeasureTheory.integral_nonneg (fun x => mul_nonneg (hf0 x) (hg0 x))
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hpt : ∀ x, 0 ≤ t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2 := fun x => by
      have : t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2 = (t * f x - g x) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hge : 0 ≤ ∫ x, (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2) ∂μ :=
      MeasureTheory.integral_nonneg (μ := μ) hpt
    have h1 := MeasureTheory.integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2
    have h2 := MeasureTheory.integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    have h3 := MeasureTheory.integral_const_mul (μ := μ) (t ^ 2) (fun x => (f x) ^ 2)
    have h4 := MeasureTheory.integral_const_mul (μ := μ) (2 * t) (fun x => f x * g x)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    linarith
  by_cases hA0 : A = 0
  · -- If A = 0, then -2 t C + B ≥ 0 for all t, so C = 0
    have hC0 : C = 0 := by
      by_contra hne
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
      have h1 := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at h1
      have h2 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCpos.ne']
      linarith
    rw [hC0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hquad (C / A)
    have h2 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [h2] at h1
    have h3 : C ^ 2 / A ≤ B := by linarith
    have := (div_le_iff₀ hApos).mp h3
    linarith

/-- Elementary Cauchy-Schwarz for continuous nonnegative functions on an interval `[a, b]`. -/
private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact integral_mul_sq_le hf0 hg0
    ((hf.pow 2).integrableOn_Ioc) ((hg.pow 2).integrableOn_Ioc) ((hf.mul hg).integrableOn_Ioc)


/-- Pointwise upper bound on `‖circleDiscrepancy N x‖^2`. -/
private lemma circleDiscrepancy_norm_sq_bounded {N : ℝ} (hN : 3 ≤ N) :
    ∃ MD : ℝ, ∀ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 ≤ MD := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  let MF : ℝ := ∑' n : ℕ, ‖mangoldtWeight N n‖
  refine ⟨(MF + N) ^ 2, fun x => ?_⟩
  have hF : ‖positiveFrequencySeries (mangoldtWeight N) x‖ ≤ MF := by
    unfold positiveFrequencySeries
    have hs : Summable (fun n : ℕ => ‖mangoldtWeight N n * fourier (n : ℤ) x‖) := by
      simpa [norm_mul] using mangoldtWeight_summable hN1
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    refine hs.tsum_le_tsum (fun n => by simp [norm_mul]) (mangoldtWeight_summable hN1)
  have hJ : ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ≤ N := by
    have hQ0 : (0 : ℝ) ≤ (arcQ N : ℝ) := Nat.cast_nonneg _
    have hsmall := two_mul_arcQ_sq_lt hN
    by_cases hmem : ∃ i ∈ majorArcIndices (arcQ N), |arcCoordinate i x| ≤ arcWidth N (arcQ N) i.1
    · obtain ⟨i, hi, hm⟩ := hmem
      rw [arcModel_eq_of_mem (majorProfile N) hN0 hQ0 hsmall x hi hm]
      unfold majorProfile
      rw [norm_div, norm_div]
      have hμ := norm_moebius_le i.1
      have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1).1
      have hφ : (1 : ℝ) ≤ (i.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hi1
      have hφn : ‖(i.1.totient : ℂ)‖ = (i.1.totient : ℝ) := by simp
      have hden : N⁻¹ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖ := by
        have hre : (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I).re = N⁻¹ := by
          simp [Complex.mul_re]
        calc N⁻¹ = |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I).re| := by
              rw [hre, abs_of_pos (inv_pos.mpr hN0)]
          _ ≤ _ := Complex.abs_re_le_norm _
      rw [hφn]
      calc ‖((moebius i.1 : ℤ) : ℂ)‖ / (i.1.totient : ℝ) /
            ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖
          ≤ 1 / N⁻¹ := div_le_div₀ zero_le_one ((div_le_one (by linarith)).mpr (by linarith))
            (inv_pos.mpr hN0) hden
        _ = N := by simp
    · push Not at hmem
      rw [arcModel_eq_zero_of_not_mem (majorProfile N) x hmem, norm_zero]
      linarith
  have hsub : ‖circleDiscrepancy N x‖ ≤ MF + N := (norm_sub_le _ _).trans (by linarith)
  exact pow_le_pow_left₀ (norm_nonneg _) hsub 2

set_option maxHeartbeats 800000 in
/-- Step 6: Sobolev + TranslatedGrid bound on `∫ ‖D‖^2 * ‖TB‖^2`. -/
theorem sobolev_grid_energy_bound_weighted
    {N h C7 : ℝ} {B' : Finset ℕ} {n0 n1 k_step m' : ℕ} {coeff : ℕ → ℂ}
    (hN : 3 ≤ N) (hk_step_pos : 1 ≤ k_step) (hm'_ge2 : 2 ≤ m')
    (hh_def : h = ((n1 - n0 : ℕ) : ℝ)) (hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ))
    (hk_le_h : (k_step : ℝ) ≤ h) (hh_le_N : h ≤ N) (hC7 : 0 < C7)
    (hge_n0 : ∀ n ∈ B', n0 ≤ n) (hle_n1 : ∀ n ∈ B', n ≤ n1) (hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0))
    (hcoeff : ∀ n ∈ B', ‖coeff n‖ ≤ 1)
    (hlem7 : ∀ β : ℝ, ∑ j ∈ Finset.range k_step,
      ∫ t in -(1 / h)..(1 / h),
        ‖circleDiscrepancy N ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      C7 * N * Real.sqrt ((k_step : ℝ) / h) * (Real.log (3 * N)) ^ 2) :
    ∫ x : AddCircle (1 : ℝ),
      ‖circleDiscrepancy N x‖ ^ 2 * ‖∑ n ∈ B', coeff n * fourier (-(n : ℤ)) x‖ ^ 2 ∂haarAddCircle ≤
      20 * C7 * N * (Real.log (3 * N)) ^ 2 * Real.sqrt (m' : ℝ) * (B'.card : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hh_pos : 0 < h := lt_of_lt_of_le (by exact_mod_cast hk_step_pos) hk_le_h
  set L := Real.log (3 * N)
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', coeff n * fourier (-(n : ℤ)) x
  change ∫ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle ≤
    20 * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * (B'.card : ℝ)
  let g : ℝ → ℂ := fun t =>
    ∑ n ∈ B', coeff n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))
  let g' : ℝ → ℂ := fun t =>
    ∑ n ∈ B', (coeff n * (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ))) *
      Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))
  have hg_norm (t : ℝ) : ‖g t‖ = ‖TB (t : AddCircle (1 : ℝ))‖ := by
    have hfac : TB (t : AddCircle (1 : ℝ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (n0 : ℂ) * (t : ℂ)) * g t := by
      dsimp only [TB, g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [fourier_coe_apply, mul_left_comm, ← Complex.exp_add]
      congr 2
      have hge := hge_n0 n hn
      have hsub : (((n - n0 : ℕ) : ℝ) : ℂ) = (n : ℂ) - (n0 : ℂ) := by
        rw [Nat.cast_sub hge]; push_cast; rfl
      rw [hsub]
      push_cast; ring
    rw [hfac, norm_mul]
    have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (n0 : ℂ) * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-2 * Real.pi * Complex.I * (n0 : ℂ) * (t : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero]
    rw [hexp1, one_mul]
  have hg_per (t : ℝ) (j : ℕ) : g (t + (j : ℝ) / (k_step : ℝ)) = g t := by
    dsimp only [g]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨qn, hqn⟩ := hdvd_step n hn
    have harg : -2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * ((t + (j : ℝ) / (k_step : ℝ) : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ) +
        ((-(qn * j : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hk_ne : (k_step : ℂ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      have hqnC : (((n - n0 : ℕ) : ℝ) : ℂ) = (k_step : ℂ) * (qn : ℂ) := by exact_mod_cast hqn
      rw [hqnC]
      push_cast
      field_simp [hk_ne]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    dsimp only [g, g']
    have hgen_d : ∀ (u : Finset ℕ),
        HasDerivAt (fun x : ℝ => ∑ n ∈ u,
          coeff n * Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (x : ℂ)))
          (∑ n ∈ u, (coeff n * (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))) t := by
      intro u
      induction u using Finset.induction_on with
      | empty => simpa using hasDerivAt_const t (0 : ℂ)
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have h1 : HasDerivAt (fun x : ℝ =>
            (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ)) * (x : ℂ))
            (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
            (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ))
        have h2 := h1.cexp.const_mul (coeff a)
        have h3 : coeff a * (Complex.exp (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) *
            (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ))) =
            (coeff a * (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (((a - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) := by ring
        rw [h3] at h2
        exact h2.add ih
    exact hgen_d B'
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg_deriv t).continuousAt)
  have hg'_cont : Continuous g' := by
    dsimp only [g']
    have hgen_c : ∀ (u : Finset ℕ), Continuous (fun t : ℝ => ∑ n ∈ u,
        (coeff n * (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).add ih
    exact hgen_c B'
  -- Parseval on [0, 1 / k_step] for g and g'
  have hg_pars : ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2 ≤ (B'.card : ℝ) / (k_step : ℝ) := by
    have hp := trig_poly_parseval_period B' n0 k_step hk_step_pos
      (fun n hn => hge_n0 n hn)
      (fun n hn => hdvd_step n hn) coeff
    rw [show (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2) =
        ((k_step : ℝ))⁻¹ * ∑ n ∈ B', ‖coeff n‖ ^ 2 from hp]
    calc ((k_step : ℝ))⁻¹ * ∑ n ∈ B', ‖coeff n‖ ^ 2
        ≤ ((k_step : ℝ))⁻¹ * ∑ _n ∈ B', (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (by positivity)
          have h1 := hcoeff n hn
          nlinarith [norm_nonneg (coeff n)]
      _ = (B'.card : ℝ) / (k_step : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hg'_pars : ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ ^ 2 ≤
      (2 * Real.pi * h) ^ 2 * ((B'.card : ℝ) / (k_step : ℝ)) := by
    have hp := trig_poly_parseval_period B' n0 k_step hk_step_pos
      (fun n hn => hge_n0 n hn)
      (fun n hn => hdvd_step n hn)
      (fun n => coeff n * (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ)))
    rw [show (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ ^ 2) =
        ((k_step : ℝ))⁻¹ * ∑ n ∈ B', ‖coeff n * (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ))‖ ^ 2 from hp]
    have hterm_le (n : ℕ) (hn : n ∈ B') :
        ‖coeff n * (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ))‖ ^ 2 ≤ (2 * Real.pi * h) ^ 2 := by
      have hle : ((n - n0 : ℕ) : ℝ) ≤ h := by
        rw [hh_def]
        have h1 := hle_n1 n hn
        exact_mod_cast Nat.sub_le_sub_right h1 n0
      have hnorm : ‖-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ)‖ =
          2 * Real.pi * ((n - n0 : ℕ) : ℝ) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [norm_mul, hnorm]
      have h1 : ‖coeff n‖ * (2 * Real.pi * ((n - n0 : ℕ) : ℝ)) ≤ 1 * (2 * Real.pi * h) :=
        mul_le_mul (hcoeff n hn) (by nlinarith [Real.pi_pos]) (by positivity) zero_le_one
      rw [one_mul] at h1
      exact pow_le_pow_left₀ (by positivity) h1 2
    calc ((k_step : ℝ))⁻¹ * ∑ n ∈ B', ‖coeff n * (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ))‖ ^ 2
        ≤ ((k_step : ℝ))⁻¹ * ∑ _n ∈ B', (2 * Real.pi * h) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = (2 * Real.pi * h) ^ 2 * ((B'.card : ℝ) / (k_step : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Define Sobolev upper bound S i on I_i = [i/h, (i+1)/h]
  let S : ℕ → ℝ := fun i =>
    h * (∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g t‖ ^ 2) +
    2 * (∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g' t‖ * ‖g t‖)
  have hS_bd (i : ℕ) (t : ℝ) (ht : t ∈ Set.Icc ((i : ℝ) / h) (((i + 1 : ℕ) : ℝ) / h)) :
      ‖g t‖ ^ 2 ≤ S i := by
    have hab : (i : ℝ) / h < ((i + 1 : ℕ) : ℝ) / h := by
      apply div_lt_div_of_pos_right _ hh_pos
      push_cast; linarith
    have hlen : (((i + 1 : ℕ) : ℝ) / h - (i : ℝ) / h)⁻¹ = h := by
      push_cast; field_simp [hh_pos.ne']; ring
    have hsob := sobolev_sup_sq_le hab (fun x _ => hg_deriv x) hg'_cont.continuousOn t ht
    rwa [hlen] at hsob
  have hS_sum : ∑ i ∈ Finset.range (m' - 1), S i ≤ 14 * (m' : ℝ) * (B'.card : ℝ) := by
    have hlen_end : (((m' - 1 : ℕ) : ℝ) / h) = 1 / (k_step : ℝ) := by
      rw [hh_eq]
      have hm1_ne : ((m' - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' - 1 ≠ 0)
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      field_simp [hm1_ne, hk_ne]
    have hcg2 : Continuous (fun t : ℝ => ‖g t‖ ^ 2) := (hg_cont.norm).pow 2
    have hcg'g : Continuous (fun t : ℝ => ‖g' t‖ * ‖g t‖) := hg'_cont.norm.mul hg_cont.norm
    have hsum1 : ∑ i ∈ Finset.range (m' - 1),
        ∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g t‖ ^ 2 =
        ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2 := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun i : ℕ => (i : ℝ) / h)
        (fun i _ => hcg2.intervalIntegrable (μ := volume) _ _)]
      rw [Nat.cast_zero, zero_div, hlen_end]
    have hsum2 : ∑ i ∈ Finset.range (m' - 1),
        ∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g' t‖ * ‖g t‖ =
        ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun i : ℕ => (i : ℝ) / h)
        (fun i _ => hcg'g.intervalIntegrable (μ := volume) _ _)]
      rw [Nat.cast_zero, zero_div, hlen_end]
    have hCS_g : ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖ ≤
        2 * Real.pi * h * ((B'.card : ℝ) / (k_step : ℝ)) := by
      have hsq := intervalIntegral_mul_sq_le (by positivity : (0 : ℝ) ≤ 1 / (k_step : ℝ))
        hg'_cont.norm hg_cont.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖ :=
        intervalIntegral.integral_nonneg (by positivity) (fun _ _ => by positivity)
      have hprod_le :
          (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ ^ 2) *
          (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2) ≤
          (2 * Real.pi * h * ((B'.card : ℝ) / (k_step : ℝ))) ^ 2 := by
        have h1 := mul_le_mul hg'_pars hg_pars
          (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)) (by positivity)
        linarith [show (2 * Real.pi * h) ^ 2 * ((B'.card : ℝ) / (k_step : ℝ)) * ((B'.card : ℝ) / (k_step : ℝ)) =
          (2 * Real.pi * h * ((B'.card : ℝ) / (k_step : ℝ))) ^ 2 by ring]
      have hsq2 : (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖) ^ 2 ≤
          (2 * Real.pi * h * ((B'.card : ℝ) / (k_step : ℝ))) ^ 2 := le_trans hsq hprod_le
      nlinarith only [hsq2, hnn, show 0 ≤ 2 * Real.pi * h * ((B'.card : ℝ) / (k_step : ℝ)) by positivity]
    have hsum_eq : ∑ i ∈ Finset.range (m' - 1), S i =
        h * (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖) := by
      dsimp only [S]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum2]
    rw [hsum_eq]
    have hmul_hg : h * (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2) ≤
        h * ((B'.card : ℝ) / (k_step : ℝ)) :=
      mul_le_mul_of_nonneg_left hg_pars hh_pos.le
    have hhk : h * ((B'.card : ℝ) / (k_step : ℝ)) = ((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ) := by
      rw [hh_eq]
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      field_simp [hk_ne]
    have hm1_le : ((m' - 1 : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast Nat.sub_le m' 1
    have hpi : Real.pi < 3.2 := Real.pi_lt_d2.trans (by norm_num)
    have h1 : h * ((B'.card : ℝ) / (k_step : ℝ)) + 2 * (2 * Real.pi * h * ((B'.card : ℝ) / (k_step : ℝ))) =
        (1 + 4 * Real.pi) * (((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ)) := by
      rw [← hhk]; ring
    have hnn_mB : 0 ≤ ((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ) := by positivity
    have h2 : (1 + 4 * Real.pi) * (((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ)) ≤
        14 * ((m' : ℝ) * (B'.card : ℝ)) := by
      have h14 : 1 + 4 * Real.pi ≤ 14 := by linarith
      have h3 : ((m' - 1 : ℕ) : ℝ) * (B'.card : ℝ) ≤ (m' : ℝ) * (B'.card : ℝ) :=
        mul_le_mul_of_nonneg_right hm1_le (Nat.cast_nonneg _)
      nlinarith only [h14, h3, hnn_mB]
    linarith only [hmul_hg, hCS_g, h1, h2]
  -- Partition [0, 1] into k_step blocks of length 1/k_step, each into (m'-1) intervals of length 1/h
  have hD_meas : Measurable (fun x : AddCircle (1 : ℝ) => ‖circleDiscrepancy N x‖ ^ 2) :=
    (((series_continuous (mangoldtWeight_summable hN1)).measurable.sub
      (measurable_arcModel_majorProfile hN0 (arcQ N) (arcQ N))).norm).pow_const 2
  obtain ⟨MD, hMD⟩ := circleDiscrepancy_norm_sq_bounded hN
  have hD_ii (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ => ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2) volume a b := by
    have hm : Measurable (fun t : ℝ => ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2) :=
      hD_meas.comp (QuotientAddGroup.continuous_mk).measurable
    refine (intervalIntegrable_const (c := MD) (μ := volume) (a := a) (b := b)).mono_fun'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hMD _
  have hDTB_ii (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ =>
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) volume a b := by
    have hm : Measurable (fun t : ℝ =>
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) :=
      (hD_meas.comp (QuotientAddGroup.continuous_mk).measurable).mul ((hg_cont.norm).pow 2).measurable
    have hg_bd : ∀ t : ℝ, ‖g t‖ ^ 2 ≤ (B'.card : ℝ) ^ 2 := fun t => by
      rw [hg_norm]
      have h1 : ‖TB (t : AddCircle (1 : ℝ))‖ ≤ (B'.card : ℝ) := by
        dsimp only [TB]
        calc ‖∑ n ∈ B', coeff n * fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))‖
            ≤ ∑ n ∈ B', ‖coeff n * fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ B', (1 : ℝ) := Finset.sum_le_sum fun n hn => by
              rw [norm_mul, show ‖fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))‖ = 1 by simp [fourier_apply], mul_one]
              exact hcoeff n hn
          _ = (B'.card : ℝ) := by simp
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine (intervalIntegrable_const (c := MD * (B'.card : ℝ) ^ 2) (μ := volume) (a := a) (b := b)).mono_fun'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (hMD _) (hg_bd t) (sq_nonneg _) (le_trans (sq_nonneg _) (hMD (t : AddCircle (1 : ℝ))))
  -- Rewrite integral over AddCircle 1 as sum over j ∈ range k_step and i ∈ range (m' - 1)
  have hcircle_to_grid :
      ∫ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle =
      ∑ i ∈ Finset.range (m' - 1), ∑ j ∈ Finset.range k_step,
        ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
    haveI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)), zero_add,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : ∫ t in (0 : ℝ)..1,
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖TB (t : AddCircle (1 : ℝ))‖ ^ 2 =
        ∫ t in (0 : ℝ)..1,
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => by rw [hg_norm]
    rw [hcongr]
    have houter : ∫ t in (0 : ℝ)..1,
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 =
        ∑ j ∈ Finset.range k_step,
          ∫ t in ((j : ℝ) / (k_step : ℝ))..(((j + 1 : ℕ) : ℝ) / (k_step : ℝ)),
            ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ => (j : ℝ) / (k_step : ℝ)) (fun j _ => hDTB_ii _ _)]
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      simp [div_self hk_ne]
    rw [houter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ => (j : ℝ) / (k_step : ℝ) + (i : ℝ) / h) (fun i _ => hDTB_ii _ _)]
    congr 1
    · simp
    · rw [hh_eq]
      have hm1_ne : ((m' - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' - 1 ≠ 0)
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      push_cast
      field_simp [hm1_ne, hk_ne]
  rw [hcircle_to_grid]
  -- Bound each inner sum over j by S i * (C7 * N * √(k_step / h) * L^2)
  have hinner_i (i : ℕ) :
      ∑ j ∈ Finset.range k_step,
        ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
      S i * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) := by
    have hterm_j (j : ℕ) :
        ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
        S i * ∫ u in -(1 / h)..(1 / h),
          ‖circleDiscrepancy N ((((i : ℝ) / h) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
      have hle_ab : (j : ℝ) / (k_step : ℝ) + (i : ℝ) / h ≤ (j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h := by
        have : (i : ℝ) / h ≤ ((i + 1 : ℕ) : ℝ) / h :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le
        linarith
      have hmono :
          ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
          ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            (S i * ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hle_ab (hDTB_ii _ _) ((hD_ii _ _).const_mul (S i))
          (fun t ht => ?_)
        have ht_shift : t - (j : ℝ) / (k_step : ℝ) ∈ Set.Icc ((i : ℝ) / h) (((i + 1 : ℕ) : ℝ) / h) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hg_eq : g t = g (t - (j : ℝ) / (k_step : ℝ)) := by
          have := hg_per (t - (j : ℝ) / (k_step : ℝ)) j
          simpa [sub_add_cancel] using this
        rw [hg_eq, mul_comm (S i)]
        exact mul_le_mul_of_nonneg_left (hS_bd i _ ht_shift) (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hmono
      -- Shift t = (i/h + j/k_step) + u and enlarge [0, 1/h] to [-1/h, 1/h]
      have hshift :
          ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 =
          ∫ u in (0 : ℝ)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        rw [intervalIntegral.integral_comp_add_left
          (fun t : ℝ => ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2)
          ((i : ℝ) / h + (j : ℝ) / (k_step : ℝ)) (a := 0) (b := 1 / h)]
        congr 1
        · ring
        · push_cast; field_simp [hh_pos.ne']; ring
      have henlarge :
          ∫ u in (0 : ℝ)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
          ∫ u in -(1 / h)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        have hii_u (a b : ℝ) : IntervalIntegrable (fun u : ℝ =>
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
            volume a b := by
          simpa using (hD_ii (a + ((i : ℝ) / h + (j : ℝ) / (k_step : ℝ)))
            (b + ((i : ℝ) / h + (j : ℝ) / (k_step : ℝ)))).comp_add_left
            ((i : ℝ) / h + (j : ℝ) / (k_step : ℝ))
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hii_u (-(1 / h)) 0) (hii_u 0 (1 / h))
        have hneg0 : 0 ≤ ∫ u in -(1 / h)..(0 : ℝ),
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith [show (0 : ℝ) < 1 / h by positivity])
            (fun _ _ => sq_nonneg _)
        linarith
      have hS0 : 0 ≤ S i := le_trans (sq_nonneg _) (hS_bd i ((i : ℝ) / h) ⟨le_rfl,
        div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le⟩)
      have hmul := mul_le_mul_of_nonneg_left henlarge hS0
      rw [hshift] at hmono
      exact le_trans hmono hmul
    have hS0 : 0 ≤ S i := le_trans (sq_nonneg _) (hS_bd i ((i : ℝ) / h) ⟨le_rfl,
      div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le⟩)
    calc ∑ j ∈ Finset.range k_step,
          ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2
        ≤ ∑ j ∈ Finset.range k_step,
            (S i * ∫ u in -(1 / h)..(1 / h),
              ‖circleDiscrepancy N ((((i : ℝ) / h) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
          Finset.sum_le_sum (fun j _ => hterm_j j)
      _ = S i * ∑ j ∈ Finset.range k_step,
            ∫ u in -(1 / h)..(1 / h),
              ‖circleDiscrepancy N ((((i : ℝ) / h) + (j : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ S i * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) :=
          mul_le_mul_of_nonneg_left (hlem7 ((i : ℝ) / h)) hS0
  -- Combine hinner_i and hS_sum, using √(k_step / h) * m' = m' / √(m' - 1) ≤ √2 * √m'
  have hsqrt_kh : Real.sqrt ((k_step : ℝ) / h) * (m' : ℝ) ≤ Real.sqrt 2 * Real.sqrt (m' : ℝ) := by
    have hkh : (k_step : ℝ) / h = (((m' - 1 : ℕ) : ℝ))⁻¹ := by
      rw [hh_eq]
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      field_simp [hk_ne]
    rw [hkh, Real.sqrt_inv]
    have hm1_pos : (0 : ℝ) < ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m' - 1)
    have h2m : (m' : ℝ) ≤ 2 * ((m' - 1 : ℕ) : ℝ) := by
      have : m' ≤ 2 * (m' - 1) := by omega
      exact_mod_cast this
    have hsq : (m' : ℝ) ^ 2 ≤ 2 * ((m' - 1 : ℕ) : ℝ) * (m' : ℝ) := by nlinarith
    rw [inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr hm1_pos)]
    calc (m' : ℝ) = Real.sqrt ((m' : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (2 * ((m' - 1 : ℕ) : ℝ) * (m' : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * Real.sqrt (m' : ℝ) * Real.sqrt ((m' - 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have h14rt2 : 14 * Real.sqrt 2 ≤ 20 := by
    have hrt2 : Real.sqrt 2 ≤ 10 / 7 := by
      have : (2 : ℝ) ≤ (10 / 7 : ℝ) ^ 2 := by norm_num
      calc Real.sqrt 2 ≤ Real.sqrt ((10 / 7 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
        _ = 10 / 7 := Real.sqrt_sq (by norm_num)
    linarith
  calc ∑ i ∈ Finset.range (m' - 1), ∑ j ∈ Finset.range k_step,
        ∫ t in ((j : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((j : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2
      ≤ ∑ i ∈ Finset.range (m' - 1), (S i * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2)) :=
        Finset.sum_le_sum (fun i _ => hinner_i i)
    _ = (∑ i ∈ Finset.range (m' - 1), S i) * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) := by
        rw [← Finset.sum_mul]
    _ ≤ (14 * (m' : ℝ) * (B'.card : ℝ)) * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) :=
        mul_le_mul_of_nonneg_right hS_sum (by positivity)
    _ = 14 * C7 * N * L ^ 2 * (Real.sqrt ((k_step : ℝ) / h) * (m' : ℝ)) * (B'.card : ℝ) := by ring
    _ ≤ 14 * C7 * N * L ^ 2 * (Real.sqrt 2 * Real.sqrt (m' : ℝ)) * (B'.card : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hsqrt_kh (by positivity : 0 ≤ 14 * C7 * N * L ^ 2)
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ = (14 * Real.sqrt 2) * (C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * (B'.card : ℝ)) := by ring
    _ ≤ 20 * (C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * (B'.card : ℝ)) :=
        mul_le_mul_of_nonneg_right h14rt2 (by positivity)
    _ = 20 * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * (B'.card : ℝ) := by ring


/-- `L²` energy bound for a trigonometric polynomial with `‖coeff n‖ ≤ 1`. -/
lemma trig_poly_L2_le (B' : Finset ℕ) (coeff : ℕ → ℂ) (hcoeff : ∀ n ∈ B', ‖coeff n‖ ≤ 1) :
    ∫ x : AddCircle (1 : ℝ),
      ‖∑ n ∈ B', coeff n * fourier (-(n : ℤ)) x‖ ^ 2 ∂haarAddCircle ≤ (B'.card : ℝ) := by
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)), zero_add,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hrew : (∫ t in (0 : ℝ)..(1 : ℝ),
      ‖∑ n ∈ B', coeff n * fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ t in (0 : ℝ)..(1 / ((1 : ℕ) : ℝ)),
      ‖∑ n ∈ B', coeff n * Complex.exp (-2 * Real.pi * Complex.I * (((n - 0 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 := by
    rw [Nat.cast_one, div_one]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hsum : (∑ n ∈ B', coeff n * fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))) =
        ∑ n ∈ B', coeff n * Complex.exp (-2 * Real.pi * Complex.I * (((n - 0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      have h1 : fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (((n - 0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [fourier_coe_apply]
        congr 1
        simp only [Nat.sub_zero, Int.cast_neg, Int.cast_natCast, Complex.ofReal_one, Complex.ofReal_natCast, div_one]; ring
      rw [h1]
    rw [hsum]
  rw [hrew, trig_poly_parseval_period B' 0 1 le_rfl (fun _ _ => Nat.zero_le _)
    (fun _ _ => one_dvd _) coeff, Nat.cast_one, inv_one, one_mul]
  calc ∑ n ∈ B', ‖coeff n‖ ^ 2
      ≤ ∑ _n ∈ B', (1 : ℝ) := Finset.sum_le_sum fun n hn => by
        have h1 := hcoeff n hn; nlinarith [norm_nonneg (coeff n)]
    _ = (B'.card : ℝ) := by simp

set_option maxHeartbeats 400000 in
/-- Combined shifted cross-term bound for `E(x+y)*J(x) + J(x+y)*E(x) + E(x+y)*E(x)` against
any bounded-coefficient trigonometric polynomial `G(x) = ∑ n ∈ B', coeff n * fourier (-n) x`. -/
theorem shifted_discrepancy_cross_bound
    {N h C7 CJ : ℝ} {B' : Finset ℕ} {n0 n1 k_step m' : ℕ} {coeff : ℕ → ℂ} (y : ℝ)
    (hN : 3 ≤ N) (hk_step_pos : 1 ≤ k_step) (hm'_ge2 : 2 ≤ m')
    (hh_def : h = ((n1 - n0 : ℕ) : ℝ)) (hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ))
    (hk_le_h : (k_step : ℝ) ≤ h) (hh_le_N : h ≤ N) (hC7 : 0 < C7) (hCJ : 0 < CJ)
    (hJ_en : ∫ x : AddCircle (1 : ℝ),
        ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle ≤
      CJ * N * Real.log (3 * N))
    (hge_n0 : ∀ n ∈ B', n0 ≤ n) (hle_n1 : ∀ n ∈ B', n ≤ n1) (hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0))
    (hcoeff : ∀ n ∈ B', ‖coeff n‖ ≤ 1)
    (hlem7 : ∀ β : ℝ, ∑ j ∈ Finset.range k_step,
      ∫ t in -(1 / h)..(1 / h),
        ‖circleDiscrepancy N ((β + (j : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      C7 * N * Real.sqrt ((k_step : ℝ) / h) * (Real.log (3 * N)) ^ 2) :
    let E := circleDiscrepancy N
    let J := arcModel N (arcQ N) (arcQ N) (majorProfile N)
    let G : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', coeff n * fourier (-(n : ℤ)) x
    ‖∫ x : AddCircle (1 : ℝ),
        (E (x + (y : AddCircle (1 : ℝ))) * J x + J (x + (y : AddCircle (1 : ℝ))) * E x +
          E (x + (y : AddCircle (1 : ℝ))) * E x) * G x ∂haarAddCircle‖ ≤
      (2 * Real.sqrt CJ + Real.sqrt (800 + 2 * CJ)) * Real.sqrt (20 * C7) *
        N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * ((m' : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt (B'.card : ℝ) := by
  intro E J G
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  have hS_cont : Continuous (positiveFrequencySeries (mangoldtWeight N)) :=
    series_continuous (mangoldtWeight_summable hN1)
  have hS2 : MemLp (positiveFrequencySeries (mangoldtWeight N)) 2 haarAddCircle := by
    obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
    exact MemLp.of_bound hS_cont.aestronglyMeasurable MS
      (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
  have hJ2 : MemLp J 2 haarAddCircle :=
    arcModel_memLp N (arcQ N) (arcQ N) (majorProfile N) (majorProfile_continuous hN0) 2
  have hE2 : MemLp E 2 haarAddCircle := hS2.sub hJ2
  have hJ2_sh : MemLp (fun x => J (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
    hJ2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hE2_sh : MemLp (fun x => E (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
    hE2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hG_cont : Continuous G := by
    dsimp only [G]; fun_prop
  have hG_bd : ∀ x, ‖G x‖ ≤ (B'.card : ℝ) := fun x => by
    calc ‖∑ n ∈ B', coeff n * fourier (-(n : ℤ)) x‖
        ≤ ∑ n ∈ B', ‖coeff n * fourier (-(n : ℤ)) x‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ B', (1 : ℝ) := Finset.sum_le_sum fun n hn => by
          rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
          exact hcoeff n hn
      _ = (B'.card : ℝ) := by simp
  have hEG2 : MemLp (fun x => E x * G x) 2 haarAddCircle := by
    refine (memLp_two_iff_integrable_sq_norm (hE2.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable)).mpr ?_
    refine ((hE2.integrable_norm_pow (by norm_num)).mul_const ((B'.card : ℝ) ^ 2)).mono'
      ((hE2.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable).norm.pow 2)
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG_bd x) 2) (sq_nonneg _)
  have hEshG2 : MemLp (fun x => E (x + (y : AddCircle (1 : ℝ))) * G x) 2 haarAddCircle := by
    refine (memLp_two_iff_integrable_sq_norm (hE2_sh.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable)).mpr ?_
    refine ((hE2_sh.integrable_norm_pow (by norm_num)).mul_const ((B'.card : ℝ) ^ 2)).mono'
      ((hE2_sh.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable).norm.pow 2)
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG_bd x) 2) (sq_nonneg _)
  -- Energy of E: `∫ ‖E‖² ≤ (800 + 2 * CJ) * N * log(3N)`
  have hE_en : ∫ x : AddCircle (1 : ℝ), ‖E x‖ ^ 2 ∂haarAddCircle ≤
      (800 + 2 * CJ) * N * Real.log (3 * N) := by
    have hpt : ∀ x, ‖E x‖ ^ 2 ≤ 2 * ‖positiveFrequencySeries (mangoldtWeight N) x‖ ^ 2 + 2 * ‖J x‖ ^ 2 := by
      intro x
      have h1 : ‖E x‖ ≤ ‖positiveFrequencySeries (mangoldtWeight N) x‖ + ‖J x‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖positiveFrequencySeries (mangoldtWeight N) x‖ - ‖J x‖), norm_nonneg (E x)]
    have hS_en := mangoldt_series_energy_sharp hN
    have hintE : Integrable (fun x => ‖E x‖ ^ 2) haarAddCircle := hE2.integrable_norm_pow (by norm_num)
    have hintS : Integrable (fun x => ‖positiveFrequencySeries (mangoldtWeight N) x‖ ^ 2) haarAddCircle :=
      hS2.integrable_norm_pow (by norm_num)
    have hintJ : Integrable (fun x => ‖J x‖ ^ 2) haarAddCircle := hJ2.integrable_norm_pow (by norm_num)
    have hintRHS : Integrable (fun x => 2 * ‖positiveFrequencySeries (mangoldtWeight N) x‖ ^ 2 + 2 * ‖J x‖ ^ 2) haarAddCircle :=
      (hintS.const_mul 2).add (hintJ.const_mul 2)
    calc ∫ x, ‖E x‖ ^ 2 ∂haarAddCircle
        ≤ ∫ x, (2 * ‖positiveFrequencySeries (mangoldtWeight N) x‖ ^ 2 + 2 * ‖J x‖ ^ 2) ∂haarAddCircle :=
          integral_mono hintE hintRHS hpt
      _ = 2 * (∫ x, ‖positiveFrequencySeries (mangoldtWeight N) x‖ ^ 2 ∂haarAddCircle) +
          2 * (∫ x, ‖J x‖ ^ 2 ∂haarAddCircle) := by
          rw [integral_add (hintS.const_mul 2) (hintJ.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 2 * (400 * N * Real.log (3 * N)) + 2 * (CJ * N * Real.log (3 * N)) := by linarith
      _ = (800 + 2 * CJ) * N * Real.log (3 * N) := by ring
  -- Sobolev bound for `E * G`
  have hSob1 : ∫ x : AddCircle (1 : ℝ), ‖E x * G x‖ ^ 2 ∂haarAddCircle ≤
      20 * C7 * N * (Real.log (3 * N)) ^ 2 * Real.sqrt (m' : ℝ) * (B'.card : ℝ) := by
    have heq : (fun x => ‖E x * G x‖ ^ 2) = fun x => ‖E x‖ ^ 2 * ‖G x‖ ^ 2 := by
      ext x; rw [norm_mul, mul_pow]
    rw [heq]
    exact sobolev_grid_energy_bound_weighted hN hk_step_pos hm'_ge2 hh_def hh_eq hk_le_h hh_le_N
      hC7 hge_n0 hle_n1 hdvd_step hcoeff hlem7
  -- Sobolev bound for `E(x+y) * G(x)` via shift `x ↦ x - y`
  have hSob2 : ∫ x : AddCircle (1 : ℝ), ‖E (x + (y : AddCircle (1 : ℝ))) * G x‖ ^ 2 ∂haarAddCircle ≤
      20 * C7 * N * (Real.log (3 * N)) ^ 2 * Real.sqrt (m' : ℝ) * (B'.card : ℝ) := by
    have hshift := MeasureTheory.integral_sub_right_eq_self (μ := haarAddCircle)
      (fun x : AddCircle (1 : ℝ) => ‖E (x + (y : AddCircle (1 : ℝ))) * G x‖ ^ 2) (y : AddCircle (1 : ℝ))
    rw [← hshift]
    let coeff' : ℕ → ℂ := fun n => coeff n * fourier (-(n : ℤ)) (-(y : AddCircle (1 : ℝ)))
    have hcoeff' : ∀ n ∈ B', ‖coeff' n‖ ≤ 1 := fun n hn => by
      dsimp only [coeff']
      rw [norm_mul, show ‖fourier (-(n : ℤ)) (-(y : AddCircle (1 : ℝ)))‖ = 1 by simp [fourier_apply], mul_one]
      exact hcoeff n hn
    have hrew : (fun x : AddCircle (1 : ℝ) =>
        ‖E (x - (y : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ))) * G (x - (y : AddCircle (1 : ℝ)))‖ ^ 2) =
        fun x : AddCircle (1 : ℝ) => ‖E x‖ ^ 2 * ‖∑ n ∈ B', coeff' n * fourier (-(n : ℤ)) x‖ ^ 2 := by
      ext x
      rw [sub_add_cancel, norm_mul, mul_pow]
      congr 3
      dsimp only [G, coeff']
      refine Finset.sum_congr rfl fun n _ => ?_
      have hff : fourier (-(n : ℤ)) (x - (y : AddCircle (1 : ℝ))) =
          fourier (-(n : ℤ)) (-(y : AddCircle (1 : ℝ))) * fourier (-(n : ℤ)) x := by
        induction x using QuotientAddGroup.induction_on with
        | H r =>
          have hsub : (r : AddCircle (1 : ℝ)) - (y : AddCircle (1 : ℝ)) =
              ((r - y : ℝ) : AddCircle (1 : ℝ)) := by rfl
          have hneg : -(y : AddCircle (1 : ℝ)) = ((-y : ℝ) : AddCircle (1 : ℝ)) := by rfl
          rw [hsub, hneg, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
          congr 1; push_cast; ring
      rw [hff]; ring
    rw [hrew]
    exact sobolev_grid_energy_bound_weighted hN hk_step_pos hm'_ge2 hh_def hh_eq hk_le_h hh_le_N
      hC7 hge_n0 hle_n1 hdvd_step hcoeff' hlem7
  -- Cauchy-Schwarz helper for `‖∫ A * B‖ ≤ √(∫ ‖A‖²) * √(∫ ‖B‖²)`
  have hCS : ∀ (A B : AddCircle (1 : ℝ) → ℂ), MemLp A 2 haarAddCircle → MemLp B 2 haarAddCircle →
      ‖∫ x, A x * B x ∂haarAddCircle‖ ≤
        Real.sqrt (∫ x, ‖A x‖ ^ 2 ∂haarAddCircle) * Real.sqrt (∫ x, ‖B x‖ ^ 2 ∂haarAddCircle) := by
    intro A B hA hB
    have h1 : ‖∫ x, A x * B x ∂haarAddCircle‖ ≤ ∫ x, ‖A x‖ * ‖B x‖ ∂haarAddCircle := by
      calc ‖∫ x, A x * B x ∂haarAddCircle‖
          ≤ ∫ x, ‖A x * B x‖ ∂haarAddCircle := norm_integral_le_integral_norm _
        _ = ∫ x, ‖A x‖ * ‖B x‖ ∂haarAddCircle := by simp_rw [norm_mul]
    have h2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hA.norm hB.norm
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h1.trans h2
  -- Split the integral into 3 terms
  have hint1 : Integrable (fun x => E (x + (y : AddCircle (1 : ℝ))) * J x * G x) haarAddCircle := by
    have h := hJ2.integrable_mul hEshG2
    exact h.congr (Filter.Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
  have hint2 : Integrable (fun x => J (x + (y : AddCircle (1 : ℝ))) * E x * G x) haarAddCircle := by
    have h := hJ2_sh.integrable_mul hEG2
    exact h.congr (Filter.Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
  have hint3 : Integrable (fun x => E (x + (y : AddCircle (1 : ℝ))) * E x * G x) haarAddCircle := by
    have h := hE2_sh.integrable_mul hEG2
    exact h.congr (Filter.Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
  have hsplit : ∫ x : AddCircle (1 : ℝ),
      (E (x + (y : AddCircle (1 : ℝ))) * J x + J (x + (y : AddCircle (1 : ℝ))) * E x +
        E (x + (y : AddCircle (1 : ℝ))) * E x) * G x ∂haarAddCircle =
      (∫ x, J x * (E (x + (y : AddCircle (1 : ℝ))) * G x) ∂haarAddCircle) +
      (∫ x, J (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle) +
      (∫ x, E (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle) := by
    have hrew : (fun x => (E (x + (y : AddCircle (1 : ℝ))) * J x + J (x + (y : AddCircle (1 : ℝ))) * E x +
        E (x + (y : AddCircle (1 : ℝ))) * E x) * G x) =
        fun x => (E (x + (y : AddCircle (1 : ℝ))) * J x * G x + J (x + (y : AddCircle (1 : ℝ))) * E x * G x) +
          E (x + (y : AddCircle (1 : ℝ))) * E x * G x := by ext x; ring
    rw [hrew]
    rw [integral_add (f := fun x => E (x + (y : AddCircle (1 : ℝ))) * J x * G x + J (x + (y : AddCircle (1 : ℝ))) * E x * G x)
      (g := fun x => E (x + (y : AddCircle (1 : ℝ))) * E x * G x) (hint1.add hint2) hint3,
      integral_add hint1 hint2]
    have ha1 : ∫ x, E (x + (y : AddCircle (1 : ℝ))) * J x * G x ∂haarAddCircle =
        ∫ x, J x * (E (x + (y : AddCircle (1 : ℝ))) * G x) ∂haarAddCircle :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have ha2 : ∫ x, J (x + (y : AddCircle (1 : ℝ))) * E x * G x ∂haarAddCircle =
        ∫ x, J (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have ha3 : ∫ x, E (x + (y : AddCircle (1 : ℝ))) * E x * G x ∂haarAddCircle =
        ∫ x, E (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [ha1, ha2, ha3]
  rw [hsplit]
  set S_sob := Real.sqrt (20 * C7 * N * (Real.log (3 * N)) ^ 2 * Real.sqrt (m' : ℝ) * (B'.card : ℝ))
  have hT1 : ‖∫ x, J x * (E (x + (y : AddCircle (1 : ℝ))) * G x) ∂haarAddCircle‖ ≤
      Real.sqrt (CJ * N * Real.log (3 * N)) * S_sob :=
    (hCS _ _ hJ2 hEshG2).trans (mul_le_mul (Real.sqrt_le_sqrt hJ_en) (Real.sqrt_le_sqrt hSob2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hT2 : ‖∫ x, J (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle‖ ≤
      Real.sqrt (CJ * N * Real.log (3 * N)) * S_sob := by
    have hshJ : ∫ x, ‖J (x + (y : AddCircle (1 : ℝ)))‖ ^ 2 ∂haarAddCircle = ∫ x, ‖J x‖ ^ 2 ∂haarAddCircle :=
      MeasureTheory.integral_add_right_eq_self (fun x => ‖J x‖ ^ 2) (y : AddCircle (1 : ℝ))
    refine (hCS _ _ hJ2_sh hEG2).trans ?_
    rw [hshJ]
    exact mul_le_mul (Real.sqrt_le_sqrt hJ_en) (Real.sqrt_le_sqrt hSob1)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hT3 : ‖∫ x, E (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle‖ ≤
      Real.sqrt ((800 + 2 * CJ) * N * Real.log (3 * N)) * S_sob := by
    have hshE : ∫ x, ‖E (x + (y : AddCircle (1 : ℝ)))‖ ^ 2 ∂haarAddCircle = ∫ x, ‖E x‖ ^ 2 ∂haarAddCircle :=
      MeasureTheory.integral_add_right_eq_self (fun x => ‖E x‖ ^ 2) (y : AddCircle (1 : ℝ))
    refine (hCS _ _ hE2_sh hEG2).trans ?_
    rw [hshE]
    exact mul_le_mul (Real.sqrt_le_sqrt hE_en) (Real.sqrt_le_sqrt hSob1)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have htri : ‖(∫ x, J x * (E (x + (y : AddCircle (1 : ℝ))) * G x) ∂haarAddCircle) +
      (∫ x, J (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle) +
      (∫ x, E (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle)‖ ≤
      (2 * Real.sqrt (CJ * N * Real.log (3 * N)) +
        Real.sqrt ((800 + 2 * CJ) * N * Real.log (3 * N))) * S_sob := by
    have h1 := norm_add_le
      ((∫ x, J x * (E (x + (y : AddCircle (1 : ℝ))) * G x) ∂haarAddCircle) +
        (∫ x, J (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle))
      (∫ x, E (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle)
    have h2 := norm_add_le
      (∫ x, J x * (E (x + (y : AddCircle (1 : ℝ))) * G x) ∂haarAddCircle)
      (∫ x, J (x + (y : AddCircle (1 : ℝ))) * (E x * G x) ∂haarAddCircle)
    linarith
  -- Simplify square roots cleanly
  have hS_sob_eq : S_sob = Real.sqrt (20 * C7) * Real.sqrt N * Real.log (3 * N) *
      ((m' : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt (B'.card : ℝ) := by
    dsimp only [S_sob]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hL_pos.le]
    have hm14 : Real.sqrt (Real.sqrt (m' : ℝ)) = (m' : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hm14]
  have hA1 : Real.sqrt (CJ * N * Real.log (3 * N)) =
      Real.sqrt CJ * Real.sqrt N * Real.sqrt (Real.log (3 * N)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hA2 : Real.sqrt ((800 + 2 * CJ) * N * Real.log (3 * N)) =
      Real.sqrt (800 + 2 * CJ) * Real.sqrt N * Real.sqrt (Real.log (3 * N)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hL32 : Real.sqrt (Real.log (3 * N)) * Real.log (3 * N) = (Real.log (3 * N)) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one (Real.log (3 * N))]
    rw [← Real.rpow_add hL_pos]
    norm_num
  have hN_sq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  calc _ ≤ (2 * Real.sqrt (CJ * N * Real.log (3 * N)) +
          Real.sqrt ((800 + 2 * CJ) * N * Real.log (3 * N))) * S_sob := htri
    _ = (2 * Real.sqrt CJ + Real.sqrt (800 + 2 * CJ)) * Real.sqrt (20 * C7) *
          (Real.sqrt N * Real.sqrt N) * (Real.sqrt (Real.log (3 * N)) * Real.log (3 * N)) *
          ((m' : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt (B'.card : ℝ) := by
        rw [hS_sob_eq, hA1, hA2]; ring
    _ = (2 * Real.sqrt CJ + Real.sqrt (800 + 2 * CJ)) * Real.sqrt (20 * C7) *
          N * (Real.log (3 * N)) ^ (3 / 2 : ℝ) * ((m' : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt (B'.card : ℝ) := by
        rw [hN_sq, hL32]

end

end KcFirstPrimeShort
