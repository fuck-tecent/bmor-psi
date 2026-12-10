import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Objects

/-!
Helpers for the family ARITHMETIC, part 1: the divisor bound, the totient lower bound and the
two properties of the Fejer weight `wt`.
-/

namespace GouB2

/-- The divisor bound `τ(N) ≤ C_ε N^ε`. -/
theorem tau_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ((N.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε := by
  set K : ℝ := max 1 (1 / (ε * Real.log 2)) with hK
  set P0 : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ with hP0
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K ^ P0, by positivity, fun N hN => ?_⟩
  have hN0 : N ≠ 0 := by omega
  have hloc : ∀ p : ℕ, p.Prime → ∀ v : ℕ,
      ((v + 1 : ℕ) : ℝ) ≤ (if p < P0 then K else 1) * ((p : ℝ) ^ v) ^ ε := by
    intro p hp v
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) ≤ p := by positivity
    split_ifs with hlt
    · have h1 : ((2 : ℝ) ^ v) ^ ε ≤ ((p : ℝ) ^ v) ^ ε :=
        Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by norm_num) hp2 v) hε.le
      have h2 : ((2 : ℝ) ^ v) ^ ε = Real.exp ((v : ℝ) * (ε * Real.log 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          Real.rpow_def_of_pos (by norm_num)]
        ring_nf
      have h3 : (v : ℝ) * (ε * Real.log 2) + 1 ≤ ((2 : ℝ) ^ v) ^ ε := by
        rw [h2]
        exact Real.add_one_le_exp _
      have hpos : 0 < ε * Real.log 2 := by positivity
      have hK2 : 1 ≤ K * (ε * Real.log 2) := by
        have hle : 1 / (ε * Real.log 2) ≤ K := le_max_right _ _
        calc (1 : ℝ) = 1 / (ε * Real.log 2) * (ε * Real.log 2) := by field_simp
          _ ≤ K * (ε * Real.log 2) := by gcongr
      have h4 : ((v + 1 : ℕ) : ℝ) ≤ K * ((v : ℝ) * (ε * Real.log 2) + 1) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) v]
      calc ((v + 1 : ℕ) : ℝ) ≤ K * ((v : ℝ) * (ε * Real.log 2) + 1) := h4
        _ ≤ K * ((p : ℝ) ^ v) ^ ε := by
          gcongr
          exact h3.trans h1
    · have hlt : P0 ≤ p := not_lt.mp hlt
      have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hlt)
      have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h2' : ((2 : ℝ) ^ (1 / ε)) ^ ε = 2 := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := h2'.symm
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h1 hε.le
      have h3 : ((p : ℝ) ^ v) ^ ε = ((p : ℝ) ^ ε) ^ v := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm, Real.rpow_mul hp0,
          Real.rpow_natCast]
      rw [one_mul, h3]
      have h5 : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
      calc ((v + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast h5
        _ ≤ ((p : ℝ) ^ ε) ^ v := pow_le_pow_left₀ (by norm_num) h2 v
  have hNprod : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  have hNeps : (N : ℝ) ^ ε = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) ^ ε := by
    rw [hNprod]
    exact (Real.finsetProd_rpow _ _ (fun i _ => by positivity) ε).symm
  have hcK : ∏ p ∈ N.primeFactors, (if p < P0 then K else 1) ≤ K ^ P0 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    refine pow_le_pow_right₀ hK1 ?_
    calc (N.primeFactors.filter (fun p => p < P0)).card ≤ (Finset.range P0).card := by
          refine Finset.card_le_card fun p hp => ?_
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = P0 := Finset.card_range P0
  rw [Nat.card_divisors hN0]
  push_cast
  calc ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ N.primeFactors,
          ((if p < P0 then K else 1) * ((p : ℝ) ^ (N.factorization p)) ^ ε) := by
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
        have := hloc p (Nat.prime_of_mem_primeFactors hp) (N.factorization p)
        push_cast at this
        exact this
    _ = (∏ p ∈ N.primeFactors, (if p < P0 then K else 1)) * (N : ℝ) ^ ε := by
        rw [Finset.prod_mul_distrib, hNeps]
    _ ≤ K ^ P0 * (N : ℝ) ^ ε := by
        gcongr

theorem divisor_sum_rpow_le_aux :
    ∀ κ : ℝ, 0 ≤ κ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ q ∈ N.divisors, (q : ℝ) ^ κ ≤ C * (N : ℝ) ^ (κ + ε) := by
  intro κ hκ ε hε
  obtain ⟨C, hC, hτ⟩ := tau_bound ε hε
  refine ⟨C, hC, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc ∑ q ∈ N.divisors, (q : ℝ) ^ κ ≤ ∑ q ∈ N.divisors, (N : ℝ) ^ κ := by
        refine Finset.sum_le_sum fun q hq => ?_
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.divisor_le hq) hκ
    _ = (N.divisors.card : ℝ) * (N : ℝ) ^ κ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * (N : ℝ) ^ ε * (N : ℝ) ^ κ := by
        gcongr
        exact hτ N hN
    _ = C * (N : ℝ) ^ (κ + ε) := by
        rw [Real.rpow_add hNpos]
        ring

/-- `N ≤ 2^ω(N) φ(N) ≤ τ(N) φ(N)`. -/
theorem self_le_card_divisors_mul_totient (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ≤ (N.divisors.card : ℝ) * (Nat.totient N : ℝ) := by
  have hN0 : N ≠ 0 := by omega
  have hφ : (Nat.totient N : ℝ) = N * ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors N)
    push_cast at h
    exact h
  have h2 : (1 / 2 : ℝ) ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have h3 : 2 ^ N.primeFactors.card ≤ N.divisors.card := by
    rw [Nat.card_divisors hN0, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hN0
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  have h3' : (2 : ℝ) ^ N.primeFactors.card ≤ (N.divisors.card : ℝ) := by exact_mod_cast h3
  have h4 : (N : ℝ) = (2 : ℝ) ^ N.primeFactors.card * ((N : ℝ) * (1 / 2 : ℝ) ^ N.primeFactors.card) := by
    rw [mul_left_comm, ← mul_pow]
    norm_num
  have hN' : (0 : ℝ) ≤ N := by positivity
  calc (N : ℝ) = (2 : ℝ) ^ N.primeFactors.card * ((N : ℝ) * (1 / 2 : ℝ) ^ N.primeFactors.card) := h4
    _ ≤ (N.divisors.card : ℝ) * ((N : ℝ) * ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul h3' (mul_le_mul_of_nonneg_left h2 hN')
          (mul_nonneg hN' (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)
    _ = (N.divisors.card : ℝ) * (Nat.totient N : ℝ) := by rw [hφ]

theorem totient_lower_aux :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ C * (N : ℝ) ^ ε * (Nat.totient N : ℝ) := by
  intro ε hε
  obtain ⟨C, hC, hτ⟩ := tau_bound ε hε
  refine ⟨C, hC, fun N hN => ?_⟩
  calc (N : ℝ) ≤ (N.divisors.card : ℝ) * (Nat.totient N : ℝ) :=
        self_le_card_divisors_mul_totient N hN
    _ ≤ C * (N : ℝ) ^ ε * (Nat.totient N : ℝ) := by
        gcongr
        exact hτ N hN

/-! ### The Fejer weight -/

theorem triangle_integral : ∫ ξ in (-1 : ℝ)..1, (1 - |ξ|) = 1 := by
  have hc : Continuous fun ξ : ℝ => 1 - |ξ| := continuous_const.sub continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have h1 : ∫ ξ in (-1 : ℝ)..0, (1 - |ξ|) = ∫ ξ in (-1 : ℝ)..0, (1 + ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonpos hξ.2]
    ring
  have h2 : ∫ ξ in (0 : ℝ)..1, (1 - |ξ|) = ∫ ξ in (0 : ℝ)..1, (1 - ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonneg hξ.1]
  have h3 : ∫ ξ in (-1 : ℝ)..0, (1 + ξ) = 1 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun y : ℝ => y + y * y / 2) (1 + x) x := by
      intro x _
      have h := (hasDerivAt_id' x).add (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    norm_num
  have h4 : ∫ ξ in (0 : ℝ)..1, (1 - ξ) = 1 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y - y * y / 2) (1 - x) x := by
      intro x _
      have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2, h3, h4]
  norm_num

theorem continuous_fejer_integrand (a : ℂ) :
    Continuous fun ξ : ℝ => ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) :=
  (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- The Fourier coefficients of the triangle function vanish at nonzero integers. -/
theorem fejer_integral (a : ℂ) (ha : a ≠ 0) (h1 : Complex.exp a = 1) :
    ∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) = 0 := by
  have hm1 : Complex.exp (-a) = 1 := by rw [Complex.exp_neg, h1, inv_one]
  have hc := continuous_fejer_integrand a
  have hE : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (a * (y : ℂ)))
      (a * Complex.exp (a * (ξ : ℂ))) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a ξ := by
      simpa using ((hasDerivAt_id' ξ).ofReal_comp).const_mul a
    simpa [mul_comm] using h1.cexp
  have hLp : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ => ((1 + y : ℝ) : ℂ)) 1 ξ := by
    intro ξ
    simpa using ((hasDerivAt_id' ξ).const_add 1).ofReal_comp
  have hLm : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ => ((1 - y : ℝ) : ℂ)) (-1) ξ := by
    intro ξ
    simpa using ((hasDerivAt_id' ξ).const_sub 1).ofReal_comp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have hI1 : ∫ ξ in (-1 : ℝ)..0, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) =
      ∫ ξ in (-1 : ℝ)..0, ((1 + ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonpos hξ.2, sub_neg_eq_add]
  have hI2 : ∫ ξ in (0 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) =
      ∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonneg hξ.1]
  have hcp : Continuous fun ξ : ℝ => ((1 + ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcm : Continuous fun ξ : ℝ => ((1 - ξ : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hd1 : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt
      (fun y : ℝ => ((1 + y : ℝ) : ℂ) * Complex.exp (a * (y : ℂ)) / a -
        Complex.exp (a * (y : ℂ)) / a ^ 2)
      (((1 + x : ℝ) : ℂ) * Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have h := (((hLp x).mul (hE x)).div_const a).sub ((hE x).div_const (a ^ 2))
    convert h using 1
    field_simp
    ring
  have hd2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun y : ℝ => ((1 - y : ℝ) : ℂ) * Complex.exp (a * (y : ℂ)) / a +
        Complex.exp (a * (y : ℂ)) / a ^ 2)
      (((1 - x : ℝ) : ℂ) * Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have h := (((hLm x).mul (hE x)).div_const a).add ((hE x).div_const (a ^ 2))
    convert h using 1
    field_simp
    ring
  rw [hI1, hI2, intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hcp.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hcm.intervalIntegrable _ _)]
  have e1 : a * ((-1 : ℝ) : ℂ) = -a := by push_cast; ring
  have e2 : a * ((1 : ℝ) : ℂ) = a := by push_cast; ring
  have e3 : a * ((0 : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [e1, e2, e3, hm1, h1, Complex.exp_zero]
  push_cast
  field_simp
  ring

theorem cxi_mul_re (ξ y : ℝ) : (cxi ξ * (y : ℂ)).re = 20 * y := by
  simp [cxi]

theorem norm_exp_cxi_mul (ξ y : ℝ) : ‖Complex.exp (cxi ξ * (y : ℂ))‖ = Real.exp (20 * y) := by
  rw [Complex.norm_exp, cxi_mul_re]

theorem wt_props_aux :
    (∀ k : ℕ, wt (k : ℝ) = if k = 1 then 1 else 0) ∧
      (∀ x : ℝ, ‖wt x‖ ≤ Real.exp (20 * (1 - x))) := by
  constructor
  · intro k
    unfold wt
    split_ifs with hk
    · subst hk
      have : ∀ ξ : ℝ, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ * (1 - ((1 : ℕ) : ℝ))) =
          ((1 - |ξ| : ℝ) : ℂ) := by
        intro ξ
        simp
      simp only [this]
      rw [intervalIntegral.integral_ofReal, triangle_integral]
      simp
    · set a : ℂ := (((k : ℤ) - 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) with ha
      have ha0 : a ≠ 0 := by
        rw [ha]
        refine mul_ne_zero ?_ Complex.two_pi_I_ne_zero
        have : ((k : ℤ) - 1 : ℤ) ≠ 0 := by omega
        exact_mod_cast this
      have hexp : Complex.exp a = 1 := Complex.exp_int_mul_two_pi_mul_I _
      have hrw : ∀ ξ : ℝ, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ * (1 - ((k : ℝ) : ℂ))) =
          Complex.exp (20 * (1 - (k : ℂ))) *
            (((1 - |ξ| : ℝ) : ℂ) * Complex.exp (a * (ξ : ℂ))) := by
        intro ξ
        have : cxi ξ * (1 - ((k : ℝ) : ℂ)) = 20 * (1 - (k : ℂ)) + a * (ξ : ℂ) := by
          rw [ha]
          unfold cxi
          push_cast
          ring
        rw [this, Complex.exp_add]
        ring
      simp only [hrw]
      rw [intervalIntegral.integral_const_mul, fejer_integral a ha0 hexp, mul_zero]
  · intro x
    unfold wt
    have hnorm : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 1,
        ‖((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ * (1 - (x : ℂ)))‖ =
          (1 - |ξ|) * Real.exp (20 * (1 - x)) := by
      intro ξ hξ
      rw [Set.uIcc_of_le (by norm_num)] at hξ
      have h0 : 0 ≤ 1 - |ξ| := by
        have := abs_le.mpr hξ
        linarith
      have h1 : cxi ξ * (1 - (x : ℂ)) = cxi ξ * (((1 - x : ℝ)) : ℂ) := by push_cast; ring
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, h1, norm_exp_cxi_mul]
    calc ‖∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ * (1 - (x : ℂ)))‖
        ≤ ∫ ξ in (-1 : ℝ)..1, ‖((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ * (1 - (x : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ ξ in (-1 : ℝ)..1, (1 - |ξ|) * Real.exp (20 * (1 - x)) :=
          intervalIntegral.integral_congr hnorm
      _ = Real.exp (20 * (1 - x)) := by
          rw [intervalIntegral.integral_mul_const, triangle_integral, one_mul]

end GouB2
