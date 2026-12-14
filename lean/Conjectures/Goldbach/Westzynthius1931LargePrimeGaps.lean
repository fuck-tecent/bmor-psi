import Mathlib
import Conjectures.Goldbach.Fgkmt2018ErdosLargePrimeGaps

theorem Conjectures.Goldbach.Westzynthius1931LargePrimeGaps : (letI := Classical.propDecidable;
∀ C : ℝ, C > 0 → ∀ N : ℕ, ∃ p q : ℕ,
  p ≥ N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧
  (∀ m : ℕ, p < m → m < q → ¬Nat.Prime m) ∧
  ((q - p : ℕ) : ℝ) ≥ C * Real.log (p : ℝ)) := by
  classical
  intro C hC N
  obtain ⟨c, X₀, hc, hX₀, hFgkmt⟩ := Conjectures.Goldbach.Fgkmt2018ErdosLargePrimeGaps
  let t : ℝ := max 3 (max (C / c) ((2 * (N : ℝ) + 4) / c))
  have ht3 : 3 ≤ t := le_max_left _ _
  have htC : C / c ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have htN : (2 * (N : ℝ) + 4) / c ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  let X : ℝ := max X₀ (Real.exp (Real.exp (Real.exp (Real.exp t))))
  have hXX₀ : X₀ ≤ X := le_max_left _ _
  have hXexp : Real.exp (Real.exp (Real.exp (Real.exp t))) ≤ X := le_max_right _ _
  obtain ⟨p, hpIcc, q, hqIcc, hp, hq, hno, hgap⟩ := hFgkmt X hXX₀
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hpIcc).1
  have hpX_nat : p ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hpIcc).2
  have hpq : p < q := by have := (Finset.mem_Icc.mp hqIcc).1; omega
  have hXpos : 0 < X := by linarith
  have hpX : (p : ℝ) ≤ X := (Nat.cast_le.mpr hpX_nat).trans (Nat.floor_le hXpos.le)
  have hL1 : Real.exp (Real.exp (Real.exp t)) ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos _) hXexp
    simpa [Real.log_exp] using h
  have hL2 : Real.exp (Real.exp t) ≤ Real.log (Real.log X) := by
    have h := Real.log_le_log (Real.exp_pos _) hL1
    simpa [Real.log_exp] using h
  have hL3 : Real.exp t ≤ Real.log (Real.log (Real.log X)) := by
    have h := Real.log_le_log (Real.exp_pos _) hL2
    simpa [Real.log_exp] using h
  have hL4 : t ≤ Real.log (Real.log (Real.log (Real.log X))) := by
    have h := Real.log_le_log (Real.exp_pos _) hL3
    simpa [Real.log_exp] using h
  set L1 := Real.log X
  set L2 := Real.log L1
  set L3 := Real.log L2
  set L4 := Real.log L3
  have hexp_ge_sq : ∀ u : ℝ, 0 ≤ u → 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    intro u hu
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at h
    linarith
  have hL3_pos : 0 < L3 := lt_of_lt_of_le (Real.exp_pos t) hL3
  have hL2_pos : 0 < L2 := lt_of_lt_of_le (Real.exp_pos _) hL2
  have hL1_ge1 : 1 ≤ L1 := by
    have h1 : 1 ≤ Real.exp (Real.exp (Real.exp t)) := Real.one_le_exp (Real.exp_pos _).le
    linarith
  have hL2_div_L3 : t ≤ L2 / L3 := by
    rw [le_div_iff₀ hL3_pos]
    have hL2_eq : Real.exp L3 = L2 := Real.exp_log hL2_pos
    have h1 : L3 ^ 2 / 2 ≤ L2 := by
      rw [← hL2_eq]
      have := hexp_ge_sq L3 hL3_pos.le
      linarith
    have h2 : 2 * t ≤ L3 := by
      have := hexp_ge_sq t (by linarith)
      nlinarith
    nlinarith
  have hL4_ge1 : 1 ≤ L4 := by linarith
  have hprod_ge : c * L1 * t ≤ c * L1 * L2 * L4 / L3 := by
    have h1 : t * 1 ≤ (L2 / L3) * L4 := mul_le_mul hL2_div_L3 hL4_ge1 (by norm_num) (by linarith)
    have h2 : c * L1 * (t * 1) ≤ c * L1 * ((L2 / L3) * L4) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have heq : c * L1 * ((L2 / L3) * L4) = c * L1 * L2 * L4 / L3 := by ring
    linarith
  have hgap_C : C * Real.log (p : ℝ) ≤ ((q - p : ℕ) : ℝ) := by
    have hlog_p : Real.log (p : ℝ) ≤ L1 := Real.log_le_log (by exact_mod_cast hp.pos) hpX
    have hc_t : C ≤ c * t := by
      have := (div_le_iff₀ hc).mp htC
      linarith
    calc C * Real.log (p : ℝ) ≤ C * L1 := mul_le_mul_of_nonneg_left hlog_p hC.le
      _ ≤ (c * t) * L1 := mul_le_mul_of_nonneg_right hc_t (by linarith)
      _ = c * L1 * t := by ring
      _ ≤ c * L1 * L2 * L4 / L3 := hprod_ge
      _ ≤ ((q - p : ℕ) : ℝ) := hgap
  have hgap_N : 2 * (N : ℝ) + 4 ≤ ((q - p : ℕ) : ℝ) := by
    have hc_N : 2 * (N : ℝ) + 4 ≤ c * t := by
      have := (div_le_iff₀ hc).mp htN
      linarith
    calc 2 * (N : ℝ) + 4 ≤ c * t := hc_N
      _ = c * 1 * t := by ring
      _ ≤ c * L1 * t := by
          have : 0 ≤ c * t := by positivity
          nlinarith
      _ ≤ c * L1 * L2 * L4 / L3 := hprod_ge
      _ ≤ ((q - p : ℕ) : ℝ) := hgap
  have hp_ge_N : N ≤ p := by
    by_contra hlt
    have hpN : p < N := Nat.lt_of_not_ge hlt
    have hN2 : 2 ≤ N := by omega
    obtain ⟨r, hr_prime, hNr, hr2N⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
    have hpr : p < r := lt_trans hpN hNr
    have hqr : q ≤ r := by
      by_contra hrq
      have hlt_q : r < q := Nat.lt_of_not_ge hrq
      exact hno r (Finset.mem_Ioc.mpr ⟨hpr, by omega⟩) hr_prime
    have hqp_le : q - p ≤ 2 * N := by omega
    have hqp_r : ((q - p : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hqp_le
    linarith
  refine ⟨p, q, hp_ge_N, hp, hq, hpq, ?_, hgap_C⟩
  intro m hpm hmq
  exact hno m (Finset.mem_Ioc.mpr ⟨hpm, by omega⟩)
