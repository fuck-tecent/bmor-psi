import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Objects

/-!
Helpers for the PARITY family: norm of an absolutely convergent product, `K^ω(q) ≪ q^ε`,
`q ≤ 2^ω(q) φ(q)`, and the bound for the Euler product `Gq`.
-/

namespace GouB2

/-- Norm of a convergent product `∏ (1 + f n)` is at most `exp (Σ ‖f n‖)`. -/
lemma norm_tprod_one_add_le (f : ℕ → ℂ) (hf : Summable fun n => ‖f n‖) :
    ‖∏' n, (1 + f n)‖ ≤ Real.exp (∑' n, ‖f n‖) := by
  have hm : Multipliable fun n => (1 + f n) := multipliable_one_add_of_summable hf
  have ht : Filter.Tendsto (fun s : Finset ℕ => ∏ n ∈ s, (1 + f n)) Filter.atTop
      (nhds (∏' n, (1 + f n))) := hm.hasProd
  have ht' : Filter.Tendsto (fun s : Finset ℕ => ‖∏ n ∈ s, (1 + f n)‖) Filter.atTop
      (nhds ‖∏' n, (1 + f n)‖) := (continuous_norm.tendsto _).comp ht
  refine le_of_tendsto' ht' (fun s => ?_)
  calc ‖∏ n ∈ s, (1 + f n)‖ = ∏ n ∈ s, ‖1 + f n‖ := norm_prod _ _
    _ ≤ ∏ n ∈ s, Real.exp ‖f n‖ := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro n _
        calc ‖1 + f n‖ ≤ ‖(1 : ℂ)‖ + ‖f n‖ := norm_add_le _ _
          _ = ‖f n‖ + 1 := by rw [norm_one, add_comm]
          _ ≤ Real.exp ‖f n‖ := Real.add_one_le_exp _
    _ = Real.exp (∑ n ∈ s, ‖f n‖) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' n, ‖f n‖) :=
        Real.exp_le_exp.mpr (hf.sum_le_tsum s (fun _ _ => norm_nonneg _))

/-- `K^ω(q) ≪ q^ε`. -/
lemma pow_card_primeFactors_le (K : ℝ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → K ^ q.primeFactors.card ≤ C * (q : ℝ) ^ ε := by
  have hK0 : 0 < K := by linarith
  refine ⟨K ^ ⌈K ^ (1 / ε)⌉₊, by positivity, ?_⟩
  intro q hq
  have hstep : ∀ p ∈ q.primeFactors,
      K ≤ (if p < ⌈K ^ (1 / ε)⌉₊ then K else 1) * (p : ℝ) ^ ε := by
    intro p hp
    have hpp : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have hpe : 1 ≤ (p : ℝ) ^ ε := Real.one_le_rpow hpp hε.le
    split_ifs with h
    · nlinarith
    · rw [not_lt] at h
      have h1 : K ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast h)
      have h2 : (K ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h1 hε.le
      rw [← Real.rpow_mul hK0.le, one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one] at h2
      linarith
  calc K ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, K := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ q.primeFactors, ((if p < ⌈K ^ (1 / ε)⌉₊ then K else 1) * (p : ℝ) ^ ε) :=
        Finset.prod_le_prod₀ (fun _ _ => hK0.le) hstep
    _ = (∏ p ∈ q.primeFactors, (if p < ⌈K ^ (1 / ε)⌉₊ then K else 1)) *
          ∏ p ∈ q.primeFactors, (p : ℝ) ^ ε := Finset.prod_mul_distrib
    _ ≤ K ^ ⌈K ^ (1 / ε)⌉₊ * (q : ℝ) ^ ε := by
        refine mul_le_mul ?_ ?_ (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
        · rw [← Finset.prod_filter, Finset.prod_const]
          apply pow_le_pow_right₀ hK
          calc (q.primeFactors.filter (fun p => p < ⌈K ^ (1 / ε)⌉₊)).card
              ≤ (Finset.range ⌈K ^ (1 / ε)⌉₊).card := by
                apply Finset.card_le_card
                intro p hp
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            _ = ⌈K ^ (1 / ε)⌉₊ := Finset.card_range _
        · rw [Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
          apply Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) _ hε.le
          have : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
          rw [← Nat.cast_prod]
          exact Nat.cast_le.mpr this

/-- `q ≤ 2^ω(q) φ(q)`. -/
lemma nat_le_two_pow_mul_totient (q : ℕ) :
    (q : ℝ) ≤ 2 ^ q.primeFactors.card * (Nat.totient q : ℝ) := by
  have h := Nat.totient_mul_prod_primeFactors q
  have h2 : ∏ p ∈ q.primeFactors, p ≤
      2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hpos : 0 < ∏ p ∈ q.primeFactors, (p - 1) := Finset.prod_pos (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega)
  have h3 : q * ∏ p ∈ q.primeFactors, (p - 1) ≤
      (2 ^ q.primeFactors.card * Nat.totient q) * ∏ p ∈ q.primeFactors, (p - 1) := by
    calc q * ∏ p ∈ q.primeFactors, (p - 1) = Nat.totient q * ∏ p ∈ q.primeFactors, p := h.symm
      _ ≤ Nat.totient q * (2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  have h4 := Nat.le_of_mul_le_mul_right h3 hpos
  exact_mod_cast h4

/-- `F_p(z) - 1` in closed form. -/
lemma Fp_sub_one (p : ℕ) (hp : p.Prime) (z : ℂ) :
    Fp p z - 1 = ((p : ℂ) ^ (-1 - z) - 1 / (p : ℂ) ^ 2) / (1 - 1 / (p : ℂ)) ^ 2 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 - 1 / (p : ℂ)) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h' : (p : ℂ) = 1 := by field_simp at h; exact h
    have : p = 1 := by exact_mod_cast h'
    exact hp.one_lt.ne' this
  unfold Fp
  rw [eq_div_iff (pow_ne_zero 2 hp1), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hp1)]
  field_simp
  ring

/-- The norm of `1 - 1/p` is at least `1/2`. -/
lemma half_le_norm_one_sub_inv (p : ℕ) (hp : p.Prime) : 1 / 2 ≤ ‖1 - 1 / (p : ℂ)‖ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have e : 1 - 1 / (p : ℂ) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

lemma norm_Fp_sub_one_le (p : ℕ) (hp : p.Prime) (z : ℂ) (_h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
    ‖Fp p z - 1‖ ≤ 8 * (p : ℝ) ^ (-1 - z.re) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Fp_sub_one p hp z, norm_div, norm_pow]
  have hA : ‖(p : ℂ) ^ (-1 - z)‖ = (p : ℝ) ^ (-1 - z.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    congr 1
  have hB : ‖1 / (p : ℂ) ^ 2‖ ≤ (p : ℝ) ^ (-1 - z.re) := by
    have e : ‖1 / (p : ℂ) ^ 2‖ = (p : ℝ) ^ (-2 : ℝ) := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_natCast, Real.rpow_neg hp0.le,
        Real.rpow_two, one_div]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hnum : ‖(p : ℂ) ^ (-1 - z) - 1 / (p : ℂ) ^ 2‖ ≤ 2 * (p : ℝ) ^ (-1 - z.re) := by
    calc _ ≤ ‖(p : ℂ) ^ (-1 - z)‖ + ‖1 / (p : ℂ) ^ 2‖ := norm_sub_le _ _
      _ ≤ (p : ℝ) ^ (-1 - z.re) + (p : ℝ) ^ (-1 - z.re) := by rw [hA]; linarith
      _ = _ := by ring
  have hden : (1 / 4 : ℝ) ≤ ‖1 - 1 / (p : ℂ)‖ ^ 2 := by
    have := half_le_norm_one_sub_inv p hp
    nlinarith
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (-1 - z.re) := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The local coefficient of `Gq` as a sequence indexed by all naturals. -/
noncomputable def gqTerm (q : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  if Nat.Prime n ∧ ¬ n ∣ q then Fp n z - 1 else 0

lemma Gq_eq_tprod (q : ℕ) (z : ℂ) : Gq q z = ∏' n : ℕ, (1 + gqTerm q z n) := by
  unfold Gq gqTerm
  refine tprod_congr (fun n => ?_)
  split_ifs <;> ring

lemma norm_gqTerm_le (q : ℕ) (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) (n : ℕ) :
    ‖gqTerm q z n‖ ≤ 8 * (n : ℝ) ^ (-1 - z.re) := by
  unfold gqTerm
  split_ifs with h
  · exact norm_Fp_sub_one_le n h.1 z h0 h1
  · rw [norm_zero]; positivity

/-- `Gq` is bounded on vertical lines `Re z = σ`, `0 < σ ≤ 1`, uniformly in `q`. -/
lemma norm_Gq_le (σ : ℝ) (h0 : 0 < σ) (h1 : σ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (z : ℂ), z.re = σ → ‖Gq q z‖ ≤ C := by
  have hsum : Summable (fun n : ℕ => 8 * (n : ℝ) ^ (-1 - σ)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 8
  refine ⟨Real.exp (∑' n : ℕ, 8 * (n : ℝ) ^ (-1 - σ)), Real.exp_pos _, ?_⟩
  intro q z hz
  have hle : ∀ n, ‖gqTerm q z n‖ ≤ 8 * (n : ℝ) ^ (-1 - σ) := by
    intro n
    have := norm_gqTerm_le q z (by rw [hz]; exact h0.le) (by rw [hz]; exact h1) n
    rwa [hz] at this
  have hs : Summable (fun n => ‖gqTerm q z n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  rw [Gq_eq_tprod]
  exact (norm_tprod_one_add_le _ hs).trans (Real.exp_le_exp.mpr (hs.tsum_le_tsum hle hsum))

end GouB2
