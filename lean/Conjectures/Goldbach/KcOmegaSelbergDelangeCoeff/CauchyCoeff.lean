import Mathlib

/-!
# Cauchy Circle Coefficient Extraction for Selberg-Delange

Contains:
1. Elementary upper bound `kc_sb_eventually_le_mul_log_log` on `∑_{p | b, p > 2} 1/p` via
   Chebyshev's central binomial divisibility `∏_{n < p ≤ 2n} p ∣ centralBinom n ≤ 4^n`.
2. Stirling upper bound `(e / n)^n ≤ C_S * √n / n!` from `Stirling.tendsto_stirlingSeq_sqrt_pi`.
3. Elementary Gaussian-type circle integral bound
   `∫_{-π}^{π} θ^2 exp(-2 r (θ/π)^2) dθ ≤ (2 + π^4) / (r √r)`.
4. Quadratic Cauchy Taylor remainder bound `holo_taylor2_bound` from Cauchy's integral formula.
5. Circle Fourier average `circleAvg` identities for monomials, `exp(ξ mX)`, holomorphic `F`
   at `0`, and saddle-point remainder estimate for `r' ≥ 1`.
-/

namespace KcOmegaSDCoeff

noncomputable section

open Complex Real Filter Finset Topology MeasureTheory

/-! ### Part 1: Elementary Chebyshev bound on `sb b` -/

lemma finset_prod_primes_dvd (s : Finset ℕ) (m : ℕ)
    (h : ∀ p ∈ s, Nat.Prime p ∧ p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert q t hqt ih =>
    rw [Finset.prod_insert hqt]
    have hq := h q (Finset.mem_insert_self q t)
    have ht : (∏ p ∈ t, p) ∣ m := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime q (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp' := (h p (Finset.mem_insert_of_mem hp)).1
      exact (Nat.coprime_primes hq.1 hp').mpr (fun heq => hqt (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd hq.2 ht

lemma prod_primes_Ioc_dvd_centralBinom (n : ℕ) :
    (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ∣ n.centralBinom := by
  have hfac : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    simpa [Nat.centralBinom, mul_assoc] using h
  refine finset_prod_primes_dvd _ _ fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨hp.2, ?_⟩
  have hdvd2n : p ∣ (2 * n).factorial := hp.2.dvd_factorial.mpr hp.1.2
  have hndvdn : ¬ (p ∣ n.factorial) := by
    intro h
    exact not_le.mpr hp.1.1 (hp.2.dvd_factorial.mp h)
  have hndvdsq : ¬ (p ∣ n.factorial * n.factorial) := by
    intro h
    rcases hp.2.dvd_mul.mp h with h1 | h1 <;> exact hndvdn h1
  rw [← hfac] at hdvd2n
  exact (hp.2.dvd_mul.mp hdvd2n).resolve_right hndvdsq

lemma sum_log_primes_Ioc_le (n : ℕ) :
    ∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, Real.log (p : ℝ) ≤ (2 * n : ℝ) * Real.log 2 := by
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hprod_le : (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ≤ 4 ^ n :=
    (Nat.le_of_dvd hcb_pos (prod_primes_Ioc_dvd_centralBinom n)).trans (Nat.centralBinom_le_four_pow n)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (p : ℝ) :=
    Finset.prod_pos fun p hp => by
      simp only [Finset.mem_filter] at hp
      exact_mod_cast hp.2.pos
  have hlog_prod : ∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact_mod_cast hp.2.ne_zero
  rw [hlog_prod]
  have hprod_leR : (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (p : ℝ)) ≤ (4 : ℝ) ^ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast hprod_le
  calc Real.log (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (p : ℝ))
      ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hprod_leR
    _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]
    _ = (2 * n : ℝ) * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring

lemma sum_inv_primes_dyadic_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 / (p : ℝ)) ≤ 2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2) := by positivity
  have hterm : ∀ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
      (1 / (p : ℝ)) ≤ Real.log (p : ℝ) / (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_gt : ((2 ^ k : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.1
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hp_pos : (0 : ℝ) < (p : ℝ) := h2k_pos.trans hp_gt
    have hlogp : (k : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
      have h1 : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log h2k_pos hp_gt.le
      simpa [Real.log_pow] using h1
    rw [div_le_div_iff₀ hp_pos hden_pos, one_mul, mul_comm (Real.log (p : ℝ))]
    exact mul_le_mul hp_gt.le hlogp (by positivity) hp_pos.le
  calc ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 / (p : ℝ))
      ≤ ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)) :=
        Finset.sum_le_sum hterm
    _ = (∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
          (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)) := by rw [← Finset.sum_div]
    _ ≤ ((2 * (2 ^ k : ℕ) : ℝ) * Real.log 2) / (((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2)) := by
        apply div_le_div_of_nonneg_right _ hden_pos.le
        have h := sum_log_primes_Ioc_le (2 ^ k)
        rwa [show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at h
    _ = 2 / (k : ℝ) := by
        have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h2k_ne, hkpos.ne', hlog2.ne']

lemma harmonic_sum_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div (by positivity) hm_pos.ne']
      have h1 : 1 - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        have h := Real.one_sub_inv_le_log_of_pos (x := ((m + 1 : ℕ) : ℝ) / (m : ℝ)) (by positivity)
        simpa [inv_div] using h
      refine le_trans ?_ h1
      have heq : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

lemma sum_inv_primes_Icc_two_pow_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ p ∈ (Finset.Icc 1 (2 ^ (M + 1))).filter Nat.Prime, (1 / (p : ℝ)) ≤
      5 / 2 + 2 * Real.log (M : ℝ) := by
  have hcover : (Finset.Icc 1 (2 ^ (M + 1))).filter Nat.Prime ⊆
      insert 2 ((Finset.Icc 1 M).biUnion
        (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_Ioc] at hp ⊢
    by_cases hp2 : p = 2
    · left; exact hp2
    · right
      have hp_gt2 : 2 < p := lt_of_le_of_ne hp.2.two_le (Ne.symm hp2)
      let k := Nat.log 2 (p - 1)
      have hk1 : 1 ≤ k := Nat.le_log_of_pow_le one_lt_two (by omega)
      have h2k_lt : 2 ^ k < p := by
        have hle : 2 ^ k ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
        omega
      have hp_le_2k1 : p ≤ 2 ^ (k + 1) := by
        have hlt : p - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two (p - 1)
        omega
      have hk_le_M : k ≤ M := by
        have hlt : 2 ^ k < 2 ^ (M + 1) := h2k_lt.trans_le hp.1.2
        have : k < M + 1 := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
        omega
      exact ⟨k, ⟨hk1, hk_le_M⟩, ⟨h2k_lt, hp_le_2k1⟩, hp.2⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 M) : Set ℕ)
      (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro k1 _ k2 _ hne
    change Disjoint ((Finset.Ioc (2 ^ k1) (2 ^ (k1 + 1))).filter Nat.Prime)
      ((Finset.Ioc (2 ^ k2) (2 ^ (k2 + 1))).filter Nat.Prime)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hle1 : ∑ p ∈ (Finset.Icc 1 (2 ^ (M + 1))).filter Nat.Prime, (1 / (p : ℝ)) ≤
      ∑ p ∈ insert 2 ((Finset.Icc 1 M).biUnion
        (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)), (1 / (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
  have hnot2 : 2 ∉ (Finset.Icc 1 M).biUnion
      (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨k, hk, hp2⟩
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc] at hk hp2
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1
    omega
  have heq2 : ∑ p ∈ insert 2 ((Finset.Icc 1 M).biUnion
        (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)), (1 / (p : ℝ)) =
      (1 / 2 : ℝ) + ∑ k ∈ Finset.Icc 1 M,
        ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 / (p : ℝ)) := by
    rw [Finset.sum_insert hnot2, Finset.sum_biUnion hdisj]
    norm_num
  have hle3 : ∑ k ∈ Finset.Icc 1 M,
      ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 / (p : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 M, (2 / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    exact sum_inv_primes_dyadic_le hk.1
  have hle4 : ∑ k ∈ Finset.Icc 1 M, (2 / (k : ℝ)) ≤ 2 * (1 + Real.log (M : ℝ)) := by
    have heq : ∑ k ∈ Finset.Icc 1 M, (2 / (k : ℝ)) = 2 * ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [heq]
    linarith [harmonic_sum_le_one_add_log M hM]
  linarith

/-- For any `c > 0`, `sb b ≤ c * log (log X)` uniformly for all `0 < |b| ≤ X^2`
once `X` is sufficiently large depending on `c`. -/
lemma kc_sb_eventually_le_mul_log_log (c : ℝ) (hc : 0 < c) :
    ∃ X0 : ℝ, Real.exp (Real.exp 4) ≤ X0 ∧
      ∀ X : ℝ, X0 ≤ X → ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 →
        ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), (1 / (p : ℝ)) ≤
          c * Real.log (Real.log X) := by
  have hlim : Filter.Tendsto (fun u : ℝ => (4 + 2 * Real.log (4 * u)) / u) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => (4 : ℝ) / u) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Filter.Tendsto (fun u : ℝ => (2 * Real.log 4) / u) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Filter.Tendsto (fun u : ℝ => 2 * (Real.log u / u)) Filter.atTop (nhds 0) := by
      have hlt : Filter.Tendsto (fun u : ℝ => Real.log u / u) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      simpa using hlt.const_mul 2
    have hsum : Filter.Tendsto (fun u : ℝ => 4 / u + (2 * Real.log 4) / u + 2 * (Real.log u / u))
        Filter.atTop (nhds (0 + 0 + 0)) := (h1.add h2).add h3
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.log_mul (by norm_num) hu.ne']
    ring
  have hev := hlim.eventually (gt_mem_nhds hc)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨U0, hU0⟩ := hev
  let U1 : ℝ := max 4 U0
  refine ⟨Real.exp (Real.exp U1), Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left 4 U0)), ?_⟩
  intro X hX b hb hbX
  have hu_ge : U1 ≤ Real.log (Real.log X) := by
    have hlogX : Real.exp U1 ≤ Real.log X := by
      have h1 := Real.log_le_log (Real.exp_pos _) hX
      rwa [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) hlogX
    rwa [Real.log_exp] at h2
  set u : ℝ := Real.log (Real.log X)
  have hu4 : 4 ≤ u := (le_max_left 4 U0).trans hu_ge
  have hu_pos : 0 < u := by linarith
  have hlogX_pos : 0 < Real.log X := by
    have h1 : Real.exp U1 ≤ Real.log X := by
      have h2 := Real.log_le_log (Real.exp_pos _) hX
      rwa [Real.log_exp] at h2
    exact (Real.exp_pos U1).trans_le h1
  have hlogX_eq : Real.log X = Real.exp u := (Real.exp_log hlogX_pos).symm
  let M : ℕ := Nat.ceil (Real.log (2 * Real.log X) / Real.log 2) + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hT_ge : 2 * Real.log X ≤ ((2 ^ (M + 1) : ℕ) : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hceil : Real.log (2 * Real.log X) / Real.log 2 ≤ (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith [Nat.le_ceil (Real.log (2 * Real.log X) / Real.log 2)]
    have hmul : Real.log (2 * Real.log X) ≤ ((M + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 := (div_le_iff₀ hlog2).mp hceil
      push_cast; linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity)] at hexp
    refine hexp.trans_eq ?_
    rw [show ((M + 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (M + 1)) by rw [Real.log_pow],
      Real.exp_log (by positivity)]
    norm_cast
  have hM_le : (M : ℝ) ≤ 4 * u := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2logX : Real.log (2 * Real.log X) = Real.log 2 + u := by
      rw [Real.log_mul two_ne_zero hlogX_pos.ne', hlogX_eq, Real.log_exp]
    have hdiv : Real.log (2 * Real.log X) / Real.log 2 ≤ 1 + 2 * u := by
      rw [h2logX, add_div, div_self (Real.log_pos one_lt_two).ne']
      have : u / Real.log 2 ≤ 2 * u := by
        rw [div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith
      linarith
    have hceil : (Nat.ceil (Real.log (2 * Real.log X) / Real.log 2) : ℝ) < 1 + 2 * u + 1 := by
      have hnn : 0 ≤ Real.log (2 * Real.log X) / Real.log 2 := by
        rw [h2logX]; positivity
      linarith [Nat.ceil_lt_add_one hnn]
    dsimp only [M]; push_cast; linarith
  let P := (Int.natAbs b).primeFactors.filter (fun p => 2 < p)
  let P_le := P.filter (fun p => p ≤ 2 ^ (M + 1))
  let P_gt := P.filter (fun p => ¬ (p ≤ 2 ^ (M + 1)))
  have hsplit : ∑ p ∈ P, (1 / (p : ℝ)) =
      (∑ p ∈ P_le, (1 / (p : ℝ))) + (∑ p ∈ P_gt, (1 / (p : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 2 ^ (M + 1)) (fun p => 1 / (p : ℝ))).symm
  have hsmall : ∑ p ∈ P_le, (1 / (p : ℝ)) ≤ 5 / 2 + 2 * Real.log (4 * u) := by
    have hsub : P_le ⊆ (Finset.Icc 1 (2 ^ (M + 1))).filter Nat.Prime := by
      intro p hp
      simp only [P_le, P, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1.1.one_lt.le, hp.2⟩, hp.1.1.1⟩
    calc ∑ p ∈ P_le, (1 / (p : ℝ))
        ≤ ∑ p ∈ (Finset.Icc 1 (2 ^ (M + 1))).filter Nat.Prime, (1 / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 5 / 2 + 2 * Real.log (M : ℝ) := sum_inv_primes_Icc_two_pow_le M hM1
      _ ≤ 5 / 2 + 2 * Real.log (4 * u) := by
          linarith [Real.log_le_log hM_pos hM_le]
  have hlarge : ∑ p ∈ P_gt, (1 / (p : ℝ)) ≤ 1 := by
    have h2logX_gt_e : Real.exp 1 ≤ 2 * Real.log X := by
      have : Real.exp 4 ≤ Real.log X := by rw [hlogX_eq]; exact Real.exp_le_exp.mpr hu4
      have h1 : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hterm : ∀ p ∈ P_gt, (1 / (p : ℝ)) ≤ Real.log (p : ℝ) / (2 * Real.log X) := by
      intro p hp
      simp only [P_gt, Finset.mem_filter, not_le] at hp
      have hp_gt : 2 * Real.log X < (p : ℝ) := hT_ge.trans_lt (by exact_mod_cast hp.2)
      have hp_pos : (0 : ℝ) < (p : ℝ) := (by positivity : (0 : ℝ) < 2 * Real.log X).trans hp_gt
      have hlogp_ge1 : 1 ≤ Real.log (p : ℝ) := by
        have h1 := Real.log_le_log (Real.exp_pos 1) (h2logX_gt_e.trans hp_gt.le)
        rwa [Real.log_exp] at h1
      rw [div_le_div_iff₀ hp_pos (by positivity), one_mul, mul_comm (Real.log (p : ℝ))]
      calc 2 * Real.log X ≤ (p : ℝ) * 1 := by linarith
        _ ≤ (p : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left hlogp_ge1 hp_pos.le
    have hprod_dvd : (∏ p ∈ P_gt, p) ∣ Int.natAbs b := by
      refine finset_prod_primes_dvd P_gt (Int.natAbs b) fun p hp => ?_
      simp only [P_gt, P, Finset.mem_filter, Nat.mem_primeFactors] at hp
      exact ⟨hp.1.1.1, hp.1.1.2.1⟩
    have hprod_le : (∏ p ∈ P_gt, (p : ℝ)) ≤ X ^ 2 := by
      have h1 : ∏ p ∈ P_gt, p ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hprod_dvd
      have h2 : (∏ p ∈ P_gt, (p : ℝ)) ≤ (Int.natAbs b : ℝ) := by
        rw [← Nat.cast_prod]; exact_mod_cast h1
      exact h2.trans hbX
    have hprod_pos : (0 : ℝ) < ∏ p ∈ P_gt, (p : ℝ) :=
      Finset.prod_pos fun p hp => by
        simp only [P_gt, P, Finset.mem_filter, Nat.mem_primeFactors] at hp
        exact_mod_cast hp.1.1.1.pos
    have hsum_log : ∑ p ∈ P_gt, Real.log (p : ℝ) ≤ 2 * Real.log X := by
      rw [← Real.log_prod (fun p hp => by
        simp only [P_gt, P, Finset.mem_filter, Nat.mem_primeFactors] at hp
        exact_mod_cast hp.1.1.1.ne_zero)]
      calc Real.log (∏ p ∈ P_gt, (p : ℝ)) ≤ Real.log (X ^ 2) := Real.log_le_log hprod_pos hprod_le
        _ = 2 * Real.log X := by rw [Real.log_pow]; push_cast; ring
    calc ∑ p ∈ P_gt, (1 / (p : ℝ))
        ≤ ∑ p ∈ P_gt, Real.log (p : ℝ) / (2 * Real.log X) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ P_gt, Real.log (p : ℝ)) / (2 * Real.log X) := by rw [← Finset.sum_div]
      _ ≤ (2 * Real.log X) / (2 * Real.log X) := div_le_div_of_nonneg_right hsum_log (by positivity)
      _ = 1 := div_self (by positivity)
  have hcu : (4 + 2 * Real.log (4 * u)) / u < c := hU0 u ((le_max_right 4 U0).trans hu_ge)
  have hfinal : 4 + 2 * Real.log (4 * u) ≤ c * u := ((div_lt_iff₀ hu_pos).mp hcu).le
  change ∑ p ∈ P, (1 / (p : ℝ)) ≤ c * u
  linarith

/-! ### Part 2: Stirling upper bound `(e / n)^n ≤ C_S * √n / n!` -/

lemma stirling_exp_div_pow_le :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ n : ℕ, 1 ≤ n →
      (Real.exp 1 / (n : ℝ)) ^ n ≤ C_S * Real.sqrt (n : ℝ) / (Nat.factorial n : ℝ) := by
  have hlim := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hbdd := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall (0 : ℝ)
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max 1 (B * Real.sqrt 2), by positivity, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hseq_le : Stirling.stirlingSeq n ≤ B := by
    have hmem : Stirling.stirlingSeq n ∈ Metric.closedBall (0 : ℝ) B := hB ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact (le_abs_self _).trans hmem
  have hdef : Stirling.stirlingSeq n =
      (Nat.factorial n : ℝ) / (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := rfl
  rw [hdef, div_le_iff₀ (by positivity)] at hseq_le
  have hsqrt : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) (n : ℝ)
  rw [hsqrt] at hseq_le
  have hpow_inv : (Real.exp 1 / (n : ℝ)) ^ n = (((n : ℝ) / Real.exp 1) ^ n)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hpow_inv, le_div_iff₀ hfac_pos, inv_mul_le_iff₀ (by positivity)]
  calc (Nat.factorial n : ℝ)
      ≤ B * (Real.sqrt 2 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := hseq_le
    _ = (B * Real.sqrt 2) * (Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by ring
    _ ≤ max 1 (B * Real.sqrt 2) * (Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by
        apply mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
    _ = ((n : ℝ) / Real.exp 1) ^ n * (max 1 (B * Real.sqrt 2) * Real.sqrt (n : ℝ)) := by ring

/-! ### Part 3: Elementary Gaussian circle integral bound -/

lemma gaussian_circle_integral_le {r : ℕ} (hr : 1 ≤ r) :
    ∫ θ in (-Real.pi)..Real.pi,
      θ ^ 2 * Real.exp (-2 * (r : ℝ) * (θ / Real.pi) ^ 2) ≤
      (2 + Real.pi ^ 4) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsr_pos : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_gt1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  let a : ℝ := 1 / Real.sqrt (r : ℝ)
  have ha_pos : 0 < a := by positivity
  have ha_le_pi : a ≤ Real.pi := by
    have h1 : 1 ≤ Real.sqrt (r : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hr)
    have h2 : a ≤ 1 := (div_le_one hsr_pos).mpr h1
    linarith
  let f : ℝ → ℝ := fun θ => θ ^ 2 * Real.exp (-2 * (r : ℝ) * (θ / Real.pi) ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hsplit1 : ∫ θ in (-Real.pi)..Real.pi, f θ =
      (∫ θ in (-Real.pi)..(-a), f θ) + (∫ θ in (-a)..a, f θ) + (∫ θ in a..Real.pi, f θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) (-a))
      (hf_cont.intervalIntegrable (μ := volume) (-a) a)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) a)
      (hf_cont.intervalIntegrable (μ := volume) a Real.pi)
    linarith
  have hmid : ∫ θ in (-a)..a, f θ ≤ 2 / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
    have hpt' : ∀ θ ∈ Set.Icc (-a) a, f θ ≤ a ^ 2 := by
      intro θ hθ
      have hsq : θ ^ 2 ≤ a ^ 2 := by nlinarith [hθ.1, hθ.2]
      have hexp : Real.exp (-2 * (r : ℝ) * (θ / Real.pi) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (θ / Real.pi)]
      calc f θ ≤ a ^ 2 * 1 := mul_le_mul hsq hexp (Real.exp_pos _).le (sq_nonneg a)
        _ = a ^ 2 := mul_one _
    have hle := intervalIntegral.integral_mono_on (by linarith : -a ≤ a)
      (hf_cont.intervalIntegrable (μ := volume) (-a) a)
      (continuous_const.intervalIntegrable (μ := volume) (-a) a) hpt'
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    refine hle.trans_eq ?_
    have ha2 : a ^ 2 = 1 / (r : ℝ) := by
      dsimp only [a]; rw [div_pow, one_pow, Real.sq_sqrt hr_pos.le]
    calc (a - -a) * a ^ 2 = 2 * a * (1 / (r : ℝ)) := by rw [ha2]; ring
      _ = 2 / ((r : ℝ) * Real.sqrt (r : ℝ)) := by dsimp only [a]; ring
  have htail_pt : ∀ θ : ℝ, θ ≠ 0 →
      f θ ≤ (Real.pi ^ 4 / (2 * (r : ℝ) ^ 2)) * (θ ^ 2)⁻¹ := by
    intro θ hθ
    let u : ℝ := 2 * (r : ℝ) * (θ / Real.pi) ^ 2
    have hu_pos : 0 < u := by positivity
    have hexp_ge : u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hexp_neg : Real.exp (-u) ≤ 2 / u ^ 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
      linarith
    have hfu : f θ = θ ^ 2 * Real.exp (-u) := by
      dsimp only [f, u]; congr 2; ring
    rw [hfu]
    calc θ ^ 2 * Real.exp (-u) ≤ θ ^ 2 * (2 / u ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_neg (sq_nonneg θ)
      _ = (Real.pi ^ 4 / (2 * (r : ℝ) ^ 2)) * (θ ^ 2)⁻¹ := by
          dsimp only [u]
          field_simp [hθ, hr_pos.ne', hpi.ne']
  have hright : ∫ θ in a..Real.pi, f θ ≤ (Real.pi ^ 4 / 2) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
    have hcont_g : ContinuousOn (fun θ : ℝ => (Real.pi ^ 4 / (2 * (r : ℝ) ^ 2)) * (θ ^ 2)⁻¹)
        (Set.uIcc a Real.pi) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
      intro θ hθ
      rw [Set.uIcc_of_le ha_le_pi] at hθ
      exact pow_ne_zero 2 (ha_pos.trans_le hθ.1).ne'
    have hle := intervalIntegral.integral_mono_on ha_le_pi
      (hf_cont.intervalIntegrable (μ := volume) a Real.pi)
      (hcont_g.intervalIntegrable (μ := volume))
      (fun θ hθ => htail_pt θ (ha_pos.trans_le hθ.1).ne')
    rw [intervalIntegral.integral_const_mul] at hle
    have hinv_int : ∫ θ in a..Real.pi, (θ ^ 2)⁻¹ = a⁻¹ - Real.pi⁻¹ := by
      have hderiv : ∀ θ ∈ Set.uIcc a Real.pi,
          HasDerivAt (fun x : ℝ => -x⁻¹) (θ ^ 2)⁻¹ θ := by
        intro θ hθ
        rw [Set.uIcc_of_le ha_le_pi] at hθ
        have hne : θ ≠ 0 := (ha_pos.trans_le hθ.1).ne'
        simpa [neg_neg] using (hasDerivAt_inv hne).fun_neg
      have hint_inv : IntervalIntegrable (fun θ : ℝ => (θ ^ 2)⁻¹) volume a Real.pi := by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
        intro θ hθ
        rw [Set.uIcc_of_le ha_le_pi] at hθ
        exact pow_ne_zero 2 (ha_pos.trans_le hθ.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      ring
    rw [hinv_int] at hle
    refine hle.trans ?_
    have h1 : a⁻¹ - Real.pi⁻¹ ≤ Real.sqrt (r : ℝ) := by
      have : a⁻¹ = Real.sqrt (r : ℝ) := by dsimp only [a]; rw [one_div, inv_inv]
      rw [this]; linarith [inv_pos.mpr hpi]
    calc (Real.pi ^ 4 / (2 * (r : ℝ) ^ 2)) * (a⁻¹ - Real.pi⁻¹)
        ≤ (Real.pi ^ 4 / (2 * (r : ℝ) ^ 2)) * Real.sqrt (r : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.pi ^ 4 / 2) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
          have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
          field_simp [hr_pos.ne', hsr_pos.ne']
          nlinarith [hsq]
  have hleft : ∫ θ in (-Real.pi)..(-a), f θ = ∫ θ in a..Real.pi, f θ := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := a) (b := Real.pi)
    have heven : ∀ θ : ℝ, f (-θ) = f θ := by
      intro θ; dsimp only [f]; ring_nf
    simpa [heven] using hcomp.symm
  rw [hsplit1, hleft]
  calc (∫ θ in a..Real.pi, f θ) + (∫ θ in (-a)..a, f θ) + (∫ θ in a..Real.pi, f θ)
      ≤ (Real.pi ^ 4 / 2) / ((r : ℝ) * Real.sqrt (r : ℝ)) +
        2 / ((r : ℝ) * Real.sqrt (r : ℝ)) +
        (Real.pi ^ 4 / 2) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by linarith
    _ = (2 + Real.pi ^ 4) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by ring

/-! ### Part 4: Quadratic Cauchy Taylor Remainder Bound -/

lemma holo_taylor2_bound {R1 Rrad Ropen K1 : ℝ}
    (hR1_pos : 0 < R1) (hR1_lt : R1 < Rrad) (hRrad_lt : Rrad < Ropen) (hK1 : 0 ≤ K1)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) Ropen))
    (hF_bd : ∀ w : ℂ, ‖w‖ ≤ Rrad → ‖F w‖ ≤ K1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ R1) :
    ∃ c1 : ℂ, ∀ ξ : ℂ, ‖ξ‖ ≤ R1 →
      ‖F ξ - F (α : ℂ) - c1 * (ξ - (α : ℂ))‖ ≤
        (Rrad * K1 / (Rrad - R1) ^ 3) * ‖ξ - (α : ℂ)‖ ^ 2 := by
  have hRrad_pos : 0 < Rrad := hR1_pos.trans hR1_lt
  have hδ : 0 < Rrad - R1 := sub_pos.mpr hR1_lt
  have hcb_sub : Metric.closedBall (0 : ℂ) Rrad ⊆ Metric.ball (0 : ℂ) Ropen :=
    Metric.closedBall_subset_ball hRrad_lt
  have hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) Rrad) :=
    (hF_diff.mono hcb_sub).continuousOn
  have hF_da : ∀ z ∈ Metric.ball (0 : ℂ) Rrad \ (∅ : Set ℂ), DifferentiableAt ℂ F z := by
    intro z hz
    exact (hF_diff z (Metric.ball_subset_ball hRrad_lt.le hz.1)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hRrad_lt.le hz.1))
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let c1 : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - (α : ℂ)) ^ 2
  refine ⟨c1, ?_⟩
  intro ξ hξ
  have hα_ball : (α : ℂ) ∈ Metric.ball (0 : ℂ) Rrad := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0]
    exact hα1.trans_lt hR1_lt
  have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) Rrad := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hξ.trans_lt hR1_lt
  have hCF_ξ := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hξ_ball hF_cont hF_da
  have hCF_α := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hα_ball hF_cont hF_da
  have hFξ : F ξ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - ξ) := by
    have h1 : (∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - ξ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * F ξ := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hCF_ξ
    rw [h1, inv_mul_cancel_left₀ h2piI]
  have hFα : F (α : ℂ) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - (α : ℂ)) := by
    have h1 : (∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - (α : ℂ))) =
        (2 * (Real.pi : ℂ) * Complex.I) * F (α : ℂ) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hCF_α
    rw [h1, inv_mul_cancel_left₀ h2piI]
  have hF_sph : ContinuousOn F (Metric.sphere (0 : ℂ) Rrad) :=
    hF_cont.mono Metric.sphere_subset_closedBall
  have hw_sub_ne : ∀ u : ℂ, ‖u‖ ≤ R1 → ∀ w ∈ Metric.sphere (0 : ℂ) Rrad,
      Rrad - R1 ≤ ‖w - u‖ := by
    intro u hu w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have h := norm_sub_norm_le w u
    linarith
  have hα_norm : ‖(α : ℂ)‖ ≤ R1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0]
  have hint1 : CircleIntegrable (fun w => F w / (w - ξ)) 0 Rrad :=
    (hF_sph.div (continuousOn_id.sub continuousOn_const)
      (fun w hw => norm_pos_iff.mp (hδ.trans_le (hw_sub_ne ξ hξ w hw)))).circleIntegrable hRrad_pos.le
  have hint2 : CircleIntegrable (fun w => F w / (w - (α : ℂ))) 0 Rrad :=
    (hF_sph.div (continuousOn_id.sub continuousOn_const)
      (fun w hw => norm_pos_iff.mp (hδ.trans_le (hw_sub_ne (α : ℂ) hα_norm w hw)))).circleIntegrable hRrad_pos.le
  have hint3 : CircleIntegrable (fun w => F w / (w - (α : ℂ)) ^ 2) 0 Rrad :=
    (hF_sph.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero 2 (norm_pos_iff.mp (hδ.trans_le (hw_sub_ne (α : ℂ) hα_norm w hw))))).circleIntegrable hRrad_pos.le
  have hint3' : CircleIntegrable (fun w => (ξ - (α : ℂ)) * (F w / (w - (α : ℂ)) ^ 2)) 0 Rrad :=
    hint3.const_mul _
  have hint12 : CircleIntegrable (fun w => F w / (w - ξ) - F w / (w - (α : ℂ))) 0 Rrad :=
    hint1.sub hint2
  have hcomb : F ξ - F (α : ℂ) - c1 * (ξ - (α : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (ξ - (α : ℂ)) ^ 2 *
        ∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / ((w - (α : ℂ)) ^ 2 * (w - ξ)) := by
    rw [hFξ, hFα]
    dsimp only [c1]
    have h1 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - ξ)) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - (α : ℂ))) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - (α : ℂ)) ^ 2) *
          (ξ - (α : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - ξ)) -
           (∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - (α : ℂ))) -
           (ξ - (α : ℂ)) * (∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - (α : ℂ)) ^ 2)) := by ring
    rw [h1, ← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hint1 hint2]
    have hsub2 := (circleIntegral.integral_sub hint12 hint3').symm
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / (w - ξ) - F w / (w - (α : ℂ))) -
          ∮ (w : ℂ) in C((0 : ℂ), Rrad), (ξ - (α : ℂ)) * (F w / (w - (α : ℂ)) ^ 2)) = _
    rw [hsub2]
    have hinner : (∮ (w : ℂ) in C((0 : ℂ), Rrad),
          F w / (w - ξ) - F w / (w - (α : ℂ)) - (ξ - (α : ℂ)) * (F w / (w - (α : ℂ)) ^ 2)) =
        (ξ - (α : ℂ)) ^ 2 * ∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / ((w - (α : ℂ)) ^ 2 * (w - ξ)) := by
      rw [← circleIntegral.integral_const_mul]
      apply circleIntegral.integral_congr hRrad_pos.le
      intro w hw
      have hwξ : w - ξ ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hw_sub_ne ξ hξ w hw))
      have hwα : w - (α : ℂ) ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hw_sub_ne (α : ℂ) hα_norm w hw))
      have hker : F w / (w - ξ) - F w / (w - (α : ℂ)) - (ξ - (α : ℂ)) * (F w / (w - (α : ℂ)) ^ 2) =
          (ξ - (α : ℂ)) ^ 2 * (F w / ((w - (α : ℂ)) ^ 2 * (w - ξ))) := by
        field_simp [hwξ, hwα]; ring
      exact hker
    rw [hinner, ← mul_assoc]
  rw [hcomb, norm_mul, norm_mul, norm_inv, norm_pow]
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [h2pi_norm]
  have hint_bd : ‖∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / ((w - (α : ℂ)) ^ 2 * (w - ξ))‖ ≤
      2 * Real.pi * Rrad * (K1 / (Rrad - R1) ^ 3) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hRrad_pos.le ?_
    intro w hw
    have hw_norm : ‖w‖ ≤ Rrad := by
      rw [Metric.mem_sphere, dist_zero_right] at hw; exact hw.le
    have hden_ge : (Rrad - R1) ^ 3 ≤ ‖(w - (α : ℂ)) ^ 2 * (w - ξ)‖ := by
      rw [norm_mul, norm_pow]
      have h1 := hw_sub_ne (α : ℂ) hα_norm w hw
      have h2 := hw_sub_ne ξ hξ w hw
      calc (Rrad - R1) ^ 3 = (Rrad - R1) ^ 2 * (Rrad - R1) := by ring
        _ ≤ ‖w - (α : ℂ)‖ ^ 2 * ‖w - ξ‖ :=
          mul_le_mul (pow_le_pow_left₀ hδ.le h1 2) h2 hδ.le (sq_nonneg _)
    rw [norm_div]
    exact div_le_div₀ hK1 (hF_bd w hw_norm) (pow_pos hδ 3) hden_ge
  calc (2 * Real.pi)⁻¹ * ‖ξ - (α : ℂ)‖ ^ 2 *
        ‖∮ (w : ℂ) in C((0 : ℂ), Rrad), F w / ((w - (α : ℂ)) ^ 2 * (w - ξ))‖
      ≤ (2 * Real.pi)⁻¹ * ‖ξ - (α : ℂ)‖ ^ 2 * (2 * Real.pi * Rrad * (K1 / (Rrad - R1) ^ 3)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (Rrad * K1 / (Rrad - R1) ^ 3) * ‖ξ - (α : ℂ)‖ ^ 2 := by
        field_simp [Real.pi_ne_zero]

/-! ### Part 5: Circle Fourier Average Identities -/

def circleAvg (g : ℂ → ℂ) (ρ : ℝ) (m : ℕ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi,
      g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m)

lemma circleAvg_exp_int (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ite_true,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · rw [ite_eq_right hk]
    have hne : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have heq : (fun θ : ℝ => Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) =
        (fun θ : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ))) := by
      ext θ; congr 1; ring
    rw [heq, integral_exp_mul_complex hne]
    have h1 : Complex.exp ((k : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : (k : ℂ) * Complex.I * (Real.pi : ℂ) =
          (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [h1]

lemma circleAvg_monomial {ρ : ℝ} (hρ : 0 < ρ) (k m : ℕ) :
    circleAvg (fun ξ => ξ ^ k) ρ m = if k = m then 1 else 0 := by
  unfold circleAvg
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hterm : ∀ θ : ℝ,
      ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
        (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m) =
      ((ρ : ℂ) ^ k * ((ρ : ℂ)⁻¹ ^ m)) *
        Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
    intro θ
    rw [mul_pow, mul_inv, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp ((m : ℂ) * -((θ : ℂ) * Complex.I)) =
        Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (ρ : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
          ((ρ : ℂ)⁻¹ ^ m * Complex.exp ((m : ℂ) * -((θ : ℂ) * Complex.I)))
        = ((ρ : ℂ) ^ k * (ρ : ℂ)⁻¹ ^ m) *
          (Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp ((m : ℂ) * -((θ : ℂ) * Complex.I))) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hterm]
  rw [intervalIntegral.integral_const_mul, circleAvg_exp_int]
  by_cases hkm : k = m
  · subst hkm
    simp only [sub_self, ite_true]
    have hρk : (ρ : ℂ) ^ k * (ρ : ℂ)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hρC, one_pow]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    rw [hρk, one_mul, inv_mul_cancel₀ h2pi]
  · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkm)
    simp [hkm, hne]

lemma intervalIntegrable_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ => ∑ i ∈ s, f i θ) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x t)
    have hft : IntervalIntegrable (fun θ => ∑ i ∈ t, f i θ) volume a b :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 : (fun θ => ∑ i ∈ insert x t, f i θ) = (fun θ => f x θ + ∑ i ∈ t, f i θ) := by
      ext θ; exact Finset.sum_insert hxt
    rw [h1]; exact hfx.add hft

lemma intervalIntegral_finset_sum_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x t)
    have hft : IntervalIntegrable (fun θ => ∑ i ∈ t, f i θ) volume a b :=
      intervalIntegrable_finset_sum_aux t f a b (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 : (fun θ => ∑ i ∈ insert x t, f i θ) = (fun θ => f x θ + ∑ i ∈ t, f i θ) := by
      ext θ; exact Finset.sum_insert hxt
    rw [h1, intervalIntegral.integral_add hfx hft,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hxt]

lemma circleAvg_poly {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ) (d : ι → ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    circleAvg (fun ξ => ∑ i ∈ s, c i * ξ ^ d i) ρ m =
      ∑ i ∈ s, if d i = m then c i else 0 := by
  unfold circleAvg
  have hsum : (fun θ : ℝ => (∑ i ∈ s, c i * ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ d i) *
      (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m)) =
      (fun θ : ℝ => ∑ i ∈ s, c i * (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ d i *
        (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m))) := by
    ext θ; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum, intervalIntegral_finset_sum_aux]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
    have hm := circleAvg_monomial hρ (d i) m
    unfold circleAvg at hm
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (c i * ∫ θ in (-Real.pi)..Real.pi,
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ d i *
              (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m))
        = c i * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ d i *
              (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m)) := by ring
      _ = c i * (if d i = m then 1 else 0) := by rw [hm]
      _ = if d i = m then c i else 0 := by split_ifs <;> ring
  · intro i _
    have hcont : Continuous (fun θ : ℝ => c i * (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ d i *
        (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m))) := by
      have hne : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := fun θ =>
        mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
      fun_prop (disch := assumption)
    exact hcont.intervalIntegrable _ _

lemma circleAvg_exp {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (m : ℕ) :
    circleAvg (fun ξ => Complex.exp (ξ * (a : ℂ))) ρ m =
      (((a ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ)) := by
  let z : ℝ → ℂ := fun θ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ∀ θ : ℝ, ‖z θ‖ = ρ := by
    intro θ; dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_ne : ∀ θ : ℝ, z θ ≠ 0 := fun θ => norm_pos_iff.mp (by rw [hz_norm]; exact hρ)
  let term : ℕ → ℝ → ℂ := fun k θ =>
    (((a ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) * (z θ ^ k * (z θ)⁻¹ ^ m)
  have hterm_cont : ∀ k : ℕ, Continuous (term k) := by
    intro k; dsimp only [term, z]
    have hne : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := hz_ne
    fun_prop (disch := assumption)
  have hterm_bd : ∀ k : ℕ, ∀ θ : ℝ, ‖term k θ‖ ≤
      (|a| * ρ) ^ k / (Nat.factorial k : ℝ) * ρ⁻¹ ^ m := by
    intro k θ
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, hz_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos k : (0 : ℝ) < (Nat.factorial k : ℝ))]
    rw [mul_pow]; ring_nf; rfl
  have hsum_bd : Summable (fun k : ℕ => (|a| * ρ) ^ k / (Nat.factorial k : ℝ) * ρ⁻¹ ^ m) :=
    (Real.summable_pow_div_factorial (|a| * ρ)).mul_right _
  have hhasSum : ∀ θ : ℝ, HasSum (fun k => term k θ)
      (Complex.exp (z θ * (a : ℂ)) * (z θ)⁻¹ ^ m) := by
    intro θ
    have hexp : HasSum (fun k : ℕ => (z θ * (a : ℂ)) ^ k / (Nat.factorial k : ℂ))
        (Complex.exp (z θ * (a : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (z θ * (a : ℂ))
    have hmul := hexp.mul_right ((z θ)⁻¹ ^ m)
    refine hmul.congr_fun fun k => ?_
    dsimp only [term]
    rw [mul_pow]
    push_cast
    ring
  have hint_tsum : HasSum (fun k : ℕ => ∫ θ in (-Real.pi)..Real.pi, term k θ)
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp (z θ * (a : ℂ)) * (z θ)⁻¹ ^ m) := by
    exact intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => (|a| * ρ) ^ k / (Nat.factorial k : ℝ) * ρ⁻¹ ^ m)
      (fun k => (hterm_cont k).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall fun θ _ => hterm_bd k θ)
      (Filter.Eventually.of_forall fun _ _ => hsum_bd)
      (continuous_const.intervalIntegrable _ _)
      (Filter.Eventually.of_forall fun θ _ => hhasSum θ)
  unfold circleAvg
  change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (z θ * (a : ℂ)) * (z θ)⁻¹ ^ m = _
  rw [← hint_tsum.tsum_eq, ← tsum_mul_left]
  have hterm_val : ∀ k : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, term k θ) =
      if k = m then (((a ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ)) else 0 := by
    intro k
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul]
    have hm := circleAvg_monomial hρ k m
    unfold circleAvg at hm
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ((((a ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) *
            ∫ θ in (-Real.pi)..Real.pi, z θ ^ k * (z θ)⁻¹ ^ m)
        = (((a ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, z θ ^ k * (z θ)⁻¹ ^ m) := by ring
      _ = (((a ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) * (if k = m then 1 else 0) := by rw [hm]
      _ = if k = m then (((a ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ)) else 0 := by
          split_ifs with h
          · subst h; ring
          · ring
  simp_rw [hterm_val]
  rw [tsum_ite_eq]

lemma circleAvg_mul_exp {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (m : ℕ) :
    circleAvg (fun ξ => ξ * Complex.exp (ξ * (a : ℂ))) ρ (m + 1) =
      (((a ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ)) := by
  have hEq : circleAvg (fun ξ => ξ * Complex.exp (ξ * (a : ℂ))) ρ (m + 1) =
      circleAvg (fun ξ => Complex.exp (ξ * (a : ℂ))) ρ m := by
    unfold circleAvg
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    have hne : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
    rw [pow_succ']
    calc (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (a : ℂ)) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m)
        = ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
          (Complex.exp ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (a : ℂ)) *
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m) := by ring
      _ = Complex.exp ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (a : ℂ)) *
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m := by
          rw [mul_inv_cancel₀ hne, one_mul]
  rw [hEq, circleAvg_exp hρ a m]

lemma circleAvg_shift_pow {ρ : ℝ} (hρ : 0 < ρ) (g : ℂ → ℂ) (k m : ℕ) :
    circleAvg (fun ξ => ξ ^ k * g ξ) ρ (m + k) = circleAvg g ρ m := by
  unfold circleAvg
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have hne : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
  rw [pow_add]
  calc ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
        g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ k)
      = (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) ^ k *
        (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m) := by
          rw [mul_pow]; ring
    _ = g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m := by
          rw [mul_inv_cancel₀ hne, one_pow, one_mul]

/-- For a function `h` holomorphic on `Metric.ball 0 Ropen` with `0 < ρ < Ropen`,
`circleAvg h ρ 0 = h 0` by Cauchy's integral formula. -/
lemma circleAvg_holo_zero {ρ Ropen : ℝ} (hρ : 0 < ρ) (hρlt : ρ < Ropen)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) Ropen)) :
    circleAvg h ρ 0 = h 0 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by simpa [Metric.mem_ball] using hρ
  have hcb : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) Ropen :=
    Metric.closedBall_subset_ball hρlt
  have hcont : ContinuousOn h (Metric.closedBall (0 : ℂ) ρ) := (hh.mono hcb).continuousOn
  have hda : ∀ z ∈ Metric.ball (0 : ℂ) ρ \ (∅ : Set ℂ), DifferentiableAt ℂ h z := by
    intro z hz
    exact (hh z (Metric.ball_subset_ball hρlt.le hz.1)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hρlt.le hz.1))
  have hCF := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty h0_mem hcont hda
  have hci : (∮ (z : ℂ) in C((0 : ℂ), ρ), (z - 0)⁻¹ • h z) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [deriv_circleMap, circleMap, zero_add, sub_zero, smul_eq_mul, smul_eq_mul]
    have hne : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
    have h1 : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
        (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
          h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
        (Complex.I * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by ring
    rw [h1, mul_inv_cancel₀ hne, one_mul]
  have hper : Function.Periodic (fun θ : ℝ => h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (2 * Real.pi) := by
    intro θ
    dsimp only
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hshift : ∫ θ in (-Real.pi)..Real.pi, h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using h1
  unfold circleAvg
  simp only [pow_zero, mul_one]
  rw [hshift]
  rw [hci, smul_eq_mul] at hCF
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hmul : ∫ θ in (0 : ℝ)..(2 * Real.pi), h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * h 0 := by
    apply mul_left_cancel₀ hI
    calc Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        = (2 * (Real.pi : ℂ) * Complex.I) * h 0 := hCF
      _ = Complex.I * (((2 * Real.pi : ℝ) : ℂ) * h 0) := by push_cast; ring
  rw [hmul, inv_mul_cancel_left₀ h2pi]

/-! ### Part 6: Main Cauchy Coefficient Extraction Bound -/

lemma circleAvg_sub_const_linear_eq {mX α : ℝ} (hmX : 0 < mX) {r' : ℕ} (hr' : 1 ≤ r')
    (hα_def : α = (r' : ℝ) / mX)
    {F : ℂ → ℂ} (hF_cont : ContinuousOn F (Metric.sphere (0 : ℂ) α)) (c1 : ℂ) :
    circleAvg (fun ξ => Complex.exp (ξ * (mX : ℂ)) * F ξ) α r' -
      (((mX ^ r' / (Nat.factorial r' : ℝ) : ℝ) : ℂ)) * F (α : ℂ) =
    circleAvg (fun ξ => Complex.exp (ξ * (mX : ℂ)) * (F ξ - F (α : ℂ) - c1 * (ξ - (α : ℂ)))) α r' := by
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'
  have hα_pos : 0 < α := by rw [hα_def]; exact div_pos hr'_pos hmX
  let z : ℝ → ℂ := fun θ => (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_ne : ∀ θ : ℝ, z θ ≠ 0 := fun θ =>
    mul_ne_zero (by exact_mod_cast hα_pos.ne') (Complex.exp_ne_zero _)
  have hz_cont : Continuous z := by dsimp only [z]; fun_prop
  have hz_sph : ∀ θ : ℝ, z θ ∈ Metric.sphere (0 : ℂ) α := fun θ => by
    dsimp only [z]
    rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hα_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
  let w : ℝ → ℂ := fun θ => Complex.exp (z θ * (mX : ℂ)) * (z θ)⁻¹ ^ r'
  have hw_cont : Continuous w := by
    dsimp only [w, z]
    have hne := hz_ne
    fun_prop (disch := assumption)
  have hF_comp : Continuous (fun θ => F (z θ)) := hF_cont.comp_continuous hz_cont hz_sph
  have h1_int : IntervalIntegrable (fun θ => F (z θ) * w θ) volume (-Real.pi) Real.pi :=
    (hF_comp.mul hw_cont).intervalIntegrable _ _
  have h2_int : IntervalIntegrable (fun θ => F (α : ℂ) * w θ) volume (-Real.pi) Real.pi :=
    (continuous_const.mul hw_cont).intervalIntegrable _ _
  have h3_int : IntervalIntegrable (fun θ => c1 * (z θ - (α : ℂ)) * w θ) volume (-Real.pi) Real.pi :=
    ((continuous_const.mul (hz_cont.sub continuous_const)).mul hw_cont).intervalIntegrable _ _
  have h12_int : IntervalIntegrable (fun θ => (F (z θ) - F (α : ℂ)) * w θ) volume (-Real.pi) Real.pi := by
    have heq : (fun θ => (F (z θ) - F (α : ℂ)) * w θ) = (fun θ => F (z θ) * w θ - F (α : ℂ) * w θ) := by
      ext θ; ring
    rw [heq]; exact h1_int.sub h2_int
  have hI_const : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, F (α : ℂ) * w θ =
      (((mX ^ r' / (Nat.factorial r' : ℝ) : ℝ) : ℂ)) * F (α : ℂ) := by
    rw [intervalIntegral.integral_const_mul]
    have hexp := circleAvg_exp hα_pos mX r'
    unfold circleAvg at hexp
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (F (α : ℂ) * ∫ θ in (-Real.pi)..Real.pi, w θ) = _
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (F (α : ℂ) * ∫ θ in (-Real.pi)..Real.pi, w θ)
        = F (α : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, w θ) := by ring
      _ = F (α : ℂ) * (((mX ^ r' / (Nat.factorial r' : ℝ) : ℝ) : ℂ)) := by rw [hexp]
      _ = _ := by ring
  have hI_lin : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, c1 * (z θ - (α : ℂ)) * w θ = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr')
    have hsplit : (fun θ => c1 * (z θ - (α : ℂ)) * w θ) =
        (fun θ => c1 * (z θ * w θ) - (c1 * (α : ℂ)) * w θ) := by ext θ; ring
    have ha_int : IntervalIntegrable (fun θ => c1 * (z θ * w θ)) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hz_cont.mul hw_cont)).intervalIntegrable _ _
    have hb_int : IntervalIntegrable (fun θ => (c1 * (α : ℂ)) * w θ) volume (-Real.pi) Real.pi :=
      (continuous_const.mul hw_cont).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_sub ha_int hb_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_sub]
    have hm1 := circleAvg_mul_exp hα_pos mX k
    have hm2 := circleAvg_exp hα_pos mX (k + 1)
    unfold circleAvg at hm1 hm2
    have hzw : (fun θ => z θ * w θ) =
        (fun θ => z θ * Complex.exp (z θ * (mX : ℂ)) * (z θ)⁻¹ ^ (k + 1)) := by
      ext θ; dsimp only [w]; rw [Nat.succ_eq_add_one]; ring
    rw [hzw]
    have hA : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (c1 * ∫ θ in (-Real.pi)..Real.pi,
        z θ * Complex.exp (z θ * (mX : ℂ)) * (z θ)⁻¹ ^ (k + 1)) =
        c1 * (((mX ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) := by
      calc _ = c1 * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
            z θ * Complex.exp (z θ * (mX : ℂ)) * (z θ)⁻¹ ^ (k + 1)) := by ring
        _ = c1 * _ := by rw [hm1]
    have hB : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((c1 * (α : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, w θ) =
        (c1 * (α : ℂ)) * (((mX ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) : ℝ) : ℂ)) := by
      calc _ = (c1 * (α : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, w θ) := by ring
        _ = (c1 * (α : ℂ)) * _ := by rw [hm2]
    rw [hA, hB]
    have hcancel : (α : ℂ) * (((mX ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) : ℝ) : ℂ)) =
        (((mX ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ)) := by
      have hreal : α * (mX ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) =
          mX ^ k / (Nat.factorial k : ℝ) := by
        rw [hα_def, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        field_simp [hmX.ne', hk1, hfk]
      exact_mod_cast hreal
    rw [mul_assoc, hcancel, sub_self]
  have hLHS : circleAvg (fun ξ => Complex.exp (ξ * (mX : ℂ)) * F ξ) α r' =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, F (z θ) * w θ := by
    unfold circleAvg; congr 1; apply intervalIntegral.integral_congr; intro θ _; dsimp only [w, z]; ring
  have hRHS : circleAvg (fun ξ => Complex.exp (ξ * (mX : ℂ)) * (F ξ - F (α : ℂ) - c1 * (ξ - (α : ℂ)))) α r' =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ((F (z θ) - F (α : ℂ)) * w θ - c1 * (z θ - (α : ℂ)) * w θ) := by
    unfold circleAvg; congr 1; apply intervalIntegral.integral_congr; intro θ _; dsimp only [w, z]; ring
  rw [hLHS, hRHS, ← hI_const]
  rw [show ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, F (z θ) * w θ) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, F (α : ℂ) * w θ) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, F (z θ) * w θ) -
       ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, F (α : ℂ) * w θ)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, c1 * (z θ - (α : ℂ)) * w θ) by
      rw [hI_lin, sub_zero]]
  rw [← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub h1_int h2_int]
  have heq12 : (fun θ => F (z θ) * w θ - F (α : ℂ) * w θ) =
      (fun θ => (F (z θ) - F (α : ℂ)) * w θ) := by ext θ; ring
  rw [heq12, ← intervalIntegral.integral_sub h12_int h3_int]

lemma circle_exp_pointwise_bound {mX : ℝ} (hmX : 0 < mX) {r' : ℕ} (hr' : 1 ≤ r')
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    let α : ℝ := (r' : ℝ) / mX
    let ξ : ℂ := (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ‖ξ - (α : ℂ)‖ ^ 2 ≤ α ^ 2 * θ ^ 2 ∧
    ‖Complex.exp (ξ * (mX : ℂ))‖ ≤
      Real.exp (r' : ℝ) * Real.exp (-2 * (r' : ℝ) * (θ / Real.pi) ^ 2) := by
  intro α ξ
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'
  have hα_pos : 0 < α := div_pos hr'_pos hmX
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  constructor
  · have hfac : ξ - (α : ℂ) = (α : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) := by
      dsimp only [ξ]; ring
    rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg α)
    have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
      nlinarith [Real.cos_sq_add_sin_sq θ, hcos]
    rw [hsq]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  · rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre : (ξ * (mX : ℂ)).re = (r' : ℝ) * Real.cos θ := by
      dsimp only [ξ, α]
      have hmC : (mX : ℂ) ≠ 0 := by exact_mod_cast hmX.ne'
      have h1 : (((r' : ℝ) / mX : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (mX : ℂ) =
          (r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        push_cast; field_simp [hmC]
      rw [h1]
      simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [hre, hcos]
    have hsin_lb : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
      have habs : |θ| / 2 ≤ Real.pi / 2 := by
        have : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1, hθ.2⟩
        linarith
      have hml := Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) habs
      have heq : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
        rcases le_total 0 θ with h0 | h0
        · rw [abs_of_nonneg h0,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2]))]
        · rw [abs_of_nonpos h0, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg,
            abs_of_nonpos (by
              have h1 : 0 ≤ Real.sin (-(θ / 2)) :=
                Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1])
              rw [Real.sin_neg] at h1; linarith)]
      rw [heq]
      calc |θ| / Real.pi = 2 / Real.pi * (|θ| / 2) := by ring
        _ ≤ Real.sin (|θ| / 2) := hml
    have hsin2_lb : (θ / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      have h1 : (|θ| / Real.pi) ^ 2 ≤ |Real.sin (θ / 2)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lb 2
      rw [div_pow, sq_abs, sq_abs] at h1
      simpa [div_pow] using h1
    nlinarith

/-- General saddle-point circle integral estimate for `r' ≥ 1` (`α = r' / mX ≤ R1`). -/
lemma circleAvg_exp_mul_holo_sub_main {R1 Rrad Ropen K1 mX : ℝ}
    (hR1_pos : 0 < R1) (hR1_lt : R1 < Rrad) (hRrad_lt : Rrad < Ropen) (hK1 : 0 ≤ K1)
    (hmX : 0 < mX)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) Ropen))
    (hF_bd : ∀ w : ℂ, ‖w‖ ≤ Rrad → ‖F w‖ ≤ K1)
    {r' : ℕ} (hr' : 1 ≤ r') (hα1 : (r' : ℝ) / mX ≤ R1) :
    let α : ℝ := (r' : ℝ) / mX
    ‖circleAvg (fun ξ => Complex.exp (ξ * (mX : ℂ)) * F ξ) α r' -
      (((mX ^ r' / (Nat.factorial r' : ℝ) : ℝ) : ℂ)) * F (α : ℂ)‖ ≤
      (Rrad * K1 / (Rrad - R1) ^ 3) * ((2 + Real.pi ^ 4) / (2 * Real.pi)) *
        (Real.exp 1 / (r' : ℝ)) ^ r' * (mX ^ r' / ((r' : ℝ) * Real.sqrt (r' : ℝ))) *
        ((r' : ℝ) ^ 2 / mX ^ 2) := by
  intro α
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'
  have hα_pos : 0 < α := div_pos hr'_pos hmX
  obtain ⟨c1, hc1⟩ := holo_taylor2_bound hR1_pos hR1_lt hRrad_lt hK1 hF_diff hF_bd hα_pos.le hα1
  have hF_sph : ContinuousOn F (Metric.sphere (0 : ℂ) α) := by
    have hsub : Metric.sphere (0 : ℂ) α ⊆ Metric.ball (0 : ℂ) Ropen := fun w hw => by
      rw [Metric.mem_sphere, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right, hw]
      exact hα1.trans_lt (hR1_lt.trans hRrad_lt)
    exact (hF_diff.mono hsub).continuousOn
  rw [circleAvg_sub_const_linear_eq hmX hr' rfl hF_sph c1]
  unfold circleAvg
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos two_pos Real.pi_pos)]
  let M2 : ℝ := Rrad * K1 / (Rrad - R1) ^ 3
  have hM2_nn : 0 ≤ M2 := by
    dsimp only [M2]
    exact div_nonneg (mul_nonneg (hR1_pos.trans hR1_lt).le hK1) (pow_nonneg (sub_pos.mpr hR1_lt).le 3)
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖Complex.exp (((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (mX : ℂ)) *
        (F ((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - F (α : ℂ) -
          c1 * ((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (α : ℂ))) *
        (((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ r')‖ ≤
      (M2 * Real.exp (r' : ℝ) * α ^ 2 / α ^ r') *
        (θ ^ 2 * Real.exp (-2 * (r' : ℝ) * (θ / Real.pi) ^ 2)) := by
    intro θ hθ
    let ξ : ℂ := (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hξ_norm : ‖ξ‖ = α := by
      dsimp only [ξ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hR2_le : ‖F ξ - F (α : ℂ) - c1 * (ξ - (α : ℂ))‖ ≤ M2 * ‖ξ - (α : ℂ)‖ ^ 2 :=
      hc1 ξ (by rw [hξ_norm]; exact hα1)
    have ⟨hsub2, hexp_le⟩ := circle_exp_pointwise_bound hmX hr' hθ
    rw [norm_mul, norm_mul, norm_pow, norm_inv, hξ_norm]
    calc ‖Complex.exp (ξ * (mX : ℂ))‖ * ‖F ξ - F (α : ℂ) - c1 * (ξ - (α : ℂ))‖ * α⁻¹ ^ r'
        ≤ (Real.exp (r' : ℝ) * Real.exp (-2 * (r' : ℝ) * (θ / Real.pi) ^ 2)) *
          (M2 * (α ^ 2 * θ ^ 2)) * α⁻¹ ^ r' := by
            gcongr
            exact hR2_le.trans (mul_le_mul_of_nonneg_left hsub2 hM2_nn)
      _ = (M2 * Real.exp (r' : ℝ) * α ^ 2 / α ^ r') *
          (θ ^ 2 * Real.exp (-2 * (r' : ℝ) * (θ / Real.pi) ^ 2)) := by
            rw [inv_pow]; ring
  have hint_le : ‖∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (mX : ℂ)) *
        (F ((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - F (α : ℂ) -
          c1 * ((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (α : ℂ))) *
        (((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ r')‖ ≤
      ∫ θ in (-Real.pi)..Real.pi,
        (M2 * Real.exp (r' : ℝ) * α ^ 2 / α ^ r') *
          (θ ^ 2 * Real.exp (-2 * (r' : ℝ) * (θ / Real.pi) ^ 2)) := by
    have hcont_rhs : Continuous (fun θ : ℝ =>
        (M2 * Real.exp (r' : ℝ) * α ^ 2 / α ^ r') *
          (θ ^ 2 * Real.exp (-2 * (r' : ℝ) * (θ / Real.pi) ^ 2))) := by fun_prop
    exact intervalIntegral.norm_integral_le_of_norm_le
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
      (Filter.Eventually.of_forall fun θ hθ => hpt θ (Set.Ioc_subset_Icc_self hθ))
      (hcont_rhs.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hint_le
  have hg := gaussian_circle_integral_le hr'
  have hconst_nn : 0 ≤ M2 * Real.exp (r' : ℝ) * α ^ 2 / α ^ r' := by positivity
  have hexp_pow : Real.exp (r' : ℝ) / α ^ r' = (Real.exp 1 / (r' : ℝ)) ^ r' * mX ^ r' := by
    have h1 : Real.exp (r' : ℝ) = (Real.exp 1) ^ r' := by rw [← Real.exp_nat_mul, mul_one]
    rw [h1]
    dsimp only [α]
    rw [div_pow, div_pow]
    field_simp [hmX.ne', hr'_pos.ne']
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, _‖
      ≤ (2 * Real.pi)⁻¹ * ((M2 * Real.exp (r' : ℝ) * α ^ 2 / α ^ r') *
          ((2 + Real.pi ^ 4) / ((r' : ℝ) * Real.sqrt (r' : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hint_le.trans (mul_le_mul_of_nonneg_left hg hconst_nn)
    _ = M2 * ((2 + Real.pi ^ 4) / (2 * Real.pi)) * (Real.exp (r' : ℝ) / α ^ r') *
        (α ^ 2 / ((r' : ℝ) * Real.sqrt (r' : ℝ))) := by ring
    _ = M2 * ((2 + Real.pi ^ 4) / (2 * Real.pi)) *
        ((Real.exp 1 / (r' : ℝ)) ^ r' * mX ^ r') *
        (((r' : ℝ) ^ 2 / mX ^ 2) / ((r' : ℝ) * Real.sqrt (r' : ℝ))) := by
        rw [hexp_pow]; dsimp only [α]; rw [div_pow]; ring
    _ = (Rrad * K1 / (Rrad - R1) ^ 3) * ((2 + Real.pi ^ 4) / (2 * Real.pi)) *
        (Real.exp 1 / (r' : ℝ)) ^ r' * (mX ^ r' / ((r' : ℝ) * Real.sqrt (r' : ℝ))) *
        ((r' : ℝ) ^ 2 / mX ^ 2) := by
        dsimp only [M2]; ring

/-- Uniform circle norm bound on `circleAvg (g₁ - g₂) ρ m`. -/
lemma norm_circleAvg_sub_le {g₁ g₂ : ℂ → ℂ} {ρ E : ℝ} (hρ : 0 < ρ) (_hE : 0 ≤ E) (m : ℕ)
    (hg₁ : ContinuousOn g₁ (Metric.sphere (0 : ℂ) ρ))
    (hg₂ : ContinuousOn g₂ (Metric.sphere (0 : ℂ) ρ))
    (hbd : ∀ ξ : ℂ, ‖ξ‖ = ρ → ‖g₁ ξ - g₂ ξ‖ ≤ E) :
    ‖circleAvg g₁ ρ m - circleAvg g₂ ρ m‖ ≤ E / ρ ^ m := by
  let z : ℝ → ℂ := fun θ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ∀ θ : ℝ, ‖z θ‖ = ρ := fun θ => by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_ne : ∀ θ : ℝ, z θ ≠ 0 := fun θ => norm_pos_iff.mp (by rw [hz_norm]; exact hρ)
  have hz_cont : Continuous z := by dsimp only [z]; fun_prop
  have hz_sph : ∀ θ : ℝ, z θ ∈ Metric.sphere (0 : ℂ) ρ := fun θ => by
    rw [Metric.mem_sphere, dist_zero_right]; exact hz_norm θ
  have hinv_cont : Continuous (fun θ => (z θ)⁻¹ ^ m) := by
    have hne := hz_ne; dsimp only [z]; fun_prop (disch := assumption)
  have hint1 : IntervalIntegrable (fun θ => g₁ (z θ) * (z θ)⁻¹ ^ m) volume (-Real.pi) Real.pi :=
    ((hg₁.comp_continuous hz_cont hz_sph).mul hinv_cont).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => g₂ (z θ) * (z θ)⁻¹ ^ m) volume (-Real.pi) Real.pi :=
    ((hg₂.comp_continuous hz_cont hz_sph).mul hinv_cont).intervalIntegrable _ _
  have heq : circleAvg g₁ ρ m - circleAvg g₂ ρ m =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, (g₁ (z θ) - g₂ (z θ)) * (z θ)⁻¹ ^ m := by
    unfold circleAvg
    rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1; apply intervalIntegral.integral_congr; intro θ _; dsimp only [z]; ring
  rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos two_pos Real.pi_pos)]
  have hint_le : ‖∫ θ in (-Real.pi)..Real.pi, (g₁ (z θ) - g₂ (z θ)) * (z θ)⁻¹ ^ m‖ ≤
      (E / ρ ^ m) * (2 * Real.pi) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -Real.pi) (b := Real.pi) (C := E / ρ ^ m)
      (f := fun θ => (g₁ (z θ) - g₂ (z θ)) * (z θ)⁻¹ ^ m)
      (fun θ _ => by
        rw [norm_mul, norm_pow, norm_inv, hz_norm, inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hbd (z θ) (hz_norm θ)) (pow_nonneg hρ.le m))
    have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    rwa [hlen] at h1
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, (g₁ (z θ) - g₂ (z θ)) * (z θ)⁻¹ ^ m‖
      ≤ (2 * Real.pi)⁻¹ * ((E / ρ ^ m) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = E / ρ ^ m := by field_simp [Real.pi_ne_zero]

end
end KcOmegaSDCoeff
