import Mathlib
import Conjectures.Erdos.Ea14IdealPsi

/-!
# OEIS A248123: Coprime Catalan Divisibility

We prove that for every positive integer `n`, there exists a positive integer `m`
coprime to `n` such that `(m * n) ∣ catalan (m + n)`.

Proof outline:
1. By Legendre's formula applied to `(N + 1) * catalan N * N! * N! = (2 * N)!`,
   for any prime `q`,
     `multiplicity q (N + 1) + multiplicity q (catalan N) = ∑ i ∈ Ico 1 b, ((2*N)/q^i - 2*(N/q^i))`.
2. Split `n = 2^a * u` with `u` odd and set `M = 2^(a + 3) * u^4`.
   Using one CRT congruence (`N ≡ (if a = 0 then 0 else M₂ - 3) [MOD M₂]` and
   `N ≡ (if u = 1 then 0 else u^4 - 2) [MOD u^4]`), we obtain a residue `m₀` coprime to `M`
   such that every `m ≡ m₀ [MOD M]` satisfies `Nat.Coprime m n` and `n ∣ catalan (m + n)`.
3. Using `Conjectures.Erdos.Ea14IdealPsi` on `K = CyclotomicField M ℚ`, for sufficiently
   large `X`, the ideal Chebyshev difference `ψ_K(3*X/5) - ψ_K(X/2)` exceeds the
   `O_K(√X log^2 X)` contribution of higher prime powers and higher-degree prime ideals,
   yielding a degree-1 prime ideal of `𝓞 K` with prime norm `p₁ ∈ (X/2, 3*X/5]`.
   Reducing the primitive `M`-th root of unity modulo this ideal gives `p₁ ≡ 1 [MOD M]`.
4. Choose a sufficiently large prime `p₂ ≡ m₀ [MOD M]` via Dirichlet's theorem
   (`Nat.forall_exists_prime_gt_and_modEq`), then a prime `p₁ ∈ (p₂/2, 3*p₂/5]` with
   `p₁ ≡ 1 [MOD M]`, and set `m = p₁ * p₂`. Then `m ≡ m₀ [MOD M]` gives `n ∣ catalan (m + n)`,
   while the Legendre `i = 2` carry term at `p₁` and `p₂` gives `p₁ ∣ catalan (m + n)`
   and `p₂ ∣ catalan (m + n)`.
-/

open scoped BigOperators NumberField Classical

namespace OeisA248123Proof

/-! ## Part 1: Legendre's Formula for Catalan Numbers -/

private lemma catalan_pos_all (N : ℕ) : 0 < catalan N := by
  have h1 : (N + 1) * catalan N = (2 * N).choose N := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have h2 : 0 < (2 * N).choose N := Nat.choose_pos (by omega)
  by_contra h0
  have hc0 : catalan N = 0 := by omega
  rw [hc0, mul_zero] at h1
  omega

private lemma multiplicity_catalan_add_succ {q : ℕ} (hq : q.Prime) (N b : ℕ)
    (hb : Nat.log q (2 * N) < b) :
    multiplicity q (N + 1) + multiplicity q (catalan N) =
      ∑ i ∈ Finset.Ico 1 b, ((2 * N) / q ^ i - 2 * (N / q ^ i)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hcat_eq : (N + 1) * catalan N * (N.factorial * N.factorial) = (2 * N).factorial := by
    have h1 : (N + 1) * catalan N = (2 * N).choose N := by
      rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    have h2 : (2 * N).choose N * N.factorial * (2 * N - N).factorial = (2 * N).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hsub : 2 * N - N = N := by omega
    rw [hsub] at h2
    calc
      (N + 1) * catalan N * (N.factorial * N.factorial)
        = (2 * N).choose N * N.factorial * N.factorial := by rw [h1]; ring
      _ = (2 * N).factorial := h2
  have hval_eq : multiplicity q (N + 1) + multiplicity q (catalan N) +
      2 * multiplicity q N.factorial = multiplicity q (2 * N).factorial := by
    have hcat_ne : catalan N ≠ 0 := (catalan_pos_all N).ne'
    have hfac_ne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
    have h1 := congrArg (multiplicity q) hcat_eq
    have hN1_ne : N + 1 ≠ 0 := Nat.succ_ne_zero N
    rw [Nat.multiplicity_mul (Nat.mul_ne_zero hN1_ne hcat_ne)
          (Nat.mul_ne_zero hfac_ne hfac_ne),
        Nat.multiplicity_mul hN1_ne hcat_ne,
        Nat.multiplicity_mul hfac_ne hfac_ne] at h1
    omega
  have hfac1 : multiplicity q N.factorial = ∑ i ∈ Finset.Ico 1 b, N / q ^ i :=
    multiplicity_factorial (p := q) (n := N) (b := b)
      (lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb)
  have hfac2 : multiplicity q (2 * N).factorial = ∑ i ∈ Finset.Ico 1 b, (2 * N) / q ^ i :=
    multiplicity_factorial (p := q) (n := 2 * N) (b := b) hb
  have hle_term : ∀ i ∈ Finset.Ico 1 b, 2 * (N / q ^ i) ≤ (2 * N) / q ^ i := by
    intro i _
    have hqp : 0 < q ^ i := pow_pos hq.pos i
    rw [Nat.le_div_iff_mul_le hqp]
    have hdm : N / q ^ i * q ^ i ≤ N := Nat.div_mul_le_self N (q ^ i)
    linarith
  have hsum_sub :
      (∑ i ∈ Finset.Ico 1 b, ((2 * N) / q ^ i - 2 * (N / q ^ i))) +
        2 * (∑ i ∈ Finset.Ico 1 b, N / q ^ i) =
      ∑ i ∈ Finset.Ico 1 b, (2 * N) / q ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle := hle_term i hi
    omega
  rw [hfac1, hfac2] at hval_eq
  omega

private lemma floor_carry_of_mod_sub {q i c N : ℕ} (hc_pos : 0 < c) (h2c : 2 * c ≤ q ^ i)
    (hmod : N % q ^ i = q ^ i - c) :
    (2 * N) / q ^ i - 2 * (N / q ^ i) = 1 := by
  set Q := q ^ i
  have hQ_pos : 0 < Q := by omega
  have hN_eq : N = Q * (N / Q) + (Q - c) := by
    have := Nat.div_add_mod N Q
    omega
  have hmul_id : Q * (2 * (N / Q) + 1) = 2 * (Q * (N / Q)) + Q := by ring
  have h2N_eq : 2 * N = Q * (2 * (N / Q) + 1) + (Q - 2 * c) := by omega
  have hrem_lt : Q - 2 * c < Q := by omega
  have hdiv2 : (2 * N) / Q = 2 * (N / Q) + 1 := by
    rw [h2N_eq, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
  omega

private lemma pow_dvd_catalan_of_odd_modEq {q a N : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    (hmod : N ≡ q ^ (a + 3) - 2 [MOD q ^ (a + 3)]) :
    q ^ a ∣ catalan N := by
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hQ_ge9 : 9 ≤ q ^ (a + 3) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
      _ ≤ q ^ (a + 3) := Nat.pow_le_pow_right hq.pos (by omega)
  have hq_not_dvd_succ : ¬ q ∣ (N + 1) := by
    intro hdvd
    have hq_dvd_Q : q ∣ q ^ (a + 3) := dvd_pow_self q (by omega)
    have hmod_q : N ≡ q ^ (a + 3) - 2 [MOD q] := hmod.of_dvd hq_dvd_Q
    have hN1 : N + 1 ≡ q ^ (a + 3) - 1 [MOD q] := by
      have hadd := hmod_q.add_right 1
      have heq : q ^ (a + 3) - 2 + 1 = q ^ (a + 3) - 1 := by omega
      rwa [heq] at hadd
    have h0 : (N + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h1 : (q ^ (a + 3) - 1) % q = 0 := by
      change (N + 1) % q = (q ^ (a + 3) - 1) % q at hN1
      omega
    have hq_dvd_sub : q ∣ q ^ (a + 3) - 1 := Nat.dvd_of_mod_eq_zero h1
    have hq_dvd_one : q ∣ 1 := by
      have hsub : q ^ (a + 3) - (q ^ (a + 3) - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hq_dvd_Q hq_dvd_sub
    exact hq.not_dvd_one hq_dvd_one
  have hv_succ : multiplicity q (N + 1) = 0 :=
    multiplicity_eq_zero_of_not_dvd hq_not_dvd_succ
  set b := max (Nat.log q (2 * N) + 1) (a + 4)
  have hb : Nat.log q (2 * N) < b := by omega
  have hval := multiplicity_catalan_add_succ hq N b hb
  rw [hv_succ, zero_add] at hval
  have hsub : Finset.Icc 2 (a + 3) ⊆ Finset.Ico 1 b := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
    omega
  have hge : a + 2 ≤ multiplicity q (catalan N) := by
    rw [hval]
    have hcard : (Finset.Icc 2 (a + 3)).card = a + 2 := by
      rw [Nat.card_Icc]; omega
    calc
      a + 2 = ∑ _i ∈ Finset.Icc 2 (a + 3), 1 := by simp [hcard]
      _ ≤ ∑ i ∈ Finset.Icc 2 (a + 3), ((2 * N) / q ^ i - 2 * (N / q ^ i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [Finset.mem_Icc] at hi
          have hqi_ge9 : 9 ≤ q ^ i := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
              _ ≤ q ^ i := Nat.pow_le_pow_right hq.pos hi.1
          have hdvd_pow : q ^ i ∣ q ^ (a + 3) := Nat.pow_dvd_pow q hi.2
          have hmod_i : N ≡ q ^ (a + 3) - 2 [MOD q ^ i] := hmod.of_dvd hdvd_pow
          have hrem : (q ^ (a + 3) - 2) % q ^ i = q ^ i - 2 := by
            obtain ⟨t, ht⟩ := hdvd_pow
            have ht_pos : 1 ≤ t := by
              by_contra h0
              have : t = 0 := by omega
              rw [this, mul_zero] at ht
              omega
            have heq : q ^ (a + 3) - 2 = q ^ i * (t - 1) + (q ^ i - 2) := by
              have : q ^ i * t = q ^ i * (t - 1) + q ^ i := by
                rw [← mul_add_one, Nat.sub_add_cancel ht_pos]
              omega
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hNrem : N % q ^ i = q ^ i - 2 := by
            change N % q ^ i = (q ^ (a + 3) - 2) % q ^ i at hmod_i
            rw [hmod_i, hrem]
          have h1 := floor_carry_of_mod_sub (q := q) (i := i) (c := 2) (N := N)
            (by omega) (by omega) hNrem
          omega
      _ ≤ ∑ i ∈ Finset.Ico 1 b, ((2 * N) / q ^ i - 2 * (N / q ^ i)) :=
          Finset.sum_le_sum_of_subset hsub
  have ha_le : a ≤ multiplicity q (catalan N) := by omega
  exact (Nat.pow_dvd_pow q ha_le).trans (pow_multiplicity_dvd q (catalan N))

private lemma pow_dvd_catalan_of_two_modEq {a N : ℕ}
    (hmod : N ≡ 2 ^ (a + 3) - 3 [MOD 2 ^ (a + 3)]) :
    2 ^ a ∣ catalan N := by
  have h2 : Nat.Prime 2 := Nat.prime_two
  have hQ_ge8 : 8 ≤ 2 ^ (a + 3) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4_not_dvd : ¬ 2 ^ 2 ∣ (N + 1) := by
    intro hdvd
    have h4_dvd_Q : 4 ∣ 2 ^ (a + 3) := by
      change 2 ^ 2 ∣ 2 ^ (a + 3)
      exact Nat.pow_dvd_pow 2 (by omega)
    have hmod4 : N ≡ 2 ^ (a + 3) - 3 [MOD 4] := hmod.of_dvd h4_dvd_Q
    have hN1 : N + 1 ≡ 2 ^ (a + 3) - 2 [MOD 4] := by
      have hadd := hmod4.add_right 1
      have heq : 2 ^ (a + 3) - 3 + 1 = 2 ^ (a + 3) - 2 := by omega
      rwa [heq] at hadd
    have h0 : (N + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hdvd)
    have h1 : (2 ^ (a + 3) - 2) % 4 = 0 := by
      change (N + 1) % 4 = (2 ^ (a + 3) - 2) % 4 at hN1
      omega
    obtain ⟨t, ht⟩ := h4_dvd_Q
    have ht_ge2 : 2 ≤ t := by omega
    have h2eq : 2 ^ (a + 3) - 2 = 4 * (t - 1) + 2 := by omega
    rw [h2eq, Nat.mul_add_mod] at h1
    omega
  have hv_succ_le : multiplicity 2 (N + 1) ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ multiplicity 2 (N + 1) := by omega
    exact h4_not_dvd ((Nat.pow_dvd_pow 2 hge2).trans (pow_multiplicity_dvd 2 (N + 1)))
  set b := max (Nat.log 2 (2 * N) + 1) (a + 4)
  have hb : Nat.log 2 (2 * N) < b := by omega
  have hval := multiplicity_catalan_add_succ h2 N b hb
  have hsub : Finset.Icc 3 (a + 3) ⊆ Finset.Ico 1 b := by
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
    omega
  have hge : a + 1 ≤ multiplicity 2 (N + 1) + multiplicity 2 (catalan N) := by
    rw [hval]
    have hcard : (Finset.Icc 3 (a + 3)).card = a + 1 := by
      rw [Nat.card_Icc]; omega
    calc
      a + 1 = ∑ _i ∈ Finset.Icc 3 (a + 3), 1 := by simp [hcard]
      _ ≤ ∑ i ∈ Finset.Icc 3 (a + 3), ((2 * N) / 2 ^ i - 2 * (N / 2 ^ i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [Finset.mem_Icc] at hi
          have h2i_ge8 : 8 ≤ 2 ^ i := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi.1
          have hdvd_pow : 2 ^ i ∣ 2 ^ (a + 3) := Nat.pow_dvd_pow 2 hi.2
          have hmod_i : N ≡ 2 ^ (a + 3) - 3 [MOD 2 ^ i] := hmod.of_dvd hdvd_pow
          have hrem : (2 ^ (a + 3) - 3) % 2 ^ i = 2 ^ i - 3 := by
            obtain ⟨t, ht⟩ := hdvd_pow
            have ht_pos : 1 ≤ t := by
              by_contra h0
              have : t = 0 := by omega
              rw [this, mul_zero] at ht
              omega
            have heq : 2 ^ (a + 3) - 3 = 2 ^ i * (t - 1) + (2 ^ i - 3) := by
              have : 2 ^ i * t = 2 ^ i * (t - 1) + 2 ^ i := by
                rw [← mul_add_one, Nat.sub_add_cancel ht_pos]
              omega
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hNrem : N % 2 ^ i = 2 ^ i - 3 := by
            change N % 2 ^ i = (2 ^ (a + 3) - 3) % 2 ^ i at hmod_i
            rw [hmod_i, hrem]
          have h1 := floor_carry_of_mod_sub (q := 2) (i := i) (c := 3) (N := N)
            (by omega) (by omega) hNrem
          omega
      _ ≤ ∑ i ∈ Finset.Ico 1 b, ((2 * N) / 2 ^ i - 2 * (N / 2 ^ i)) :=
          Finset.sum_le_sum_of_subset hsub
  have ha_le : a ≤ multiplicity 2 (catalan N) := by omega
  exact (Nat.pow_dvd_pow 2 ha_le).trans (pow_multiplicity_dvd 2 (catalan N))

private lemma prime_one_dvd_catalan {p₁ p₂ n : ℕ} (hp₁ : p₁.Prime)
    (hn : n + 1 < p₁) (hlo : 3 * p₁ < 2 * p₂) (hhi : p₂ < 2 * p₁) :
    p₁ ∣ catalan (p₁ * p₂ + n) := by
  set N := p₁ * p₂ + n
  have hnot_dvd : ¬ p₁ ∣ (N + 1) := by
    intro hdvd
    have h1 : p₁ ∣ p₁ * p₂ := dvd_mul_right p₁ p₂
    have h2 : p₁ ∣ n + 1 := by
      have heq : N + 1 = p₁ * p₂ + (n + 1) := by omega
      rw [heq] at hdvd
      exact (Nat.dvd_add_right h1).mp hdvd
    have hle := Nat.le_of_dvd (by omega) h2
    omega
  have hv_succ : multiplicity p₁ (N + 1) = 0 := multiplicity_eq_zero_of_not_dvd hnot_dvd
  set b := max (Nat.log p₁ (2 * N) + 1) 3
  have hb : Nat.log p₁ (2 * N) < b := by omega
  have hval := multiplicity_catalan_add_succ hp₁ N b hb
  rw [hv_succ, zero_add] at hval
  have h2_mem : 2 ∈ Finset.Ico 1 b := by simp only [Finset.mem_Ico]; omega
  have hdiv1 : N / p₁ ^ 2 < 2 := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp₁.pos 2)]
    have hp2_le : p₂ ≤ 2 * p₁ - 1 := by omega
    have hmul : p₁ * p₂ ≤ p₁ * (2 * p₁ - 1) := Nat.mul_le_mul_left p₁ hp2_le
    have hlin : p₁ * (2 * p₁ - 1) + n < 2 * p₁ ^ 2 := by
      have : p₁ * (2 * p₁ - 1) + p₁ = 2 * p₁ ^ 2 := by
        zify [show 1 ≤ 2 * p₁ by have := hp₁.two_le; omega]; ring
      omega
    omega
  have hdiv2 : 3 ≤ (2 * N) / p₁ ^ 2 := by
    rw [Nat.le_div_iff_mul_le (pow_pos hp₁.pos 2)]
    have hmul : 3 * p₁ * p₁ < 2 * p₂ * p₁ := Nat.mul_lt_mul_of_pos_right hlo hp₁.pos
    have : 3 * p₁ ^ 2 = 3 * p₁ * p₁ := by ring
    have : 2 * p₂ * p₁ = 2 * (p₁ * p₂) := by ring
    omega
  have hterm : 1 ≤ (2 * N) / p₁ ^ 2 - 2 * (N / p₁ ^ 2) := by omega
  have hge1 : 1 ≤ multiplicity p₁ (catalan N) := by
    rw [hval]
    exact hterm.trans (Finset.single_le_sum
      (f := fun i => (2 * N) / p₁ ^ i - 2 * (N / p₁ ^ i)) (fun _ _ => Nat.zero_le _) h2_mem)
  exact (pow_one p₁ ▸ Nat.pow_dvd_pow p₁ hge1).trans (pow_multiplicity_dvd p₁ (catalan N))

private lemma prime_two_dvd_catalan {p₁ p₂ n : ℕ} (hp₂ : p₂.Prime)
    (hn : n + 1 < p₂) (hlt : p₁ < p₂) (hhi : p₂ < 2 * p₁) :
    p₂ ∣ catalan (p₁ * p₂ + n) := by
  set N := p₁ * p₂ + n
  have hnot_dvd : ¬ p₂ ∣ (N + 1) := by
    intro hdvd
    have h1 : p₂ ∣ p₁ * p₂ := dvd_mul_left p₂ p₁
    have h2 : p₂ ∣ n + 1 := by
      have heq : N + 1 = p₁ * p₂ + (n + 1) := by omega
      rw [heq] at hdvd
      exact (Nat.dvd_add_right h1).mp hdvd
    have hle := Nat.le_of_dvd (by omega) h2
    omega
  have hv_succ : multiplicity p₂ (N + 1) = 0 := multiplicity_eq_zero_of_not_dvd hnot_dvd
  set b := max (Nat.log p₂ (2 * N) + 1) 3
  have hb : Nat.log p₂ (2 * N) < b := by omega
  have hval := multiplicity_catalan_add_succ hp₂ N b hb
  rw [hv_succ, zero_add] at hval
  have h2_mem : 2 ∈ Finset.Ico 1 b := by simp only [Finset.mem_Ico]; omega
  have hdiv1 : N / p₂ ^ 2 = 0 := by
    apply Nat.div_eq_of_lt
    have hp1_le : p₁ ≤ p₂ - 1 := by omega
    have hmul : p₁ * p₂ ≤ (p₂ - 1) * p₂ := Nat.mul_le_mul_right p₂ hp1_le
    have hlin : (p₂ - 1) * p₂ + p₂ = p₂ ^ 2 := by
      zify [hp₂.pos]; ring
    omega
  have hdiv2 : 1 ≤ (2 * N) / p₂ ^ 2 := by
    rw [Nat.le_div_iff_mul_le (pow_pos hp₂.pos 2)]
    have hmul : p₂ * p₂ < 2 * p₁ * p₂ := Nat.mul_lt_mul_of_pos_right hhi hp₂.pos
    have : 1 * p₂ ^ 2 = p₂ * p₂ := by ring
    have : 2 * p₁ * p₂ = 2 * (p₁ * p₂) := by ring
    omega
  have hterm : 1 ≤ (2 * N) / p₂ ^ 2 - 2 * (N / p₂ ^ 2) := by omega
  have hge1 : 1 ≤ multiplicity p₂ (catalan N) := by
    rw [hval]
    exact hterm.trans (Finset.single_le_sum
      (f := fun i => (2 * N) / p₂ ^ i - 2 * (N / p₂ ^ i)) (fun _ _ => Nat.zero_le _) h2_mem)
  exact (pow_one p₂ ▸ Nat.pow_dvd_pow p₂ hge1).trans (pow_multiplicity_dvd p₂ (catalan N))

/-! ## Part 2: Single-CRT Residue Class Forcing `n ∣ catalan (m + n)` -/

private lemma exists_crt_modulus_for_n (n : ℕ) (hn : 0 < n) :
    ∃ M m₀ : ℕ, 8 ≤ M ∧ Nat.Coprime m₀ M ∧
      ∀ m : ℕ, m ≡ m₀ [MOD M] → Nat.Coprime m n ∧ n ∣ catalan (m + n) := by
  set a := n.factorization 2
  set u := n / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ a * u := (Nat.mul_div_cancel' h2a_dvd).symm
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := Nat.eq_zero_of_not_pos h0
    rw [hu0, mul_zero] at hn_eq
    exact hn.ne' hn_eq
  have hu_odd : ¬ 2 ∣ u := by
    intro h2u
    have h2a1 : 2 ^ (a + 1) ∣ n := by
      rw [hn_eq, pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ a) h2u
    have hle : a + 1 ≤ n.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne').mp h2a1
    omega
  set M₂ := 2 ^ (a + 3)
  set M_odd := u ^ 4
  have hM₂_ge8 : 8 ≤ M₂ := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hModd_pos : 1 ≤ M_odd := one_le_pow₀ hu_pos
  have hcop_M : Nat.Coprime M₂ M_odd := by
    apply Nat.Coprime.pow
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hu_odd
  set r₂ := if a = 0 then 0 else M₂ - 3
  set r_odd := if u = 1 then 0 else M_odd - 2
  obtain ⟨N₀, hN₀_2, hN₀_odd⟩ := Nat.chineseRemainder hcop_M r₂ r_odd
  set M := M₂ * M_odd
  have hM_ge8 : 8 ≤ M := by
    have h := Nat.mul_le_mul hM₂_ge8 hModd_pos
    simpa [M] using h
  set m₀ := (N₀ + M - n % M) % M
  have hm₀_add : m₀ + n ≡ N₀ [MOD M] := by
    have hlt : n % M < M := Nat.mod_lt n (by omega)
    have h1 : m₀ + n % M ≡ N₀ [MOD M] := by
      change (m₀ + n % M) % M = N₀ % M
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : N₀ + M - n % M + n % M = N₀ + M := by omega
      rw [heq, Nat.add_mod_right]
    have h2 : n ≡ n % M [MOD M] := (Nat.mod_modEq n M).symm
    exact (Nat.ModEq.add_left m₀ h2).trans h1
  have hcop_m₀ : Nat.Coprime m₀ M := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd m₀ M).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hp_m₀ : p ∣ m₀ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left m₀ M)
    have hp_M : p ∣ M := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right m₀ M)
    rcases hp.dvd_mul.mp hp_M with hp2 | hpu
    · have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
      have h2_m₀ : 2 ∣ m₀ := hp_eq2 ▸ hp_m₀
      have h2_dvd_M₂ : 2 ∣ M₂ := dvd_pow_self 2 (by omega)
      have h2_dvd_M : 2 ∣ M := h2_dvd_M₂.trans (dvd_mul_right M₂ M_odd)
      have hmod2 : m₀ + n ≡ r₂ [MOD 2] :=
        (hm₀_add.of_dvd h2_dvd_M).trans (hN₀_2.of_dvd h2_dvd_M₂)
      have hm₀_even : m₀ % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_m₀
      by_cases ha0 : a = 0
      · have hr2 : r₂ = 0 := by simp [r₂, ha0]
        rw [hr2] at hmod2
        have hn_odd : n % 2 = 1 := by
          have : n = u := by rw [hn_eq, ha0, pow_zero, one_mul]
          rw [this]
          omega
        change (m₀ + n) % 2 = 0 % 2 at hmod2
        omega
      · have hr2 : r₂ = M₂ - 3 := by simp [r₂, ha0]
        rw [hr2] at hmod2
        have h2_dvd_n : 2 ∣ n := by
          rw [hn_eq]
          exact (dvd_pow_self 2 ha0).trans (dvd_mul_right _ _)
        have hn_even : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd_n
        have hM₂_even : M₂ % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd_M₂
        change (m₀ + n) % 2 = (M₂ - 3) % 2 at hmod2
        omega
    · have hp_u : p ∣ u := hp.dvd_of_dvd_pow hpu
      have hp_odd : p ≠ 2 := by
        intro h2
        rw [h2] at hp_u
        exact hu_odd hp_u
      have hu_ne1 : u ≠ 1 := by
        intro h1
        rw [h1] at hp_u
        exact hp.not_dvd_one hp_u
      have hp_dvd_Modd : p ∣ M_odd := hp_u.trans (dvd_pow_self u (by omega))
      have hp_dvd_M : p ∣ M := hp_dvd_Modd.trans (dvd_mul_left M_odd M₂)
      have hmod_p : m₀ + n ≡ M_odd - 2 [MOD p] := by
        have h1 := (hm₀_add.of_dvd hp_dvd_M).trans (hN₀_odd.of_dvd hp_dvd_Modd)
        simpa [r_odd, hu_ne1] using h1
      have hp_dvd_n : p ∣ n := by
        rw [hn_eq]; exact hp_u.trans (dvd_mul_left u _)
      have hsum_dvd : p ∣ m₀ + n := dvd_add hp_m₀ hp_dvd_n
      have h0 : (m₀ + n) % p = 0 := Nat.mod_eq_zero_of_dvd hsum_dvd
      have h1 : (M_odd - 2) % p = 0 := by
        change (m₀ + n) % p = (M_odd - 2) % p at hmod_p
        omega
      have hp_sub : p ∣ M_odd - 2 := Nat.dvd_of_mod_eq_zero h1
      have hModd_ge3 : 3 ≤ M_odd := by
        have hu3 : 3 ≤ u := by
          have := hp.two_le
          have := Nat.le_of_dvd hu_pos hp_u
          omega
        calc 3 ≤ u := hu3
          _ ≤ u ^ 4 := Nat.le_self_pow (by omega) u
      have hp_dvd_2 : p ∣ 2 := by
        have heq : M_odd - (M_odd - 2) = 2 := by omega
        rw [← heq]
        exact Nat.dvd_sub hp_dvd_Modd hp_sub
      have := Nat.le_of_dvd (by omega) hp_dvd_2
      have := hp.two_le
      omega
  refine ⟨M, m₀, hM_ge8, hcop_m₀, fun m hm => ?_⟩
  have hm_cop_M : Nat.Coprime m M := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    have h1 : Nat.gcd M m = Nat.gcd M m₀ := by
      rw [Nat.gcd_rec, Nat.gcd_rec M m₀]
      have : m % M = m₀ % M := hm
      rw [this]
    rw [h1, Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one]
    exact hcop_m₀
  have hn_dvd_M : n ∣ M := by
    rw [hn_eq]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (dvd_pow_self u (by omega))
  have hm_cop_n : Nat.Coprime m n := hm_cop_M.coprime_dvd_right hn_dvd_M
  have hN_mod_M : m + n ≡ N₀ [MOD M] := (hm.add_right n).trans hm₀_add
  have h2a_dvd_cat : 2 ^ a ∣ catalan (m + n) := by
    by_cases ha0 : a = 0
    · rw [ha0, pow_zero]; exact one_dvd _
    · have hmod2 : m + n ≡ M₂ - 3 [MOD M₂] := by
        have h1 := (hN_mod_M.of_dvd (dvd_mul_right M₂ M_odd)).trans hN₀_2
        simpa [r₂, ha0] using h1
      exact pow_dvd_catalan_of_two_modEq hmod2
  have hu_dvd_cat : u ∣ catalan (m + n) := by
    by_cases hu1 : u = 1
    · rw [hu1]; exact one_dvd _
    · have hprod : ∏ q ∈ u.primeFactors, q ^ (u.factorization q) = u :=
        (Nat.prod_primeFactors_pow_factorization hu_pos.ne').symm
      rw [← hprod]
      have hprod_dvd : ∀ (s : Finset ℕ),
          (∀ q ∈ s, q.Prime ∧ q ^ u.factorization q ∣ catalan (m + n)) →
          (∏ q ∈ s, q ^ u.factorization q) ∣ catalan (m + n) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert q s hqnot ih =>
          intro hs
          rw [Finset.prod_insert hqnot]
          have hq' := hs q (Finset.mem_insert_self q s)
          have hs' := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
          have hcop : Nat.Coprime (q ^ u.factorization q) (∏ r ∈ s, r ^ u.factorization r) :=
            Nat.Coprime.prod_right fun r hr =>
              ((Nat.coprime_primes hq'.1 (hs r (Finset.mem_insert_of_mem hr)).1).mpr
                (fun h => hqnot (h ▸ hr))).pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd hq'.2 hs'
      apply hprod_dvd
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      refine ⟨hqp, ?_⟩
      have hq_dvd_u : q ∣ u := Nat.dvd_of_mem_primeFactors hq
      have hq_odd : q ≠ 2 := by
        intro h2; rw [h2] at hq_dvd_u; exact hu_odd hq_dvd_u
      set e := u.factorization q
      have he_pos : 1 ≤ e :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hq))
      have hqe_dvd_u : q ^ e ∣ u := Nat.ordProj_dvd u q
      have hq4e_dvd : q ^ (4 * e) ∣ M_odd := by
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd hqe_dvd_u 4
      have hqe3_dvd : q ^ (e + 3) ∣ M_odd :=
        (Nat.pow_dvd_pow q (by omega : e + 3 ≤ 4 * e)).trans hq4e_dvd
      have hmod_odd : m + n ≡ M_odd - 2 [MOD M_odd] := by
        have h1 := (hN_mod_M.of_dvd (dvd_mul_left M_odd M₂)).trans hN₀_odd
        simpa [r_odd, hu1] using h1
      have hmod_q : m + n ≡ q ^ (e + 3) - 2 [MOD q ^ (e + 3)] := by
        have h1 := hmod_odd.of_dvd hqe3_dvd
        obtain ⟨t, ht⟩ := hqe3_dvd
        have ht_pos : 1 ≤ t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          rw [ht0, mul_zero] at ht
          exact (by omega : M_odd ≠ 0) ht
        have hqe3_ge9 : 9 ≤ q ^ (e + 3) := by
          have hq3 : 3 ≤ q := by have := hqp.two_le; omega
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
            _ ≤ q ^ (e + 3) := Nat.pow_le_pow_right hqp.pos (by omega)
        have hrem : (M_odd - 2) % q ^ (e + 3) = (q ^ (e + 3) - 2) % q ^ (e + 3) := by
          have heq : M_odd - 2 = q ^ (e + 3) * (t - 1) + (q ^ (e + 3) - 2) := by
            have : q ^ (e + 3) * t = q ^ (e + 3) * (t - 1) + q ^ (e + 3) := by
              rw [← mul_add_one, Nat.sub_add_cancel ht_pos]
            omega
          rw [heq, Nat.mul_add_mod]
        exact h1.trans hrem
      exact pow_dvd_catalan_of_odd_modEq hqp hq_odd hmod_q
  refine ⟨hm_cop_n, ?_⟩
  nth_rw 1 [hn_eq]
  have hcop_2a_u : Nat.Coprime (2 ^ a) u :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hu_odd).pow_left a
  exact hcop_2a_u.mul_dvd_of_dvd_of_dvd h2a_dvd_cat hu_dvd_cat

/-! ## Part 3: Primes `p₁ ≡ 1 [MOD M]` in `(X / 2, 3 * X / 5]` via `Ea14IdealPsi` -/

private lemma prod_one_sub_primRoot {K : Type*} [Field K] {M : ℕ} (hM : 0 < M)
    {ζ : K} (hζ : IsPrimitiveRoot ζ M) :
    ∏ k ∈ Finset.Ico 1 M, ((1 : K) - ζ ^ k) = (M : K) := by
  open Polynomial in
  have hsplit : (X ^ M - 1 : K[X]) = ∏ k ∈ Finset.range M, (X - C (ζ ^ k)) := by
    have hroots : ∀ k ∈ Finset.range M, (X - C (ζ ^ k)) ∣ (X ^ M - 1 : K[X]) := by
      intro k _
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
          ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    have hcop : Set.Pairwise (Finset.range M : Set ℕ) fun i j =>
        IsCoprime (X - C (ζ ^ i) : K[X]) (X - C (ζ ^ j)) := by
      intro i hi j hj hij
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      rw [isUnit_iff_ne_zero, sub_ne_zero]
      intro heq
      exact hij (hζ.injOn_pow hi hj heq)
    have hdvd : (∏ k ∈ Finset.range M, (X - C (ζ ^ k))) ∣ (X ^ M - 1 : K[X]) :=
      Finset.prod_dvd_of_coprime hcop hroots
    have hmon1 : (X ^ M - 1 : K[X]).Monic := Polynomial.monic_X_pow_sub_C 1 hM.ne'
    have hmon2 : (∏ k ∈ Finset.range M, (X - C (ζ ^ k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hdeg1 : (X ^ M - 1 : K[X]).natDegree = M := by
      simpa using (Polynomial.natDegree_X_pow_sub_C (n := M) (a := (1 : K)))
    have hdeg2 : (∏ k ∈ Finset.range M, (X - C (ζ ^ k))).natDegree = M := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
      have hterm : ∀ x ∈ Finset.range M, (X - C (ζ ^ x) : K[X]).natDegree = 1 :=
        fun x _ => Polynomial.natDegree_X_sub_C (ζ ^ x)
      rw [Finset.sum_congr rfl hterm]
      simp
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact hmon1.ne_zero hq
    have hdeg_q : q.natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hq
      rw [hdeg1, Polynomial.natDegree_mul hmon2.ne_zero hq_ne, hdeg2] at h
      omega
    have hlc_q : q.leadingCoeff = 1 := by
      have h := congrArg Polynomial.leadingCoeff hq
      rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at h
      exact h.symm
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_q]
      have : q.coeff 0 = 1 := by
        rw [← hdeg_q]; exact hlc_q
      simp [this]
    rw [hq, hq1, mul_one]
  open Polynomial in
  have hgeom : (X ^ M - 1 : K[X]) = (X - 1) * ∑ k ∈ Finset.range M, X ^ k := by
    rw [mul_comm, geom_sum_mul]
  open Polynomial in
  have hprod_split : (∏ k ∈ Finset.range M, (X - C (ζ ^ k))) =
      (X - 1) * ∏ k ∈ Finset.Ico 1 M, (X - C (ζ ^ k)) := by
    have h0 : Finset.range M = insert 0 (Finset.Ico 1 M) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.prod_insert (by simp), pow_zero, map_one]
  open Polynomial in
  have hcancel : (∏ k ∈ Finset.Ico 1 M, (X - C (ζ ^ k))) = ∑ k ∈ Finset.range M, X ^ k := by
    have hne : (X - 1 : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    apply mul_left_cancel₀ hne
    rw [← hprod_split, ← hsplit, hgeom]
  have heval := congrArg (Polynomial.evalRingHom (1 : K)) hcancel
  simp only [map_prod, map_sum, map_sub, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, Polynomial.eval_C, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at heval
  exact heval

private lemma prime_modEq_one_of_absNorm_eq_prime {M : ℕ} [NeZero M]
    {I : Ideal (𝓞 (CyclotomicField M ℚ))} (hI_ne : I ≠ ⊥) (hI_prime : I.IsPrime)
    {p : ℕ} (hp : p.Prime) (hnorm : I.absNorm = p) (hMp : M < p) :
    p ≡ 1 [MOD M] := by
  have hM_pos : 0 < M := NeZero.pos M
  have : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne M)⟩
  have : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  have : NumberField (CyclotomicField M ℚ) :=
    IsCyclotomicExtension.numberField {M} ℚ (CyclotomicField M ℚ)
  have : I.IsMaximal := hI_prime.isMaximal hI_ne
  let _ : Field (𝓞 (CyclotomicField M ℚ) ⧸ I) := Ideal.Quotient.field I
  have hfin_quot : Finite (𝓞 (CyclotomicField M ℚ) ⧸ I) :=
    (Ideal.absNorm_ne_zero_iff I).mp (by rw [hnorm]; exact hp.ne_zero)
  let _ : Fintype (𝓞 (CyclotomicField M ℚ) ⧸ I) := Fintype.ofFinite (𝓞 (CyclotomicField M ℚ) ⧸ I)
  have hcard_quot : Fintype.card (𝓞 (CyclotomicField M ℚ) ⧸ I) = p := by
    rw [← Nat.card_eq_fintype_card]
    change Submodule.cardQuot I = p
    rw [← Ideal.absNorm_apply, hnorm]
  have hchar : CharP (𝓞 (CyclotomicField M ℚ) ⧸ I) p := by
    have hprime_char :=
      CharP.char_is_prime_or_zero (𝓞 (CyclotomicField M ℚ) ⧸ I)
        (ringChar (𝓞 (CyclotomicField M ℚ) ⧸ I))
    have hpos_char : ringChar (𝓞 (CyclotomicField M ℚ) ⧸ I) ≠ 0 := by
      intro h0
      have : CharP (𝓞 (CyclotomicField M ℚ) ⧸ I) 0 := ringChar.of_eq h0
      have : CharZero (𝓞 (CyclotomicField M ℚ) ⧸ I) :=
        CharP.charP_to_charZero (𝓞 (CyclotomicField M ℚ) ⧸ I)
      have : Infinite (𝓞 (CyclotomicField M ℚ) ⧸ I) :=
        CharZero.infinite (𝓞 (CyclotomicField M ℚ) ⧸ I)
      exact not_finite (𝓞 (CyclotomicField M ℚ) ⧸ I)
    have hpr_char : (ringChar (𝓞 (CyclotomicField M ℚ) ⧸ I)).Prime :=
      hprime_char.resolve_right hpos_char
    have hdvd : ringChar (𝓞 (CyclotomicField M ℚ) ⧸ I) ∣ p := by
      have := ringChar.spec (𝓞 (CyclotomicField M ℚ) ⧸ I)
      obtain ⟨n, _, hcard_eq⟩ :=
        FiniteField.card (𝓞 (CyclotomicField M ℚ) ⧸ I) (ringChar (𝓞 (CyclotomicField M ℚ) ⧸ I))
      rw [hcard_quot] at hcard_eq
      rw [hcard_eq]
      exact dvd_pow_self _ n.pos.ne'
    have heq : ringChar (𝓞 (CyclotomicField M ℚ) ⧸ I) = p :=
      (Nat.prime_dvd_prime_iff_eq hpr_char hp).mp hdvd
    exact ringChar.of_eq heq
  set ζ : CyclotomicField M ℚ := IsCyclotomicExtension.zeta M ℚ (CyclotomicField M ℚ)
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M ℚ (CyclotomicField M ℚ)
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨Polynomial.X ^ M - 1, Polynomial.monic_X_pow_sub_C 1 hM_pos.ne', ?_⟩
    simp [hζ.pow_eq_one]
  set ζO : 𝓞 (CyclotomicField M ℚ) := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ M = 1 := by
    apply Subtype.ext
    change ζ ^ M = 1
    exact hζ.pow_eq_one
  have hprodO : ∏ k ∈ Finset.Ico 1 M, ((1 : 𝓞 (CyclotomicField M ℚ)) - ζO ^ k) =
      (M : 𝓞 (CyclotomicField M ℚ)) := by
    apply Subtype.ext
    change algebraMap (𝓞 (CyclotomicField M ℚ)) (CyclotomicField M ℚ)
        (∏ k ∈ Finset.Ico 1 M, ((1 : 𝓞 (CyclotomicField M ℚ)) - ζO ^ k)) =
      algebraMap (𝓞 (CyclotomicField M ℚ)) (CyclotomicField M ℚ) (M : 𝓞 (CyclotomicField M ℚ))
    simp only [map_prod, map_sub, map_one, map_pow, map_natCast]
    exact prod_one_sub_primRoot hM_pos hζ
  set φ : 𝓞 (CyclotomicField M ℚ) →+* (𝓞 (CyclotomicField M ℚ) ⧸ I) := Ideal.Quotient.mk I
  set z : 𝓞 (CyclotomicField M ℚ) ⧸ I := φ ζO
  have hz_pow : z ^ M = 1 := by
    rw [← map_pow, hζO_pow, map_one]
  have hz_ne_zero : z ≠ 0 := by
    intro h0
    have : (0 : 𝓞 (CyclotomicField M ℚ) ⧸ I) ^ M = 1 := h0 ▸ hz_pow
    rw [zero_pow hM_pos.ne'] at this
    exact zero_ne_one this
  set u : (𝓞 (CyclotomicField M ℚ) ⧸ I)ˣ := Units.mk0 z hz_ne_zero
  have hu_pow : u ^ M = 1 := by
    ext; simpa [u] using hz_pow
  have hord_dvd_M : orderOf u ∣ M := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq_M : orderOf u = M := by
    by_contra hne
    have hlt : orderOf u < M := lt_of_le_of_ne (Nat.le_of_dvd hM_pos hord_dvd_M) hne
    have hpos : 0 < orderOf u := orderOf_pos u
    have hmem : orderOf u ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hpos, hlt⟩
    have hpow_z : z ^ orderOf u = 1 := by
      have h1 : (u ^ orderOf u : (𝓞 (CyclotomicField M ℚ) ⧸ I)ˣ) = 1 := pow_orderOf_eq_one u
      exact congrArg Units.val h1
    have hprod_zero : φ (∏ k ∈ Finset.Ico 1 M, ((1 : 𝓞 (CyclotomicField M ℚ)) - ζO ^ k)) = 0 := by
      rw [map_prod]
      apply Finset.prod_eq_zero hmem
      simp [z, hpow_z]
    rw [hprodO, map_natCast] at hprod_zero
    have hp_dvd_M : p ∣ M :=
      (CharP.cast_eq_zero_iff (𝓞 (CyclotomicField M ℚ) ⧸ I) p M).mp hprod_zero
    have hle := Nat.le_of_dvd hM_pos hp_dvd_M
    omega
  have hord_dvd_card : orderOf u ∣ Fintype.card (𝓞 (CyclotomicField M ℚ) ⧸ I)ˣ := orderOf_dvd_card
  rw [hord_eq_M, Fintype.card_units, hcard_quot] at hord_dvd_card
  obtain ⟨t, ht⟩ := hord_dvd_card
  change p % M = 1 % M
  have hp_eq : p = M * t + 1 := by have := hp.two_le; omega
  rw [hp_eq, Nat.mul_add_mod]

private lemma prime_ideal_absNorm_prime_pow {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI_ne : I ≠ ⊥) (hI_prime : I.IsPrime) :
    ∃ p f : ℕ, p.Prime ∧ 1 ≤ f ∧ I.absNorm = p ^ f ∧ (p : 𝓞 K) ∈ I := by
  have : I.IsMaximal := hI_prime.isMaximal hI_ne
  let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  have hfin : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI_ne
  let _ : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite (𝓞 K ⧸ I)
  set p := ringChar (𝓞 K ⧸ I)
  have hpos_char : p ≠ 0 := by
    intro h0
    have : CharP (𝓞 K ⧸ I) 0 := ringChar.of_eq h0
    have : CharZero (𝓞 K ⧸ I) := CharP.charP_to_charZero (𝓞 K ⧸ I)
    have : Infinite (𝓞 K ⧸ I) := CharZero.infinite (𝓞 K ⧸ I)
    exact not_finite (𝓞 K ⧸ I)
  have hp : p.Prime := (CharP.char_is_prime_or_zero (𝓞 K ⧸ I) p).resolve_right hpos_char
  obtain ⟨f, _, hcard⟩ := FiniteField.card (𝓞 K ⧸ I) p
  have hnorm : I.absNorm = p ^ (f : ℕ) := by
    rw [Ideal.absNorm_apply]
    change Nat.card (𝓞 K ⧸ I) = p ^ (f : ℕ)
    rw [Nat.card_eq_fintype_card, hcard]
  have hp_mem : (p : 𝓞 K) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  exact ⟨p, (f : ℕ), hp, f.pos, hnorm, hp_mem⟩

private lemma card_prime_ideals_over_prime_le_finrank {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ I ∈ T, I ≠ ⊥ ∧ I.IsPrime ∧ (p : 𝓞 K) ∈ I) :
    T.card ≤ Module.finrank ℚ K := by
  have hmax : ∀ I ∈ T, I.IsMaximal := fun I hI => (hT I hI).2.1.isMaximal (hT I hI).1
  have hcop : Set.Pairwise (T : Set (Ideal (𝓞 K))) IsCoprime := by
    intro I hI J hJ hne
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne_top
    have h1 : I = I ⊔ J := (hmax I hI).eq_of_le hne_top le_sup_left
    have h2 : J = I ⊔ J := (hmax J hJ).eq_of_le hne_top le_sup_right
    exact hne (h1.trans h2.symm)
  have hspan_le_inf : Ideal.span {(p : 𝓞 K)} ≤ ⨅ I ∈ T, I := by
    rw [le_iInf₂_iff]
    intro I hI
    rw [Ideal.span_singleton_le_iff_mem]
    exact (hT I hI).2.2
  have hprod_eq_inf : ∏ I ∈ T, I = ⨅ I ∈ T, I :=
    Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop
  have hdvd : (∏ I ∈ T, I.absNorm) ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) := by
    rw [← map_prod Ideal.absNorm]
    exact Ideal.absNorm_dvd_absNorm_of_le (hprod_eq_inf ▸ hspan_le_inf)
  have hspan_norm : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton]
    have hcast : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap]
    have hrank : Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K
    rw [hrank, ← Nat.cast_pow, Int.natAbs_natCast]
  rw [hspan_norm] at hdvd
  have hprod_ge : p ^ T.card ≤ ∏ I ∈ T, I.absNorm := by
    calc p ^ T.card = ∏ _I ∈ T, p := by simp
      _ ≤ ∏ I ∈ T, I.absNorm := by
          refine Finset.prod_le_prod fun I hI => ?_
          obtain ⟨q, f, hq, hf, hnorm, _⟩ :=
            prime_ideal_absNorm_prime_pow (hT I hI).1 (hT I hI).2.1
          have hq_eq_p : q = p := by
            have hd1 : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
              Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).mpr (hT I hI).2.2)
            rw [hnorm, hspan_norm] at hd1
            have hd2 : q ∣ p ^ Module.finrank ℚ K := (dvd_pow_self q (by omega)).trans hd1
            exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd2)
          rw [hnorm, hq_eq_p]
          exact Nat.le_self_pow (by omega) p
  have hle_pow : p ^ T.card ≤ p ^ Module.finrank ℚ K :=
    hprod_ge.trans (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow

private lemma psi_err_simplify {C D d X N ψ : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hN3 : 3 ≤ N) (hNX : N ≤ X) (hlogX1 : 1 ≤ Real.log (2 * X))
    (hpsi : |ψ - N| ≤ C * Real.sqrt N * (Real.log (2 * N) * D + d * (Real.log (2 * N)) ^ 2)) :
    |ψ - N| ≤ C * Real.sqrt X * (D + d) * (Real.log (2 * X)) ^ 2 := by
  have hsq : Real.sqrt N ≤ Real.sqrt X := Real.sqrt_le_sqrt hNX
  have hlg : Real.log (2 * N) ≤ Real.log (2 * X) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlg_nn : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hlg_sq : Real.log (2 * N) ≤ (Real.log (2 * X)) ^ 2 := by nlinarith
  have hlg2_sq : (Real.log (2 * N)) ^ 2 ≤ (Real.log (2 * X)) ^ 2 := by nlinarith
  have hinner : Real.log (2 * N) * D + d * (Real.log (2 * N)) ^ 2 ≤
      (D + d) * (Real.log (2 * X)) ^ 2 := by
    have h1 : Real.log (2 * N) * D ≤ (Real.log (2 * X)) ^ 2 * D :=
      mul_le_mul_of_nonneg_right hlg_sq hD
    have h2 : d * (Real.log (2 * N)) ^ 2 ≤ d * (Real.log (2 * X)) ^ 2 :=
      mul_le_mul_of_nonneg_left hlg2_sq hd
    linarith
  calc |ψ - N|
    ≤ C * Real.sqrt N * (Real.log (2 * N) * D + d * (Real.log (2 * N)) ^ 2) := hpsi
    _ ≤ C * Real.sqrt X * ((D + d) * (Real.log (2 * X)) ^ 2) := by
        have h1 : C * Real.sqrt N ≤ C * Real.sqrt X := mul_le_mul_of_nonneg_left hsq hC.le
        exact mul_le_mul h1 hinner (by positivity) (by positivity)
    _ = C * Real.sqrt X * (D + d) * (Real.log (2 * X)) ^ 2 := by ring

private lemma exists_prime_modEq_one_in_interval {M : ℕ} [NeZero M] :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ p : ℕ, p.Prime ∧ X / 2 < p ∧ p ≤ 3 * X / 5 ∧ p ≡ 1 [MOD M] := by
  have : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne M)⟩
  have : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  have : NumberField (CyclotomicField M ℚ) :=
    IsCyclotomicExtension.numberField {M} ℚ (CyclotomicField M ℚ)
  obtain ⟨C, hC_pos, hpsi⟩ := Conjectures.Erdos.Ea14IdealPsi
  set d_nat : ℕ := Module.finrank ℚ (CyclotomicField M ℚ)
  set d : ℝ := (d_nat : ℝ)
  set D : ℝ := Real.log |(NumberField.discr (CyclotomicField M ℚ) : ℝ)|
  have hd_pos : 1 ≤ d_nat := Module.finrank_pos (R := ℚ) (M := CyclotomicField M ℚ)
  have hD_nn : 0 ≤ D := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |NumberField.discr (CyclotomicField M ℚ)| :=
      Int.one_le_abs (NumberField.discr_ne_zero (CyclotomicField M ℚ))
    exact_mod_cast this
  set B : ℝ := 2 * C * (D + d) + 3 * d + 10
  have hB_pos : 0 < B := by positivity
  have hlim : Filter.Tendsto (fun x : ℝ => (Real.log (2 * x)) ^ 2 / Real.sqrt x)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => (Real.log y) ^ 2 / y ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 := h0.tendsto_div_nhds_zero
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
      rw [Real.rpow_two]
    have hcomp : Filter.Tendsto (fun x : ℝ => (Real.log (2 * x)) ^ 2 / (2 * x) ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) :=
      h1.comp (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hmul := hcomp.const_mul (Real.sqrt 2)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hev := (tendsto_order.mp hlim).2 (1 / (20 * B)) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set X₀ : ℕ := max (Nat.ceil R₀ + 1) (max (2 * M + 100) 1000)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX_ge1000 : 1000 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX_R₀ : R₀ ≤ (X : ℝ) := by
    have h1 : Nat.ceil R₀ + 1 ≤ X := le_trans (le_max_left _ _) hX
    have h2 : R₀ ≤ (Nat.ceil R₀ : ℝ) := Nat.le_ceil R₀
    have h3 : (Nat.ceil R₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : Nat.ceil R₀ ≤ X)
    linarith
  have hX_M : 2 * M + 100 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  set N₁ : ℕ := X / 2
  set N₂ : ℕ := 3 * X / 5
  have hN₁_ge3 : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (by omega : 3 ≤ N₁)
  have hN₂_ge3 : (3 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast (by omega : 3 ≤ N₂)
  have hN₁_le_N₂ : N₁ ≤ N₂ := by omega
  have hN₂_le_X : N₂ ≤ X := by omega
  have hpsi1 := hpsi (CyclotomicField M ℚ) (N₁ : ℝ) hN₁_ge3
  have hpsi2 := hpsi (CyclotomicField M ℚ) (N₂ : ℝ) hN₂_ge3
  simp only [Nat.floor_natCast] at hpsi1 hpsi2
  set S₁ : Finset (Ideal (𝓞 (CyclotomicField M ℚ))) :=
    (Ring.HasFiniteQuotients.finite_absNorm_le N₁).toFinset
  set P₁ := S₁.filter (fun I => I ≠ ⊥ ∧ I.IsPrime)
  set S₂ : Finset (Ideal (𝓞 (CyclotomicField M ℚ))) :=
    (Ring.HasFiniteQuotients.finite_absNorm_le N₂).toFinset
  set P₂ := S₂.filter (fun I => I ≠ ⊥ ∧ I.IsPrime)
  set ψ₁ : ℝ := ∑ I ∈ P₁, ∑ j ∈ Finset.Icc 1 N₁,
    if I.absNorm ^ j ≤ N₁ then Real.log (I.absNorm : ℝ) else 0
  set ψ₂ : ℝ := ∑ I ∈ P₂, ∑ j ∈ Finset.Icc 1 N₂,
    if I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0
  by_contra hno
  push Not at hno
  have hP1_sub : P₁ ⊆ P₂ := by
    intro I hI
    simp only [P₁, P₂, S₁, S₂, Finset.mem_filter, Set.Finite.mem_toFinset] at hI ⊢
    exact ⟨hI.1.trans hN₁_le_N₂, hI.2⟩
  have hψ₁_eq : ψ₁ = ∑ I ∈ P₂, ∑ j ∈ Finset.Icc 1 N₂,
      if I.absNorm ^ j ≤ N₁ then Real.log (I.absNorm : ℝ) else 0 := by
    have hinner : ∀ I ∈ P₂,
        (∑ j ∈ Finset.Icc 1 N₂, if I.absNorm ^ j ≤ N₁ then Real.log (I.absNorm : ℝ) else 0) =
        if I ∈ P₁ then ∑ j ∈ Finset.Icc 1 N₁,
          if I.absNorm ^ j ≤ N₁ then Real.log (I.absNorm : ℝ) else 0 else 0 := by
      intro I hI
      have hI_ne : I ≠ ⊥ := (Finset.mem_filter.mp hI).2.1
      have hI_pr : I.IsPrime := (Finset.mem_filter.mp hI).2.2
      obtain ⟨q, f, hq, hf, hnorm, _⟩ := prime_ideal_absNorm_prime_pow hI_ne hI_pr
      have hnorm_ge2 : 2 ≤ I.absNorm := by
        rw [hnorm]; exact hq.two_le.trans (Nat.le_self_pow (by omega) q)
      by_cases hmem : I ∈ P₁
      · simp only [hmem, ↓reduceIte]
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN₁_le_N₂) fun j hj hjnot => ?_
        simp only [Finset.mem_Icc] at hj hjnot
        have hj_gt : N₁ < j := by omega
        have hgt : N₁ < I.absNorm ^ j := by
          calc N₁ < j := hj_gt
            _ ≤ 2 ^ j := Nat.le_of_lt Nat.lt_two_pow_self
            _ ≤ I.absNorm ^ j := Nat.pow_le_pow_left hnorm_ge2 j
        simp [not_le.mpr hgt]
      · simp only [hmem, ↓reduceIte]
        have hnorm_gt : N₁ < I.absNorm := by
          by_contra hle
          apply hmem
          simp only [P₁, S₁, Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨not_lt.mp hle, hI_ne, hI_pr⟩
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        have hgt : N₁ < I.absNorm ^ j :=
          lt_of_lt_of_le hnorm_gt (Nat.le_self_pow (by omega) I.absNorm)
        simp [not_le.mpr hgt]
    calc
      ψ₁ = ∑ I ∈ P₁, ∑ j ∈ Finset.Icc 1 N₁,
            if I.absNorm ^ j ≤ N₁ then Real.log (I.absNorm : ℝ) else 0 := rfl
      _ = ∑ I ∈ P₂, if I ∈ P₁ then ∑ j ∈ Finset.Icc 1 N₁,
            if I.absNorm ^ j ≤ N₁ then Real.log (I.absNorm : ℝ) else 0 else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hP1_sub]
      _ = ∑ I ∈ P₂, ∑ j ∈ Finset.Icc 1 N₂,
            if I.absNorm ^ j ≤ N₁ then Real.log (I.absNorm : ℝ) else 0 :=
          Finset.sum_congr rfl fun I hI => (hinner I hI).symm
  have hdiff_eq : ψ₂ - ψ₁ = ∑ I ∈ P₂, ∑ j ∈ Finset.Icc 1 N₂,
      if N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0 := by
    rw [hψ₁_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h2 : I.absNorm ^ j ≤ N₂
    · by_cases h1 : I.absNorm ^ j ≤ N₁
      · simp [h1, h2, not_lt.mpr h1]
      · simp [h1, h2, lt_of_not_ge h1]
    · have h1 : ¬ I.absNorm ^ j ≤ N₁ := fun h => h2 (h.trans hN₁_le_N₂)
      simp [h1, h2]
  have hdiff_le : ψ₂ - ψ₁ ≤
      ∑ q ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime,
        ((P₂.filter (fun I => (q : 𝓞 (CyclotomicField M ℚ)) ∈ I)).card : ℝ) *
          ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) := by
    rw [hdiff_eq]
    have hlogN₂_nn : 0 ≤ Real.log (N₂ : ℝ) := Real.log_nonneg (by linarith)
    have hterm_le : ∀ I ∈ P₂,
        (∑ j ∈ Finset.Icc 1 N₂,
          if N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0) ≤
        ∑ q ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime,
          if (q : 𝓞 (CyclotomicField M ℚ)) ∈ I then
            ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ)
          else 0 := by
      intro I hI
      have hI_ne : I ≠ ⊥ := (Finset.mem_filter.mp hI).2.1
      have hI_pr : I.IsPrime := (Finset.mem_filter.mp hI).2.2
      obtain ⟨q, f, hq, hf, hnorm, hq_mem⟩ := prime_ideal_absNorm_prime_pow hI_ne hI_pr
      have hnorm_ge2 : 2 ≤ I.absNorm := by
        rw [hnorm]; exact hq.two_le.trans (Nat.le_self_pow (by omega) q)
      have hc_nn : 0 ≤ ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) := by positivity
      by_cases hq_small : q ≤ Nat.sqrt N₂
      · have hq_mem_fin : q ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hq_small⟩, hq⟩
        have hsum_le :
            (∑ j ∈ Finset.Icc 1 N₂,
              if N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0) ≤
            ∑ j ∈ Finset.Icc 1 (Nat.log 2 N₂ + 1), Real.log (N₂ : ℝ) := by
          have hzero_hi : ∀ j ∈ Finset.Icc 1 N₂, j ∉ Finset.Icc 1 (Nat.log 2 N₂ + 1) →
              (if N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0) = 0 := by
            intro j hj hjnot
            simp only [Finset.mem_Icc] at hj hjnot
            have hj_gt : Nat.log 2 N₂ + 1 < j := by omega
            have hpow_gt : N₂ < I.absNorm ^ j := by
              have h1 : N₂ < 2 ^ (Nat.log 2 N₂ + 1) := Nat.lt_pow_succ_log_self (by omega) N₂
              have h2 : 2 ^ (Nat.log 2 N₂ + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
              have h3 : 2 ^ j ≤ I.absNorm ^ j := Nat.pow_le_pow_left hnorm_ge2 j
              omega
            simp [not_le.mpr hpow_gt]
          calc
            (∑ j ∈ Finset.Icc 1 N₂,
              if N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0)
              = ∑ j ∈ (Finset.Icc 1 N₂) ∩ (Finset.Icc 1 (Nat.log 2 N₂ + 1)),
                  if N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0 := by
                  symm
                  refine Finset.sum_subset Finset.inter_subset_left fun j hj hjnot => ?_
                  exact hzero_hi j hj (fun h => hjnot (Finset.mem_inter.mpr ⟨hj, h⟩))
            _ ≤ ∑ j ∈ (Finset.Icc 1 N₂) ∩ (Finset.Icc 1 (Nat.log 2 N₂ + 1)), Real.log (N₂ : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs with hcond
                · apply Real.log_le_log (by exact_mod_cast (by omega : 0 < I.absNorm))
                  have hI_le : I.absNorm ≤ N₂ := (Finset.mem_filter.mp hI).1 |> (Set.Finite.mem_toFinset _).mp
                  exact_mod_cast hI_le
                · exact hlogN₂_nn
            _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log 2 N₂ + 1), Real.log (N₂ : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => hlogN₂_nn)
        have hcard_log : (Finset.Icc 1 (Nat.log 2 N₂ + 1)).card = Nat.log 2 N₂ + 1 := by
          rw [Nat.card_Icc]; omega
        have hconst : (∑ j ∈ Finset.Icc 1 N₂,
              if N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0) ≤
            ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) := by
          simpa [Finset.sum_const, hcard_log, nsmul_eq_mul] using hsum_le
        have hsingle : ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) ≤
            ∑ r ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime,
              if (r : 𝓞 (CyclotomicField M ℚ)) ∈ I then
                ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) else 0 := by
          have h1 : ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) =
              (if (q : 𝓞 (CyclotomicField M ℚ)) ∈ I then
                ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) else 0) := by
            simp only [hq_mem, ↓reduceIte]
          exact h1.le.trans (Finset.single_le_sum
            (f := fun r : ℕ => if (r : 𝓞 (CyclotomicField M ℚ)) ∈ I then
              ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) else 0)
            (fun _ _ => by split_ifs <;> linarith) hq_mem_fin)
        exact hconst.trans hsingle
      · have hzero : (∑ j ∈ Finset.Icc 1 N₂,
            if N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_Icc] at hj
          have hnot_cond : ¬ (N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂) := by
            rintro ⟨hgt, hle⟩
            have hq_gt_sq : N₂ < q ^ 2 := by
              have h2 : N₂ < (Nat.sqrt N₂ + 1) ^ 2 := by
                rw [sq]; exact Nat.lt_succ_sqrt N₂
              have h3 : (Nat.sqrt N₂ + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
              omega
            have hfj : f * j = 1 := by
              by_contra hne1
              have hpos_fj : 1 ≤ f * j := Nat.mul_pos hf hj.1
              have hge2 : 2 ≤ f * j := by omega
              have : q ^ 2 ≤ I.absNorm ^ j := by
                rw [hnorm, ← pow_mul]
                exact Nat.pow_le_pow_right hq.pos hge2
              omega
            have hf1 : f = 1 := (mul_eq_one.mp hfj).1
            have hj1 : j = 1 := (mul_eq_one.mp hfj).2
            have hnorm_q : I.absNorm = q := by rw [hnorm, hf1, pow_one]
            rw [hj1, pow_one, hnorm_q] at hgt hle
            have hMq : M < q := by omega
            have hmod1 : q ≡ 1 [MOD M] :=
              prime_modEq_one_of_absNorm_eq_prime hI_ne hI_pr hq hnorm_q hMq
            exact hno q hq hgt hle hmod1
          simp only [hnot_cond, ↓reduceIte]
        rw [hzero]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
    calc
      (∑ I ∈ P₂, ∑ j ∈ Finset.Icc 1 N₂,
          if N₁ < I.absNorm ^ j ∧ I.absNorm ^ j ≤ N₂ then Real.log (I.absNorm : ℝ) else 0)
        ≤ ∑ I ∈ P₂, ∑ q ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime,
            if (q : 𝓞 (CyclotomicField M ℚ)) ∈ I then
              ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) else 0 :=
          Finset.sum_le_sum hterm_le
      _ = ∑ q ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime,
            ∑ I ∈ P₂, if (q : 𝓞 (CyclotomicField M ℚ)) ∈ I then
              ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ q ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime,
            ((P₂.filter (fun I => (q : 𝓞 (CyclotomicField M ℚ)) ∈ I)).card : ℝ) *
              ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hlog2X_ge1 : (1 : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
    have h1 : Real.exp 1 ≤ 2 * (X : ℝ) := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge1000
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlog_N₂_le : Real.log (N₂ : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (by omega : N₂ ≤ 2 * X))
  have hnatlog_le : ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 * (X : ℝ)) := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 N₂) ≤ (N₂ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N₂ ≠ 0)
    have h2 : (Nat.log 2 N₂ : ℝ) * Real.log 2 ≤ Real.log (N₂ : ℝ) := by
      have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 N₂)) h1
      rwa [Real.log_pow] at this
    have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h3 : (Nat.log 2 N₂ : ℝ) ≤ 2 * Real.log (N₂ : ℝ) := by nlinarith
    push_cast
    linarith
  have hsqrt_N₂_le : (Nat.sqrt N₂ : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have h1 : (Nat.sqrt N₂) ^ 2 ≤ N₂ := by
      have := Nat.sqrt_le N₂; nlinarith
    exact_mod_cast (h1.trans hN₂_le_X)
  have hcard_q : (((Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime).card : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h1 : ((Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime).card ≤ Nat.sqrt N₂ := by
      calc ((Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime).card
        ≤ (Finset.Icc 2 (Nat.sqrt N₂)).card := Finset.card_filter_le _ _
        _ ≤ Nat.sqrt N₂ := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast h1) hsqrt_N₂_le
  have hdiff_upper : ψ₂ - ψ₁ ≤ 3 * d * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    have hlogN₂_nn : 0 ≤ Real.log (N₂ : ℝ) := Real.log_nonneg (by linarith)
    have hterm_bd : ∀ q ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime,
        ((P₂.filter (fun I => (q : 𝓞 (CyclotomicField M ℚ)) ∈ I)).card : ℝ) *
          ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) ≤
        3 * d * (Real.log (2 * (X : ℝ))) ^ 2 := by
      intro q hq_mem
      have hqp : q.Prime := (Finset.mem_filter.mp hq_mem).2
      have hcard_le : (P₂.filter (fun I => (q : 𝓞 (CyclotomicField M ℚ)) ∈ I)).card ≤ d_nat := by
        apply card_prime_ideals_over_prime_le_finrank hqp
        intro I hI
        have hI1 := Finset.mem_filter.mp hI
        have hI2 := Finset.mem_filter.mp hI1.1
        exact ⟨hI2.2.1, hI2.2.2, hI1.2⟩
      have hcard_r : ((P₂.filter (fun I => (q : 𝓞 (CyclotomicField M ℚ)) ∈ I)).card : ℝ) ≤ d := by
        dsimp [d]
        exact_mod_cast hcard_le
      have hprod_log : ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) ≤
          3 * (Real.log (2 * (X : ℝ))) ^ 2 := by
        calc ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ)
          ≤ (3 * Real.log (2 * (X : ℝ))) * Real.log (2 * (X : ℝ)) :=
            mul_le_mul hnatlog_le hlog_N₂_le hlogN₂_nn (by positivity)
          _ = 3 * (Real.log (2 * (X : ℝ))) ^ 2 := by ring
      calc ((P₂.filter (fun I => (q : 𝓞 (CyclotomicField M ℚ)) ∈ I)).card : ℝ) *
            ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ)
        = ((P₂.filter (fun I => (q : 𝓞 (CyclotomicField M ℚ)) ∈ I)).card : ℝ) *
            (((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ)) := by ring
        _ ≤ d * (3 * (Real.log (2 * (X : ℝ))) ^ 2) :=
            mul_le_mul hcard_r hprod_log (by positivity) (by positivity)
        _ = 3 * d * (Real.log (2 * (X : ℝ))) ^ 2 := by ring
    calc ψ₂ - ψ₁
      ≤ ∑ q ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime,
          ((P₂.filter (fun I => (q : 𝓞 (CyclotomicField M ℚ)) ∈ I)).card : ℝ) *
            ((Nat.log 2 N₂ + 1 : ℕ) : ℝ) * Real.log (N₂ : ℝ) := hdiff_le
      _ ≤ ∑ _q ∈ (Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime,
          3 * d * (Real.log (2 * (X : ℝ))) ^ 2 := Finset.sum_le_sum hterm_bd
      _ = (((Finset.Icc 2 (Nat.sqrt N₂)).filter Nat.Prime).card : ℝ) *
          (3 * d * (Real.log (2 * (X : ℝ))) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt (X : ℝ) * (3 * d * (Real.log (2 * (X : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_q (by positivity)
      _ = 3 * d * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by ring
  have hd_nn : 0 ≤ d := Nat.cast_nonneg d_nat
  have hE1 : |ψ₁ - (N₁ : ℝ)| ≤ C * Real.sqrt (X : ℝ) * (D + d) * (Real.log (2 * (X : ℝ))) ^ 2 :=
    psi_err_simplify hC_pos hD_nn hd_nn hN₁_ge3 (by exact_mod_cast (by omega : N₁ ≤ X))
      hlog2X_ge1 hpsi1
  have hE2 : |ψ₂ - (N₂ : ℝ)| ≤ C * Real.sqrt (X : ℝ) * (D + d) * (Real.log (2 * (X : ℝ))) ^ 2 :=
    psi_err_simplify hC_pos hD_nn hd_nn hN₂_ge3 (by exact_mod_cast hN₂_le_X)
      hlog2X_ge1 hpsi2
  have hdiff_lower : ((N₂ : ℝ) - (N₁ : ℝ)) -
      2 * C * (D + d) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 ≤ ψ₂ - ψ₁ := by
    have h1 := (abs_le.mp hE1).2
    have h2 := (abs_le.mp hE2).1
    linarith
  have hgap : (X : ℝ) / 20 ≤ (N₂ : ℝ) - (N₁ : ℝ) := by
    have hnat : X ≤ 20 * (N₂ - N₁) := by omega
    have hreal : (X : ℝ) ≤ 20 * ((N₂ : ℝ) - (N₁ : ℝ)) := by
      have : ((N₂ - N₁ : ℕ) : ℝ) = (N₂ : ℝ) - (N₁ : ℝ) := Nat.cast_sub hN₁_le_N₂
      rw [← this]
      exact_mod_cast hnat
    linarith
  have hcomb : (X : ℝ) / 20 ≤ B * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    have hsqrt_nn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
    have hlog2_nn : 0 ≤ (Real.log (2 * (X : ℝ))) ^ 2 := sq_nonneg _
    have hB_ge : 2 * C * (D + d) + 3 * d ≤ B := by dsimp [B]; linarith
    have h1 : (X : ℝ) / 20 ≤
        (2 * C * (D + d) + 3 * d) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
      linarith
    have h2 : (2 * C * (D + d) + 3 * d) * (Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2) ≤
        B * (Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2) :=
      mul_le_mul_of_nonneg_right hB_ge (mul_nonneg hsqrt_nn hlog2_nn)
    linarith
  have hsmall := hR₀ (X : ℝ) hX_R₀
  have hsqX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X))
  have hsq_eq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hlt_X : B * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 < (X : ℝ) / 20 := by
    have h1 : (Real.log (2 * (X : ℝ))) ^ 2 < Real.sqrt (X : ℝ) / (20 * B) := by
      have := (div_lt_iff₀ hsqX_pos).mp hsmall
      calc (Real.log (2 * (X : ℝ))) ^ 2 < 1 / (20 * B) * Real.sqrt (X : ℝ) := this
        _ = Real.sqrt (X : ℝ) / (20 * B) := by ring
    have h2 : B * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 <
        B * Real.sqrt (X : ℝ) * (Real.sqrt (X : ℝ) / (20 * B)) :=
      mul_lt_mul_of_pos_left h1 (mul_pos hB_pos hsqX_pos)
    have h3 : B * Real.sqrt (X : ℝ) * (Real.sqrt (X : ℝ) / (20 * B)) = (X : ℝ) / 20 := by
      have hB_ne : B ≠ 0 := hB_pos.ne'
      calc B * Real.sqrt (X : ℝ) * (Real.sqrt (X : ℝ) / (20 * B))
        = (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * B / (20 * B) := by ring
        _ = (X : ℝ) * B / (20 * B) := by rw [hsq_eq]
        _ = (X : ℝ) / 20 := by field_simp
    linarith
  linarith

/-! ## Part 4: Assembly of `L-oeis-a248123-problem` -/

theorem main_theorem :
    let a (n : ℕ) : ℕ :=
      sInf { m : ℕ | 0 < m ∧ Nat.gcd m n = 1 ∧ (m * n) ∣ catalan (m + n) }
    ∀ (n : ℕ), 0 < n → 0 < a n := by
  intro a n hn
  suffices hne : ({ m : ℕ | 0 < m ∧ Nat.gcd m n = 1 ∧ (m * n) ∣ catalan (m + n) }).Nonempty by
    exact (Nat.sInf_mem hne).1
  by_cases hn1 : n = 1
  · refine ⟨1, by omega, by simp [hn1], ?_⟩
    rw [hn1]
    exact one_dvd _
  obtain ⟨M, m₀, hM_ge8, hcop_m₀, hcrt⟩ := exists_crt_modulus_for_n n hn
  have : NeZero M := ⟨by omega⟩
  obtain ⟨X₀, hX₀⟩ := exists_prime_modEq_one_in_interval (M := M)
  set B := max X₀ (2 * n + 20)
  obtain ⟨p₂, hp₂_gt, hp₂_pr, hp₂_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (by omega : M ≠ 0) hcop_m₀
  have hp₂_ge : X₀ ≤ p₂ := le_trans (le_max_left _ _) hp₂_gt.le
  obtain ⟨p₁, hp₁_pr, hp₁_lo, hp₁_hi, hp₁_mod⟩ := hX₀ p₂ hp₂_ge
  set m := p₁ * p₂
  have hm_pos : 0 < m := mul_pos hp₁_pr.pos hp₂_pr.pos
  have hm_mod : m ≡ m₀ [MOD M] := by
    have hmul := hp₁_mod.mul hp₂_mod
    simpa [m] using hmul
  obtain ⟨hcop_m_n, hn_dvd⟩ := hcrt m hm_mod
  have hp₁_gt_n : n + 1 < p₁ := by
    have : 2 * n + 20 < p₂ := lt_of_le_of_lt (le_max_right _ _) hp₂_gt
    omega
  have hp₁_lt_p₂ : p₁ < p₂ := by omega
  have hp₂_lt_2p₁ : p₂ < 2 * p₁ := by omega
  have h3p₁_lt_2p₂ : 3 * p₁ < 2 * p₂ := by
    have : 5 * p₁ ≤ 3 * p₂ := by omega
    have : 2 ≤ p₁ := hp₁_pr.two_le
    omega
  have hp₁_dvd : p₁ ∣ catalan (m + n) :=
    prime_one_dvd_catalan hp₁_pr hp₁_gt_n h3p₁_lt_2p₂ hp₂_lt_2p₁
  have hp₂_dvd : p₂ ∣ catalan (m + n) :=
    prime_two_dvd_catalan hp₂_pr (by omega) hp₁_lt_p₂ hp₂_lt_2p₁
  have hcop_p₁_p₂ : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁_pr hp₂_pr).mpr hp₁_lt_p₂.ne
  have hm_dvd : m ∣ catalan (m + n) := hcop_p₁_p₂.mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_dvd
  have hmn_dvd : m * n ∣ catalan (m + n) := hcop_m_n.mul_dvd_of_dvd_of_dvd hm_dvd hn_dvd
  exact ⟨m, hm_pos, Nat.coprime_iff_gcd_eq_one.mp hcop_m_n, hmn_dvd⟩

end OeisA248123Proof

theorem Conjectures.Oeis.A248123Problem : (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      sInf { m : ℕ | 0 < m ∧ Nat.gcd m n = 1 ∧ (m * n) ∣ catalan (m + n) }
    ∀ (n : ℕ) (hn : 0 < n), 0 < a n) := by
  exact OeisA248123Proof.main_theorem
