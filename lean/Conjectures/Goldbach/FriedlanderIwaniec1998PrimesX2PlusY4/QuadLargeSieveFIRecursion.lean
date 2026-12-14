import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIStep

/-!
# Heath-Brown (1995) Quadratic Large Sieve: Full Recursion & Theorem 1

This module closes the Heath-Brown (1995) recursive descent from `QuadLargeSieveFIStep`:
1. `chebyshev_prime_count_lower` & `exists_odd_primes_Icc`: elementary `ℕ`-arithmetic Chebyshev
   lower bound on primes in `[L, 2 k]` from `Nat.choose (2 * k) k`.
2. `quadSieveBound_dyadic_all`: removes the restriction `M ≥ 2 * N₀^(2 - 1/ξ)` from
   `quadSieveBound_dyadic_bootstrap_step` via an odd-prime shift `m ↦ p * m`.
3. `quadSieveBound_of_dyadic`: lifts dyadic bounds on `(oddSqfDyad, oddSqfDyad)` to full
   `QuadSieveBound M N` on `(oddSqf M, oddSqf N)`.
4. `quadSieveBound_bootstrap_step` & `quadSieveBound_iter`: descends along `ξ_r = (r + 2) / (r + 1) → 1`.
5. `heath_brown_quad_large_sieve` & `heath_brown_quad_large_sieve_bilinear`:
   **Heath-Brown (1995), Theorem 1** (sharp quadratic large sieve for odd squarefree integers).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Real Complex Finset

/-! ## Section 1: Elementary Chebyshev prime count lower bound -/

/-- Elementary Chebyshev lower bound (pure `ℕ` arithmetic via `Nat.choose (2 * k) k`):
`2 * k ≤ (Nat.log 2 (2 * k) + 1) * (#{p ∈ [1, 2k] | p prime} + 1)`. -/
lemma chebyshev_prime_count_lower {k : ℕ} (hk : 1 ≤ k) :
    2 * k ≤ (Nat.log 2 (2 * k) + 1) * (((Finset.Icc 1 (2 * k)).filter Nat.Prime).card + 1) := by
  set c := Nat.choose (2 * k) k
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  have h2k_pos : 0 < 2 * k := by omega
  have hpow_le : 2 ^ (2 * k) ≤ (2 * k + 1) * c := by
    rw [← Nat.sum_range_choose (2 * k)]
    calc ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i
        ≤ ∑ _i ∈ Finset.range (2 * k + 1), c := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hmid := Nat.choose_le_middle i (2 * k)
          have hdiv : 2 * k / 2 = k := by omega
          rwa [hdiv] at hmid
      _ = (2 * k + 1) * c := by simp
  have hpf_sub : c.primeFactors ⊆ (Finset.Icc 1 (2 * k)).filter Nat.Prime := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_c : p ∣ c := Nat.dvd_of_mem_primeFactors hp
    have hc_dvd_fac : c ∣ (2 * k).factorial := by
      refine ⟨k.factorial * k.factorial, ?_⟩
      have hmul := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      have hsub : 2 * k - k = k := by omega
      rw [hsub] at hmul
      linarith [hmul, show c * (k.factorial * k.factorial) = c * k.factorial * k.factorial by ring]
    have hp_le : p ≤ 2 * k := (Nat.Prime.dvd_factorial hp_prime).mp (hp_dvd_c.trans hc_dvd_fac)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le⟩, hp_prime⟩
  set s := Nat.log 2 (2 * k) + 1
  have h2k_lt : 2 * k < 2 ^ s := Nat.lt_pow_succ_log_self (by norm_num) (2 * k)
  have hc_le : c ≤ (2 ^ s) ^ ((Finset.Icc 1 (2 * k)).filter Nat.Prime).card := by
    have hfac_eq := Nat.prod_factorization_pow_eq_self hc_pos.ne'
    have h1 : c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) := by
      simpa [Finsupp.prod, Nat.support_factorization] using hfac_eq.symm
    rw [h1]
    calc ∏ p ∈ c.primeFactors, p ^ (c.factorization p)
        ≤ ∏ _p ∈ c.primeFactors, 2 ^ s :=
          Finset.prod_le_prod' (fun p _ =>
            (Nat.pow_factorization_choose_le h2k_pos).trans (le_of_lt h2k_lt))
      _ = (2 ^ s) ^ c.primeFactors.card := by simp
      _ ≤ (2 ^ s) ^ ((Finset.Icc 1 (2 * k)).filter Nat.Prime).card :=
          Nat.pow_le_pow_right (by positivity) (Finset.card_le_card hpf_sub)
  set P := ((Finset.Icc 1 (2 * k)).filter Nat.Prime).card
  have h2_le : 2 ^ (2 * k) ≤ 2 ^ (s * (P + 1)) := by
    calc 2 ^ (2 * k) ≤ (2 * k + 1) * c := hpow_le
      _ ≤ 2 ^ s * (2 ^ s) ^ P := Nat.mul_le_mul (by omega) hc_le
      _ = 2 ^ s * 2 ^ (s * P) := by rw [← pow_mul]
      _ = 2 ^ (s + s * P) := by rw [← pow_add]
      _ = 2 ^ (s * (P + 1)) := by ring_nf
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2_le

/-- Helper: `l + 6 ≤ 2 ^ (l + 3)` for all `l : ℕ`. -/
private lemma add_six_le_two_pow_add_three (l : ℕ) : l + 6 ≤ 2 ^ (l + 3) := by
  induction l with
  | zero => norm_num
  | succ n ih =>
    calc n + 1 + 6 ≤ 2 * (n + 6) := by omega
      _ ≤ 2 * 2 ^ (n + 3) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1 + 3) := by ring

/-- For any `L ≥ 3` and `T : ℕ`, with `B = L + T + 4` and `k = 2 * B * (Nat.log 2 B + 6)`,
there exists a Finset `P` of `T` distinct odd primes in `[L, 2 * k]`. -/
lemma exists_odd_primes_Icc {L T : ℕ} (hL : 3 ≤ L) :
    let B := L + T + 4
    let k := 2 * B * (Nat.log 2 B + 6)
    ∃ P : Finset ℕ, P.card = T ∧ ∀ p ∈ P, p.Prime ∧ Odd p ∧ L ≤ p ∧ p ≤ 2 * k := by
  intro B k
  have hB_ge : 7 ≤ B := by omega
  have hk_ge : 1 ≤ k := Nat.mul_pos (by omega) (by omega)
  set l := Nat.log 2 B
  have hB_lt : B < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
  have hl_le : l + 6 ≤ 2 ^ (l + 3) := add_six_le_two_pow_add_three l
  have h2k_lt : 2 * k < 2 ^ (2 * l + 6) := by
    have hmul : B * (l + 6) < 2 ^ (l + 1) * 2 ^ (l + 3) :=
      Nat.mul_lt_mul_of_lt_of_le' hB_lt hl_le (by positivity)
    have h4 : 2 * k = 4 * (B * (l + 6)) := by dsimp only [k]; ring
    rw [h4]
    calc 4 * (B * (l + 6)) < 4 * (2 ^ (l + 1) * 2 ^ (l + 3)) :=
          Nat.mul_lt_mul_of_pos_left hmul (by norm_num)
      _ = 2 ^ (2 * l + 6) := by rw [← pow_add]; ring_nf
  have hlog_le : Nat.log 2 (2 * k) + 1 ≤ 2 * (l + 6) := by
    have hlt : Nat.log 2 (2 * k) < 2 * l + 6 := Nat.log_lt_of_lt_pow (by omega) h2k_lt
    omega
  set P_all := (Finset.Icc 1 (2 * k)).filter Nat.Prime
  have hcheb := chebyshev_prime_count_lower hk_ge
  have h2B_le : 2 * B ≤ P_all.card + 1 := by
    have h1 : 2 * (l + 6) * (2 * B) = 2 * k := by dsimp only [k]; ring
    have h2 : 2 * (l + 6) * (2 * B) ≤ 2 * (l + 6) * (P_all.card + 1) := by
      calc 2 * (l + 6) * (2 * B) = 2 * k := h1
        _ ≤ (Nat.log 2 (2 * k) + 1) * (P_all.card + 1) := hcheb
        _ ≤ 2 * (l + 6) * (P_all.card + 1) := Nat.mul_le_mul_right _ hlog_le
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  set Q := (Finset.Icc L (2 * k)).filter Nat.Prime
  have hsub_union : P_all ⊆ Finset.range L ∪ Q := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hIcc := Finset.mem_Icc.mp hmem.1
    by_cases hlt : p < L
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hIcc.2⟩, hmem.2⟩)
  have hQ_card : T ≤ Q.card := by
    have hcu : P_all.card ≤ L + Q.card :=
      (Finset.card_le_card hsub_union).trans ((Finset.card_union_le _ _).trans (by simp))
    omega
  obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hQ_card
  refine ⟨P, hP_card, fun p hp => ?_⟩
  have hmem := Finset.mem_filter.mp (hP_sub hp)
  have hIcc := Finset.mem_Icc.mp hmem.1
  exact ⟨hmem.2, hmem.2.odd_of_ne_two (by omega), hIcc.1, hIcc.2⟩

/-! ## Section 2: Prime-shift extension to all dyadic `(M₀, N₀)` -/

/-- Helper: partition `∑ n ∈ oddSqf N, f n` into `Nat.log 2 N + 1` dyadic blocks cleanly. -/
private lemma dyadic_oddSqf_partition {α : Type*} [AddCommMonoid α] {N : ℕ} (hN : 1 ≤ N) (f : ℕ → α) :
    (∑ n ∈ oddSqf N, f n) =
      ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ n ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun n => n ≤ N ∧ Odd n ∧ Squarefree n), f n := by
  unfold oddSqf
  rw [Finset.sum_filter, dyadic_Icc_partition hN]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  symm
  have hfilt : (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun n => n ≤ N ∧ Odd n ∧ Squarefree n) =
      ((Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ N)).filter (fun n => Odd n ∧ Squarefree n) := by
    ext n; simp [and_assoc]
  rw [hfilt, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun _ _ => by congr 1)

/-- Helper: `2 ^ m.primeFactors.card ≤ m` for all `1 ≤ m`. -/
private lemma two_pow_card_primeFactors_le {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m.primeFactors.card ≤ m := by
  have hprod_le : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := hprod_le

/-- Helper: for `m ∈ oddSqfDyad M₀` and a Finset `P` of `Nat.log 2 (2 * M₀) + 2` primes,
there exists `p ∈ P` with `¬ (p ∣ m)`. -/
private lemma exists_prime_not_dvd_of_card {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (P : Finset ℕ) (hP_card : P.card = Nat.log 2 (2 * M₀) + 2)
    (hP_prime : ∀ p ∈ P, p.Prime)
    {m : ℕ} (hm : m ∈ oddSqfDyad M₀) :
    ∃ p ∈ P, ¬ (p ∣ m) := by
  have hm_rng : M₀ ≤ m ∧ m ≤ 2 * M₀ := by
    simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.2, hm.1.1.2⟩
  have hcard_lt : m.primeFactors.card < P.card := by
    have h1 : 2 ^ m.primeFactors.card < 2 ^ (Nat.log 2 (2 * M₀) + 1) :=
      (two_pow_card_primeFactors_le (by omega)).trans_lt
        (hm_rng.2.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) (2 * M₀)))
    have h2 : m.primeFactors.card < Nat.log 2 (2 * M₀) + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
    omega
  by_contra hall
  push_neg at hall
  have hsub : P ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨hP_prime p hp, hall p hp, by omega⟩
  have := Finset.card_le_card hsub
  omega

/-- Helper: Part 1 (`¬ p ∣ m`, `¬ p ∣ n`) of the prime-shift bound for a single odd prime `p`. -/
private lemma prime_shift_coprime_part {ξ' η₁ C_s : ℝ}
    (hCs : 0 < C_s) (hStep : ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → (2 : ℝ) * (N : ℝ) ^ ξ' ≤ (M : ℝ) →
      ∀ b : ℕ → ℂ,
        (∑ m ∈ oddSqfDyad M, ‖∑ n ∈ oddSqfDyad N, b n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
          C_s * (((M * N : ℕ) : ℝ) ^ η₁) * (M : ℝ) * ∑ n ∈ oddSqfDyad N, ‖b n‖ ^ 2)
    {M₀ N₀ p : ℕ} (hM₀ : 1 ≤ M₀) (hN₀ : 1 ≤ N₀)
    (hp_prime : p.Prime) (hp_odd : Odd p)
    (hpM_ge : (2 : ℝ) * (N₀ : ℝ) ^ ξ' ≤ ((p * M₀ : ℕ) : ℝ))
    (a : ℕ → ℂ) :
    (∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
      ‖∑ n ∈ (oddSqfDyad N₀).filter (fun n => ¬ (p ∣ n)), a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
      C_s * ((((p * M₀) * N₀ : ℕ) : ℝ) ^ η₁) * ((p * M₀ : ℕ) : ℝ) *
        ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
  let a_cop : ℕ → ℂ := fun n => if ¬ (p ∣ n) then a n * (jacobiSym (n : ℤ) p : ℂ) else 0
  have hinner_eq : ∀ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
      (∑ n ∈ (oddSqfDyad N₀).filter (fun n => ¬ (p ∣ n)), a n * (jacobiSym (n : ℤ) m : ℂ)) =
      ∑ n ∈ oddSqfDyad N₀, a_cop n * (jacobiSym (n : ℤ) (p * m) : ℂ) := by
    intro m hm
    have hm_pos : 0 < m := by
      have := (Finset.mem_filter.mp hm).1
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1.1
    have : NeZero m := ⟨hm_pos.ne'⟩
    have : NeZero p := ⟨hp_prime.pos.ne'⟩
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n _
    dsimp only [a_cop]
    by_cases hpdvd : p ∣ n
    · simp [hpdvd]
    · simp only [hpdvd, not_false_eq_true, ↓reduceIte]
      have hcop : Int.gcd (n : ℤ) p = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact (hp_prime.coprime_iff_not_dvd.mpr hpdvd).symm
      have hsq : (jacobiSym (n : ℤ) p : ℂ) * (jacobiSym (n : ℤ) p : ℂ) = 1 := by
        have h1 : jacobiSym (n : ℤ) p ^ 2 = 1 := jacobiSym.sq_one hcop
        have h2 : ((jacobiSym (n : ℤ) p : ℂ) ^ 2) = 1 := by exact_mod_cast h1
        simpa [sq] using h2
      have hmul_j : (jacobiSym (n : ℤ) (p * m) : ℂ) =
          (jacobiSym (n : ℤ) p : ℂ) * (jacobiSym (n : ℤ) m : ℂ) := by
        rw [jacobiSym.mul_right]; push_cast; rfl
      rw [hmul_j]
      calc a n * (jacobiSym (n : ℤ) m : ℂ)
          = a n * (1 * (jacobiSym (n : ℤ) m : ℂ)) := by ring
        _ = a n * (((jacobiSym (n : ℤ) p : ℂ) * (jacobiSym (n : ℤ) p : ℂ)) * (jacobiSym (n : ℤ) m : ℂ)) := by
            rw [hsq]
        _ = _ := by ring
  have himg_sub : ((oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m))).image (fun m => p * m) ⊆
      oddSqfDyad (p * M₀) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rcases Finset.mem_filter.mp hm with ⟨hm_dy, hndvd⟩
    simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm_dy ⊢
    have hcop : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hndvd
    have hsqf : Squarefree (p * m) := (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hm_dy.1.2.2⟩
    refine ⟨⟨⟨Nat.mul_pos hp_prime.pos hm_dy.1.1.1, ?_⟩, hp_odd.mul hm_dy.1.2.1, hsqf⟩, ?_⟩
    · calc p * m ≤ p * (2 * M₀) := Nat.mul_le_mul_left p hm_dy.1.1.2
        _ = 2 * (p * M₀) := by ring
    · exact Nat.mul_le_mul_left p hm_dy.2
  have hsum_le :
      (∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
        ‖∑ n ∈ (oddSqfDyad N₀).filter (fun n => ¬ (p ∣ n)), a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
      ∑ m' ∈ oddSqfDyad (p * M₀),
        ‖∑ n ∈ oddSqfDyad N₀, a_cop n * (jacobiSym (n : ℤ) m' : ℂ)‖ ^ 2 := by
    calc _ = ∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
              ‖∑ n ∈ oddSqfDyad N₀, a_cop n * (jacobiSym (n : ℤ) (p * m) : ℂ)‖ ^ 2 :=
            Finset.sum_congr rfl (fun m hm => by rw [hinner_eq m hm])
      _ = ∑ m' ∈ ((oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m))).image (fun m => p * m),
            ‖∑ n ∈ oddSqfDyad N₀, a_cop n * (jacobiSym (n : ℤ) m' : ℂ)‖ ^ 2 := by
            rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp_prime.pos hxy)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => sq_nonneg _)
  have ha_cop_le : (∑ n ∈ oddSqfDyad N₀, ‖a_cop n‖ ^ 2) ≤ ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
    refine Finset.sum_le_sum (fun n _ => ?_)
    dsimp only [a_cop]
    by_cases hpdvd : p ∣ n
    · simp [hpdvd]
    · simp only [hpdvd, not_false_eq_true, ↓reduceIte]
      rw [norm_mul]
      have hj : ‖(jacobiSym (n : ℤ) p : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        rcases jacobiSym.trichotomy (n : ℤ) p with h | h | h <;> (rw [h]; norm_num)
      have h1 : ‖a n‖ * ‖(jacobiSym (n : ℤ) p : ℂ)‖ ≤ ‖a n‖ * 1 :=
        mul_le_mul_of_nonneg_left hj (norm_nonneg _)
      rw [mul_one] at h1
      exact pow_le_pow_left₀ (by positivity) h1 2
  have hstep_app := hStep (p * M₀) N₀ (Nat.mul_pos hp_prime.pos hM₀) hN₀ hpM_ge a_cop
  refine hsum_le.trans (hstep_app.trans ?_)
  exact mul_le_mul_of_nonneg_left ha_cop_le (by positivity)

/-- Helper: Part 2 (`p ∣ n`) of the prime-shift bound for a single odd prime `p`. -/
private lemma prime_shift_div_part {ξ' η₁ C_s : ℝ}
    (hCs : 0 < C_s) (hη₁_nn : 0 ≤ η₁) (hξ'1 : 1 < ξ') (hξ'2 : ξ' ≤ 2)
    (hStep : ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → (2 : ℝ) * (N : ℝ) ^ ξ' ≤ (M : ℝ) →
      ∀ b : ℕ → ℂ,
        (∑ m ∈ oddSqfDyad M, ‖∑ n ∈ oddSqfDyad N, b n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
          C_s * (((M * N : ℕ) : ℝ) ^ η₁) * (M : ℝ) * ∑ n ∈ oddSqfDyad N, ‖b n‖ ^ 2)
    {M₀ N₀ p : ℕ} (hM₀ : 1 ≤ M₀) (hN₀ : 1 ≤ N₀)
    (hM_lt : (M₀ : ℝ) < 2 * (N₀ : ℝ) ^ ξ')
    (hp_prime : p.Prime)
    (hp_ge : 16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) ≤ (p : ℝ))
    (a : ℕ → ℂ) :
    (∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
      ‖∑ n ∈ (oddSqfDyad N₀).filter (fun n => p ∣ n), a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
      (Nat.log 2 (2 * N₀) + 1 : ℝ) * C_s * ((((M₀ * (2 * N₀) : ℕ) : ℝ)) ^ η₁) * (M₀ : ℝ) *
        ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
  set S_div := (oddSqfDyad N₀).filter (fun n => p ∣ n)
  set N₁ := 2 * N₀ / p
  by_cases hN₁ : N₁ = 0
  · have hEmpty : S_div = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_dy, hpdvd⟩
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn_dy
      have hp_le_n : p ≤ n := Nat.le_of_dvd hn_dy.1.1.1 hpdvd
      have : 1 ≤ 2 * N₀ / p := Nat.div_pos (hp_le_n.trans hn_dy.1.1.2) hp_prime.pos
      omega
    rw [hEmpty]; simp; positivity
  have hN₁_ge1 : 1 ≤ N₁ := Nat.pos_of_ne_zero hN₁
  let b : ℕ → ℂ := fun n' => if p * n' ∈ S_div then a (p * n') else 0
  have hinner_norm : ∀ m ∈ oddSqfDyad M₀,
      ‖∑ n ∈ S_div, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      ‖∑ n' ∈ oddSqf N₁, b n' * (jacobiSym (n' : ℤ) m : ℂ)‖ ^ 2 := by
    intro m _
    have hbij : (∑ n ∈ S_div, a n * (jacobiSym (n : ℤ) m : ℂ)) =
        (jacobiSym (p : ℤ) m : ℂ) * ∑ n' ∈ oddSqf N₁, b n' * (jacobiSym (n' : ℤ) m : ℂ) := by
      rw [Finset.mul_sum]
      have hsub : S_div.image (fun n => n / p) ⊆ oddSqf N₁ := by
        intro n' hn'
        rcases Finset.mem_image.mp hn' with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨hn_dy, hpdvd⟩
        simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn_dy ⊢
        have hpmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
        have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn_dy.1.1.1 hpdvd) hp_prime.pos
        have hle : n / p ≤ N₁ := Nat.div_le_div_right hn_dy.1.1.2
        have hodd : Odd (n / p) := (Nat.odd_mul.mp (hpmul.symm ▸ hn_dy.1.2.1)).2
        have hsqf : Squarefree (n / p) := Squarefree.of_mul_right (hpmul.symm ▸ hn_dy.1.2.2)
        exact ⟨⟨hge1, hle⟩, hodd, hsqf⟩
      have hsum_b : (∑ n' ∈ oddSqf N₁, (jacobiSym (p : ℤ) m : ℂ) * (b n' * (jacobiSym (n' : ℤ) m : ℂ))) =
          ∑ n' ∈ S_div.image (fun n => n / p),
            (jacobiSym (p : ℤ) m : ℂ) * (a (p * n') * (jacobiSym (n' : ℤ) m : ℂ)) := by
        rw [← Finset.sum_subset hsub (fun n' _ hnot => by
          have hnot_mem : ¬ (p * n' ∈ S_div) := fun hmem =>
            hnot (Finset.mem_image.mpr ⟨p * n', hmem, Nat.mul_div_cancel_left n' hp_prime.pos⟩)
          simp [b, hnot_mem])]
        refine Finset.sum_congr rfl (fun n' hn' => ?_)
        rcases Finset.mem_image.mp hn' with ⟨n, hn, rfl⟩
        have hpmul : p * (n / p) = n := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
        dsimp only [b]; rw [if_pos (hpmul.symm ▸ hn)]
      rw [hsum_b, Finset.sum_image]
      · refine Finset.sum_congr rfl (fun n hn => ?_)
        have hpdvd : p ∣ n := (Finset.mem_filter.mp hn).2
        have hpmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
        rw [hpmul]
        have hj : (jacobiSym (n : ℤ) m : ℂ) =
            (jacobiSym (p : ℤ) m : ℂ) * (jacobiSym ((n / p : ℕ) : ℤ) m : ℂ) := by
          have : (n : ℤ) = (p : ℤ) * ((n / p : ℕ) : ℤ) := by exact_mod_cast hpmul.symm
          rw [this, jacobiSym.mul_left]; push_cast; rfl
        rw [hj]; ring
      · intro x hx y hy hxy
        dsimp only at hxy
        have hx' := Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2
        have hy' := Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2
        rw [← hx', ← hy', hxy]
    rw [hbij, norm_mul]
    have hj : ‖(jacobiSym (p : ℤ) m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      rcases jacobiSym.trichotomy (p : ℤ) m with h | h | h <;> (rw [h]; norm_num)
    have h1 : ‖(jacobiSym (p : ℤ) m : ℂ)‖ * ‖∑ n' ∈ oddSqf N₁, b n' * (jacobiSym (n' : ℤ) m : ℂ)‖ ≤
        1 * ‖∑ n' ∈ oddSqf N₁, b n' * (jacobiSym (n' : ℤ) m : ℂ)‖ :=
      mul_le_mul_of_nonneg_right hj (norm_nonneg _)
    rw [one_mul] at h1
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hN₁_real_le : (N₁ : ℝ) ≤ (M₀ : ℝ) / (8 * (N₀ : ℝ) ^ (ξ' - 1)) := by
    have h1 : (N₁ : ℝ) ≤ (2 * (N₀ : ℝ)) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self (2 * N₀) p
    have h2 : (2 * (N₀ : ℝ)) / (p : ℝ) ≤ (2 * (N₀ : ℝ)) / (16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp_ge
    refine h1.trans (h2.trans ?_)
    have hpow : (N₀ : ℝ) ^ ξ' = (N₀ : ℝ) * (N₀ : ℝ) ^ (ξ' - 1) := by
      rw [← Real.rpow_one_add' hN₀_pos.le (by linarith : (1 : ℝ) + (ξ' - 1) ≠ 0)]; ring_nf
    rw [hpow]
    have hden_ne : (N₀ : ℝ) * (N₀ : ℝ) ^ (ξ' - 1) ≠ 0 := by positivity
    field_simp [hM₀_pos.ne', hN₀_pos.ne', hden_ne]
    ring_nf; rfl
  have h2pow_le_M₀ : ∀ j ∈ Finset.range (Nat.log 2 N₁ + 1),
      (2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ ξ' ≤ (M₀ : ℝ) := by
    intro j hj
    have hj_le : 2 ^ j ≤ N₁ := Nat.pow_le_of_le_log hN₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ (M₀ : ℝ) / (8 * (N₀ : ℝ) ^ (ξ' - 1)) :=
      (by exact_mod_cast hj_le : ((2 ^ j : ℕ) : ℝ) ≤ (N₁ : ℝ)).trans hN₁_real_le
    have hstep1 : ((2 ^ j : ℕ) : ℝ) ^ ξ' ≤ ((M₀ : ℝ) / (8 * (N₀ : ℝ) ^ (ξ' - 1))) ^ ξ' :=
      Real.rpow_le_rpow (by positivity) h2j_le (by linarith)
    have hsplit_rpow : ((M₀ : ℝ) / (8 * (N₀ : ℝ) ^ (ξ' - 1))) ^ ξ' =
        (M₀ : ℝ) * (((M₀ : ℝ) / (N₀ : ℝ) ^ ξ') ^ (ξ' - 1)) / (8 : ℝ) ^ ξ' := by
      rw [Real.div_rpow hM₀_pos.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hN₀_pos.le, Real.div_rpow hM₀_pos.le (by positivity),
        ← Real.rpow_mul hN₀_pos.le]
      have hM_split : (M₀ : ℝ) ^ ξ' = (M₀ : ℝ) * (M₀ : ℝ) ^ (ξ' - 1) := by
        rw [← Real.rpow_one_add' hM₀_pos.le (by linarith : (1 : ℝ) + (ξ' - 1) ≠ 0)]; ring_nf
      rw [hM_split, show (ξ' - 1) * ξ' = ξ' * (ξ' - 1) by ring]
      field_simp [show (8 : ℝ) ^ ξ' ≠ 0 by positivity,
        show (N₀ : ℝ) ^ (ξ' * (ξ' - 1)) ≠ 0 by positivity]
    have hratio_le : ((M₀ : ℝ) / (N₀ : ℝ) ^ ξ') ^ (ξ' - 1) ≤ 2 := by
      have hlt2 : (M₀ : ℝ) / (N₀ : ℝ) ^ ξ' ≤ 2 := (div_le_iff₀ (by positivity)).mpr hM_lt.le
      calc ((M₀ : ℝ) / (N₀ : ℝ) ^ ξ') ^ (ξ' - 1)
          ≤ (2 : ℝ) ^ (ξ' - 1) := Real.rpow_le_rpow (by positivity) hlt2 (by linarith)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h8_ge : (8 : ℝ) ≤ (8 : ℝ) ^ ξ' := by
      calc (8 : ℝ) = (8 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 8).symm
        _ ≤ (8 : ℝ) ^ ξ' := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ ξ'
        ≤ 2 * ((M₀ : ℝ) * (((M₀ : ℝ) / (N₀ : ℝ) ^ ξ') ^ (ξ' - 1)) / (8 : ℝ) ^ ξ') := by
          rw [← hsplit_rpow]; exact mul_le_mul_of_nonneg_left hstep1 (by norm_num)
      _ ≤ 2 * ((M₀ : ℝ) * 2 / 8) := by gcongr
      _ = (1 / 2 : ℝ) * (M₀ : ℝ) := by ring
      _ ≤ (M₀ : ℝ) := by linarith
  let bj (j : ℕ) (n' : ℕ) : ℂ := if n' < 2 * 2 ^ j ∧ n' ≤ N₁ then b n' else 0
  have hdyad_part : ∀ m ∈ oddSqfDyad M₀,
      (∑ n' ∈ oddSqf N₁, b n' * (jacobiSym (n' : ℤ) m : ℂ)) =
      ∑ j ∈ Finset.range (Nat.log 2 N₁ + 1),
        ∑ n' ∈ oddSqfDyad (2 ^ j), bj j n' * (jacobiSym (n' : ℤ) m : ℂ) := by
    intro m _
    rw [dyadic_oddSqf_partition hN₁_ge1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsub : (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun n' => n' ≤ N₁ ∧ Odd n' ∧ Squarefree n') ⊆
        oddSqfDyad (2 ^ j) := by
      intro n' hn'
      rcases Finset.mem_filter.mp hn' with ⟨hIco, _, hodd, hsqf⟩
      rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos j) hlo), le_of_lt hhi⟩, hodd, hsqf⟩, hlo⟩
    symm
    have hzero : ∀ n' ∈ oddSqfDyad (2 ^ j),
        n' ∉ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun n' => n' ≤ N₁ ∧ Odd n' ∧ Squarefree n') →
        bj j n' * (jacobiSym (n' : ℤ) m : ℂ) = 0 := by
      intro n' hn' hnot
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn'
      simp only [Finset.mem_filter, Finset.mem_Ico, not_and] at hnot
      dsimp only [bj]
      have hfalse : ¬ (n' < 2 * 2 ^ j ∧ n' ≤ N₁) := fun ⟨hlt, hle⟩ =>
        hnot ⟨hn'.2, hlt⟩ hle hn'.1.2.1 hn'.1.2.2
      simp [hfalse]
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl (fun n' hn' => ?_)
    rcases Finset.mem_filter.mp hn' with ⟨hIco, hle, _, _⟩
    dsimp only [bj]
    rw [if_pos ⟨(Finset.mem_Ico.mp hIco).2, hle⟩]
  have hcs_m : ∀ m ∈ oddSqfDyad M₀,
      ‖∑ n' ∈ oddSqf N₁, b n' * (jacobiSym (n' : ℤ) m : ℂ)‖ ^ 2 ≤
      (Nat.log 2 N₁ + 1 : ℝ) * ∑ j ∈ Finset.range (Nat.log 2 N₁ + 1),
        ‖∑ n' ∈ oddSqfDyad (2 ^ j), bj j n' * (jacobiSym (n' : ℤ) m : ℂ)‖ ^ 2 := by
    intro m hm
    rw [hdyad_part m hm]
    have h1 := norm_sum_le (Finset.range (Nat.log 2 N₁ + 1))
      (fun j => ∑ n' ∈ oddSqfDyad (2 ^ j), bj j n' * (jacobiSym (n' : ℤ) m : ℂ))
    have h2 : ‖∑ j ∈ Finset.range (Nat.log 2 N₁ + 1),
        ∑ n' ∈ oddSqfDyad (2 ^ j), bj j n' * (jacobiSym (n' : ℤ) m : ℂ)‖ ^ 2 ≤
      (∑ j ∈ Finset.range (Nat.log 2 N₁ + 1),
        (1 : ℝ) * ‖∑ n' ∈ oddSqfDyad (2 ^ j), bj j n' * (jacobiSym (n' : ℤ) m : ℂ)‖) ^ 2 := by
      simp_rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    simp
  have hbj_sum : (∑ j ∈ Finset.range (Nat.log 2 N₁ + 1), ∑ n' ∈ oddSqfDyad (2 ^ j), ‖bj j n'‖ ^ 2) ≤
      ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
    have h1 : (∑ j ∈ Finset.range (Nat.log 2 N₁ + 1), ∑ n' ∈ oddSqfDyad (2 ^ j), ‖bj j n'‖ ^ 2) =
        ∑ n' ∈ oddSqf N₁, ‖b n'‖ ^ 2 := by
      symm
      rw [dyadic_oddSqf_partition hN₁_ge1]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hsub : (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun n' => n' ≤ N₁ ∧ Odd n' ∧ Squarefree n') ⊆
          oddSqfDyad (2 ^ j) := by
        intro n' hn'
        rcases Finset.mem_filter.mp hn' with ⟨hIco, _, hodd, hsqf⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
        simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos j) hlo), le_of_lt hhi⟩, hodd, hsqf⟩, hlo⟩
      symm
      rw [← Finset.sum_subset hsub (fun n' hn' hnot => ?_)]
      · refine Finset.sum_congr rfl (fun n' hn' => ?_)
        rcases Finset.mem_filter.mp hn' with ⟨hIco, hle, _, _⟩
        dsimp only [bj]; rw [if_pos ⟨(Finset.mem_Ico.mp hIco).2, hle⟩]
      · simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn'
        simp only [Finset.mem_filter, Finset.mem_Ico, not_and] at hnot
        dsimp only [bj]
        have hf : ¬ (n' < 2 * 2 ^ j ∧ n' ≤ N₁) := fun ⟨hlt, hle⟩ => hnot ⟨hn'.2, hlt⟩ hle hn'.1.2.1 hn'.1.2.2
        simp [hf]
    rw [h1]
    have himg : ((oddSqf N₁).filter (fun n' => p * n' ∈ S_div)).image (fun n' => p * n') ⊆ oddSqfDyad N₀ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n', hn', rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn').2).1
    calc ∑ n' ∈ oddSqf N₁, ‖b n'‖ ^ 2
        = ∑ n' ∈ (oddSqf N₁).filter (fun n' => p * n' ∈ S_div), ‖a (p * n')‖ ^ 2 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun n' _ => ?_)
          dsimp only [b]; split_ifs <;> simp
      _ = ∑ x ∈ ((oddSqf N₁).filter (fun n' => p * n' ∈ S_div)).image (fun n' => p * n'), ‖a x‖ ^ 2 := by
          rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp_prime.pos hxy)]
      _ ≤ ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
  have hN₁_le_2N₀ : N₁ ≤ 2 * N₀ := Nat.div_le_self _ _
  calc (∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
          ‖∑ n ∈ S_div, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2)
      ≤ ∑ m ∈ oddSqfDyad M₀, ‖∑ n' ∈ oddSqf N₁, b n' * (jacobiSym (n' : ℤ) m : ℂ)‖ ^ 2 := by
        calc _ ≤ ∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
                    ‖∑ n' ∈ oddSqf N₁, b n' * (jacobiSym (n' : ℤ) m : ℂ)‖ ^ 2 :=
                Finset.sum_le_sum (fun m hm => hinner_norm m (Finset.mem_filter.mp hm).1)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ m ∈ oddSqfDyad M₀,
          (Nat.log 2 N₁ + 1 : ℝ) * ∑ j ∈ Finset.range (Nat.log 2 N₁ + 1),
            ‖∑ n' ∈ oddSqfDyad (2 ^ j), bj j n' * (jacobiSym (n' : ℤ) m : ℂ)‖ ^ 2 :=
        Finset.sum_le_sum hcs_m
    _ = (Nat.log 2 N₁ + 1 : ℝ) * ∑ j ∈ Finset.range (Nat.log 2 N₁ + 1),
          ∑ m ∈ oddSqfDyad M₀, ‖∑ n' ∈ oddSqfDyad (2 ^ j), bj j n' * (jacobiSym (n' : ℤ) m : ℂ)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Nat.log 2 N₁ + 1 : ℝ) * ∑ j ∈ Finset.range (Nat.log 2 N₁ + 1),
          C_s * (((M₀ * (2 * N₀) : ℕ) : ℝ) ^ η₁) * (M₀ : ℝ) * ∑ n' ∈ oddSqfDyad (2 ^ j), ‖bj j n'‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj => ?_)) (by positivity)
        have hstep_j := hStep M₀ (2 ^ j) hM₀ (Nat.one_le_two_pow) (h2pow_le_M₀ j hj) (bj j)
        refine hstep_j.trans ?_
        have h2j_le : 2 ^ j ≤ 2 * N₀ :=
          (Nat.pow_le_of_le_log hN₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hN₁_le_2N₀
        have hrpow_le : (((M₀ * 2 ^ j : ℕ) : ℝ) ^ η₁) ≤ (((M₀ * (2 * N₀) : ℕ) : ℝ) ^ η₁) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.mul_le_mul_left M₀ h2j_le) hη₁_nn
        have hsum_nn : 0 ≤ ∑ n' ∈ oddSqfDyad (2 ^ j), ‖bj j n'‖ ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hCs.le) (by positivity)) hsum_nn
    _ = (Nat.log 2 N₁ + 1 : ℝ) * (C_s * (((M₀ * (2 * N₀) : ℕ) : ℝ) ^ η₁) * (M₀ : ℝ) *
          ∑ j ∈ Finset.range (Nat.log 2 N₁ + 1), ∑ n' ∈ oddSqfDyad (2 ^ j), ‖bj j n'‖ ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (Nat.log 2 (2 * N₀) + 1 : ℝ) * (C_s * (((M₀ * (2 * N₀) : ℕ) : ℝ) ^ η₁) * (M₀ : ℝ) *
          ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) := by
        have hlog_le : (Nat.log 2 N₁ + 1 : ℝ) ≤ (Nat.log 2 (2 * N₀) + 1 : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hN₁_le_2N₀) 1
        refine mul_le_mul hlog_le (mul_le_mul_of_nonneg_left hbj_sum (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- **Unrestricted Dyadic Bound**: removes `2 * N₀ ^ ξ' ≤ M₀` via the odd-prime shift lemma. -/
theorem quadSieveBound_dyadic_all {ξ' η₁ C_s : ℝ}
    (hCs : 0 < C_s) (hη₁_pos : 0 < η₁) (hξ'1 : 1 < ξ') (hξ'2 : ξ' ≤ 2)
    (hStep : ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → (2 : ℝ) * (N : ℝ) ^ ξ' ≤ (M : ℝ) →
      ∀ b : ℕ → ℂ,
        (∑ m ∈ oddSqfDyad M, ‖∑ n ∈ oddSqfDyad N, b n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
          C_s * (((M * N : ℕ) : ℝ) ^ η₁) * (M : ℝ) * ∑ n ∈ oddSqfDyad N, ‖b n‖ ^ 2)
    {η : ℝ} (hη_gt : 3 * η₁ < η) :
    ∃ C₂ > 0, ∀ M₀ N₀ : ℕ, 1 ≤ M₀ → 1 ≤ N₀ → ∀ a : ℕ → ℂ,
      (∑ m ∈ oddSqfDyad M₀, ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
        C₂ * (((M₀ * N₀ : ℕ) : ℝ) ^ η) * ((M₀ : ℝ) + (N₀ : ℝ) ^ ξ') *
          ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
  have hgap : 0 < η - 3 * η₁ := by linarith
  set ε_l := (η - 3 * η₁) / (6 * (η₁ + 1))
  have hε_l_pos : 0 < ε_l := by positivity
  obtain ⟨C_log, hC_log_pos, hlog_bd⟩ := nat_log2_add_one_le_rpow (ε := ε_l) hε_l_pos
  set K_p : ℝ := 3000 * C_log ^ 2 * (32 : ℝ) ^ (2 * ε_l)
  set C_part1 : ℝ := K_p ^ (η₁ + 1)
  set C_part2 : ℝ := 2 * C_log * (2 : ℝ) ^ (ε_l + η₁)
  set C_T : ℝ := 2 * C_log * (2 : ℝ) ^ ε_l
  set C₂ : ℝ := max C_s (2 * C_T * C_s * (C_part1 + C_part2))
  refine ⟨C₂, by positivity, fun M₀ N₀ hM₀ hN₀ a => ?_⟩
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hMN_ge1 : (1 : ℝ) ≤ ((M₀ * N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM₀ hN₀
  have hMN_pos : (0 : ℝ) < ((M₀ * N₀ : ℕ) : ℝ) := by linarith
  have hsum_a_nn : 0 ≤ ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hbig : (2 : ℝ) * (N₀ : ℝ) ^ ξ' ≤ (M₀ : ℝ)
  · have h1 := hStep M₀ N₀ hM₀ hN₀ hbig a
    refine h1.trans ?_
    have hCs_le : C_s ≤ C₂ := le_max_left _ _
    have hpow_le : (((M₀ * N₀ : ℕ) : ℝ) ^ η₁) ≤ (((M₀ * N₀ : ℕ) : ℝ) ^ η) :=
      Real.rpow_le_rpow_of_exponent_le hMN_ge1 (by linarith)
    have hM_le : (M₀ : ℝ) ≤ (M₀ : ℝ) + (N₀ : ℝ) ^ ξ' := by
      have : 0 ≤ (N₀ : ℝ) ^ ξ' := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hCs_le hpow_le (by positivity) (by positivity)) hM_le (by positivity) (by positivity))
      hsum_a_nn
  push_neg at hbig
  set L := max 3 (Nat.ceil (16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ)))
  set T := Nat.log 2 (2 * M₀) + 2
  set B := L + T + 4
  set k := 2 * B * (Nat.log 2 B + 6)
  have hL_ge3 : 3 ≤ L := le_max_left _ _
  have hL_ge_real : 16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
  have h8_lt : (8 : ℝ) < 16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) := by
    rw [lt_div_iff₀ hM₀_pos]; linarith
  have hL_le_real : (L : ℝ) ≤ 18 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) := by
    have hceil_ge : 8 ≤ Nat.ceil (16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ)) := by
      have : (8 : ℝ) ≤ (Nat.ceil (16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ)) : ℝ) :=
        h8_lt.le.trans (Nat.le_ceil _)
      exact_mod_cast this
    have hL_eq : L = Nat.ceil (16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ)) := max_eq_right (by omega)
    rw [hL_eq]
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) by positivity)
    have h1_lt : (1 : ℝ) < 2 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) := by rw [lt_div_iff₀ hM₀_pos]; linarith
    have h18 : 16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) + 2 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) = 18 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) := by ring
    linarith
  obtain ⟨P, hP_card, hP_spec⟩ := exists_odd_primes_Icc (T := T) hL_ge3
  let F (m : ℕ) : ℝ := ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2
  have hcover : (∑ m ∈ oddSqfDyad M₀, F m) ≤
      ∑ p ∈ P, ∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)), F m := by
    calc ∑ m ∈ oddSqfDyad M₀, F m
        ≤ ∑ m ∈ oddSqfDyad M₀, ∑ p ∈ P, if ¬ (p ∣ m) then F m else 0 := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          obtain ⟨p₀, hp₀_mem, hp₀_ndvd⟩ :=
            exists_prime_not_dvd_of_card hM₀ P hP_card (fun p hp => (hP_spec p hp).1) hm
          have hsingle := Finset.single_le_sum (f := fun p => if ¬ (p ∣ m) then F m else 0)
            (fun p _ => by split_ifs <;> positivity) hp₀_mem
          simpa [hp₀_ndvd] using hsingle
      _ = ∑ p ∈ P, ∑ m ∈ oddSqfDyad M₀, if ¬ (p ∣ m) then F m else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, ∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)), F m :=
          Finset.sum_congr rfl (fun p _ => (Finset.sum_filter _ _).symm)
  have hNξ_le : (N₀ : ℝ) ^ ξ' ≤ ((M₀ * N₀ : ℕ) : ℝ) ^ 2 := by
    have h1 : (N₀ : ℝ) ^ ξ' ≤ (N₀ : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN₀) hξ'2
    rw [Real.rpow_two] at h1
    exact h1.trans (pow_le_pow_left₀ hN₀_pos.le (by exact_mod_cast Nat.le_mul_of_pos_left N₀ hM₀) 2)
  have hB_le : (B : ℝ) ≤ 32 * ((M₀ * N₀ : ℕ) : ℝ) ^ 2 := by
    have hL_le2 : (L : ℝ) ≤ 18 * (N₀ : ℝ) ^ ξ' :=
      hL_le_real.trans (div_le_self (by positivity) (by exact_mod_cast hM₀))
    have hT_le : (T : ℝ) ≤ 2 * (M₀ : ℝ) + 2 := by
      have := Nat.log_le_self 2 (2 * M₀)
      exact_mod_cast show T ≤ 2 * M₀ + 2 by omega
    have hM_le2 : (M₀ : ℝ) ≤ ((M₀ * N₀ : ℕ) : ℝ) ^ 2 := by
      have h1 : (M₀ : ℝ) ≤ ((M₀ * N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right M₀ hN₀
      exact h1.trans (le_self_pow₀ hMN_ge1 (by norm_num))
    have h1_le2 : (1 : ℝ) ≤ ((M₀ * N₀ : ℕ) : ℝ) ^ 2 := one_le_pow₀ hMN_ge1
    have hB_eq : (B : ℝ) = (L : ℝ) + (T : ℝ) + 4 := by exact_mod_cast rfl
    linarith [hB_eq, hL_le2, hT_le, hNξ_le, hM_le2, h1_le2]
  have h2M_rpow : (((2 * M₀ : ℕ) : ℝ) ^ ε_l) ≤ (2 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) := by
    have h1 : ((2 * M₀ : ℕ) : ℝ) ≤ 2 * ((M₀ * N₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right M₀ hN₀)
    exact (Real.rpow_le_rpow (by positivity) h1 hε_l_pos.le).trans_eq (Real.mul_rpow (by positivity) (by positivity))
  have h2N_rpow : (((2 * N₀ : ℕ) : ℝ) ^ ε_l) ≤ (2 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) := by
    have h1 : ((2 * N₀ : ℕ) : ℝ) ≤ 2 * ((M₀ * N₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left N₀ hM₀)
    exact (Real.rpow_le_rpow (by positivity) h1 hε_l_pos.le).trans_eq (Real.mul_rpow (by positivity) (by positivity))
  have hB_rpow : ((B : ℝ) ^ ε_l) ≤ (32 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ (2 * ε_l)) := by
    calc (B : ℝ) ^ ε_l ≤ (32 * ((M₀ * N₀ : ℕ) : ℝ) ^ 2) ^ ε_l :=
          Real.rpow_le_rpow (by positivity) hB_le hε_l_pos.le
      _ = (32 : ℝ) ^ ε_l * ((((M₀ * N₀ : ℕ) : ℝ) ^ 2) ^ ε_l) := Real.mul_rpow (by positivity) (by positivity)
      _ = (32 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ (2 * ε_l)) := by
          rw [← Real.rpow_natCast (((M₀ * N₀ : ℕ) : ℝ)) 2, ← Real.rpow_mul hMN_pos.le]; push_cast; rfl
  have h2_le32 : (2 : ℝ) ^ ε_l ≤ (32 : ℝ) ^ ε_l :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hε_l_pos.le
  have hlogM_simp : (Nat.log 2 (2 * M₀) + 6 : ℝ) ≤ 6 * C_log * (32 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) := by
    have h1 := hlog_bd (2 * M₀) (by omega)
    have h2 : (Nat.log 2 (2 * M₀) + 6 : ℝ) ≤ 6 * (Nat.log 2 (2 * M₀) + 1 : ℝ) := by linarith
    calc (Nat.log 2 (2 * M₀) + 6 : ℝ) ≤ 6 * (C_log * (((2 * M₀ : ℕ) : ℝ) ^ ε_l)) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
      _ ≤ 6 * (C_log * ((32 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_log_pos.le) (by norm_num)
          exact h2M_rpow.trans (mul_le_mul_of_nonneg_right h2_le32 (by positivity))
      _ = _ := by ring
  have hlogB_simp : (Nat.log 2 B + 6 : ℝ) ≤ 6 * C_log * (32 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ (2 * ε_l)) := by
    have h1 := hlog_bd B (by omega)
    have h2 : (Nat.log 2 B + 6 : ℝ) ≤ 6 * (Nat.log 2 B + 1 : ℝ) := by linarith
    calc (Nat.log 2 B + 6 : ℝ) ≤ 6 * (C_log * ((B : ℝ) ^ ε_l)) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
      _ ≤ 6 * (C_log * ((32 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ (2 * ε_l)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_rpow hC_log_pos.le) (by norm_num)
      _ = _ := by ring
  have hT_bd : (T : ℝ) ≤ C_T * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) := by
    have h1 := hlog_bd (2 * M₀) (by omega)
    have h2 : (T : ℝ) ≤ 2 * (Nat.log 2 (2 * M₀) + 1 : ℝ) := by
      have : T = Nat.log 2 (2 * M₀) + 2 := rfl
      have h0 : (0 : ℝ) ≤ (Nat.log 2 (2 * M₀) : ℝ) := by positivity
      have hTeq : (T : ℝ) = (Nat.log 2 (2 * M₀) : ℝ) + 2 := by exact_mod_cast this
      linarith
    calc (T : ℝ) ≤ 2 * (C_log * (((2 * M₀ : ℕ) : ℝ) ^ ε_l)) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
      _ ≤ 2 * (C_log * ((2 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2M_rpow hC_log_pos.le) (by norm_num)
      _ = C_T * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) := by dsimp only [C_T]; ring
  -- Bound each prime term p ∈ P
  have hexp_le : 3 * η₁ + 3 * (η₁ + 1) * ε_l + ε_l ≤ η := by
    have h1 : (3 * (η₁ + 1) + 1) * ε_l ≤ 4 * (η₁ + 1) * ε_l :=
      mul_le_mul_of_nonneg_right (by linarith) hε_l_pos.le
    have h2 : 4 * (η₁ + 1) * ε_l = (2 / 3 : ℝ) * (η - 3 * η₁) := by
      dsimp only [ε_l]
      field_simp [show (η₁ + 1 : ℝ) ≠ 0 by positivity]
      ring
    linarith
  have hprime_bd : ∀ p ∈ P,
      (∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)), F m) ≤
      2 * C_s * (C_part1 + C_part2) * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) *
        (N₀ : ℝ) ^ ξ' * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
    intro p hp
    rcases hP_spec p hp with ⟨hp_prime, hp_odd, hp_geL, hp_le2k⟩
    have hp_ge_real : 16 * (N₀ : ℝ) ^ ξ' / (M₀ : ℝ) ≤ (p : ℝ) :=
      hL_ge_real.trans (by exact_mod_cast hp_geL)
    have hpM_ge : (2 : ℝ) * (N₀ : ℝ) ^ ξ' ≤ ((p * M₀ : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hp_ge_real hM₀_pos.le
      rw [div_mul_cancel₀ _ hM₀_pos.ne'] at hmul
      have hcast : ((p * M₀ : ℕ) : ℝ) = (p : ℝ) * (M₀ : ℝ) := by push_cast; rfl
      rw [hcast]
      have : 0 ≤ (N₀ : ℝ) ^ ξ' := by positivity
      linarith
    -- Split each m's inner sum into ¬(p ∣ n) and (p ∣ n)
    have hsplit_p : ∀ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
        F m ≤ 2 * ‖∑ n ∈ (oddSqfDyad N₀).filter (fun n => ¬ (p ∣ n)), a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 +
              2 * ‖∑ n ∈ (oddSqfDyad N₀).filter (fun n => p ∣ n), a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := by
      intro m _
      have heq : (∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (n : ℤ) m : ℂ)) =
          (∑ n ∈ (oddSqfDyad N₀).filter (fun n => ¬ (p ∣ n)), a n * (jacobiSym (n : ℤ) m : ℂ)) +
          (∑ n ∈ (oddSqfDyad N₀).filter (fun n => p ∣ n), a n * (jacobiSym (n : ℤ) m : ℂ)) := by
        rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not (oddSqfDyad N₀) (fun n => p ∣ n) _).symm
      dsimp only [F]; rw [heq]
      have htri := norm_add_le
        (∑ n ∈ (oddSqfDyad N₀).filter (fun n => ¬ (p ∣ n)), a n * (jacobiSym (n : ℤ) m : ℂ))
        (∑ n ∈ (oddSqfDyad N₀).filter (fun n => p ∣ n), a n * (jacobiSym (n : ℤ) m : ℂ))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hid : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
        linarith [sq_nonneg (x - y), show (x + y) ^ 2 + (x - y) ^ 2 = 2 * x ^ 2 + 2 * y ^ 2 by ring]
      exact hsq.trans (hid _ _)
    have hP1 := prime_shift_coprime_part hCs hStep hM₀ hN₀ hp_prime hp_odd hpM_ge a
    have hP2 := prime_shift_div_part hCs hη₁_pos.le hξ'1 hξ'2 hStep hM₀ hN₀ hbig hp_prime hp_ge_real a
    -- Upper bound on p * M₀
    have hpM_up : ((p * M₀ : ℕ) : ℝ) ≤ K_p * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) * (N₀ : ℝ) ^ ξ' := by
      have hp_le_real : (p : ℝ) ≤ 4 * (B : ℝ) * (Nat.log 2 B + 6 : ℝ) := by
        have h2 : (2 * k : ℕ) = 4 * B * (Nat.log 2 B + 6) := by dsimp only [k]; ring
        rw [h2] at hp_le2k; exact_mod_cast hp_le2k
      have hBM_le : (B : ℝ) * (M₀ : ℝ) ≤ 20 * (Nat.log 2 (2 * M₀) + 6 : ℝ) * (N₀ : ℝ) ^ ξ' := by
        have hB_eq : (B : ℝ) = (L : ℝ) + (Nat.log 2 (2 * M₀) + 6 : ℝ) := by
          exact_mod_cast show B = L + (Nat.log 2 (2 * M₀) + 6) by omega
        rw [hB_eq, add_mul]
        have hLM : (L : ℝ) * (M₀ : ℝ) ≤ 18 * (N₀ : ℝ) ^ ξ' := by
          have := mul_le_mul_of_nonneg_right hL_le_real hM₀_pos.le
          rwa [div_mul_cancel₀ _ hM₀_pos.ne'] at this
        have hTM : (Nat.log 2 (2 * M₀) + 6 : ℝ) * (M₀ : ℝ) ≤
            (Nat.log 2 (2 * M₀) + 6 : ℝ) * (2 * (N₀ : ℝ) ^ ξ') :=
          mul_le_mul_of_nonneg_left hbig.le (by positivity)
        have hlog_ge1 : (1 : ℝ) ≤ (Nat.log 2 (2 * M₀) + 6 : ℝ) := by
          linarith [show (0 : ℝ) ≤ (Nat.log 2 (2 * M₀) : ℝ) by positivity]
        have h18 := mul_le_mul_of_nonneg_right hlog_ge1 (show (0 : ℝ) ≤ 18 * (N₀ : ℝ) ^ ξ' by positivity)
        linarith
      have h32sq : (32 : ℝ) ^ ε_l * (32 : ℝ) ^ ε_l = (32 : ℝ) ^ (2 * ε_l) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 32)]; ring_nf
      have hMN3 : (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) * (((M₀ * N₀ : ℕ) : ℝ) ^ (2 * ε_l)) =
          (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) := by
        rw [← Real.rpow_add hMN_pos]; ring_nf
      have hcast : ((p * M₀ : ℕ) : ℝ) = (p : ℝ) * (M₀ : ℝ) := by push_cast; rfl
      rw [hcast]
      calc (p : ℝ) * (M₀ : ℝ)
          ≤ (4 * (B : ℝ) * (Nat.log 2 B + 6 : ℝ)) * (M₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hp_le_real hM₀_pos.le
        _ = 4 * ((B : ℝ) * (M₀ : ℝ)) * (Nat.log 2 B + 6 : ℝ) := by ring
        _ ≤ 4 * (20 * (Nat.log 2 (2 * M₀) + 6 : ℝ) * (N₀ : ℝ) ^ ξ') * (Nat.log 2 B + 6 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBM_le (by norm_num)) (by positivity)
        _ ≤ 4 * (20 * (6 * C_log * (32 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l)) * (N₀ : ℝ) ^ ξ') *
              (6 * C_log * (32 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ (2 * ε_l))) := by
            gcongr
        _ = 2880 * C_log ^ 2 * ((32 : ℝ) ^ ε_l * (32 : ℝ) ^ ε_l) *
              ((((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) * (((M₀ * N₀ : ℕ) : ℝ) ^ (2 * ε_l))) * (N₀ : ℝ) ^ ξ' := by ring
        _ = 2880 * C_log ^ 2 * (32 : ℝ) ^ (2 * ε_l) * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) * (N₀ : ℝ) ^ ξ' := by
            rw [h32sq, hMN3]
        _ ≤ K_p * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) * (N₀ : ℝ) ^ ξ' := by
            dsimp only [K_p]
            have hnn : 0 ≤ C_log ^ 2 * (32 : ℝ) ^ (2 * ε_l) * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) * (N₀ : ℝ) ^ ξ' := by
              positivity
            linarith
    have hP1_bd : C_s * ((((p * M₀) * N₀ : ℕ) : ℝ) ^ η₁) * ((p * M₀ : ℕ) : ℝ) ≤
        C_s * C_part1 * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) * (N₀ : ℝ) ^ ξ' := by
      have hpMN_up : (((p * M₀) * N₀ : ℕ) : ℝ) ≤ K_p * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 + 3 * ε_l)) := by
        have hcast : (((p * M₀) * N₀ : ℕ) : ℝ) = ((p * M₀ : ℕ) : ℝ) * (N₀ : ℝ) := by push_cast; rfl
        rw [hcast]
        have hN_le_MN : (N₀ : ℝ) ≤ ((M₀ * N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left N₀ hM₀
        have hN3 : (N₀ : ℝ) ^ ξ' * (N₀ : ℝ) ≤ ((M₀ * N₀ : ℕ) : ℝ) ^ (3 : ℝ) := by
          have h1 : (N₀ : ℝ) ^ ξ' * (N₀ : ℝ) ≤ ((M₀ * N₀ : ℕ) : ℝ) ^ 2 * ((M₀ * N₀ : ℕ) : ℝ) :=
            mul_le_mul hNξ_le hN_le_MN hN₀_pos.le (by positivity)
          have h2 : ((M₀ * N₀ : ℕ) : ℝ) ^ 2 * ((M₀ * N₀ : ℕ) : ℝ) = ((M₀ * N₀ : ℕ) : ℝ) ^ (3 : ℕ) := by ring
          rw [h2, ← Real.rpow_natCast] at h1; exact_mod_cast h1
        calc ((p * M₀ : ℕ) : ℝ) * (N₀ : ℝ)
            ≤ (K_p * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) * (N₀ : ℝ) ^ ξ') * (N₀ : ℝ) :=
              mul_le_mul_of_nonneg_right hpM_up hN₀_pos.le
          _ = K_p * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) * ((N₀ : ℝ) ^ ξ' * (N₀ : ℝ)) := by ring
          _ ≤ K_p * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hN3 (by positivity)
          _ = K_p * ((((M₀ * N₀ : ℕ) : ℝ) ^ (3 : ℝ)) * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l))) := by ring
          _ = K_p * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 + 3 * ε_l)) := by rw [← Real.rpow_add hMN_pos]
      have hrpow_pMN : ((((p * M₀) * N₀ : ℕ) : ℝ) ^ η₁) ≤
          K_p ^ η₁ * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * η₁ * ε_l)) := by
        calc ((((p * M₀) * N₀ : ℕ) : ℝ) ^ η₁)
            ≤ (K_p * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 + 3 * ε_l))) ^ η₁ :=
              Real.rpow_le_rpow (by positivity) hpMN_up hη₁_pos.le
          _ = K_p ^ η₁ * ((((M₀ * N₀ : ℕ) : ℝ) ^ (3 + 3 * ε_l)) ^ η₁) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = K_p ^ η₁ * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * η₁ * ε_l)) := by
              rw [← Real.rpow_mul hMN_pos.le]; congr 2; ring
      have hKp_comb : K_p ^ η₁ * K_p = C_part1 := by
        dsimp only [C_part1]
        rw [Real.rpow_add (by positivity : (0 : ℝ) < K_p), Real.rpow_one]
      have hMN_comb : (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * η₁ * ε_l)) * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) =
          (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) := by
        rw [← Real.rpow_add hMN_pos]; congr 1; ring
      calc C_s * ((((p * M₀) * N₀ : ℕ) : ℝ) ^ η₁) * ((p * M₀ : ℕ) : ℝ)
          ≤ C_s * (K_p ^ η₁ * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * η₁ * ε_l))) *
              (K_p * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l)) * (N₀ : ℝ) ^ ξ') :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow_pMN hCs.le) hpM_up (by positivity) (by positivity)
        _ = C_s * (K_p ^ η₁ * K_p) *
              ((((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * η₁ * ε_l)) * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * ε_l))) *
              (N₀ : ℝ) ^ ξ' := by ring
        _ = C_s * C_part1 * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) * (N₀ : ℝ) ^ ξ' := by
            rw [hKp_comb, hMN_comb]
    have hP2_bd : (Nat.log 2 (2 * N₀) + 1 : ℝ) * C_s * ((((M₀ * (2 * N₀) : ℕ) : ℝ)) ^ η₁) * (M₀ : ℝ) ≤
        C_s * C_part2 * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) * (N₀ : ℝ) ^ ξ' := by
      have hlogN_up : (Nat.log 2 (2 * N₀) + 1 : ℝ) ≤ C_log * (2 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) := by
        calc (Nat.log 2 (2 * N₀) + 1 : ℝ) ≤ C_log * (((2 * N₀ : ℕ) : ℝ) ^ ε_l) := hlog_bd (2 * N₀) (by omega)
          _ ≤ C_log * ((2 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l)) :=
              mul_le_mul_of_nonneg_left h2N_rpow hC_log_pos.le
          _ = _ := by ring
      have h2MN_rpow : (((M₀ * (2 * N₀) : ℕ) : ℝ) ^ η₁) = (2 : ℝ) ^ η₁ * (((M₀ * N₀ : ℕ) : ℝ) ^ η₁) := by
        have hcast : ((M₀ * (2 * N₀) : ℕ) : ℝ) = 2 * ((M₀ * N₀ : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, Real.mul_rpow (by positivity) (by positivity)]
      have h2_comb : (2 : ℝ) ^ ε_l * (2 : ℝ) ^ η₁ = (2 : ℝ) ^ (ε_l + η₁) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hMN_comb2 : (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) * (((M₀ * N₀ : ℕ) : ℝ) ^ η₁) ≤
          (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) := by
        rw [← Real.rpow_add hMN_pos]
        have hpos_prod : 0 ≤ 3 * η₁ * ε_l := by positivity
        exact Real.rpow_le_rpow_of_exponent_le hMN_ge1 (by linarith)
      rw [h2MN_rpow]
      calc (Nat.log 2 (2 * N₀) + 1 : ℝ) * C_s * ((2 : ℝ) ^ η₁ * (((M₀ * N₀ : ℕ) : ℝ) ^ η₁)) * (M₀ : ℝ)
          ≤ (C_log * (2 : ℝ) ^ ε_l * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l)) * C_s *
              ((2 : ℝ) ^ η₁ * (((M₀ * N₀ : ℕ) : ℝ) ^ η₁)) * (2 * (N₀ : ℝ) ^ ξ') := by
            gcongr
        _ = C_s * (2 * C_log * ((2 : ℝ) ^ ε_l * (2 : ℝ) ^ η₁)) *
              ((((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) * (((M₀ * N₀ : ℕ) : ℝ) ^ η₁)) * (N₀ : ℝ) ^ ξ' := by ring
        _ = C_s * C_part2 * ((((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) * (((M₀ * N₀ : ℕ) : ℝ) ^ η₁)) * (N₀ : ℝ) ^ ξ' := by
            rw [h2_comb]
        _ ≤ C_s * C_part2 * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) * (N₀ : ℝ) ^ ξ' := by
            gcongr
    calc (∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)), F m)
        ≤ ∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
            (2 * ‖∑ n ∈ (oddSqfDyad N₀).filter (fun n => ¬ (p ∣ n)), a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 +
             2 * ‖∑ n ∈ (oddSqfDyad N₀).filter (fun n => p ∣ n), a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) :=
          Finset.sum_le_sum hsplit_p
      _ = 2 * (∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
              ‖∑ n ∈ (oddSqfDyad N₀).filter (fun n => ¬ (p ∣ n)), a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) +
          2 * (∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)),
              ‖∑ n ∈ (oddSqfDyad N₀).filter (fun n => p ∣ n), a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (C_s * C_part1 * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) * (N₀ : ℝ) ^ ξ' *
            ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) +
          2 * (C_s * C_part2 * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) * (N₀ : ℝ) ^ ξ' *
            ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) := by
          have ha1 := hP1.trans (mul_le_mul_of_nonneg_right hP1_bd hsum_a_nn)
          have ha2 := hP2.trans (mul_le_mul_of_nonneg_right hP2_bd hsum_a_nn)
          linarith
      _ = _ := by ring
  -- Sum over p ∈ P
  have hMN_final : (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) ≤
      (((M₀ * N₀ : ℕ) : ℝ) ^ η) := by
    rw [← Real.rpow_add hMN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hMN_ge1 (by linarith)
  have hC₂_ge : 2 * C_T * C_s * (C_part1 + C_part2) ≤ C₂ := le_max_right _ _
  have hNξ_le_sum : (N₀ : ℝ) ^ ξ' ≤ (M₀ : ℝ) + (N₀ : ℝ) ^ ξ' := by linarith
  calc ∑ m ∈ oddSqfDyad M₀, F m
      ≤ ∑ p ∈ P, ∑ m ∈ (oddSqfDyad M₀).filter (fun m => ¬ (p ∣ m)), F m := hcover
    _ ≤ ∑ _p ∈ P, (2 * C_s * (C_part1 + C_part2) *
          (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) *
          (N₀ : ℝ) ^ ξ' * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) := Finset.sum_le_sum hprime_bd
    _ = (T : ℝ) * (2 * C_s * (C_part1 + C_part2) *
          (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) *
          (N₀ : ℝ) ^ ξ' * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) := by
        rw [Finset.sum_const, hP_card, nsmul_eq_mul]
    _ ≤ (C_T * (((M₀ * N₀ : ℕ) : ℝ) ^ ε_l)) * (2 * C_s * (C_part1 + C_part2) *
          (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l)) *
          (N₀ : ℝ) ^ ξ' * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hT_bd (by positivity)
    _ = (2 * C_T * C_s * (C_part1 + C_part2)) *
          ((((M₀ * N₀ : ℕ) : ℝ) ^ ε_l) * (((M₀ * N₀ : ℕ) : ℝ) ^ (3 * η₁ + 3 * (η₁ + 1) * ε_l))) *
          (N₀ : ℝ) ^ ξ' * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by ring
    _ ≤ C₂ * (((M₀ * N₀ : ℕ) : ℝ) ^ η) * ((M₀ : ℝ) + (N₀ : ℝ) ^ ξ') *
          ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
        gcongr

/-! ## Section 3: Lifting dyadic bounds to `QuadSieveBound M N` -/

/-- Lift an unrestricted dyadic bound on `(oddSqfDyad, oddSqfDyad)` to full `QuadSieveBound M N`. -/
theorem quadSieveBound_of_dyadic {ξ' η₀ C₂ : ℝ}
    (hC₂ : 0 < C₂) (hη₀_nn : 0 ≤ η₀) (hξ'_nn : 0 ≤ ξ')
    (hDyad : ∀ M₀ N₀ : ℕ, 1 ≤ M₀ → 1 ≤ N₀ → ∀ a : ℕ → ℂ,
      (∑ m ∈ oddSqfDyad M₀, ‖∑ n ∈ oddSqfDyad N₀, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
        C₂ * (((M₀ * N₀ : ℕ) : ℝ) ^ η₀) * ((M₀ : ℝ) + (N₀ : ℝ) ^ ξ') *
          ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2)
    {η : ℝ} (hη_gt : η₀ < η) :
    ∃ C₃ > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      QuadSieveBound M N (C₃ * (((M : ℝ) * (N : ℝ)) ^ η) * ((M : ℝ) + (N : ℝ) ^ ξ')) := by
  have hdiff : 0 < η - η₀ := by linarith
  obtain ⟨C_log, hC_log_pos, hlog_bd⟩ := nat_log2_add_one_le_rpow (ε := (η - η₀) / 2) (by positivity)
  refine ⟨C₂ * C_log ^ 2, by positivity, fun M N hM hN a => ?_⟩
  have hM0 : M ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let aj (j : ℕ) (n : ℕ) : ℂ := if n < 2 * 2 ^ j ∧ n ≤ N then a n else 0
  have hinner_split : ∀ m ∈ oddSqf M,
      (∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)) =
      ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ) := by
    intro m _
    rw [dyadic_oddSqf_partition hN]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsub : (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun n => n ≤ N ∧ Odd n ∧ Squarefree n) ⊆
        oddSqfDyad (2 ^ j) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIco, _, hodd, hsqf⟩
      rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos j) hlo), le_of_lt hhi⟩, hodd, hsqf⟩, hlo⟩
    symm
    rw [← Finset.sum_subset hsub (fun n hn hnot => ?_)]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      rcases Finset.mem_filter.mp hn with ⟨hIco, hle, _, _⟩
      dsimp only [aj]; rw [if_pos ⟨(Finset.mem_Ico.mp hIco).2, hle⟩]
    · simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_filter, Finset.mem_Ico, not_and] at hnot
      dsimp only [aj]
      have hf : ¬ (n < 2 * 2 ^ j ∧ n ≤ N) := fun ⟨hlt, hle⟩ => hnot ⟨hn.2, hlt⟩ hle hn.1.2.1 hn.1.2.2
      simp [hf]
  have hcs_m : ∀ m ∈ oddSqf M,
      ‖∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      (Nat.log 2 N + 1 : ℝ) * ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ‖∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := by
    intro m hm
    rw [hinner_split m hm]
    have h1 := norm_sum_le (Finset.range (Nat.log 2 N + 1))
      (fun j => ∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ))
    have h2 : ‖∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 ≤
      (∑ j ∈ Finset.range (Nat.log 2 N + 1),
        (1 : ℝ) * ‖∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ)‖) ^ 2 := by
      simp_rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    simp
  have haj_sum : (∑ j ∈ Finset.range (Nat.log 2 N + 1), ∑ n ∈ oddSqfDyad (2 ^ j), ‖aj j n‖ ^ 2) =
      ∑ n ∈ oddSqf N, ‖a n‖ ^ 2 := by
    symm
    rw [dyadic_oddSqf_partition hN]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsub : (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun n => n ≤ N ∧ Odd n ∧ Squarefree n) ⊆
        oddSqfDyad (2 ^ j) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIco, _, hodd, hsqf⟩
      rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos j) hlo), le_of_lt hhi⟩, hodd, hsqf⟩, hlo⟩
    symm
    rw [← Finset.sum_subset hsub (fun n hn hnot => ?_)]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      rcases Finset.mem_filter.mp hn with ⟨hIco, hle, _, _⟩
      dsimp only [aj]; rw [if_pos ⟨(Finset.mem_Ico.mp hIco).2, hle⟩]
    · simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_filter, Finset.mem_Ico, not_and] at hnot
      dsimp only [aj]
      have hf : ¬ (n < 2 * 2 ^ j ∧ n ≤ N) := fun ⟨hlt, hle⟩ => hnot ⟨hn.2, hlt⟩ hle hn.1.2.1 hn.1.2.2
      simp [hf]
  -- Bound each j-sum over oddSqf M by partitioning oddSqf M into oddSqfDyad (2^i)
  have hm_block : ∀ j ∈ Finset.range (Nat.log 2 N + 1),
      (∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
      (Nat.log 2 M + 1 : ℝ) * C₂ * (((M : ℝ) * (N : ℝ)) ^ η₀) * ((M : ℝ) + (N : ℝ) ^ ξ') *
        ∑ n ∈ oddSqfDyad (2 ^ j), ‖aj j n‖ ^ 2 := by
    intro j hj
    have h2j_le_N : 2 ^ j ≤ N := Nat.pow_le_of_le_log hN0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hpart_m :
        (∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2) ≤
        ∑ i ∈ Finset.range (Nat.log 2 M + 1),
          ∑ m ∈ oddSqfDyad (2 ^ i), ‖∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := by
      rw [dyadic_oddSqf_partition hM]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hsub : (Finset.Ico (2 ^ i) (2 * 2 ^ i)).filter (fun m => m ≤ M ∧ Odd m ∧ Squarefree m) ⊆
          oddSqfDyad (2 ^ i) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hIco, _, hodd, hsqf⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
        simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos i) hlo), le_of_lt hhi⟩, hodd, hsqf⟩, hlo⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    refine hpart_m.trans ?_
    calc ∑ i ∈ Finset.range (Nat.log 2 M + 1),
            ∑ m ∈ oddSqfDyad (2 ^ i), ‖∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2
        ≤ ∑ _i ∈ Finset.range (Nat.log 2 M + 1),
            C₂ * (((M : ℝ) * (N : ℝ)) ^ η₀) * ((M : ℝ) + (N : ℝ) ^ ξ') *
              ∑ n ∈ oddSqfDyad (2 ^ j), ‖aj j n‖ ^ 2 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have h2i_le_M : 2 ^ i ≤ M := Nat.pow_le_of_le_log hM0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          have hdy := hDyad (2 ^ i) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow (aj j)
          refine hdy.trans ?_
          have hprod_le : ((2 ^ i * 2 ^ j : ℕ) : ℝ) ≤ (M : ℝ) * (N : ℝ) := by
            exact_mod_cast Nat.mul_le_mul h2i_le_M h2j_le_N
          have hrpow_le : (((2 ^ i * 2 ^ j : ℕ) : ℝ) ^ η₀) ≤ (((M : ℝ) * (N : ℝ)) ^ η₀) :=
            Real.rpow_le_rpow (by positivity) hprod_le hη₀_nn
          have h2i_real : ((2 ^ i : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2i_le_M
          have h2j_rpow : ((2 ^ j : ℕ) : ℝ) ^ ξ' ≤ (N : ℝ) ^ ξ' :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2j_le_N) hξ'_nn
          have hsum_nn : 0 ≤ ∑ n ∈ oddSqfDyad (2 ^ j), ‖aj j n‖ ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          gcongr
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hlog_prod : (Nat.log 2 N + 1 : ℝ) * (Nat.log 2 M + 1 : ℝ) ≤
      C_log ^ 2 * (((M : ℝ) * (N : ℝ)) ^ ((η - η₀) / 2)) := by
    have h1 := hlog_bd M hM
    have h2 := hlog_bd N hN
    calc (Nat.log 2 N + 1 : ℝ) * (Nat.log 2 M + 1 : ℝ)
        ≤ (C_log * (N : ℝ) ^ ((η - η₀) / 2)) * (C_log * (M : ℝ) ^ ((η - η₀) / 2)) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = C_log ^ 2 * ((M : ℝ) ^ ((η - η₀) / 2) * (N : ℝ) ^ ((η - η₀) / 2)) := by ring
      _ = C_log ^ 2 * (((M : ℝ) * (N : ℝ)) ^ ((η - η₀) / 2)) := by
          rw [← Real.mul_rpow hM_pos.le hN_pos.le]
  have hMN_ge1 : (1 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by exact_mod_cast Nat.mul_pos hM hN
  have hMN_exp : (((M : ℝ) * (N : ℝ)) ^ ((η - η₀) / 2)) * (((M : ℝ) * (N : ℝ)) ^ η₀) ≤
      (((M : ℝ) * (N : ℝ)) ^ η) := by
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hMN_ge1 (by linarith)
  calc ∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqf N, a n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2
      ≤ ∑ m ∈ oddSqf M, (Nat.log 2 N + 1 : ℝ) * ∑ j ∈ Finset.range (Nat.log 2 N + 1),
          ‖∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 :=
        Finset.sum_le_sum hcs_m
    _ = (Nat.log 2 N + 1 : ℝ) * ∑ j ∈ Finset.range (Nat.log 2 N + 1),
          ∑ m ∈ oddSqf M, ‖∑ n ∈ oddSqfDyad (2 ^ j), aj j n * (jacobiSym (n : ℤ) m : ℂ)‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Nat.log 2 N + 1 : ℝ) * ∑ j ∈ Finset.range (Nat.log 2 N + 1),
          (Nat.log 2 M + 1 : ℝ) * C₂ * (((M : ℝ) * (N : ℝ)) ^ η₀) * ((M : ℝ) + (N : ℝ) ^ ξ') *
            ∑ n ∈ oddSqfDyad (2 ^ j), ‖aj j n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hm_block) (by positivity)
    _ = ((Nat.log 2 N + 1 : ℝ) * (Nat.log 2 M + 1 : ℝ)) *
          (C₂ * (((M : ℝ) * (N : ℝ)) ^ η₀) * ((M : ℝ) + (N : ℝ) ^ ξ') *
            ∑ j ∈ Finset.range (Nat.log 2 N + 1), ∑ n ∈ oddSqfDyad (2 ^ j), ‖aj j n‖ ^ 2) := by
        rw [← Finset.mul_sum]; ring
    _ = ((Nat.log 2 N + 1 : ℝ) * (Nat.log 2 M + 1 : ℝ)) *
          (C₂ * (((M : ℝ) * (N : ℝ)) ^ η₀) * ((M : ℝ) + (N : ℝ) ^ ξ') *
            ∑ n ∈ oddSqf N, ‖a n‖ ^ 2) := by rw [haj_sum]
    _ ≤ (C_log ^ 2 * (((M : ℝ) * (N : ℝ)) ^ ((η - η₀) / 2))) *
          (C₂ * (((M : ℝ) * (N : ℝ)) ^ η₀) * ((M : ℝ) + (N : ℝ) ^ ξ') *
            ∑ n ∈ oddSqf N, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hlog_prod (by positivity)
    _ = (C₂ * C_log ^ 2) *
          ((((M : ℝ) * (N : ℝ)) ^ ((η - η₀) / 2)) * (((M : ℝ) * (N : ℝ)) ^ η₀)) *
          ((M : ℝ) + (N : ℝ) ^ ξ') * ∑ n ∈ oddSqf N, ‖a n‖ ^ 2 := by ring
    _ ≤ (C₂ * C_log ^ 2) * (((M : ℝ) * (N : ℝ)) ^ η) * ((M : ℝ) + (N : ℝ) ^ ξ') *
          ∑ n ∈ oddSqf N, ‖a n‖ ^ 2 := by
        have hsum_nn : 0 ≤ ∑ n ∈ oddSqf N, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        gcongr

/-! ## Section 4: Bootstrap induction & Heath-Brown (1995) Theorem 1 -/

/-- **Full Bootstrap Step**: improves the exponent `ξ ∈ (1, 2]` to `2 - 1 / ξ` across all `(M, N)`. -/
theorem quadSieveBound_bootstrap_step {ξ : ℝ} (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2)
    (hIH : ∀ δ : ℝ, 0 < δ → ∃ C > 0, ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C * (((X : ℝ) * (Y : ℝ)) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ))) :
    ∀ η : ℝ, 0 < η → ∃ C' > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      QuadSieveBound M N (C' * (((M : ℝ) * (N : ℝ)) ^ η) * ((M : ℝ) + (N : ℝ) ^ (2 - 1 / ξ))) := by
  intro η hη
  set δ : ℝ := min (η / 12) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_η1 : δ < η / 6 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨C_IH, hC_IH, hIH_δ⟩ := hIH δ hδ_pos
  obtain ⟨C_s, hC_s, hStep⟩ :=
    quadSieveBound_dyadic_bootstrap_step hC_IH hδ_pos hδ_le hξ1 hξ2 hIH_δ hδ_lt_η1
  have hξ'1 : 1 < 2 - 1 / ξ := by
    have : 1 / ξ < 1 := (div_lt_one (by linarith)).mpr hξ1
    linarith
  have hξ'2 : 2 - 1 / ξ ≤ 2 := by
    have : 0 < 1 / ξ := by positivity
    linarith
  obtain ⟨C₂, hC₂, hDyad⟩ :=
    quadSieveBound_dyadic_all hC_s (by positivity) hξ'1 hξ'2 hStep (η := 2 * η / 3) (by linarith)
  exact quadSieveBound_of_dyadic hC₂ (by positivity) (by linarith) hDyad (η := η) (by linarith)

/-- Inductive descent along `ξ_r = (r + 2) / (r + 1) → 1`. -/
theorem quadSieveBound_iter (r : ℕ) :
    ∀ δ : ℝ, 0 < δ → ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      QuadSieveBound M N (C * (((M : ℝ) * (N : ℝ)) ^ δ) *
        ((M : ℝ) + (N : ℝ) ^ (((r : ℝ) + 2) / ((r : ℝ) + 1)))) := by
  induction r with
  | zero =>
    intro δ hδ
    refine ⟨48, by norm_num, fun M N hM hN => ?_⟩
    have hbase := quadSieveBound_base_xi2 hM hN
    have hMN_ge1 : (1 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by exact_mod_cast Nat.mul_pos hM hN
    have hrpow_ge1 : (1 : ℝ) ≤ ((M : ℝ) * (N : ℝ)) ^ δ := Real.one_le_rpow hMN_ge1 hδ.le
    have hexp : (((0 : ℕ) : ℝ) + 2) / (((0 : ℕ) : ℝ) + 1) = (2 : ℝ) := by norm_num
    rw [hexp]
    refine quadSieveBound_mono le_rfl le_rfl ?_ hbase
    have hnn : 0 ≤ (M : ℝ) + (N : ℝ) ^ (2 : ℝ) := by positivity
    calc 48 * ((M : ℝ) + (N : ℝ) ^ (2 : ℝ))
        = (48 * 1) * ((M : ℝ) + (N : ℝ) ^ (2 : ℝ)) := by ring
      _ ≤ (48 * (((M : ℝ) * (N : ℝ)) ^ δ)) * ((M : ℝ) + (N : ℝ) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_ge1 (by norm_num)) hnn
  | succ k ih =>
    have hk1 : (1 : ℝ) < ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [one_lt_div (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith
    have hk2 : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith
    have hstep := quadSieveBound_bootstrap_step hk1 hk2 ih
    have hexp_eq : 2 - 1 / (((k : ℝ) + 2) / ((k : ℝ) + 1)) =
        (((k + 1 : ℕ) : ℝ) + 2) / (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    simpa only [hexp_eq] using hstep

/-- **Heath-Brown (1995) Quadratic Large Sieve (Theorem 1, L² mean-value form)**:
for every `ε > 0`, there exists `C > 0` such that for all `M, N ≥ 1` and all `a : ℕ → ℂ`:
`∑_{m ∈ oddSqf M} ‖∑_{n ∈ oddSqf N} a n * (n / m)‖² ≤ C * (M * N)^ε * (M + N) * ∑_{n ∈ oddSqf N} ‖a n‖²`. -/
theorem heath_brown_quad_large_sieve {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      QuadSieveBound M N (C * (((M : ℝ) * (N : ℝ)) ^ ε) * ((M : ℝ) + (N : ℝ))) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / ε)
  have hinv_le : (1 : ℝ) / ((r : ℝ) + 1) ≤ ε / 2 := by
    have hr1 : (2 : ℝ) / ε < (r : ℝ) + 1 := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
    have hmul := mul_lt_mul_of_pos_left hr1 (show (0 : ℝ) < ε / 2 by positivity)
    have hsimp : ε / 2 * (2 / ε) = 1 := by field_simp [hε.ne']
    linarith
  obtain ⟨C, hC_pos, hbound⟩ := quadSieveBound_iter r (ε / 2) (by positivity)
  refine ⟨C, hC_pos, fun M N hM hN => ?_⟩
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hMN_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) := by positivity
  have hMN_ge_N : (N : ℝ) ≤ (M : ℝ) * (N : ℝ) := by nlinarith
  have hexp_eq : ((r : ℝ) + 2) / ((r : ℝ) + 1) = 1 + 1 / ((r : ℝ) + 1) := by
    field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]; ring
  have hN_rpow : (N : ℝ) ^ (((r : ℝ) + 2) / ((r : ℝ) + 1)) ≤
      (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (N : ℝ) := by
    rw [hexp_eq, Real.rpow_add hN_pos, Real.rpow_one]
    have h1 : (N : ℝ) ^ (1 / ((r : ℝ) + 1)) ≤ (N : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 hinv_le
    have h2 : (N : ℝ) ^ (ε / 2) ≤ ((M : ℝ) * (N : ℝ)) ^ (ε / 2) :=
      Real.rpow_le_rpow hN_pos.le hMN_ge_N (by positivity)
    calc (N : ℝ) * (N : ℝ) ^ (1 / ((r : ℝ) + 1))
        ≤ (N : ℝ) * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hN_pos.le
      _ = _ := by ring
  have hMN_ge1 : (1 : ℝ) ≤ ((M : ℝ) * (N : ℝ)) ^ (ε / 2) :=
    Real.one_le_rpow (by nlinarith) (by positivity)
  have hsum_le : (M : ℝ) + (N : ℝ) ^ (((r : ℝ) + 2) / ((r : ℝ) + 1)) ≤
      (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * ((M : ℝ) + (N : ℝ)) := by
    have hM_le : (M : ℝ) ≤ (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (M : ℝ) := by nlinarith
    linarith
  refine quadSieveBound_mono le_rfl le_rfl ?_ (hbound M N hM hN)
  calc C * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * ((M : ℝ) + (N : ℝ) ^ (((r : ℝ) + 2) / ((r : ℝ) + 1)))
      ≤ C * (((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * ((((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * ((M : ℝ) + (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C * ((((M : ℝ) * (N : ℝ)) ^ (ε / 2)) * (((M : ℝ) * (N : ℝ)) ^ (ε / 2))) * ((M : ℝ) + (N : ℝ)) := by ring
    _ = C * (((M : ℝ) * (N : ℝ)) ^ ε) * ((M : ℝ) + (N : ℝ)) := by
        rw [← Real.rpow_add hMN_pos, show ε / 2 + ε / 2 = ε by ring]

/-- **Heath-Brown (1995) Quadratic Large Sieve (Theorem 1, sharp bilinear form)**:
for every `ε > 0`, there exists `C > 0` such that for all `M, N ≥ 1` and arbitrary `a, b : ℕ → ℂ`:
`‖∑_{m ∈ oddSqf M} ∑_{n ∈ oddSqf N} a m * b n * (m / n)‖ ≤ C * (M * N)^ε * (√M + √N) * ‖a‖₂ * ‖b‖₂`. -/
theorem heath_brown_quad_large_sieve_bilinear {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ a b : ℕ → ℂ,
      ‖∑ m ∈ oddSqf M, ∑ n ∈ oddSqf N, a m * b n * (jacobiSym (m : ℤ) n : ℂ)‖ ≤
        C * (((M : ℝ) * (N : ℝ)) ^ ε) * (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ)) *
          Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ oddSqf N, ‖b n‖ ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hQ⟩ := heath_brown_quad_large_sieve (ε := 2 * ε) (by positivity)
  refine ⟨Real.sqrt (4 * C₀), by positivity, fun M N hM hN a b => ?_⟩
  -- Flip (m / n) to (n / m) via quadSieveBound_symm, then apply quadSieveBound_iff_bilinear
  have hQ_flip : QuadSieveBound N M (4 * C₀ * (((M : ℝ) * (N : ℝ)) ^ (2 * ε)) * ((M : ℝ) + (N : ℝ))) := by
    have hsym := quadSieveBound_symm (by positivity) (hQ M N hM hN)
    simpa [mul_assoc] using hsym
  have hbil := (quadSieveBound_iff_bilinear (by positivity)).mp hQ_flip a b
  have hbil_sqrt :
      ‖∑ n ∈ oddSqf N, ∑ m ∈ oddSqf M, b n * a m * (jacobiSym (m : ℤ) n : ℂ)‖ ≤
      Real.sqrt (4 * C₀ * (((M : ℝ) * (N : ℝ)) ^ (2 * ε)) * ((M : ℝ) + (N : ℝ))) *
        Real.sqrt (∑ n ∈ oddSqf N, ‖b n‖ ^ 2) * Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) := by
    have hsq := Real.le_sqrt_of_sq_le hbil
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hsq
    have hcomm_in : (∑ n ∈ oddSqf N, ∑ m ∈ oddSqf M, b n * a m * (jacobiSym (m : ℤ) n : ℂ)) =
        ∑ m ∈ oddSqf N, ∑ n ∈ oddSqf M, b m * a n * (jacobiSym (n : ℤ) m : ℂ) := rfl
    linarith [hsq, show Real.sqrt (4 * C₀ * (((M : ℝ) * (N : ℝ)) ^ (2 * ε)) * ((M : ℝ) + (N : ℝ))) *
        Real.sqrt (∑ n ∈ oddSqf N, ‖b n‖ ^ 2) * Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) =
      Real.sqrt (4 * C₀ * (((M : ℝ) * (N : ℝ)) ^ (2 * ε)) * ((M : ℝ) + (N : ℝ))) *
        Real.sqrt (∑ n ∈ oddSqf M, ‖a n‖ ^ 2) * Real.sqrt (∑ m ∈ oddSqf N, ‖b m‖ ^ 2) by ring]
  have hcomm : (∑ m ∈ oddSqf M, ∑ n ∈ oddSqf N, a m * b n * (jacobiSym (m : ℤ) n : ℂ)) =
      ∑ n ∈ oddSqf N, ∑ m ∈ oddSqf M, b n * a m * (jacobiSym (m : ℤ) n : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => by ring))
  rw [hcomm]
  refine hbil_sqrt.trans ?_
  have hsqrt_prod :
      Real.sqrt (4 * C₀ * (((M : ℝ) * (N : ℝ)) ^ (2 * ε)) * ((M : ℝ) + (N : ℝ))) ≤
      Real.sqrt (4 * C₀) * (((M : ℝ) * (N : ℝ)) ^ ε) * (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hrpow_sqrt : Real.sqrt (((M : ℝ) * (N : ℝ)) ^ (2 * ε)) = ((M : ℝ) * (N : ℝ)) ^ ε := by
      have hsq : (((M : ℝ) * (N : ℝ)) ^ ε) ^ 2 = ((M : ℝ) * (N : ℝ)) ^ (2 * ε) := by
        rw [sq, ← Real.rpow_add (by positivity)]; congr 1; ring
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hsqrt_add : Real.sqrt ((M : ℝ) + (N : ℝ)) ≤ Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ) := by
      have hsq : (Real.sqrt ((M : ℝ) + (N : ℝ))) ^ 2 ≤ (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have : 0 ≤ 2 * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) := by positivity
        linarith
      nlinarith [Real.sqrt_nonneg ((M : ℝ) + (N : ℝ)), Real.sqrt_nonneg (M : ℝ), Real.sqrt_nonneg (N : ℝ)]
    rw [hrpow_sqrt]
    exact mul_le_mul_of_nonneg_left hsqrt_add (by positivity)
  calc Real.sqrt (4 * C₀ * (((M : ℝ) * (N : ℝ)) ^ (2 * ε)) * ((M : ℝ) + (N : ℝ))) *
        Real.sqrt (∑ n ∈ oddSqf N, ‖b n‖ ^ 2) * Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2)
      = Real.sqrt (4 * C₀ * (((M : ℝ) * (N : ℝ)) ^ (2 * ε)) * ((M : ℝ) + (N : ℝ))) *
          Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ oddSqf N, ‖b n‖ ^ 2) := by ring
    _ ≤ (Real.sqrt (4 * C₀) * (((M : ℝ) * (N : ℝ)) ^ ε) * (Real.sqrt (M : ℝ) + Real.sqrt (N : ℝ))) *
          Real.sqrt (∑ m ∈ oddSqf M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ oddSqf N, ‖b n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqrt_prod (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
