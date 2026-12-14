import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSmallDCoreFI

/-!
# Type II Dispersion Small-d Helper Engine (FI 1998)

Provides the shared modular factorization, CRT zero-mean, and off-`superGoodOffPos`
re-insertion tools used by both `d = 1` and `1 < d <= D_pv` in `TypeIIDispersionSmallDFI`:

1. `smoothPartNat Q n` and `card_gBoxAll_large_smoothPart_le`: elementary Rankin-style
   upper bound `4 * D₁ * (log D₁ + 1) * Q^2 / sqrt S` for Gaussian integers in `gBoxAll`
   whose `Q`-smooth norm part exceeds `S`.
2. `smoothPrimary Q S` and `sum_gBoxAll_small_smooth_eq`: unique Gaussian factorization
   `z = γ * z'` with `γ ∈ smoothPrimary Q S` and `IsCoprime z' (8 * 4^k * Q)`.
3. `norm_sum_gBoxAll_mod_zero_mean_le`: master modular cancellation bound on `gBoxAll`
   for any `gModMk (8 * 4^k * Q)`-determined function with zero unit-group mean on every
   `γ ∈ smoothPrimary Q S` (or `m ≠ 0`).
4. `sum_gMod_units_eq_zero_of_coprime_factor`, `sum_gMod_units_jacobi_eq_zero`, and
   `sum_gMod_units_localF2Mod_sub_S0_eq_zero`: CRT reduction and exact one-prime zero-mean
   identities for `d > 1` (Jacobi non-residue sign flip) and `d = 1` (`localS2Mod - localS0Mod`
   orbit averaging).
5. `sum_off_superGood_tau_sq_le`: universal `(gBoxAll ×ˢ gBoxAll) \ superGoodOffPos` tail
   bound for any weight bounded by `2 * τ(|Δ|)^2` (vanishing at `Δ = 0`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Smooth Norm Part and Elementary Tail Bound -/

/-- The `Q`-smooth part of a natural number `n`: product of `p ^ v_p(n)` over primes `p ∣ n`
with `p ∣ Q`. -/
noncomputable def smoothPartNat (Q n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ∣ Q), p ^ n.factorization p

lemma smoothPartNat_pos (Q n : ℕ) : 0 < smoothPartNat Q n := by
  unfold smoothPartNat
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

lemma smoothPartNat_dvd (Q n : ℕ) : smoothPartNat Q n ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact dvd_zero _
  · unfold smoothPartNat
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn
    conv_rhs => rw [hfac]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p) (Finset.filter_subset _ _)

lemma smoothPartNat_primeFactors_subset (Q n : ℕ) (hQ : Q ≠ 0) :
    (smoothPartNat Q n).primeFactors ⊆ Q.primeFactors := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpdvd := Nat.dvd_of_mem_primeFactors hp
  unfold smoothPartNat at hpdvd
  have hex : ∀ (S : Finset ℕ), p ∣ ∏ q ∈ S, q ^ n.factorization q →
      ∃ q ∈ S, p ∣ q ^ n.factorization q := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp at hS; exact absurd hS hpp.ne_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hS
      rcases hpp.dvd_mul.mp hS with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · rcases ih h2 with ⟨b, hb, hdb⟩
        exact ⟨b, Finset.mem_insert_of_mem hb, hdb⟩
  rcases hex _ hpdvd with ⟨q, hqS, hpq⟩
  rcases Finset.mem_filter.mp hqS with ⟨hqpf, hqQ⟩
  have hqp := Nat.prime_of_mem_primeFactors hqpf
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
  subst hpeq
  exact Nat.mem_primeFactors.mpr ⟨hpp, hqQ, hQ⟩

lemma smoothPartNat_coprime_div {Q n : ℕ} (hQ : Q ≠ 0) (hn : n ≠ 0) :
    Nat.Coprime (n / smoothPartNat Q n) Q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hp_div : p ∣ n / smoothPartNat Q n := dvd_trans hpd (Nat.gcd_dvd_left _ _)
  have hp_Q : p ∣ Q := dvd_trans hpd (Nat.gcd_dvd_right _ _)
  have hs_dvd : smoothPartNat Q n ∣ n := smoothPartNat_dvd Q n
  have hmul : smoothPartNat Q n * (n / smoothPartNat Q n) = n := Nat.mul_div_cancel' hs_dvd
  have hp_n : p ∣ n := by rw [← hmul]; exact dvd_mul_of_dvd_right hp_div _
  have hp_mem : p ∈ n.primeFactors.filter (fun q => q ∣ Q) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hp_n, hn⟩, hp_Q⟩
  have hp_pow_s : p ^ n.factorization p ∣ smoothPartNat Q n := by
    unfold smoothPartNat
    exact Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp_mem
  have hp_succ : p ^ (n.factorization p + 1) ∣ n := by
    rw [pow_succ]
    calc p ^ n.factorization p * p ∣ smoothPartNat Q n * (n / smoothPartNat Q n) := mul_dvd_mul hp_pow_s hp_div
      _ = n := hmul
  have hle := (hpp.pow_dvd_iff_le_factorization hn).mp hp_succ
  omega

lemma smoothPartNat_mul_of_coprime {Q s m : ℕ} (hQ : Q ≠ 0) (hs_pos : 0 < s) (hm_pos : 0 < m)
    (hs_sm : s.primeFactors ⊆ Q.primeFactors) (hm_cop : Nat.Coprime m Q) :
    smoothPartNat Q (s * m) = s := by
  have hsm_cop : Nat.Coprime s m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hps : p ∣ s := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hpm : p ∣ m := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hpQ : p ∣ Q := Nat.dvd_of_mem_primeFactors (hs_sm (Nat.mem_primeFactors.mpr ⟨hpp, hps, hs_pos.ne'⟩))
    exact hpp.not_dvd_one (hm_cop ▸ Nat.dvd_gcd hpm hpQ)
  have hpf_eq : (s * m).primeFactors.filter (fun p => p ∣ Q) = s.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.primeFactors_mul hs_pos.ne' hm_pos.ne', Finset.mem_union]
    constructor
    · rintro ⟨hps | hpm, hpQ⟩
      · exact hps
      · exfalso
        have hpp := Nat.prime_of_mem_primeFactors hpm
        exact hpp.not_dvd_one (hm_cop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) hpQ)
    · intro hps
      exact ⟨Or.inl hps, Nat.dvd_of_mem_primeFactors (hs_sm hps)⟩
  unfold smoothPartNat
  rw [hpf_eq]
  have hcongr : ∀ p ∈ s.primeFactors, p ^ (s * m).factorization p = p ^ s.factorization p := by
    intro p hp
    rw [Nat.factorization_mul hs_pos.ne' hm_pos.ne', Finsupp.add_apply]
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hnd : ¬ p ∣ m := fun hpm =>
      hpp.not_dvd_one (hsm_cop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpm)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  rw [Finset.prod_congr rfl hcongr]
  exact (Nat.prod_primeFactors_pow_factorization hs_pos.ne').symm

/-- Finite geometric-derivative sum bound: for `0 ≤ r < 1` and any `N`,
`∑_{e < N} (e + 1) * r ^ e ≤ 1 / (1 - r) ^ 2`. -/
private lemma sum_nat_succ_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ e ∈ Finset.range N, ((e + 1 : ℕ) : ℝ) * r ^ e ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ (sq_pos_of_pos h1r)]
  -- Exact telescoping: `(1 - r)^2 * ∑_{e=0}^{N-1} (e+1) r^e = 1 - (N+1) r^N + N r^{N+1} ≤ 1`!
  have hid : (∑ e ∈ Finset.range N, ((e + 1 : ℕ) : ℝ) * r ^ e) * (1 - r) ^ 2 =
      1 - ((N + 1 : ℕ) : ℝ) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast; ring
  rw [hid]
  have hdiff : ((N + 1 : ℕ) : ℝ) * r ^ N - (N : ℝ) * r ^ (N + 1) =
      r ^ N * (1 + (N : ℝ) * (1 - r)) := by push_cast; ring
  have hnn : 0 ≤ r ^ N * (1 + (N : ℝ) * (1 - r)) := by positivity
  linarith

/-- Elementary smooth-divisor reciprocal-sqrt sum bound: for odd `Q ≥ 1` and any `N`,
`∑_{s ∈ [1, N], pf(s) ⊆ pf(Q)} τ(s) / √s ≤ Q^2`. -/
lemma sum_divisors_div_sqrt_smooth_le {Q N : ℕ} (hQ : 1 ≤ Q) (hQ_odd : Odd Q) :
    ∑ s ∈ (Finset.Icc 1 N).filter (fun s => s.primeFactors ⊆ Q.primeFactors),
        (s.divisors.card : ℝ) / Real.sqrt (s : ℝ) ≤ (Q : ℝ) ^ 2 := by
  set S := (Finset.Icc 1 N).filter (fun s => s.primeFactors ⊆ Q.primeFactors)
  set P := Q.primeFactors
  let Ebox : Finset (∀ p ∈ P, ℕ) := P.pi (fun _ => Finset.range (N + 1))
  have hfac_zero : ∀ {n p : ℕ}, p ∉ n.primeFactors → n.factorization p = 0 := fun {n p} hp => by
    rw [← Nat.support_factorization] at hp
    exact Finsupp.notMem_support_iff.mp hp
  -- Map each `s ∈ S` injectively to its factorization tuple `e : ∀ p ∈ P, ℕ`.
  have hle_pi : ∑ s ∈ S, (s.divisors.card : ℝ) / Real.sqrt (s : ℝ) ≤
      ∑ e ∈ Ebox, ∏ p ∈ P.attach, (((e p.1 p.2 + 1 : ℕ) : ℝ) / (Real.sqrt (p.1 : ℝ)) ^ (e p.1 p.2)) := by
    have hinj : Set.InjOn (fun s : ℕ => (fun p (_ : p ∈ P) => s.factorization p)) (S : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs₁) with ⟨hI₁, hpf₁⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs₂) with ⟨hI₂, hpf₂⟩
      have hs1_ne : s₁ ≠ 0 := by have := (Finset.mem_Icc.mp hI₁).1; omega
      have hs2_ne : s₂ ≠ 0 := by have := (Finset.mem_Icc.mp hI₂).1; omega
      have h1 : s₁ = ∏ p ∈ P, p ^ s₁.factorization p := by
        rw [← Finset.prod_subset hpf₁ (fun p _ hp => by rw [hfac_zero hp, pow_zero])]
        exact Nat.prod_primeFactors_pow_factorization hs1_ne
      have h2 : s₂ = ∏ p ∈ P, p ^ s₂.factorization p := by
        rw [← Finset.prod_subset hpf₂ (fun p _ hp => by rw [hfac_zero hp, pow_zero])]
        exact Nat.prod_primeFactors_pow_factorization hs2_ne
      rw [h1, h2]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpeq := congrFun (congrFun heq p) hp
      dsimp only at hpeq
      rw [hpeq]
    have hmap : ∀ s ∈ S, (fun p (_ : p ∈ P) => s.factorization p) ∈ Ebox := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hI, _⟩
      refine Finset.mem_pi.mpr fun p _ => Finset.mem_range.mpr ?_
      have hs_le : s ≤ N := (Finset.mem_Icc.mp hI).2
      have hlt : s.factorization p < s + 1 := by
        by_cases hp : p ∈ s.primeFactors
        · have hpp := Nat.prime_of_mem_primeFactors hp
          have hpow : p ^ s.factorization p ≤ s :=
            Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hI).1; omega) (Nat.ordProj_dvd s p)
          have hlt2 : s.factorization p < 2 ^ s.factorization p := Nat.lt_two_pow_self
          have h2p : 2 ^ s.factorization p ≤ p ^ s.factorization p := Nat.pow_le_pow_left hpp.two_le _
          omega
        · rw [hfac_zero hp]; omega
      omega
    have hval : ∀ s ∈ S, (s.divisors.card : ℝ) / Real.sqrt (s : ℝ) =
        ∏ p ∈ P.attach, (((s.factorization p.1 + 1 : ℕ) : ℝ) / (Real.sqrt (p.1 : ℝ)) ^ (s.factorization p.1)) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hI, hpf⟩
      have hs_ne : s ≠ 0 := by have := (Finset.mem_Icc.mp hI).1; omega
      have htau : (s.divisors.card : ℝ) = ∏ p ∈ P, ((s.factorization p + 1 : ℕ) : ℝ) := by
        have hN : s.divisors.card = ∏ p ∈ s.primeFactors, (s.factorization p + 1) :=
          Nat.card_divisors hs_ne
        rw [hN, Nat.cast_prod]
        exact Finset.prod_subset hpf fun p _ hp => by
          rw [hfac_zero hp]; norm_num
      have hsq : Real.sqrt (s : ℝ) = ∏ p ∈ P, (Real.sqrt (p : ℝ)) ^ (s.factorization p) := by
        have hs_eq : (s : ℝ) = ∏ p ∈ P, (p : ℝ) ^ (s.factorization p) := by
          have hN : s = ∏ p ∈ P, p ^ s.factorization p := by
            rw [← Finset.prod_subset hpf (fun p _ hp => by rw [hfac_zero hp, pow_zero])]
            exact Nat.prod_primeFactors_pow_factorization hs_ne
          conv_lhs => rw [hN]
          push_cast; rfl
        rw [hs_eq]
        have hsqrt_prod : ∀ (A : Finset ℕ) (g : ℕ → ℝ), (∀ a ∈ A, 0 ≤ g a) →
            Real.sqrt (∏ a ∈ A, g a) = ∏ a ∈ A, Real.sqrt (g a) := by
          intro A g hg
          induction A using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
                Real.sqrt_mul (hg a (Finset.mem_insert_self a t)),
                ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))]
        rw [hsqrt_prod P _ (fun _ _ => by positivity)]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
      rw [htau, hsq, ← Finset.prod_div_distrib, ← Finset.prod_attach]
    let φ : ℕ → ∀ p ∈ P, ℕ := fun s p _ => s.factorization p
    have himg : ∑ s ∈ S, ∏ p ∈ P.attach, (((s.factorization p.1 + 1 : ℕ) : ℝ) / (Real.sqrt (p.1 : ℝ)) ^ (s.factorization p.1)) =
        ∑ e ∈ S.image φ,
          ∏ p ∈ P.attach, (((e p.1 p.2 + 1 : ℕ) : ℝ) / (Real.sqrt (p.1 : ℝ)) ^ (e p.1 p.2)) := by
      symm
      exact Finset.sum_image (fun a ha b hb h => hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)
    calc ∑ s ∈ S, (s.divisors.card : ℝ) / Real.sqrt (s : ℝ)
        = ∑ s ∈ S, ∏ p ∈ P.attach, (((s.factorization p.1 + 1 : ℕ) : ℝ) / (Real.sqrt (p.1 : ℝ)) ^ (s.factorization p.1)) :=
            Finset.sum_congr rfl hval
      _ = ∑ e ∈ S.image φ,
            ∏ p ∈ P.attach, (((e p.1 p.2 + 1 : ℕ) : ℝ) / (Real.sqrt (p.1 : ℝ)) ^ (e p.1 p.2)) := himg
      _ ≤ ∑ e ∈ Ebox, ∏ p ∈ P.attach, (((e p.1 p.2 + 1 : ℕ) : ℝ) / (Real.sqrt (p.1 : ℝ)) ^ (e p.1 p.2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
              (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have hpi_eq : ∑ e ∈ Ebox, ∏ p ∈ P.attach, (((e p.1 p.2 + 1 : ℕ) : ℝ) / (Real.sqrt (p.1 : ℝ)) ^ (e p.1 p.2)) =
      ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) : ℝ) / (Real.sqrt (p : ℝ)) ^ k) :=
    (Finset.prod_sum P (fun _ => Finset.range (N + 1)) (fun p k => (((k + 1 : ℕ) : ℝ) / (Real.sqrt (p : ℝ)) ^ k))).symm
  refine hle_pi.trans (hpi_eq.le.trans ?_)
  have hper_p : ∀ p ∈ P, ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) : ℝ) / (Real.sqrt (p : ℝ)) ^ k) ≤ (p : ℝ) ^ 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_Q := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := hQ_odd.of_dvd_nat hp_dvd_Q
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by rcases hp_odd with ⟨m, hm⟩; have := hpp.two_le; omega
      exact_mod_cast this
    have hsq3 : (3 / 2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have : ((3 / 2 : ℝ) ^ 2) ≤ (p : ℝ) := by linarith
      calc (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt this
    set r : ℝ := 1 / Real.sqrt (p : ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hr23 : r ≤ 2 / 3 := by
      dsimp only [r]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (p : ℝ))]; linarith
    have hr1 : r < 1 := by linarith
    have hrew : ∀ k ∈ Finset.range (N + 1),
        (((k + 1 : ℕ) : ℝ) / (Real.sqrt (p : ℝ)) ^ k) = ((k + 1 : ℕ) : ℝ) * r ^ k := by
      intro k _; dsimp only [r]; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hrew]
    refine (sum_nat_succ_mul_pow_le hr0 hr1 (N + 1)).trans ?_
    have h19 : (1 / 9 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
    have h9 : 1 / (1 - r) ^ 2 ≤ 9 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 - r) ^ 2)]; linarith
    nlinarith
  have hprod_le : ∀ (A : Finset ℕ) (f g : ℕ → ℝ),
      (∀ a ∈ A, 0 ≤ f a) → (∀ a ∈ A, f a ≤ g a) → ∏ a ∈ A, f a ≤ ∏ a ∈ A, g a := by
    intro A f g hf hfg
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) (fun b hb => hfg b (Finset.mem_insert_of_mem hb)))
        (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
  calc ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), (((k + 1 : ℕ) : ℝ) / (Real.sqrt (p : ℝ)) ^ k)
      ≤ ∏ p ∈ P, (p : ℝ) ^ 2 :=
        hprod_le P _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hper_p
    _ = ((∏ p ∈ P, p : ℕ) : ℝ) ^ 2 := by rw [Nat.cast_prod, Finset.prod_pow]
    _ ≤ (Q : ℝ) ^ 2 := by
        have hrad_le : ∏ p ∈ P, p ≤ Q :=
          Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd Q)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) 2

/-- Cardinality of `{z ∈ gBoxAll D₀ D₁ : S < smoothPartNat Q z.norm.toNat}` is at most
`4 * D₁ * (log D₁ + 1)^2 * Q^2 / √S`. -/
theorem card_gBoxAll_large_smoothPart_le {Q D₀ D₁ S : ℕ} (hQ : 1 ≤ Q) (hQ_odd : Odd Q)
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hS : 1 ≤ S) :
    (((gBoxAll D₀ D₁).filter (fun z => S < smoothPartNat Q z.norm.toNat)).card : ℝ) ≤
      4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 * (Q : ℝ) ^ 2 / Real.sqrt (S : ℝ) := by
  have hD₁ : 1 ≤ D₁ := le_trans hD₀ hD₀₁
  have hQ_ne : Q ≠ 0 := by omega
  set Bad := (gBoxAll D₀ D₁).filter (fun z => S < smoothPartNat Q z.norm.toNat)
  set SmSet := (Finset.Icc (S + 1) D₁).filter (fun s => s.primeFactors ⊆ Q.primeFactors)
  have hsub : Bad ⊆ SmSet.biUnion (fun s =>
      (Finset.Icc 1 (D₁ / s)).biUnion (fun m =>
        (gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = s * m))) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzB, hs_gt⟩
    rcases mem_gBoxAll_iff.mp hzB with ⟨_, _, hlo, hhi⟩
    set n := z.norm.toNat
    have hn_pos : 1 ≤ n := by omega
    have hn_le : n ≤ D₁ := by omega
    set s := smoothPartNat Q n
    have hs_dvd : s ∣ n := smoothPartNat_dvd Q n
    have hs_pos : 0 < s := smoothPartNat_pos Q n
    have hs_le : s ≤ D₁ := (Nat.le_of_dvd (by omega) hs_dvd).trans hn_le
    set m := n / s
    have hsm : s * m = n := Nat.mul_div_cancel' hs_dvd
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hs_dvd) hs_pos
    have hm_le : m ≤ D₁ / s := Nat.div_le_div_right hn_le
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hs_le⟩, smoothPartNat_primeFactors_subset Q n hQ_ne⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
      Finset.mem_filter.mpr ⟨hzB, hsm.symm⟩⟩
  have hcard_le : (Bad.card : ℝ) ≤
      ∑ s ∈ SmSet, ∑ m ∈ Finset.Icc 1 (D₁ / s), (4 * (s.divisors.card : ℝ) * (m.divisors.card : ℝ)) := by
    have hN : Bad.card ≤ ∑ s ∈ SmSet, ∑ m ∈ Finset.Icc 1 (D₁ / s),
        ((gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = s * m)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    have hR : (Bad.card : ℝ) ≤
        ((∑ s ∈ SmSet, ∑ m ∈ Finset.Icc 1 (D₁ / s),
          ((gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = s * m)).card : ℕ) : ℝ) := by
      exact_mod_cast hN
    refine hR.trans ?_
    push_cast
    refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun m hm => ?_
    have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsm1 : 1 ≤ s * m := Nat.mul_pos hs1 hm1
    by_cases hodd : Odd (s * m)
    · have hc := card_gBoxAll_norm_eq_le_exp (D₀ := D₀) (D₁ := D₁) hsm1 hodd
      have htau : (s * m).divisors.card ≤ s.divisors.card * m.divisors.card := by
        rw [Nat.divisors_mul]; exact Finset.card_mul_le
      have h1 : ((gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = s * m)).card ≤
          4 * (s.divisors.card * m.divisors.card) := hc.trans (Nat.mul_le_mul_left 4 htau)
      exact_mod_cast h1.trans_eq (by ring)
    · have hemp : (gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = s * m) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzB, hzn⟩
        rcases mem_gBoxAll_iff.mp hzB with ⟨_, hz_odd, hlo, _⟩
        have hoddN : Odd z.norm.toNat := by
          rcases hz_odd with ⟨t, ht⟩
          have ht_nn : 0 ≤ t := by omega
          exact ⟨t.toNat, by omega⟩
        rw [hzn] at hoddN; exact hodd hoddN
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  -- Inner sum over `m ≤ D₁ / s` is at most `(D₁ / s) * (log D₁ + 1)^2`.
  have hinner : ∀ s ∈ SmSet,
      ∑ m ∈ Finset.Icc 1 (D₁ / s), (4 * (s.divisors.card : ℝ) * (m.divisors.card : ℝ)) ≤
      (4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 / Real.sqrt (S : ℝ)) *
        ((s.divisors.card : ℝ) / Real.sqrt (s : ℝ)) := by
    intro s hs
    have hs_gt : S < s := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega
    have hs_le : s ≤ D₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
    have hs_pos : 0 < s := by omega
    have hM1 : 1 ≤ D₁ / s := Nat.div_pos hs_le hs_pos
    have hsum_m : ∑ m ∈ Finset.Icc 1 (D₁ / s), (m.divisors.card : ℝ) ≤
        ((D₁ : ℝ) / (s : ℝ)) * (Real.log (D₁ : ℝ) + 1) ^ 2 := by
      have h1 := sum_divisors_pow_le 1 hM1
      simp only [pow_one] at h1
      have hM_le : ((D₁ / s : ℕ) : ℝ) ≤ (D₁ : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hs_pos : (0 : ℝ) < (s : ℝ))]
        exact_mod_cast Nat.div_mul_le_self D₁ s
      have hlog_le : (Real.log ((D₁ / s : ℕ) : ℝ) + 1) ^ 2 ≤ (Real.log (D₁ : ℝ) + 1) ^ 2 := by
        have hle : ((D₁ / s : ℕ) : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast Nat.div_le_self D₁ s
        have hposM : (0 : ℝ) < ((D₁ / s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D₁ / s)
        have hnn : 0 ≤ Real.log ((D₁ / s : ℕ) : ℝ) + 1 :=
          (add_nonneg) (Real.log_nonneg (by exact_mod_cast hM1)) zero_le_one
        exact pow_le_pow_left₀ hnn (by linarith [Real.log_le_log hposM hle]) 2
      exact h1.trans (mul_le_mul hM_le hlog_le (by positivity) (by positivity))
    have hs_sqrt : (1 : ℝ) / (s : ℝ) ≤ 1 / (Real.sqrt (S : ℝ) * Real.sqrt (s : ℝ)) := by
      have hS_le_s : Real.sqrt (S : ℝ) ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hs_gt.le)
      have hprod : Real.sqrt (S : ℝ) * Real.sqrt (s : ℝ) ≤ (s : ℝ) := by
        calc Real.sqrt (S : ℝ) * Real.sqrt (s : ℝ)
            ≤ Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) := mul_le_mul_of_nonneg_right hS_le_s (Real.sqrt_nonneg _)
          _ = (s : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg s)
      exact one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hS))
        (Real.sqrt_pos.mpr (by exact_mod_cast hs_pos))) hprod
    rw [← Finset.mul_sum]
    calc (4 * (s.divisors.card : ℝ)) * ∑ m ∈ Finset.Icc 1 (D₁ / s), (m.divisors.card : ℝ)
        ≤ (4 * (s.divisors.card : ℝ)) * (((D₁ : ℝ) / (s : ℝ)) * (Real.log (D₁ : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_m (by positivity)
      _ = (4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 * (s.divisors.card : ℝ)) * (1 / (s : ℝ)) := by ring
      _ ≤ (4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 * (s.divisors.card : ℝ)) *
            (1 / (Real.sqrt (S : ℝ) * Real.sqrt (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hs_sqrt (by positivity)
      _ = (4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 / Real.sqrt (S : ℝ)) *
            ((s.divisors.card : ℝ) / Real.sqrt (s : ℝ)) := by ring
  have hSm_sub : SmSet ⊆ (Finset.Icc 1 D₁).filter (fun s => s.primeFactors ⊆ Q.primeFactors) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hI, hpf⟩
    rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hpf⟩
  calc (Bad.card : ℝ)
      ≤ ∑ s ∈ SmSet, (4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 / Real.sqrt (S : ℝ)) *
          ((s.divisors.card : ℝ) / Real.sqrt (s : ℝ)) :=
        hcard_le.trans (Finset.sum_le_sum hinner)
    _ = (4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 / Real.sqrt (S : ℝ)) *
          ∑ s ∈ SmSet, (s.divisors.card : ℝ) / Real.sqrt (s : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 / Real.sqrt (S : ℝ)) *
          ∑ s ∈ (Finset.Icc 1 D₁).filter (fun s => s.primeFactors ⊆ Q.primeFactors),
            (s.divisors.card : ℝ) / Real.sqrt (s : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hSm_sub (fun _ _ _ => by positivity)) (by positivity)
    _ ≤ (4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 / Real.sqrt (S : ℝ)) * (Q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divisors_div_sqrt_smooth_le hQ hQ_odd) (by positivity)
    _ = 4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 * (Q : ℝ) ^ 2 / Real.sqrt (S : ℝ) := by ring

/-! ### Section 2: Unique Smooth Gaussian Factorization `z = γ * z'` -/

/-- Primary, primitive Gaussian integers of odd `Q`-smooth norm in `[1, S]`. -/
noncomputable def smoothPrimary (Q S : ℕ) : Finset GaussianInt :=
  (gDisk S).filter (fun γ =>
    IsPrimary γ ∧ IsPrimitive γ ∧ Odd γ.norm ∧
    γ.norm.toNat.primeFactors ⊆ Q.primeFactors ∧
    1 ≤ γ.norm.toNat ∧ γ.norm.toNat ≤ S)

lemma mem_smoothPrimary_iff {Q S : ℕ} {γ : GaussianInt} :
    γ ∈ smoothPrimary Q S ↔
      IsPrimary γ ∧ IsPrimitive γ ∧ Odd γ.norm ∧
      γ.norm.toNat.primeFactors ⊆ Q.primeFactors ∧
      1 ≤ γ.norm.toNat ∧ γ.norm.toNat ≤ S := by
  unfold smoothPrimary
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨mem_gDisk_of_norm_le ?_, h⟩
    have hnn := gnorm_nonneg γ
    omega

lemma card_smoothPrimary_le (Q S : ℕ) (hS : 1 ≤ S) :
    (smoothPrimary Q S).card ≤ 9 * S :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_gDisk_le S hS)

/-- For a primitive Gaussian integer `z` of odd norm, `z` and `star z` are coprime in `ℤ[i]`. -/
lemma isCoprime_z_star_of_primitive_odd {z : GaussianInt} (hprim : IsPrimitive z) (hodd : Odd z.norm) :
    IsCoprime z (star z) := by
  -- In the Euclidean domain `GaussianInt`, `IsCoprime a b ↔ IsUnit (EuclideanDomain.gcd a b)`.
  set g := EuclideanDomain.gcd z (star z)
  have hg_z : g ∣ z := EuclideanDomain.gcd_dvd_left z (star z)
  have hg_s : g ∣ star z := EuclideanDomain.gcd_dvd_right z (star z)
  have hg_unit : IsUnit g := by
    rw [GaussianChen.isUnit_iff_gnorm_eq_one]
    by_contra hne1
    have hg0 : g ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at hg_z
      rw [hg_z] at hodd; simp [Zsqrtd.norm] at hodd
    have hgn_pos : 1 ≤ GaussianChen.gnorm g := (GaussianChen.gnorm_pos_iff g).mpr hg0
    have hgn_gt1 : 1 < GaussianChen.gnorm g := by omega
    -- `g` divides `z + star z = 2 * z.re` and `z - star z = 2 * i * z.im`, and `gnorm g ∣ gnorm z` (odd).
    have hgn_odd : Odd (GaussianChen.gnorm g) := by
      have hd : GaussianChen.gnorm g ∣ GaussianChen.gnorm z := GaussianChen.gnorm_dvd_of_dvd hg_z
      have hodd_z : Odd (GaussianChen.gnorm z) := by
        rcases hodd with ⟨t, ht⟩
        have hnn := GaussianChen.gnorm_coe_int z
        exact ⟨t.toNat, by omega⟩
      exact hodd_z.of_dvd_nat hd
    -- Let `p` be an odd prime dividing `gnorm g`; wait: `g ∣ (2 * z.re)` and `g ∣ (2 * z.im)` in `ℤ[i]`!
    have hg_2re : g ∣ ((2 * z.re : ℤ) : GaussianInt) := by
      have hsum : z + star z = ((2 * z.re : ℤ) : GaussianInt) := by
        ext <;> simp [Zsqrtd.star_mk] <;> ring
      rw [← hsum]; exact dvd_add hg_z hg_s
    have hg_2im : g ∣ ((2 * z.im : ℤ) : GaussianInt) := by
      have hdiff : (⟨0, -1⟩ : GaussianInt) * (z - star z) = ((2 * z.im : ℤ) : GaussianInt) := by
        ext <;> simp [Zsqrtd.star_mk] <;> ring
      rw [← hdiff]; exact dvd_mul_of_dvd_right (dvd_sub hg_z hg_s) _
    -- Since `z` is primitive, `∃ a b : ℤ, a * z.re + b * z.im = 1`, so `g ∣ 2` in `ℤ[i]`!
    have hbez : ∃ a b : ℤ, a * z.re + b * z.im = 1 := by
      have hg1 : Int.gcd z.re z.im = 1 := hprim
      refine ⟨Int.gcdA z.re z.im, Int.gcdB z.re z.im, ?_⟩
      have h := Int.gcd_eq_gcd_ab z.re z.im
      rw [hg1, Nat.cast_one] at h; linarith
    rcases hbez with ⟨a, b, hab⟩
    have hg_2 : g ∣ ((2 : ℕ) : GaussianInt) := by
      have hid : ((2 : ℕ) : GaussianInt) = (a : GaussianInt) * ((2 * z.re : ℤ) : GaussianInt) +
          (b : GaussianInt) * ((2 * z.im : ℤ) : GaussianInt) := by
        have h1 : (2 : ℤ) = a * (2 * z.re) + b * (2 * z.im) := by linear_combination -2 * hab
        have h2 := congrArg (fun k : ℤ => (k : GaussianInt)) h1
        simpa [Int.cast_add, Int.cast_mul] using h2
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hg_2re _) (dvd_mul_of_dvd_right hg_2im _)
    have hgn_4 : GaussianChen.gnorm g ∣ 4 := by
      have := GaussianChen.gnorm_dvd_of_dvd hg_2
      rwa [GaussianChen.gnorm_natCast] at this
    rcases hgn_odd with ⟨m, hm⟩
    have hle4 : GaussianChen.gnorm g ≤ 4 := Nat.le_of_dvd (by norm_num) hgn_4
    have : GaussianChen.gnorm g = 3 := by omega
    rw [this] at hgn_4; norm_num at hgn_4
  rcases hg_unit with ⟨u, hu⟩
  refine ⟨(u⁻¹ : GaussianIntˣ) * EuclideanDomain.gcdA z (star z),
          (u⁻¹ : GaussianIntˣ) * EuclideanDomain.gcdB z (star z), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab z (star z)
  have hmul : ((u⁻¹ : GaussianIntˣ) : GaussianInt) * g = 1 := by rw [← hu]; exact u.inv_mul
  calc ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA z (star z) * z +
        ((u⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB z (star z) * star z
      = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (z * EuclideanDomain.gcdA z (star z) +
          star z * EuclideanDomain.gcdB z (star z)) := by ring
    _ = ((u⁻¹ : GaussianIntˣ) : GaussianInt) * g := by rw [← hbez]
    _ = 1 := hmul

/-- If `Nat.Coprime (GaussianChen.gnorm z) M`, then `IsCoprime z (M : GaussianInt)`. -/
lemma isCoprime_natCast_of_coprime_gnorm {z : GaussianInt} {M : ℕ}
    (hcop : Nat.Coprime (GaussianChen.gnorm z) M) :
    IsCoprime z (M : GaussianInt) := by
  have hcopZ : IsCoprime z.norm (M : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
    simpa [GaussianChen.gnorm] using hcop
  rcases hcopZ with ⟨a, b, hab⟩
  refine ⟨(a : GaussianInt) * star z, (b : GaussianInt), ?_⟩
  have hzs : star z * z = (z.norm : GaussianInt) := by
    ext <;> simp [Zsqrtd.norm, Zsqrtd.star_mk] <;> ring
  calc (a : GaussianInt) * star z * z + (b : GaussianInt) * (M : GaussianInt)
      = (a : GaussianInt) * (z.norm : GaussianInt) + (b : GaussianInt) * (M : GaussianInt) := by
          rw [mul_assoc, hzs]
    _ = ((a * z.norm + b * (M : ℤ) : ℤ) : GaussianInt) := by push_cast; rfl
    _ = 1 := by rw [hab, Int.cast_one]

/-- Conversely, if `IsCoprime z (M : GaussianInt)`, then `Nat.Coprime (GaussianChen.gnorm z) M`. -/
lemma coprime_gnorm_of_isCoprime_natCast {z : GaussianInt} {M : ℕ}
    (hcop : IsCoprime z (M : GaussianInt)) :
    Nat.Coprime (GaussianChen.gnorm z) M := by
  rcases hcop with ⟨a, b, hab⟩
  have hstar : IsCoprime (star z) (M : GaussianInt) := by
    refine ⟨star a, star b, ?_⟩
    have h := congrArg star hab
    simp only [star_add, star_mul, star_one, star_natCast] at h
    linear_combination h
  have hnorm_cop : IsCoprime (z * star z) (M : GaussianInt) := IsCoprime.mul_left ⟨a, b, hab⟩ hstar
  have hzs : z * star z = ((GaussianChen.gnorm z : ℕ) : GaussianInt) := by
    ext <;> simp [GaussianChen.gnorm_eq_int, Zsqrtd.star_mk] <;> ring
  rw [hzs] at hnorm_cop
  rcases hnorm_cop with ⟨u, v, huv⟩
  have hre := congrArg Zsqrtd.re huv
  simp only [Zsqrtd.re_add, gmul_re, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
    mul_zero, sub_zero, Zsqrtd.re_one] at hre
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : (p : ℤ) ∣ (GaussianChen.gnorm z : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_left _ _))
  have hp2 : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_right _ _))
  have hp_one : (p : ℤ) ∣ 1 := by rw [← hre]; exact dvd_add (dvd_mul_of_dvd_right hp1 _) (dvd_mul_of_dvd_right hp2 _)
  exact hpp.not_dvd_one (Int.natCast_dvd_natCast.mp hp_one)

/-- For any primitive `z` of odd norm and any odd `Q ≥ 1`, `z` factors UNIQUELY as `z = γ * z'`
with `γ` primary, primitive, `γ.norm.toNat = smoothPartNat Q z.norm.toNat`, and `z'` primitive,
odd norm, `IsCoprime z' (Q : GaussianInt)`. -/
theorem exists_unique_smooth_factor {Q : ℕ} (hQ : 1 ≤ Q) (hQ_odd : Odd Q)
    {z : GaussianInt} (hz_prim : IsPrimitive z) (hz_odd : Odd z.norm) :
    ∃! p : GaussianInt × GaussianInt,
      IsPrimary p.1 ∧ IsPrimitive p.1 ∧ Odd p.1.norm ∧
      p.1.norm.toNat.primeFactors ⊆ Q.primeFactors ∧
      IsPrimitive p.2 ∧ Odd p.2.norm ∧
      IsCoprime p.2 (Q : GaussianInt) ∧
      p.1 * p.2 = z := by
  have hQ_ne : Q ≠ 0 := by omega
  set n := z.norm.toNat
  have hz_nn : 0 ≤ z.norm := gnorm_nonneg z
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hz_odd; simp [Zsqrtd.norm] at hz_odd
  have hn_pos : 0 < n := by
    have : 0 < GaussianChen.gnorm z := (GaussianChen.gnorm_pos_iff z).mpr hz_ne
    have hgn : (GaussianChen.gnorm z : ℤ) = z.norm := GaussianChen.gnorm_coe_int z
    omega
  set s := smoothPartNat Q n
  have hs_pos : 0 < s := smoothPartNat_pos Q n
  have hs_dvd : s ∣ n := smoothPartNat_dvd Q n
  have hm_cop : Nat.Coprime (n / s) Q := smoothPartNat_coprime_div hQ_ne hn_pos.ne'
  -- Existence: take `g = EuclideanDomain.gcd z (s : GaussianInt)`!
  set g := EuclideanDomain.gcd z (s : GaussianInt)
  have hg_z : g ∣ z := EuclideanDomain.gcd_dvd_left z (s : GaussianInt)
  have hg_s : g ∣ (s : GaussianInt) := EuclideanDomain.gcd_dvd_right z (s : GaussianInt)
  have hg_norm : GaussianChen.gnorm g = s := by
    -- Show `g * star g` is associated to `(s : GaussianInt)`!
    have hg_star_s : star g ∣ (s : GaussianInt) := by
      rcases hg_s with ⟨w, hw⟩
      refine ⟨star w, ?_⟩
      have h := congrArg star hw
      simpa [map_mul, map_natCast] using h
    have hcop_gs : IsCoprime g (star g) := by
      rcases isCoprime_z_star_of_primitive_odd hz_prim hz_odd with ⟨a, b, hab⟩
      rcases hg_z with ⟨w, hw⟩
      refine ⟨a * w, b * star w, ?_⟩
      have hws : star z = star g * star w := by rw [hw, star_mul, mul_comm]
      calc a * w * g + b * star w * star g = a * (g * w) + b * (star g * star w) := by ring
        _ = a * z + b * star z := by rw [← hw, ← hws]
        _ = 1 := hab
    have hmul_dvd_s : g * star g ∣ (s : GaussianInt) := hcop_gs.mul_dvd hg_s hg_star_s
    have hgn_dvd_s : GaussianChen.gnorm g ∣ s := by
      have h1 : g * star g = ((GaussianChen.gnorm g : ℕ) : GaussianInt) := by
        ext <;> simp [GaussianChen.gnorm_eq_int] <;> ring
      rw [h1] at hmul_dvd_s
      rcases hmul_dvd_s with ⟨w, hw⟩
      have hre := congrArg Zsqrtd.re hw
      simp only [Zsqrtd.re_natCast, gmul_re, Zsqrtd.im_natCast, zero_mul, sub_zero] at hre
      have hdZ : ((GaussianChen.gnorm g : ℕ) : ℤ) ∣ (s : ℤ) := ⟨w.re, hre⟩
      exact Int.natCast_dvd_natCast.mp hdZ
    rcases hg_z with ⟨z₀, hz₀⟩
    rcases hg_s with ⟨s₀, hs₀⟩
    have hg_ne : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hs₀; exact hs_pos.ne' (by simpa using hs₀)
    have hcop_0 : IsCoprime z₀ s₀ := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab z (s : GaussianInt)
      refine ⟨EuclideanDomain.gcdA z (s : GaussianInt), EuclideanDomain.gcdB z (s : GaussianInt), ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g * (EuclideanDomain.gcdA z (s : GaussianInt) * z₀ + EuclideanDomain.gcdB z (s : GaussianInt) * s₀)
          = (g * z₀) * EuclideanDomain.gcdA z (s : GaussianInt) +
            (g * s₀) * EuclideanDomain.gcdB z (s : GaussianInt) := by ring
        _ = z * EuclideanDomain.gcdA z (s : GaussianInt) +
            (s : GaussianInt) * EuclideanDomain.gcdB z (s : GaussianInt) := by rw [← hz₀, ← hs₀]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    have hs0_dvd_star : s₀ ∣ star z := by
      have hs_dvd_zz : (s : GaussianInt) ∣ z * star z := by
        have hzs : z * star z = (n : GaussianInt) := by
          have hn_eq : (n : ℤ) = z.norm := by omega
          ext <;> simp
          · rw [hn_eq, gnorm_eq]; ring
          · ring
        rw [hzs]
        rcases hs_dvd with ⟨k, hk⟩
        exact ⟨(k : GaussianInt), by rw [hk, Nat.cast_mul]⟩
      have h1 : g * s₀ ∣ g * (z₀ * star z) := by
        rw [← hs₀, ← mul_assoc, ← hz₀]; exact hs_dvd_zz
      have h2 : s₀ ∣ z₀ * star z := (mul_dvd_mul_iff_left hg_ne).mp h1
      exact hcop_0.symm.dvd_of_dvd_mul_left h2
    have hgn_s0_dvd : GaussianChen.gnorm s₀ ∣ GaussianChen.gnorm g := by
      have hstar_s0_z : star s₀ ∣ z := by
        rcases hs0_dvd_star with ⟨w, hw⟩
        refine ⟨star w, ?_⟩
        have h := congrArg star hw; simpa [star_mul, mul_comm] using h
      have hstar_s0_s : star s₀ ∣ (s : GaussianInt) := by
        refine ⟨star g, ?_⟩
        have h := congrArg star hs₀; simpa [star_mul, map_natCast, mul_comm] using h
      have hstar_s0_g : star s₀ ∣ g := EuclideanDomain.dvd_gcd hstar_s0_z hstar_s0_s
      have h1 := GaussianChen.gnorm_dvd_of_dvd hstar_s0_g
      have hgn_star : GaussianChen.gnorm (star s₀) = GaussianChen.gnorm s₀ := by
        unfold GaussianChen.gnorm; simp [Zsqrtd.norm]
      rwa [hgn_star] at h1
    have hsq_eq : s ^ 2 = GaussianChen.gnorm g * GaussianChen.gnorm s₀ := by
      have h1 := congrArg GaussianChen.gnorm hs₀
      rwa [GaussianChen.gnorm_natCast, GaussianChen.gnorm_mul] at h1
    have hg_pos : 0 < GaussianChen.gnorm g := (GaussianChen.gnorm_pos_iff g).mpr hg_ne
    have hs0_le : GaussianChen.gnorm s₀ ≤ GaussianChen.gnorm g := Nat.le_of_dvd hg_pos hgn_s0_dvd
    have hle : s ^ 2 ≤ (GaussianChen.gnorm g) ^ 2 := by nlinarith
    have hs_le_g : s ≤ GaussianChen.gnorm g := by nlinarith
    exact le_antisymm (Nat.le_of_dvd hs_pos hgn_dvd_s) hs_le_g
  have hg_odd : Odd g.norm := by
    have hgn_eq : (GaussianChen.gnorm g : ℤ) = g.norm := GaussianChen.gnorm_coe_int g
    have hs_odd : Odd s := by
      have hn_odd : Odd n := by
        rcases hz_odd with ⟨t, ht⟩; exact ⟨t.toNat, by omega⟩
      exact hn_odd.of_dvd_nat hs_dvd
    rcases hs_odd with ⟨k, hk⟩
    exact ⟨(k : ℤ), by omega⟩
  obtain ⟨γ, ⟨hγ_assoc, hγ_prim⟩, _⟩ := exists_unique_primary_associate hg_odd
  have hγ_dvd_z : γ ∣ z := hγ_assoc.symm.dvd_iff_dvd_left.mpr hg_z
  rcases hγ_dvd_z with ⟨z', hz'⟩
  have hγ_gnorm : GaussianChen.gnorm γ = s := by
    rcases hγ_assoc.symm with ⟨u, hu⟩
    have hun : GaussianChen.gnorm (u : GaussianInt) = 1 :=
      GaussianChen.gnorm_unit u.isUnit
    have h1 := congrArg GaussianChen.gnorm hu
    rw [GaussianChen.gnorm_mul, hun, mul_one] at h1
    exact h1.trans hg_norm
  have hγ_norm_eq : γ.norm.toNat = s := by
    have h1 := GaussianChen.gnorm_coe_int γ
    have h2 := gnorm_nonneg γ
    omega
  have hγ_odd : Odd γ.norm := by
    have h1 := GaussianChen.gnorm_coe_int γ
    have h2 := GaussianChen.gnorm_coe_int g
    rw [hγ_gnorm, ← hg_norm] at h1
    rwa [← h1, h2]
  have hz'_gnorm : GaussianChen.gnorm z' = n / s := by
    have h1 := congrArg GaussianChen.gnorm hz'
    rw [GaussianChen.gnorm_mul, hγ_gnorm] at h1
    have hzn : GaussianChen.gnorm z = n := by
      have h2 := GaussianChen.gnorm_coe_int z
      omega
    rw [hzn] at h1
    exact Nat.eq_div_of_mul_eq_right hs_pos.ne' h1.symm
  have hz'_odd : Odd z'.norm := by
    have hn_eq : z.norm = γ.norm * z'.norm := by rw [hz', Zsqrtd.norm_mul]
    rw [hn_eq] at hz_odd
    exact (Int.odd_mul.mp hz_odd).2
  have hprim_of_dvd : ∀ {a : GaussianInt}, a ∣ z → IsPrimitive a := by
    intro a ha
    unfold IsPrimitive
    by_contra hne1
    have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at ha; exact hz_ne ha
    have hg0 : Int.gcd a.re a.im ≠ 0 := by
      intro h0
      have hr0 : a.re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h0)
      have hi0 : a.im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h0)
      exact ha0 (by ext <;> assumption)
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hre : (p : ℤ) ∣ a.re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_left _ _)))
    have him : (p : ℤ) ∣ a.im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_right _ _)))
    rcases ha with ⟨w, hw⟩
    have hzre : (p : ℤ) ∣ z.re := by rw [hw, gmul_re]; exact dvd_sub (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _)
    have hzim : (p : ℤ) ∣ z.im := by rw [hw, gmul_im]; exact dvd_add (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _)
    have hpg : p ∣ Int.gcd z.re z.im :=
      Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hzre))
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hzim))
    rw [hz_prim] at hpg; exact hpp.not_dvd_one hpg
  refine ⟨(γ, z'), ⟨hγ_prim, hprim_of_dvd ⟨z', hz'⟩, hγ_odd,
      hγ_norm_eq ▸ smoothPartNat_primeFactors_subset Q n hQ_ne,
      hprim_of_dvd ⟨γ, by rw [mul_comm, ← hz']⟩, hz'_odd,
      isCoprime_natCast_of_coprime_gnorm (hz'_gnorm ▸ hm_cop), hz'.symm⟩, ?_⟩
  -- Uniqueness!
  rintro ⟨γ₁, z₁'⟩ ⟨h1_prim, _, h1_odd, h1_pf, _, _, h1_cop, hmul1⟩
  have h1_gn_pos : 0 < GaussianChen.gnorm γ₁ := (GaussianChen.gnorm_pos_iff γ₁).mpr
    (fun h0 => by rw [h0, zero_mul] at hmul1; exact hz_ne hmul1.symm)
  have hz1_gn_pos : 0 < GaussianChen.gnorm z₁' := (GaussianChen.gnorm_pos_iff z₁').mpr
    (fun h0 => by rw [h0, mul_zero] at hmul1; exact hz_ne hmul1.symm)
  have h1_norm_eq : GaussianChen.gnorm γ₁ = γ₁.norm.toNat := by
    have h := GaussianChen.gnorm_coe_int γ₁; have := gnorm_nonneg γ₁; omega
  have h1_prod : GaussianChen.gnorm γ₁ * GaussianChen.gnorm z₁' = n := by
    have h := congrArg GaussianChen.gnorm hmul1
    rw [GaussianChen.gnorm_mul] at h
    have hzn : GaussianChen.gnorm z = n := by have := GaussianChen.gnorm_coe_int z; omega
    exact h.trans hzn
  have h1_s : GaussianChen.gnorm γ₁ = s := by
    have hsm := smoothPartNat_mul_of_coprime hQ_ne h1_gn_pos hz1_gn_pos (h1_norm_eq ▸ h1_pf)
      (coprime_gnorm_of_isCoprime_natCast h1_cop)
    rw [h1_prod] at hsm; exact hsm.symm
  -- Since `γ₁ ∣ z = γ * z'` and `gcd(gnorm γ₁, gnorm z') = gcd(s, n/s) = 1`, `IsCoprime γ₁ z'` so `γ₁ ∣ γ`!
  have hcop_γ1_z' : IsCoprime γ₁ z' := by
    have hcop_n : Nat.Coprime (GaussianChen.gnorm γ₁) (GaussianChen.gnorm z') := by
      rw [h1_s, hz'_gnorm]
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hps : p ∣ s := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hpm : p ∣ n / s := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpQ : p ∣ Q := Nat.dvd_of_mem_primeFactors
        (smoothPartNat_primeFactors_subset Q n hQ_ne (Nat.mem_primeFactors.mpr ⟨hpp, hps, hs_pos.ne'⟩))
      exact hpp.not_dvd_one (hm_cop ▸ Nat.dvd_gcd hpm hpQ)
    have hcop_z' : IsCoprime γ₁ ((GaussianChen.gnorm z' : ℕ) : GaussianInt) :=
      isCoprime_natCast_of_coprime_gnorm hcop_n
    have hzs' : z' * star z' = ((GaussianChen.gnorm z' : ℕ) : GaussianInt) := by
      ext <;> simp [GaussianChen.gnorm_eq_int, Zsqrtd.star_mk] <;> ring
    rw [← hzs'] at hcop_z'
    exact hcop_z'.of_mul_right_left
  have hγ1_dvd_γ : γ₁ ∣ γ := hcop_γ1_z'.dvd_of_dvd_mul_right ⟨z₁', by rw [hmul1, hz']⟩
  have hγ1_assoc_γ : Associated γ₁ γ := by
    rcases hγ1_dvd_γ with ⟨u, hu⟩
    have hun : GaussianChen.gnorm u = 1 := by
      have h1 := congrArg GaussianChen.gnorm hu
      rw [GaussianChen.gnorm_mul, hγ_gnorm, h1_s] at h1
      have h2 : s * 1 = s * GaussianChen.gnorm u := by linarith
      exact (Nat.mul_left_cancel hs_pos h2).symm
    obtain ⟨uu, huu⟩ := (GaussianChen.isUnit_iff_gnorm_eq_one u).mpr hun
    exact ⟨uu, by rw [huu, hu]⟩
  have hγ1_eq : γ₁ = γ := by
    obtain ⟨w, ⟨_, _⟩, huniq⟩ := exists_unique_primary_associate hγ_odd
    have h1 := huniq γ₁ ⟨hγ1_assoc_γ.symm, h1_prim⟩
    have h2 := huniq γ ⟨Associated.refl γ, hγ_prim⟩
    exact h1.trans h2.symm
  have hγ_ne : γ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hz'; exact hz_ne hz'
  have hz1'_eq : z₁' = z' := mul_left_cancel₀ hγ_ne (by rw [← hγ1_eq, hmul1, hz', hγ1_eq])
  exact Prod.ext hγ1_eq hz1'_eq

/-- Product of two primitive Gaussian integers with coprime norms is primitive. -/
private lemma isPrimitive_mul_of_coprime_gnorm {γ z' : GaussianInt}
    (hγ_prim : IsPrimitive γ) (hγ_odd : Odd γ.norm)
    (hz'_prim : IsPrimitive z') (hz'_odd : Odd z'.norm)
    (hcop_norm : Nat.Coprime (GaussianChen.gnorm γ) (GaussianChen.gnorm z')) :
    IsPrimitive (γ * z') := by
  unfold IsPrimitive
  by_contra hne1
  have hmul_ne : γ * z' ≠ 0 := mul_ne_zero (fun h0 => by rw [h0] at hγ_odd; simp [Zsqrtd.norm] at hγ_odd)
    (fun h0 => by rw [h0] at hz'_odd; simp [Zsqrtd.norm] at hz'_odd)
  have hg0 : Int.gcd (γ * z').re (γ * z').im ≠ 0 := by
    intro h0
    have hr0 : (γ * z').re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h0)
    have hi0 : (γ * z').im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h0)
    exact hmul_ne (by ext <;> assumption)
  obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne1
  have hp_re : (p : ℤ) ∣ (γ * z').re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_left _ _)))
  have hp_im : (p : ℤ) ∣ (γ * z').im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpd (Nat.gcd_dvd_right _ _)))
  have hp_dvd_prod : (p : GaussianInt) ∣ γ * z' := by
    rcases hp_re with ⟨a, ha⟩; rcases hp_im with ⟨b, hb⟩
    refine ⟨⟨a, b⟩, ?_⟩; ext <;> simp [ha, hb]
  have hp2_gn : p ^ 2 ∣ GaussianChen.gnorm γ * GaussianChen.gnorm z' := by
    have h1 := GaussianChen.gnorm_dvd_of_dvd hp_dvd_prod
    rwa [GaussianChen.gnorm_natCast, GaussianChen.gnorm_mul] at h1
  have hp_or : p ∣ GaussianChen.gnorm γ ∨ p ∣ GaussianChen.gnorm z' :=
    hpp.dvd_mul.mp (dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hp2_gn)
  rcases hp_or with hpγ | hpz
  · have hndz : ¬ p ∣ GaussianChen.gnorm z' := fun h =>
      hpp.not_dvd_one (hcop_norm ▸ Nat.dvd_gcd hpγ h)
    have hcop_pz' : IsCoprime (p : GaussianInt) z' :=
      (isCoprime_natCast_of_coprime_gnorm (hpp.coprime_iff_not_dvd.mpr hndz).symm).symm
    have hp_dvd_γ : (p : GaussianInt) ∣ γ := hcop_pz'.dvd_of_dvd_mul_right hp_dvd_prod
    rcases hp_dvd_γ with ⟨w, hw⟩
    have hre : (p : ℤ) ∣ γ.re := ⟨w.re, by have := congrArg Zsqrtd.re hw; simpa using this⟩
    have him : (p : ℤ) ∣ γ.im := ⟨w.im, by have := congrArg Zsqrtd.im hw; simpa using this⟩
    have hg : p ∣ Int.gcd γ.re γ.im :=
      Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hre))
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr him))
    rw [hγ_prim] at hg; exact hpp.not_dvd_one hg
  · have hndγ : ¬ p ∣ GaussianChen.gnorm γ := fun h =>
      hpp.not_dvd_one (hcop_norm ▸ Nat.dvd_gcd h hpz)
    have hcop_pγ : IsCoprime (p : GaussianInt) γ :=
      (isCoprime_natCast_of_coprime_gnorm (hpp.coprime_iff_not_dvd.mpr hndγ).symm).symm
    have hp_dvd_z' : (p : GaussianInt) ∣ z' := hcop_pγ.dvd_of_dvd_mul_left hp_dvd_prod
    rcases hp_dvd_z' with ⟨w, hw⟩
    have hre : (p : ℤ) ∣ z'.re := ⟨w.re, by have := congrArg Zsqrtd.re hw; simpa using this⟩
    have him : (p : ℤ) ∣ z'.im := ⟨w.im, by have := congrArg Zsqrtd.im hw; simpa using this⟩
    have hg : p ∣ Int.gcd z'.re z'.im :=
      Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hre))
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr him))
    rw [hz'_prim] at hg; exact hpp.not_dvd_one hg

/-- Exact sum factorization over `γ ∈ smoothPrimary Q S` and coprime `z'` modulo `8 * 4^k * Q`. -/
theorem sum_gBoxAll_small_smooth_eq {Q D₀ D₁ S k : ℕ} (hQ : 1 ≤ Q) (hQ_odd : Odd Q)
    (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hS : 1 ≤ S) (F : GaussianInt → ℂ) :
    ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => smoothPartNat Q z.norm.toNat ≤ S), F z =
    ∑ γ ∈ smoothPrimary Q S,
      ∑ z' ∈ (gBoxAll ((D₀ + γ.norm.toNat - 1) / γ.norm.toNat) (D₁ / γ.norm.toNat)).filter
        (fun z' => IsCoprime z' ((8 * 4 ^ k * Q : ℕ) : GaussianInt)), F (γ * z') := by
  have hQ_ne : Q ≠ 0 := by omega
  have hrhs : (∑ γ ∈ smoothPrimary Q S,
      ∑ z' ∈ (gBoxAll ((D₀ + γ.norm.toNat - 1) / γ.norm.toNat) (D₁ / γ.norm.toNat)).filter
        (fun z' => IsCoprime z' ((8 * 4 ^ k * Q : ℕ) : GaussianInt)), F (γ * z')) =
      ∑ p ∈ (smoothPrimary Q S).sigma (fun γ =>
        (gBoxAll ((D₀ + γ.norm.toNat - 1) / γ.norm.toNat) (D₁ / γ.norm.toNat)).filter
          (fun z' => IsCoprime z' ((8 * 4 ^ k * Q : ℕ) : GaussianInt))), F (p.1 * p.2) :=
    Finset.sum_sigma' (smoothPrimary Q S) _ (fun γ z' => F (γ * z'))
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨γ, z'⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hγ, hz'⟩
    dsimp only at hγ hz'
    rcases mem_smoothPrimary_iff.mp hγ with ⟨_, hγ_prim, hγ_odd, hγ_pf, hγ_ge1, hγ_leS⟩
    rcases Finset.mem_filter.mp hz' with ⟨hz'B, hz'_cop⟩
    rcases mem_gBoxAll_iff.mp hz'B with ⟨hz'_prim, hz'_odd, hz'_lo, hz'_hi⟩
    have hcop_Q : IsCoprime z' (Q : GaussianInt) := by
      have hcopN := coprime_gnorm_of_isCoprime_natCast hz'_cop
      exact isCoprime_natCast_of_coprime_gnorm (Nat.Coprime.coprime_dvd_right (dvd_mul_left Q (8 * 4 ^ k)) hcopN)
    have hcop_norm : Nat.Coprime (GaussianChen.gnorm γ) (GaussianChen.gnorm z') := by
      have hcop_z'Q : Nat.Coprime (GaussianChen.gnorm z') Q := coprime_gnorm_of_isCoprime_natCast hcop_Q
      have hγ_gn_eq : GaussianChen.gnorm γ = γ.norm.toNat := by
        have := GaussianChen.gnorm_coe_int γ; have := gnorm_nonneg γ; omega
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpγ : p ∣ γ.norm.toNat := hγ_gn_eq ▸ dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hpz : p ∣ GaussianChen.gnorm z' := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpQ : p ∣ Q := Nat.dvd_of_mem_primeFactors (hγ_pf (Nat.mem_primeFactors.mpr ⟨hpp, hpγ, by omega⟩))
      exact hpp.not_dvd_one (hcop_z'Q ▸ Nat.dvd_gcd hpz hpQ)
    have hmul_prim : IsPrimitive (γ * z') :=
      isPrimitive_mul_of_coprime_gnorm hγ_prim hγ_odd hz'_prim hz'_odd hcop_norm
    have hmul_odd : Odd (γ * z').norm := by rw [Zsqrtd.norm_mul]; exact hγ_odd.mul hz'_odd
    have hγ_nn : 0 ≤ γ.norm := gnorm_nonneg γ
    have hz'_nn : 0 ≤ z'.norm := gnorm_nonneg z'
    have hmul_norm_toNat : (γ * z').norm.toNat = γ.norm.toNat * z'.norm.toNat := by
      rw [Zsqrtd.norm_mul]; exact Int.toNat_mul hγ_nn hz'_nn
    have hz'_toNat : (z'.norm.toNat : ℤ) = z'.norm := Int.toNat_of_nonneg hz'_nn
    have hmul_toNat_eq : ((γ * z').norm.toNat : ℤ) = (γ * z').norm := Int.toNat_of_nonneg (gnorm_nonneg _)
    have hlo_mul : (D₀ : ℤ) ≤ (γ * z').norm := by
      have hz'_loN : (D₀ + γ.norm.toNat - 1) / γ.norm.toNat ≤ z'.norm.toNat := by omega
      have hceil : D₀ ≤ γ.norm.toNat * ((D₀ + γ.norm.toNat - 1) / γ.norm.toNat) := by
        have h1 := Nat.div_add_mod (D₀ + γ.norm.toNat - 1) γ.norm.toNat
        have h2 := Nat.mod_lt (D₀ + γ.norm.toNat - 1) (by omega : 0 < γ.norm.toNat)
        omega
      have h3 : D₀ ≤ γ.norm.toNat * z'.norm.toNat := hceil.trans (Nat.mul_le_mul_left _ hz'_loN)
      rw [← hmul_norm_toNat] at h3
      omega
    have hhi_mul : (γ * z').norm ≤ (D₁ : ℤ) := by
      have hz'_hiN : z'.norm.toNat ≤ D₁ / γ.norm.toNat := by omega
      have h3 : γ.norm.toNat * z'.norm.toNat ≤ D₁ :=
        (Nat.mul_le_mul_left _ hz'_hiN).trans (Nat.mul_div_le D₁ γ.norm.toNat)
      rw [← hmul_norm_toNat] at h3
      omega
    have hsm_eq : smoothPartNat Q (γ * z').norm.toNat = γ.norm.toNat := by
      rw [hmul_norm_toNat]
      have hz'_pos : 0 < z'.norm.toNat := by
        have hne : z' ≠ 0 := fun h0 => by rw [h0] at hz'_odd; simp [Zsqrtd.norm] at hz'_odd
        have h1 := (GaussianChen.gnorm_pos_iff z').mpr hne
        have h2 := GaussianChen.gnorm_coe_int z'
        omega
      have hz'_copN : Nat.Coprime z'.norm.toNat Q := by
        have h1 := coprime_gnorm_of_isCoprime_natCast hcop_Q
        have h2 := GaussianChen.gnorm_coe_int z'
        have h3 : GaussianChen.gnorm z' = z'.norm.toNat := by omega
        rwa [← h3]
      exact smoothPartNat_mul_of_coprime hQ_ne (by omega) hz'_pos hγ_pf hz'_copN
    exact Finset.mem_filter.mpr ⟨mem_gBoxAll_iff.mpr ⟨hmul_prim, hmul_odd, hlo_mul, hhi_mul⟩, hsm_eq ▸ hγ_leS⟩
  · rintro ⟨γ₁, z₁'⟩ hp₁ ⟨γ₂, z₂'⟩ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨hγ₁, hz₁'⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hγ₂, hz₂'⟩
    rcases mem_smoothPrimary_iff.mp hγ₁ with ⟨h1_pr, h1_prim, h1_odd, h1_pf, h1_ge1, _⟩
    rcases mem_smoothPrimary_iff.mp hγ₂ with ⟨h2_pr, h2_prim, h2_odd, h2_pf, _, _⟩
    rcases Finset.mem_filter.mp hz₁' with ⟨hz1B, hz1_cop⟩
    rcases Finset.mem_filter.mp hz₂' with ⟨hz2B, hz2_cop⟩
    rcases mem_gBoxAll_iff.mp hz1B with ⟨hz1_prim, hz1_odd, _, _⟩
    rcases mem_gBoxAll_iff.mp hz2B with ⟨hz2_prim, hz2_odd, _, _⟩
    have hcop1Q : IsCoprime z₁' (Q : GaussianInt) :=
      isCoprime_natCast_of_coprime_gnorm
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left Q (8 * 4 ^ k)) (coprime_gnorm_of_isCoprime_natCast hz1_cop))
    have hcop2Q : IsCoprime z₂' (Q : GaussianInt) :=
      isCoprime_natCast_of_coprime_gnorm
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left Q (8 * 4 ^ k)) (coprime_gnorm_of_isCoprime_natCast hz2_cop))
    have hcop_norm1 : Nat.Coprime (GaussianChen.gnorm γ₁) (GaussianChen.gnorm z₁') := by
      have hcop_z'Q : Nat.Coprime (GaussianChen.gnorm z₁') Q := coprime_gnorm_of_isCoprime_natCast hcop1Q
      have hγ_gn_eq : GaussianChen.gnorm γ₁ = γ₁.norm.toNat := by
        have := GaussianChen.gnorm_coe_int γ₁; have := gnorm_nonneg γ₁; omega
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpγ : p ∣ γ₁.norm.toNat := hγ_gn_eq ▸ dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hpz : p ∣ GaussianChen.gnorm z₁' := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpQ : p ∣ Q := Nat.dvd_of_mem_primeFactors (h1_pf (Nat.mem_primeFactors.mpr ⟨hpp, hpγ, by omega⟩))
      exact hpp.not_dvd_one (hcop_z'Q ▸ Nat.dvd_gcd hpz hpQ)
    have hmul_prim : IsPrimitive (γ₁ * z₁') :=
      isPrimitive_mul_of_coprime_gnorm h1_prim h1_odd hz1_prim hz1_odd hcop_norm1
    have hmul_odd : Odd (γ₁ * z₁').norm := by rw [Zsqrtd.norm_mul]; exact h1_odd.mul hz1_odd
    obtain ⟨w, _, huniq⟩ := exists_unique_smooth_factor hQ hQ_odd hmul_prim hmul_odd
    have h1 := huniq (γ₁, z₁') ⟨h1_pr, h1_prim, h1_odd, h1_pf, hz1_prim, hz1_odd, hcop1Q, rfl⟩
    have h2 := huniq (γ₂, z₂') ⟨h2_pr, h2_prim, h2_odd, h2_pf, hz2_prim, hz2_odd, hcop2Q, heq.symm⟩
    have hpair := h1.trans h2.symm
    exact Sigma.ext (congrArg Prod.fst hpair) (heq_of_eq (congrArg Prod.snd hpair))
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzB, hsm_le⟩
    rcases mem_gBoxAll_iff.mp hzB with ⟨hz_prim, hz_odd, hlo, hhi⟩
    obtain ⟨⟨γ, z'⟩, ⟨hγ_pr, hγ_prim, hγ_odd, hγ_pf, hz'_prim, hz'_odd, hz'_copQ, hmul⟩, _⟩ :=
      exists_unique_smooth_factor hQ hQ_odd hz_prim hz_odd
    have hγ_nn : 0 ≤ γ.norm := gnorm_nonneg γ
    have hz'_nn : 0 ≤ z'.norm := gnorm_nonneg z'
    have hmul_toNat : z.norm.toNat = γ.norm.toNat * z'.norm.toNat := by
      rw [← hmul, Zsqrtd.norm_mul]; exact Int.toNat_mul hγ_nn hz'_nn
    have hγ_pos : 0 < γ.norm.toNat := by
      have hne : γ ≠ 0 := fun h0 => by rw [h0] at hγ_odd; simp [Zsqrtd.norm] at hγ_odd
      have h1 := (GaussianChen.gnorm_pos_iff γ).mpr hne
      have h2 := GaussianChen.gnorm_coe_int γ; omega
    have hz'_pos : 0 < z'.norm.toNat := by
      have hne : z' ≠ 0 := fun h0 => by rw [h0] at hz'_odd; simp [Zsqrtd.norm] at hz'_odd
      have h1 := (GaussianChen.gnorm_pos_iff z').mpr hne
      have h2 := GaussianChen.gnorm_coe_int z'; omega
    have hγ_eq_sm : γ.norm.toNat = smoothPartNat Q z.norm.toNat := by
      rw [hmul_toNat]
      have hz'_copN : Nat.Coprime z'.norm.toNat Q := by
        have h1 := coprime_gnorm_of_isCoprime_natCast hz'_copQ
        have h2 := GaussianChen.gnorm_coe_int z'
        have h3 : GaussianChen.gnorm z' = z'.norm.toNat := by omega
        rwa [← h3]
      exact (smoothPartNat_mul_of_coprime hQ_ne hγ_pos hz'_pos hγ_pf hz'_copN).symm
    have hγ_mem : γ ∈ smoothPrimary Q S :=
      mem_smoothPrimary_iff.mpr ⟨hγ_pr, hγ_prim, hγ_odd, hγ_pf, hγ_pos, hγ_eq_sm ▸ hsm_le⟩
    have hz'_lo : (((D₀ + γ.norm.toNat - 1) / γ.norm.toNat : ℕ) : ℤ) ≤ z'.norm := by
      have h1 : D₀ ≤ γ.norm.toNat * z'.norm.toNat := by
        have hz_toNat : (z.norm.toNat : ℤ) = z.norm := Int.toNat_of_nonneg (gnorm_nonneg z)
        rw [← hmul_toNat]; omega
      have h2 : (D₀ + γ.norm.toNat - 1) / γ.norm.toNat ≤ z'.norm.toNat := by
        rw [Nat.div_le_iff_le_mul_add_pred hγ_pos]; omega
      have hz'_toNat : (z'.norm.toNat : ℤ) = z'.norm := Int.toNat_of_nonneg hz'_nn
      omega
    have hz'_hi : z'.norm ≤ ((D₁ / γ.norm.toNat : ℕ) : ℤ) := by
      have h1 : γ.norm.toNat * z'.norm.toNat ≤ D₁ := by
        have hz_toNat : (z.norm.toNat : ℤ) = z.norm := Int.toNat_of_nonneg (gnorm_nonneg z)
        rw [← hmul_toNat]; omega
      have h2 : z'.norm.toNat ≤ D₁ / γ.norm.toNat := (Nat.le_div_iff_mul_le hγ_pos).mpr (by rw [mul_comm]; exact h1)
      have hz'_toNat : (z'.norm.toNat : ℤ) = z'.norm := Int.toNat_of_nonneg hz'_nn
      omega
    have hz'_cop_all : IsCoprime z' ((8 * 4 ^ k * Q : ℕ) : GaussianInt) := by
      have hcopQ := coprime_gnorm_of_isCoprime_natCast hz'_copQ
      have hodd_gn : Odd (GaussianChen.gnorm z') := by
        rcases hz'_odd with ⟨t, ht⟩
        have h2 : (GaussianChen.gnorm z' : ℤ) = z'.norm := by
          have := GaussianChen.gnorm_coe_int z'
          simpa [Zsqrtd.norm, sq] using this
        have ht_nn : 0 ≤ t := by linarith
        have ht_eq : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht_nn
        have hgn_eq : (GaussianChen.gnorm z' : ℤ) = 2 * (t.toNat : ℤ) + 1 := by rw [h2, ht, ht_eq]
        exact ⟨t.toNat, by exact_mod_cast hgn_eq⟩
      have hcop2 : Nat.Coprime (GaussianChen.gnorm z') (8 * 4 ^ k) := by
        have hpow2 : 8 * 4 ^ k = 2 ^ (2 * k + 3) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]; congr 1; omega
        rw [hpow2]
        refine Nat.Coprime.pow_right _ ?_
        have h2nd : ¬ 2 ∣ GaussianChen.gnorm z' := by rcases hodd_gn with ⟨m, hm⟩; omega
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).symm
      exact isCoprime_natCast_of_coprime_gnorm (hcop2.mul_right hcopQ)
    refine ⟨⟨γ, z'⟩, Finset.mem_sigma.mpr ⟨hγ_mem, Finset.mem_filter.mpr
      ⟨mem_gBoxAll_iff.mpr ⟨hz'_prim, hz'_odd, hz'_lo, hz'_hi⟩, hz'_cop_all⟩⟩, hmul⟩

/-! ### Section 3: Master Modular Zero-Mean Theorem on `gBoxAll` -/

/-- **Master Modular Zero-Mean Cancellation Bound on `gBoxAll`**:
If `F z = f (gModMk (8 * 4^k * Q_odd) z)` is bounded by `M_f`, and whenever `m = 0` its
unit-group average over `r ∈ U_q` of `f (gModMk q γ * r)` vanishes for every
`γ ∈ smoothPrimary Q_odd S`, then the `gBoxAll D₀ D₁` sum saves an arbitrary power `(log x)^{-B₀}`! -/
theorem norm_sum_gBoxAll_mod_zero_mean_le
    (A_Q A_K B₀ : ℝ) (hAQ : 0 < A_Q) (hAK : 0 < A_K) (hB₀ : 0 < B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D₁ k Q_odd : ℕ) (α : ℕ → ℝ),
        2 ≤ D₀ → D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → x ^ ((1 : ℝ) / 5) ≤ (D₀ : ℝ) → (D₁ : ℝ) ≤ x →
        k ≤ twoAdicCutoffK x →
        1 ≤ Q_odd → Odd Q_odd → (Q_odd : ℝ) ≤ (Real.log x) ^ A_Q →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
        ∀ [Fintype (GaussianChen.GMod ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt))]
          (f : GaussianChen.GMod ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) → ℂ) (M_f : ℝ),
          0 ≤ M_f → (∀ r, ‖f r‖ ≤ M_f) →
          ∀ (m : ℤ), |(m : ℝ)| ≤ (Real.log x) ^ A_K →
            ((∀ γ ∈ smoothPrimary Q_odd ⌊(Real.log x) ^ (4 * A_Q + 2 * B₀ + 20)⌋₊,
              (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt))).filter IsUnit,
                f (GaussianChen.gModMk ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) γ * r)) = 0) ∨ m ≠ 0) →
            ‖∑ z ∈ gBoxAll D₀ D₁,
                (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                  f (GaussianChen.gModMk ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt) z) * gAngCharM m z‖ ≤
              C * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by
  set A_S : ℝ := 4 * A_Q + 2 * B₀ + 20
  set A_in : ℝ := max (2 * A_Q + 110) A_K
  set B_in : ℝ := B₀ + A_S + 2 * A_Q + 110
  obtain ⟨C₁, hC₁, hmod⟩ := norm_sum_gBoxAll_mod_mul_grossenM_le A_in B_in (by positivity) (by positivity)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      (100 : ℝ) ≤ Real.log x ∧
      (Real.log x) ^ A_S + 1 ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) ∧
      4 * ((Real.log x) ^ A_S + 1) ≤ x ^ ((1 : ℝ) / 5) ∧
      (32 : ℝ) ^ 2 * (Real.log x) ^ (96 + 2 * A_Q) ≤ (Real.log x) ^ A_in ∧
      (Real.log x) ^ (10 : ℝ) ≥ 64 * (Real.log x + 1) ^ 2 ∧
      9 * C₁ * (32 : ℝ) ^ 2 ≤ (Real.log x) ^ (10 : ℝ) := by
    have hlog := Real.tendsto_log_atTop
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x := Filter.eventually_ge_atTop 16
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, (100 : ℝ) ≤ Real.log x :=
      hlog.eventually (Filter.eventually_ge_atTop 100)
    have h3 : ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x) ^ A_S + 1 ≤ Real.exp ((Real.log x) ^ ((2 : ℝ) / 3)) := by
      have ho := isLittleO_rpow_exp_atTop (3 * A_S / 2)
      have ht : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ ((2 : ℝ) / 3)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hlog
      filter_upwards [hlog.eventually (Filter.eventually_ge_atTop 2),
          ht.eventually (ho.bound (show (0 : ℝ) < 1 / 2 by norm_num))] with x hl hbd
      have hl_pos : 0 < Real.log x := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hl_pos.le _) _),
          Real.norm_of_nonneg (Real.exp_pos _).le] at hbd
      rw [← Real.rpow_mul hl_pos.le] at hbd
      have hexp : (2 : ℝ) / 3 * (3 * A_S / 2) = A_S := by ring
      rw [hexp] at hbd
      have h1le : (1 : ℝ) ≤ (Real.log x) ^ A_S := Real.one_le_rpow (by linarith) (by positivity)
      linarith
    have h4 : ∀ᶠ x : ℝ in Filter.atTop,
        4 * ((Real.log x) ^ A_S + 1) ≤ x ^ ((1 : ℝ) / 5) := by
      have ho := isLittleO_log_rpow_rpow_atTop A_S (show (0 : ℝ) < 1 / 5 by norm_num)
      filter_upwards [Filter.eventually_ge_atTop 16, hlog.eventually (Filter.eventually_ge_atTop 2),
          ho.bound (show (0 : ℝ) < 1 / 8 by norm_num)] with x hx16 hl hbd
      have hl_pos : 0 < Real.log x := by linarith
      have hx_pos : 0 < x := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hl_pos.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hbd
      have h1le : (1 : ℝ) ≤ (Real.log x) ^ A_S := Real.one_le_rpow (by linarith) (by positivity)
      linarith
    have h5 : ∀ᶠ x : ℝ in Filter.atTop,
        (32 : ℝ) ^ 2 * (Real.log x) ^ (96 + 2 * A_Q) ≤ (Real.log x) ^ A_in := by
      filter_upwards [hlog.eventually (Filter.eventually_ge_atTop 100)] with x hl
      have hl_pos : 0 < Real.log x := by linarith
      have h1024 : (32 : ℝ) ^ 2 ≤ (Real.log x) ^ (2 : ℝ) := by
        have : (100 : ℝ) ^ (2 : ℝ) ≤ (Real.log x) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hl (by norm_num)
        norm_num at this ⊢; linarith
      calc (32 : ℝ) ^ 2 * (Real.log x) ^ (96 + 2 * A_Q)
          ≤ (Real.log x) ^ (2 : ℝ) * (Real.log x) ^ (96 + 2 * A_Q) :=
            mul_le_mul_of_nonneg_right h1024 (Real.rpow_nonneg hl_pos.le _)
        _ = (Real.log x) ^ (98 + 2 * A_Q) := by rw [← Real.rpow_add hl_pos]; congr 1; ring
        _ ≤ (Real.log x) ^ A_in := Real.rpow_le_rpow_of_exponent_le (by linarith)
            (le_trans (by linarith) (le_max_left _ _))
    have h6 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ (10 : ℝ) ≥ 64 * (Real.log x + 1) ^ 2 := by
      filter_upwards [hlog.eventually (Filter.eventually_ge_atTop 100)] with x hl
      have h1 : (Real.log x) ^ (4 : ℝ) ≤ (Real.log x) ^ (10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : (Real.log x) ^ (4 : ℝ) = (Real.log x) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h3 : 64 * (Real.log x + 1) ^ 2 ≤ (Real.log x) ^ 4 := by
        have h256 : (256 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
        have hL2 : 256 * (Real.log x) ^ 2 ≤ (Real.log x) ^ 4 := by
          have := mul_le_mul_of_nonneg_right h256 (sq_nonneg (Real.log x))
          linarith [show (Real.log x) ^ 2 * (Real.log x) ^ 2 = (Real.log x) ^ 4 by ring]
        have h1L : (Real.log x + 1) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by nlinarith
        linarith
      rw [← h2] at h3
      exact h3.trans h1
    have h7 : ∀ᶠ x : ℝ in Filter.atTop, 9 * C₁ * (32 : ℝ) ^ 2 ≤ (Real.log x) ^ (10 : ℝ) := by
      have ht : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ (10 : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10)).comp hlog
      exact ht.eventually (Filter.eventually_ge_atTop (9 * C₁ * (32 : ℝ) ^ 2))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨X₀, hX₀⟩ := hev.exists_forall_of_atTop
  set X₁ : ℝ := max 16 X₀
  set C_sm : ℝ := 32 * (Real.log X₁) ^ B₀
  refine ⟨max C_sm 2, by positivity,
    fun x hx16 D₀ D₁ k Q_odd α hD₀ hD₀₁ hD₁₂ hxD₀ hD₁x hk hQ_pos hQ_odd hQ_le hα _ f M_f hMf hf_bd m hm_le hzero => ?_⟩
  let q : GaussianInt := ((8 * 4 ^ k * Q_odd : ℕ) : GaussianInt)
  have hD₁ : 1 ≤ D₁ := le_trans (by omega : 1 ≤ D₀) hD₀₁
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  -- Small `x ≤ X₁`: trivial bound `16 * D₁ * M_f * D₀^(-1/4) ≤ 32 * M_f * D₁^(3/4)`.
  by_cases hsm : x ≤ X₁
  · have htriv : ‖∑ z ∈ gBoxAll D₀ D₁,
        (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          f (GaussianChen.gModMk q z) * gAngCharM m z‖ ≤ 32 * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) := by
      calc ‖∑ z ∈ gBoxAll D₀ D₁, _‖
          ≤ ∑ z ∈ gBoxAll D₀ D₁, ‖(α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              f (GaussianChen.gModMk q z) * gAngCharM m z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gBoxAll D₀ D₁, (2 * M_f * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) := by
            refine Finset.sum_le_sum fun z hz => ?_
            rcases mem_gBoxAll_iff.mp hz with ⟨_, hz_odd, hlo, _⟩
            have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hz_odd; simp [Zsqrtd.norm] at hz_odd
            rw [norm_mul, norm_mul, norm_mul, norm_gAngCharM hz_ne m, mul_one,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_of_nonneg (Real.rpow_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ z.norm)) _)]
            have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
            have hzn_ge : (D₀ : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hlo
            have hrpow : (z.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ 2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
              have h1 : (z.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ (D₀ : ℝ) ^ (-(1 : ℝ) / 4) :=
                Real.rpow_le_rpow_of_nonpos hD0_pos hzn_ge (by norm_num)
              have hD12R : (D₁ : ℝ) / 2 ≤ (D₀ : ℝ) := by
                have hcast : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁₂
                linarith
              have h2 : (D₀ : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((D₁ : ℝ) / 2) ^ (-(1 : ℝ) / 4) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hD12R (by norm_num)
              have h3 : ((D₁ : ℝ) / 2) ^ (-(1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 4) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
                rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num),
                    show (2 : ℝ) ^ (-(1 : ℝ) / 4) = ((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ by
                      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num)],
                    div_inv_eq_mul, mul_comm]
              have h24 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
                calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              calc (z.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := (h1.trans h2).trans_eq h3
                _ ≤ 2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := mul_le_mul_of_nonneg_right h24 (by positivity)
            have ha1 : |α z.norm.toNat| ≤ 1 := hα.bound _
            have hzn_nn : (0 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ z.norm)
            have h12 : |α z.norm.toNat| * (z.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ 2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
              have := mul_le_mul ha1 hrpow (Real.rpow_nonneg hzn_nn _) zero_le_one; rwa [one_mul] at this
            exact (mul_le_mul h12 (hf_bd _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
        _ = ((gBoxAll D₀ D₁).card : ℝ) * (2 * M_f * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (D₁ : ℝ)) * (2 * M_f * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_gBoxAll_le (D₀ := D₀) hD₁) (by positivity)
        _ = 32 * M_f * ((D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
        _ = 32 * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) := by
            have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
            have hD34 : (D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) = (D₁ : ℝ) ^ ((3 : ℝ) / 4) := by
              calc (D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)
                  = (D₁ : ℝ) ^ (1 : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by rw [Real.rpow_one]
                _ = (D₁ : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 4)) := (Real.rpow_add hD1_pos _ _).symm
                _ = (D₁ : ℝ) ^ ((3 : ℝ) / 4) := by congr 1; norm_num
            rw [hD34]
    have hlog_le : (Real.log x) ^ B₀ ≤ (Real.log X₁) ^ B₀ :=
      Real.rpow_le_rpow hlog_pos.le (Real.log_le_log (by linarith) hsm) hB₀.le
    calc ‖∑ z ∈ gBoxAll D₀ D₁, _‖
        ≤ 32 * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) := htriv
      _ = (32 * (Real.log x) ^ B₀) * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by
          field_simp [(Real.rpow_pos_of_pos hlog_pos B₀).ne']
      _ ≤ C_sm * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by dsimp only [C_sm]; gcongr
      _ ≤ max C_sm 2 * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by gcongr; exact le_max_left _ _
  -- Large `x > X₁`: split `gBoxAll` by `smoothPartNat Q_odd z.norm.toNat ≤ S` vs `> S`!
  push Not at hsm
  obtain ⟨_, hlog100, hS_Y, hS_D0, hq_Ain, hlog10_big, h9C1_le⟩ := hX₀ x (le_trans (le_max_right 16 X₀) hsm.le)
  set S : ℕ := ⌊(Real.log x) ^ A_S⌋₊
  have hS_ge1 : 1 ≤ S := Nat.le_floor (Real.one_le_rpow (by linarith) (by positivity))
  have hS_le : (S : ℝ) ≤ (Real.log x) ^ A_S := Nat.floor_le (by positivity)
  have hS_ge_half : (1 / 2 : ℝ) * (Real.log x) ^ A_S ≤ (S : ℝ) := by
    have h1 : (Real.log x) ^ A_S < (S : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (Real.log x) ^ A_S := by
      calc (2 : ℝ) ≤ 100 := by norm_num
        _ = 100 ^ (1 : ℝ) := (Real.rpow_one 100).symm
        _ ≤ (Real.log x) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hlog100 (by norm_num)
        _ ≤ (Real.log x) ^ A_S := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [A_S]; linarith)
    linarith
  have hsplit : ∑ z ∈ gBoxAll D₀ D₁,
        (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          f (GaussianChen.gModMk q z) * gAngCharM m z =
      (∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => smoothPartNat Q_odd z.norm.toNat ≤ S),
        (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          f (GaussianChen.gModMk q z) * gAngCharM m z) +
      (∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => ¬ smoothPartNat Q_odd z.norm.toNat ≤ S),
        (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          f (GaussianChen.gModMk q z) * gAngCharM m z) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  -- Part 1: Large smooth part tail `≤ 1 * M_f * D₁^(3/4) / (log x)^B₀`!
  have htail : ‖∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => ¬ smoothPartNat Q_odd z.norm.toNat ≤ S),
        (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          f (GaussianChen.gModMk q z) * gAngCharM m z‖ ≤
      M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by
    have hfilt : (gBoxAll D₀ D₁).filter (fun z => ¬ smoothPartNat Q_odd z.norm.toNat ≤ S) =
        (gBoxAll D₀ D₁).filter (fun z => S < smoothPartNat Q_odd z.norm.toNat) := by
      congr 1; ext z; simp only [not_le]
    rw [hfilt]
    have hcard := card_gBoxAll_large_smoothPart_le hQ_pos hQ_odd (by omega) hD₀₁ hS_ge1
    have hpt : ∀ z ∈ (gBoxAll D₀ D₁).filter (fun z => S < smoothPartNat Q_odd z.norm.toNat),
        ‖(α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          f (GaussianChen.gModMk q z) * gAngCharM m z‖ ≤ 2 * M_f * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
      intro z hz
      rcases mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1 with ⟨_, hz_odd, hlo, _⟩
      have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hz_odd; simp [Zsqrtd.norm] at hz_odd
      rw [norm_mul, norm_mul, norm_mul, norm_gAngCharM hz_ne m, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.rpow_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ z.norm)) _)]
      have hrpow : (z.norm : ℝ) ^ (-(1 : ℝ) / 4) ≤ 2 * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < D₀)) (by exact_mod_cast hlo : (D₀ : ℝ) ≤ (z.norm : ℝ)) (by norm_num : -(1 : ℝ) / 4 ≤ 0)
        have hD12R : (D₁ : ℝ) / 2 ≤ (D₀ : ℝ) := by
          have hcast : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁₂
          linarith
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hD12R (by norm_num : -(1 : ℝ) / 4 ≤ 0)
        have h3 : ((D₁ : ℝ) / 2) ^ (-(1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 4) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num),
              show (2 : ℝ) ^ (-(1 : ℝ) / 4) = ((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ by
                rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num)],
              div_inv_eq_mul, mul_comm]
        have h24 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one 2)
        exact (h1.trans h2).trans (h3.le.trans (mul_le_mul_of_nonneg_right h24 (by positivity)))
      have hzn_nn : (0 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ z.norm)
      have h12 := mul_le_mul (hα.bound z.norm.toNat) hrpow (Real.rpow_nonneg hzn_nn _) zero_le_one
      rw [one_mul] at h12
      exact (mul_le_mul h12 (hf_bd _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hsqrtS_ge : (1 / 2 : ℝ) * (Real.log x) ^ (2 * A_Q + B₀ + 10) ≤ Real.sqrt (S : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hS_ge_half
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hlog_pos.le] at h1
      have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
        have : (1 / 2 : ℝ) ^ (2 : ℕ) ≤ 1 / 2 := by norm_num
        calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
      have hexp : A_S * ((1 : ℝ) / 2) = 2 * A_Q + B₀ + 10 := by dsimp only [A_S]; ring
      rw [hexp] at h1
      exact (mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hlog_pos.le _)).trans h1
    have hQ2_le : (Q_odd : ℝ) ^ 2 ≤ (Real.log x) ^ (2 * A_Q) := by
      calc (Q_odd : ℝ) ^ 2 ≤ ((Real.log x) ^ A_Q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = (Real.log x) ^ (2 * A_Q) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; congr 1; ring
    have hlogD : (Real.log (D₁ : ℝ) + 1) ^ 2 ≤ (Real.log x + 1) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Real.log_nonneg (by exact_mod_cast hD₁)) zero_le_one)
        (add_le_add (Real.log_le_log (by exact_mod_cast hD₁) hD₁x) le_rfl) 2
    have hfrac : 8 * (Real.log x + 1) ^ 2 * (Real.log x) ^ (2 * A_Q) /
        ((1 / 2 : ℝ) * (Real.log x) ^ (2 * A_Q + B₀ + 10)) ≤ 1 / (Real.log x) ^ B₀ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsplit_p : (Real.log x) ^ (2 * A_Q + B₀ + 10) =
          (Real.log x) ^ (2 * A_Q) * (Real.log x) ^ B₀ * (Real.log x) ^ (10 : ℝ) := by
        rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]
      rw [hsplit_p]
      have h16 : 8 * (Real.log x + 1) ^ 2 ≤ (1 / 2 : ℝ) * (Real.log x) ^ (10 : ℝ) := by linarith
      calc 8 * (Real.log x + 1) ^ 2 * (Real.log x) ^ (2 * A_Q) * (Real.log x) ^ B₀
          = (8 * (Real.log x + 1) ^ 2) * ((Real.log x) ^ (2 * A_Q) * (Real.log x) ^ B₀) := by ring
        _ ≤ ((1 / 2 : ℝ) * (Real.log x) ^ (10 : ℝ)) * ((Real.log x) ^ (2 * A_Q) * (Real.log x) ^ B₀) :=
            mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = 1 * ((1 / 2 : ℝ) * ((Real.log x) ^ (2 * A_Q) * (Real.log x) ^ B₀ * (Real.log x) ^ (10 : ℝ))) := by ring
    calc ‖∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => S < smoothPartNat Q_odd z.norm.toNat), _‖
        ≤ ∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => S < smoothPartNat Q_odd z.norm.toNat),
            (2 * M_f * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) := (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ = (((gBoxAll D₀ D₁).filter (fun z => S < smoothPartNat Q_odd z.norm.toNat)).card : ℝ) *
            (2 * M_f * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 * (Q_odd : ℝ) ^ 2 / Real.sqrt (S : ℝ)) *
            (2 * M_f * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (4 * (D₁ : ℝ) * (Real.log x + 1) ^ 2 * (Real.log x) ^ (2 * A_Q) /
            ((1 / 2 : ℝ) * (Real.log x) ^ (2 * A_Q + B₀ + 10))) *
            (2 * M_f * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) := by gcongr
      _ = (8 * (Real.log x + 1) ^ 2 * (Real.log x) ^ (2 * A_Q) /
            ((1 / 2 : ℝ) * (Real.log x) ^ (2 * A_Q + B₀ + 10))) *
            M_f * ((D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
      _ ≤ (1 / (Real.log x) ^ B₀) * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) := by
            have hD34 : (D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) = (D₁ : ℝ) ^ ((3 : ℝ) / 4) := by
              have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
              calc (D₁ : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4)
                  = (D₁ : ℝ) ^ (1 : ℝ) * (D₁ : ℝ) ^ (-(1 : ℝ) / 4) := by rw [Real.rpow_one]
                _ = (D₁ : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 4)) := (Real.rpow_add hD1_pos _ _).symm
                _ = (D₁ : ℝ) ^ ((3 : ℝ) / 4) := by congr 1; norm_num
            rw [hD34]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac hMf) (by positivity)
      _ = M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by ring
  -- Part 2: Small smooth part `≤ 1 * M_f * D₁^(3/4) / (log x)^B₀` via `sum_gBoxAll_small_smooth_eq` + `hmod`!
  have hmain : ‖∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => smoothPartNat Q_odd z.norm.toNat ≤ S),
        (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          f (GaussianChen.gModMk q z) * gAngCharM m z‖ ≤
      M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by
    rw [sum_gBoxAll_small_smooth_eq hQ_pos hQ_odd (by omega) hD₀₁ hS_ge1]
    have hq_ne : q ≠ 0 := by
      dsimp only [q]
      have hpos : 0 < 8 * 4 ^ k * Q_odd := by positivity
      exact Nat.cast_ne_zero.mpr hpos.ne'
    have h4k_le : (4 ^ k : ℝ) ≤ 4 * (Real.log x) ^ 48 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hll_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
      have hk_le : (k : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 := by
        have hk1 : (k : ℝ) ≤ (twoAdicCutoffK x : ℝ) := by exact_mod_cast hk
        have hceil : (twoAdicCutoffK x : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 := by
          unfold twoAdicCutoffK; exact (Nat.ceil_lt_add_one (by positivity)).le
        linarith
      have h4eq : (4 ^ k : ℝ) = Real.exp ((2 * (k : ℝ)) * Real.log 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← Real.rpow_natCast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        push_cast; congr 1; ring
      have hexp : (2 * (k : ℝ)) * Real.log 2 ≤ 48 * Real.log (Real.log x) + 2 * Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_right hk_le hlog2.le
        have h2 : (24 * Real.log (Real.log x) / Real.log 2 + 1) * Real.log 2 =
            24 * Real.log (Real.log x) + Real.log 2 := by field_simp [hlog2.ne']
        linarith
      calc (4 ^ k : ℝ) = Real.exp ((2 * (k : ℝ)) * Real.log 2) := h4eq
        _ ≤ Real.exp (48 * Real.log (Real.log x) + 2 * Real.log 2) := Real.exp_le_exp.mpr hexp
        _ = Real.exp (48 * Real.log (Real.log x)) * Real.exp (2 * Real.log 2) := Real.exp_add _ _
        _ = (Real.log x) ^ 48 * 4 := by
            have h1 : Real.exp (48 * Real.log (Real.log x)) = (Real.log x) ^ 48 := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlog_pos, mul_comm]; push_cast; rfl
            have h2 : Real.exp (2 * Real.log 2) = 4 := by
              rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num,
                  Real.exp_log (by norm_num)]; norm_num
            rw [h1, h2]
        _ = 4 * (Real.log x) ^ 48 := by ring
    have hgnq_le_raw : (GaussianChen.gnorm q : ℝ) ≤ (32 : ℝ) ^ 2 * (Real.log x) ^ (96 + 2 * A_Q) := by
      have hgnq : GaussianChen.gnorm q = (8 * 4 ^ k * Q_odd) ^ 2 := by
        dsimp only [q]; exact GaussianChen.gnorm_natCast _
      rw [hgnq, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      have hbase : (8 : ℝ) * (4 : ℝ) ^ k * (Q_odd : ℝ) ≤ 32 * (Real.log x) ^ (48 + A_Q) := by
        calc (8 : ℝ) * (4 : ℝ) ^ k * (Q_odd : ℝ)
            ≤ 8 * (4 * (Real.log x) ^ 48) * (Real.log x) ^ A_Q := by gcongr
          _ = 32 * ((Real.log x) ^ (48 : ℝ) * (Real.log x) ^ A_Q) := by
              rw [show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ = 32 * (Real.log x) ^ (48 + A_Q) := by rw [← Real.rpow_add hlog_pos]
      calc ((8 : ℝ) * (4 : ℝ) ^ k * (Q_odd : ℝ)) ^ 2
          ≤ (32 * (Real.log x) ^ (48 + A_Q)) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
        _ = (32 : ℝ) ^ 2 * (Real.log x) ^ (96 + 2 * A_Q) := by
            rw [mul_pow, show ((Real.log x) ^ (48 + A_Q)) ^ 2 = (Real.log x) ^ (96 + 2 * A_Q) by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; congr 1; push_cast; ring]
    have hgnq_le : (GaussianChen.gnorm q : ℝ) ≤ (Real.log x) ^ A_in := hgnq_le_raw.trans hq_Ain
    have hm_Ain : |(m : ℝ)| ≤ (Real.log x) ^ A_in :=
      hm_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _))
    have hper_γ : ∀ γ ∈ smoothPrimary Q_odd S,
        ‖∑ z' ∈ (gBoxAll ((D₀ + γ.norm.toNat - 1) / γ.norm.toNat) (D₁ / γ.norm.toNat)).filter
            (fun z' => IsCoprime z' q),
            (α (γ * z').norm.toNat : ℂ) * ((((γ * z').norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              f (GaussianChen.gModMk q (γ * z')) * gAngCharM m (γ * z')‖ ≤
        C₁ * M_f * (GaussianChen.gnorm q : ℝ) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B_in := by
      intro γ hγ
      rcases mem_smoothPrimary_iff.mp hγ with ⟨_, _, hγ_odd, _, hγ_ge1, hγ_leS⟩
      set g := γ.norm.toNat
      set D₀' := (D₀ + g - 1) / g
      set D₁' := D₁ / g
      have hγ_ne : γ ≠ 0 := fun h0 => by rw [h0] at hγ_odd; simp [Zsqrtd.norm] at hγ_odd
      have hγ_nn : 0 ≤ γ.norm := gnorm_nonneg γ
      have hγ_eqR : (γ.norm : ℝ) = (g : ℝ) := by dsimp only [g]; exact_mod_cast (Int.toNat_of_nonneg hγ_nn).symm
      have hg_pos : 0 < g := by omega
      have hD₀_div_ge2 : 2 ≤ D₀ / g := by
        have h1 : (2 : ℝ) * (g : ℝ) ≤ (D₀ : ℝ) := by
          have hgR : (g : ℝ) ≤ (Real.log x) ^ A_S := (by exact_mod_cast hγ_leS : (g : ℝ) ≤ (S : ℝ)).trans hS_le
          linarith
        have h2 : 2 * g ≤ D₀ := by exact_mod_cast h1
        exact (Nat.le_div_iff_mul_le hg_pos).mpr (by omega)
      have hD01_div : D₀ / g ≤ D₁' := Nat.div_le_div_right hD₀₁
      have hD0_div_le : D₀ / g ≤ D₀' := Nat.div_le_div_right (by omega)
      -- Extend the sum from `gBoxAll D₀' D₁'` to `gBoxAll (D₀ / g) D₁'` (extra terms have `g * N(z') < D₀`, so `α = 0`)!
      have hext :
          ∑ z' ∈ (gBoxAll D₀' D₁').filter (fun z' => IsCoprime z' q),
            (α (γ * z').norm.toNat : ℂ) * ((((γ * z').norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              f (GaussianChen.gModMk q (γ * z')) * gAngCharM m (γ * z') =
          ∑ z' ∈ (gBoxAll (D₀ / g) D₁').filter (fun z' => IsCoprime z' q),
            (α (γ * z').norm.toNat : ℂ) * ((((γ * z').norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              f (GaussianChen.gModMk q (γ * z')) * gAngCharM m (γ * z') := by
        refine Finset.sum_subset ?_ ?_
        · intro z' hz'
          rcases Finset.mem_filter.mp hz' with ⟨hzB, hzC⟩
          rcases mem_gBoxAll_iff.mp hzB with ⟨h1, h2, h3, h4⟩
          exact Finset.mem_filter.mpr ⟨mem_gBoxAll_iff.mpr ⟨h1, h2, le_trans (by exact_mod_cast hD0_div_le) h3, h4⟩, hzC⟩
        · intro z' hz' hnot
          rcases Finset.mem_filter.mp hz' with ⟨hzB, hzC⟩
          rcases mem_gBoxAll_iff.mp hzB with ⟨h1, h2, _, h4⟩
          have hlt : z'.norm < (D₀' : ℤ) := by
            by_contra hge; push_neg at hge
            exact hnot (Finset.mem_filter.mpr ⟨mem_gBoxAll_iff.mpr ⟨h1, h2, hge, h4⟩, hzC⟩)
          have hmul_lt : (γ * z').norm.toNat < D₀ := by
            have hz'_nn : 0 ≤ z'.norm := gnorm_nonneg z'
            have htoNat : (z'.norm.toNat : ℤ) = z'.norm := Int.toNat_of_nonneg hz'_nn
            have hzlt : z'.norm.toNat < D₀' := by omega
            have hle_pred : z'.norm.toNat + 1 ≤ (D₀ + g - 1) / g := hzlt
            have hmul_le : g * (z'.norm.toNat + 1) ≤ D₀ + g - 1 :=
              (Nat.mul_le_mul_left g hle_pred).trans (Nat.mul_div_le (D₀ + g - 1) g)
            rw [Zsqrtd.norm_mul, Int.toNat_mul hγ_nn hz'_nn]
            have hmul_lt' : g * z'.norm.toNat < D₀ := by
              have h1 : g * z'.norm.toNat + g ≤ D₀ + g - 1 := by
                linarith [show g * (z'.norm.toNat + 1) = g * z'.norm.toNat + g by ring]
              omega
            simpa only [g] using hmul_lt'
          have hα0 : α (γ * z').norm.toNat = 0 := by
            by_contra hne
            have hlo := (hα.supp _ hne).1
            omega
          rw [hα0]; simp
      rw [hext]
      -- Factor out `(g : ℝ)^(-1/4) * gAngCharM m γ`!
      have hrew : ∀ z' ∈ (gBoxAll (D₀ / g) D₁').filter (fun z' => IsCoprime z' q),
          (α (γ * z').norm.toNat : ℂ) * ((((γ * z').norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            f (GaussianChen.gModMk q (γ * z')) * gAngCharM m (γ * z') =
          ((((g : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM m γ) *
          ((α (g * z'.norm.toNat) : ℂ) * (((z'.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            f (GaussianChen.gModMk q γ * GaussianChen.gModMk q z') * gAngCharM m z') := by
        intro z' hz'
        rcases mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz').1 with ⟨_, hz'_odd, _, _⟩
        have hz'_ne : z' ≠ 0 := fun h0 => by rw [h0] at hz'_odd; simp [Zsqrtd.norm] at hz'_odd
        have hz'_nn : 0 ≤ z'.norm := gnorm_nonneg z'
        rw [Zsqrtd.norm_mul, Int.toNat_mul hγ_nn hz'_nn, Int.cast_mul, hγ_eqR,
            Real.mul_rpow (Nat.cast_nonneg g) (by exact_mod_cast hz'_nn), Complex.ofReal_mul,
            map_mul, gAngCharM_mul m γ z']
        ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg g) _),
          norm_gAngCharM hγ_ne m, mul_one]
      have hg_leY : g ≤ ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ :=
        hγ_leS.trans (Nat.floor_mono (by linarith))
      have hα_div : PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ (D₀ / g) D₁'
          (fun n => α (g * n)) :=
        hα.div_smooth (g := g) hg_pos (fun p hp => (Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_primeFactors hp)).trans hg_leY)
      have hD₁'_le_x : (D₁' : ℝ) ≤ x :=
        (by exact_mod_cast Nat.div_le_self D₁ g : (D₁' : ℝ) ≤ (D₁ : ℝ)).trans hD₁x
      have hzero' : (∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod q)).filter IsUnit,
          f (GaussianChen.gModMk q γ * r)) = 0 ∨ m ≠ 0 := by
        rcases hzero with h0 | hm
        · exact Or.inl (h0 γ hγ)
        · exact Or.inr hm
      have hbd_in := hmod x hx16 (D₀ / g) D₁' (fun n => α (g * n)) hD₀_div_ge2 hD01_div hD₁'_le_x hα_div
        q hq_ne hgnq_le (fun r => f (GaussianChen.gModMk q γ * r)) M_f hMf
        (fun r => hf_bd _) m hm_Ain hzero'
      have hD1'_rpow : (g : ℝ) ^ (-(1 : ℝ) / 4) * (D₁' : ℝ) ^ ((3 : ℝ) / 4) ≤ (D₁ : ℝ) ^ ((3 : ℝ) / 4) := by
        have hg1 : (g : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
          calc (g : ℝ) ^ (-(1 : ℝ) / 4) ≤ (1 : ℝ) ^ (-(1 : ℝ) / 4) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by exact_mod_cast hγ_ge1) (by norm_num)
            _ = 1 := Real.one_rpow _
        have hD1' : (D₁' : ℝ) ^ ((3 : ℝ) / 4) ≤ (D₁ : ℝ) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self D₁ g) (by norm_num)
        calc (g : ℝ) ^ (-(1 : ℝ) / 4) * (D₁' : ℝ) ^ ((3 : ℝ) / 4)
            ≤ 1 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) := mul_le_mul hg1 hD1' (by positivity) zero_le_one
          _ = (D₁ : ℝ) ^ ((3 : ℝ) / 4) := one_mul _
      calc (g : ℝ) ^ (-(1 : ℝ) / 4) * ‖∑ z' ∈ (gBoxAll (D₀ / g) D₁').filter (fun z' => IsCoprime z' q), _‖
          ≤ (g : ℝ) ^ (-(1 : ℝ) / 4) * (C₁ * M_f * (GaussianChen.gnorm q : ℝ) * (D₁' : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B_in) :=
            mul_le_mul_of_nonneg_left hbd_in (by positivity)
        _ = C₁ * M_f * (GaussianChen.gnorm q : ℝ) * ((g : ℝ) ^ (-(1 : ℝ) / 4) * (D₁' : ℝ) ^ ((3 : ℝ) / 4)) / (Real.log x) ^ B_in := by ring
        _ ≤ C₁ * M_f * (GaussianChen.gnorm q : ℝ) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B_in := by gcongr
    calc ‖∑ γ ∈ smoothPrimary Q_odd S, _‖
        ≤ ∑ γ ∈ smoothPrimary Q_odd S,
            (C₁ * M_f * (GaussianChen.gnorm q : ℝ) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B_in) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hper_γ)
      _ = ((smoothPrimary Q_odd S).card : ℝ) *
            (C₁ * M_f * (GaussianChen.gnorm q : ℝ) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B_in) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * (S : ℝ)) * (C₁ * M_f * ((32 : ℝ) ^ 2 * (Real.log x) ^ (96 + 2 * A_Q)) *
            (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B_in) := by
          have hcard := card_smoothPrimary_le Q_odd S hS_ge1
          have hcardR : ((smoothPrimary Q_odd S).card : ℝ) ≤ 9 * (S : ℝ) := by exact_mod_cast hcard
          gcongr
      _ ≤ (9 * (Real.log x) ^ A_S) * (C₁ * M_f * ((32 : ℝ) ^ 2 * (Real.log x) ^ (96 + 2 * A_Q)) *
            (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B_in) := by gcongr
      _ = ((9 * C₁ * (32 : ℝ) ^ 2) * (Real.log x) ^ (A_S + 96 + 2 * A_Q) / (Real.log x) ^ B_in) *
            (M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
          have hpow : (Real.log x) ^ A_S * (Real.log x) ^ (96 + 2 * A_Q) = (Real.log x) ^ (A_S + 96 + 2 * A_Q) := by
            rw [← Real.rpow_add hlog_pos]; congr 1; ring
          rw [← hpow]; ring
      _ ≤ (1 / (Real.log x) ^ B₀) * (M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          calc (9 * C₁ * (32 : ℝ) ^ 2) * (Real.log x) ^ (A_S + 96 + 2 * A_Q) * (Real.log x) ^ B₀
              ≤ (Real.log x) ^ (10 : ℝ) * (Real.log x) ^ (A_S + 96 + 2 * A_Q) * (Real.log x) ^ B₀ := by gcongr
            _ = (Real.log x) ^ (10 + (A_S + 96 + 2 * A_Q) + B₀) := by
                rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]
            _ ≤ (Real.log x) ^ B_in :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [B_in]; linarith)
      _ = M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by ring
  calc ‖∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => smoothPartNat Q_odd z.norm.toNat ≤ S), _‖ +
        ‖∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => ¬ smoothPartNat Q_odd z.norm.toNat ≤ S), _‖
      ≤ M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ +
        M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := add_le_add hmain htail
    _ = 2 * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by ring
    _ ≤ max C_sm 2 * M_f * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by gcongr; exact le_max_right _ _


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
