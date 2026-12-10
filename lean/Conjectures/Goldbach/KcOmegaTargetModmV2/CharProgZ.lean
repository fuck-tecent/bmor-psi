import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.KcOmegaTargetModmV2.DirichletPowGrh

/-!
# Character Expansion and Bonferroni Sieve for `z^{Ω(N - q c)}`

Provides the core Type I analytic tools for `z^{Ω(v)}` (`‖z‖ ≤ 1`):
1. `bonferroni_avoid_primes`: exact finite Bonferroni inequality of even order `2 R` on any finite set of primes.
2. `sum_powersetCard_prod_le`: `r! * ∑_{|s|=r} ∏_{p ∈ s} f p ≤ (∑_p f p)^r`.
3. `two_pow_card_primeFactors_le`: `2^{ω(N)} ≤ C * N^(1/100)`.
4. `nonprincipal_char_sum_coprime_even_bound`: GRH bound for
   `∑_{u ∈ Ioc A B, u ⊥ N, Even (N * u)} w(u) * z^{Ω(u)} * χ(u)` (`χ ≠ 1 mod Q`)
   for any monotone or antitone weight `w`.
-/

namespace KcOmegaTargetModmV2.CharProgZ

open Finset ArithmeticFunction Complex Real
open KcOmegaTargetModmV2.DirichletPowGrh
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Exact Finite Bonferroni Inequality -/

private lemma alt_sum_choose_succ (k M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * (((k + 1).choose j : ℕ) : ℝ) =
      (-1 : ℝ) ^ M * ((k.choose M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ']
    ring

private lemma prime_dvd_finset_prod' {u : Finset ℕ} {p : ℕ} (hpr : p.Prime)
    (hd : p ∣ ∏ q ∈ u, q) : ∃ q ∈ u, p ∣ q := by
  induction u using Finset.induction_on with
  | empty => simp at hd; exact absurd hd hpr.ne_one
  | insert a u ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hpr.dvd_mul.mp hd with hpa | hpu
    · exact ⟨a, Finset.mem_insert_self a u, hpa⟩
    · obtain ⟨q, hqu, hpq⟩ := ih hpu
      exact ⟨q, Finset.mem_insert_of_mem hqu, hpq⟩

/-- For a set `s` of distinct primes, `(∏ p ∈ s, p) ∣ c ↔ ∀ p ∈ s, p ∣ c`. -/
lemma prod_primes_dvd_iff {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {c : ℕ} :
    (∏ p ∈ s, p) ∣ c ↔ ∀ p ∈ s, p ∣ c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr := hs a (Finset.mem_insert_self a u)
    have hcop : a.Coprime (∏ p ∈ u, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes ha_pr (hs p (Finset.mem_insert_of_mem hp))).mpr (fun h => ha (h ▸ hp))
    have hdvd_iff : a * (∏ p ∈ u, p) ∣ c ↔ a ∣ c ∧ (∏ p ∈ u, p) ∣ c :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hdvd_iff, ih fun p hp => hs p (Finset.mem_insert_of_mem hp)]
    simp only [Finset.mem_insert, forall_eq_or_imp]

/-- Exact Bonferroni inequality of even order `2 * R` on any finite set of primes `P`. -/
theorem bonferroni_avoid_primes {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (R c : ℕ) :
    |(if ∀ p ∈ P, ¬ p ∣ c then (1 : ℝ) else 0) -
      ∑ s ∈ P.powerset.filter (fun s => s.card ≤ 2 * R),
        if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0| ≤
      ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 := by
  set A := P.filter (fun p => p ∣ c)
  have hsub_iff : ∀ s ∈ P.powerset, ((∏ p ∈ s, p) ∣ c ↔ s ⊆ A) := by
    intro s hs
    have hsP := Finset.mem_powerset.mp hs
    rw [prod_primes_dvd_iff fun p hp => hP p (hsP hp)]
    constructor
    · intro h p hp; exact Finset.mem_filter.mpr ⟨hsP hp, h p hp⟩
    · intro h p hp; exact (Finset.mem_filter.mp (h hp)).2
  have hB_eq : (∑ s ∈ P.powerset.filter (fun s => s.card ≤ 2 * R),
        if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0) =
      ∑ j ∈ Finset.range (2 * R + 1), (-1 : ℝ) ^ j * ((A.card.choose j : ℕ) : ℝ) := by
    have h1 : (∑ s ∈ P.powerset.filter (fun s => s.card ≤ 2 * R),
        if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0) =
        ∑ s ∈ A.powerset.filter (fun s => s.card ≤ 2 * R), (-1 : ℝ) ^ s.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hsP, hcard⟩, hdvd⟩
        exact ⟨(hsub_iff s (Finset.mem_powerset.mpr hsP)).mp hdvd, hcard⟩
      · rintro ⟨hsA, hcard⟩
        have hsP : s ⊆ P := hsA.trans (Finset.filter_subset _ _)
        exact ⟨⟨hsP, hcard⟩, (hsub_iff s (Finset.mem_powerset.mpr hsP)).mpr hsA⟩
    rw [h1]
    have hpart : A.powerset.filter (fun s => s.card ≤ 2 * R) =
        (Finset.range (2 * R + 1)).biUnion (fun j => A.powersetCard j) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsA, hle⟩; exact ⟨s.card, by omega, hsA, rfl⟩
      · rintro ⟨j, hj, hsA, hcard⟩; exact ⟨hsA, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∑ s ∈ A.powersetCard j, (-1 : ℝ) ^ s.card = ∑ _s ∈ A.powersetCard j, (-1 : ℝ) ^ j :=
        Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    · intro i _ j _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hsi hsj
      exact hne ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)
  have hR_eq : (∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0) =
      ((A.card.choose (2 * R) : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hset : (P.powersetCard (2 * R)).filter (fun s => (∏ p ∈ s, p) ∣ c) = A.powersetCard (2 * R) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsP, hcard⟩, hdvd⟩
        exact ⟨(hsub_iff s (Finset.mem_powerset.mpr hsP)).mp hdvd, hcard⟩
      · rintro ⟨hsA, hcard⟩
        have hsP : s ⊆ P := hsA.trans (Finset.filter_subset _ _)
        exact ⟨⟨hsP, hcard⟩, (hsub_iff s (Finset.mem_powerset.mpr hsP)).mpr hsA⟩
    rw [hset, Finset.card_powersetCard]
  rw [hB_eq, hR_eq]
  by_cases hA : A.card = 0
  · have hno : ∀ p ∈ P, ¬ p ∣ c := by
      intro p hp hdvd
      have hmem : p ∈ A := Finset.mem_filter.mpr ⟨hp, hdvd⟩
      have := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    rw [ite_eq_left hno, hA]
    have hsum1 : ∑ j ∈ Finset.range (2 * R + 1), (-1 : ℝ) ^ j * ((Nat.choose 0 j : ℕ) : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        cases j with
        | zero => contradiction
        | succ k => simp
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
    rw [hsum1, sub_self, abs_zero]
    positivity
  · obtain ⟨k, hk⟩ : ∃ k, A.card = k + 1 := Nat.exists_eq_succ_of_ne_zero hA
    have hhit : ¬ ∀ p ∈ P, ¬ p ∣ c := by
      intro hall
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp⟩ := hne
      exact hall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    rw [ite_eq_right hhit, hk, alt_sum_choose_succ k (2 * R), zero_sub, abs_neg]
    have hneg1 : (-1 : ℝ) ^ (2 * R) = 1 := by
      rw [pow_mul]; norm_num
    rw [hneg1, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.choose_le_choose (2 * R) (Nat.le_succ k)

/-- Multinomial-type upper bound: `r! * ∑_{s ∈ P.powersetCard r} ∏_{p ∈ s} f p ≤ (∑_{p ∈ P} f p)^r`. -/
theorem sum_powersetCard_prod_le {P : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ P, 0 ≤ f p) (r : ℕ) :
    (Nat.factorial r : ℝ) * ∑ s ∈ P.powersetCard r, ∏ p ∈ s, f p ≤ (∑ p ∈ P, f p) ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hstep : ((m + 1 : ℕ) : ℝ) * ∑ s ∈ P.powersetCard (m + 1), ∏ p ∈ s, f p ≤
        (∑ p ∈ P, f p) * ∑ t ∈ P.powersetCard m, ∏ p ∈ t, f p := by
      have hL : ((m + 1 : ℕ) : ℝ) * ∑ s ∈ P.powersetCard (m + 1), ∏ p ∈ s, f p =
          ∑ s ∈ P.powersetCard (m + 1), ∑ a ∈ s, f a * ∏ p ∈ s.erase a, f p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hcard : s.card = m + 1 := (Finset.mem_powersetCard.mp hs).2
        have heq : ∀ a ∈ s, f a * ∏ p ∈ s.erase a, f p = ∏ p ∈ s, f p := fun a ha =>
          Finset.mul_prod_erase s f ha
        rw [Finset.sum_congr rfl heq, Finset.sum_const, hcard, nsmul_eq_mul]
      have hbij : (∑ s ∈ P.powersetCard (m + 1), ∑ a ∈ s, f a * ∏ p ∈ s.erase a, f p) =
          ∑ t ∈ P.powersetCard m, ∑ a ∈ P \ t, f a * ∏ p ∈ t, f p := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_sigma.mp hx with ⟨hxs, hxa⟩
          rcases Finset.mem_powersetCard.mp hxs with ⟨hsP, hscard⟩
          refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hsP,
            by rw [Finset.card_erase_of_mem hxa]; omega⟩,
            Finset.mem_sdiff.mpr ⟨hsP hxa, Finset.notMem_erase _ _⟩⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases Finset.mem_sigma.mp hx₁ with ⟨_, ha₁⟩
          rcases Finset.mem_sigma.mp hx₂ with ⟨_, ha₂⟩
          rcases x₁ with ⟨s₁, a₁⟩; rcases x₂ with ⟨s₂, a₂⟩
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨her, rfl⟩
          dsimp only at ha₁ ha₂ her
          have hs : s₁ = s₂ := by rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, her]
          subst hs; rfl
        · intro y hy
          rcases Finset.mem_sigma.mp hy with ⟨hyt, hya⟩
          rcases Finset.mem_powersetCard.mp hyt with ⟨htP, htcard⟩
          rcases Finset.mem_sdiff.mp hya with ⟨haP, hant⟩
          refine ⟨⟨insert y.2 y.1, y.2⟩, Finset.mem_sigma.mpr ⟨
            Finset.mem_powersetCard.mpr ⟨Finset.insert_subset haP htP,
              by rw [Finset.card_insert_of_notMem hant, htcard]⟩,
            Finset.mem_insert_self _ _⟩, ?_⟩
          simp [Finset.erase_insert hant]
        · intro _ _; rfl
      rw [hL, hbij]
      calc ∑ t ∈ P.powersetCard m, ∑ a ∈ P \ t, f a * ∏ p ∈ t, f p
          ≤ ∑ t ∈ P.powersetCard m, ∑ a ∈ P, f a * ∏ p ∈ t, f p := by
            refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a ha _ => ?_
            have htP := (Finset.mem_powersetCard.mp ht).1
            exact mul_nonneg (hf a ha) (Finset.prod_nonneg fun p hp => hf p (htP hp))
        _ = (∑ p ∈ P, f p) * ∑ t ∈ P.powersetCard m, ∏ p ∈ t, f p := by
            simp_rw [← Finset.sum_mul]; rw [← Finset.mul_sum]
    have hfac : (Nat.factorial (m + 1) : ℝ) = (Nat.factorial m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; ring
    rw [hfac, mul_assoc, pow_succ']
    calc (Nat.factorial m : ℝ) * (((m + 1 : ℕ) : ℝ) * ∑ s ∈ P.powersetCard (m + 1), ∏ p ∈ s, f p)
        ≤ (Nat.factorial m : ℝ) * ((∑ p ∈ P, f p) * ∑ t ∈ P.powersetCard m, ∏ p ∈ t, f p) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ p ∈ P, f p) * ((Nat.factorial m : ℝ) * ∑ t ∈ P.powersetCard m, ∏ p ∈ t, f p) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ m :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)

/-- Elementary divisor bound `2^{ω(N)} ≤ C * N^(1/100)` for all `N ≥ 1`. -/
theorem two_pow_card_primeFactors_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (2 : ℝ) ^ N.primeFactors.card ≤ C * (N : ℝ) ^ (1 / 100 : ℝ) := by
  let B : ℕ := 2 ^ 100
  refine ⟨(2 : ℝ) ^ B, by positivity, fun N hN => ?_⟩
  set S_sm := N.primeFactors.filter (fun p => p ≤ B)
  set S_lg := N.primeFactors.filter (fun p => ¬ p ≤ B)
  have hcard : N.primeFactors.card = S_sm.card + S_lg.card := by
    have h := Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p => p ≤ B) (fun _ => (1 : ℕ))
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, S_sm, S_lg] using h.symm
  have hsm : S_sm.card ≤ B := by
    have hsub : S_sm ⊆ Finset.Icc 1 B := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le,
        (Finset.mem_filter.mp hp).2⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hlg : (2 : ℝ) ^ S_lg.card ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : (2 ^ 100 : ℕ) ^ S_lg.card ≤ N := by
      calc (2 ^ 100 : ℕ) ^ S_lg.card = ∏ _p ∈ S_lg, B := by simp [B]
        _ ≤ ∏ p ∈ S_lg, p := Finset.prod_le_prod fun p hp => by
            have hgt := (Finset.mem_filter.mp hp).2; omega
        _ ≤ ∏ p ∈ N.primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
              (Nat.prime_of_mem_primeFactors hp).one_le
        _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
    have h1R : ((2 : ℝ) ^ S_lg.card) ^ (100 : ℝ) ≤ (N : ℝ) := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
      exact_mod_cast h1
    have hpow := Real.rpow_le_rpow (by positivity) h1R (show (0 : ℝ) ≤ 1 / 100 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    exact hpow
  rw [hcard, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hsm) hlg (by positivity) (by positivity)

/-! ### 2. Non-principal Character Sums with Coprimality, Parity, and Sieve Avoidance -/

/-- Exact Möbius inversion for `u.Coprime N` (`u ≥ 1`):
`(if u.Coprime N then 1 else 0) = ∑ s ∈ N.primeFactors.powerset, if (∏ p ∈ s, p) ∣ u then (-1)^s.card else 0`. -/
lemma coprime_indicator_eq_sum_primeFactors {N u : ℕ} (hN : 1 ≤ N) (_hu : 1 ≤ u) :
    (if u.Coprime N then (1 : ℂ) else 0) =
      ∑ s ∈ N.primeFactors.powerset, if (∏ p ∈ s, p) ∣ u then (-1 : ℂ) ^ s.card else 0 := by
  set A := N.primeFactors.filter (fun p => p ∣ u)
  have hcop_iff : u.Coprime N ↔ A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hcop p hp
      rcases Finset.mem_filter.mp hp with ⟨hpN, hpu⟩
      have hpr := Nat.prime_of_mem_primeFactors hpN
      have hd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpu (Nat.dvd_of_mem_primeFactors hpN)
      exact hpr.ne_one (Nat.dvd_one.mp hd1)
    · intro hemp
      by_contra hnc
      have hg_ne1 : Nat.gcd u N ≠ 1 := hnc
      obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hg_ne1
      have hpu : p ∣ u := dvd_trans hpg (Nat.gcd_dvd_left u N)
      have hpN : p ∣ N := dvd_trans hpg (Nat.gcd_dvd_right u N)
      exact hemp p (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpN, by omega⟩, hpu⟩)
  have hsum_A : ∑ s ∈ A.powerset, (-1 : ℂ) ^ s.card = if A = ∅ then 1 else 0 := by
    have h1 : ∏ _p ∈ A, ((1 : ℂ) + (-1 : ℂ)) = ∑ s ∈ A.powerset, ∏ _p ∈ s, (-1 : ℂ) :=
      Finset.prod_one_add (f := fun _ => (-1 : ℂ)) A
    have h2 : ∑ s ∈ A.powerset, (-1 : ℂ) ^ s.card = ∏ _p ∈ A, ((1 : ℂ) + (-1 : ℂ)) := by
      rw [h1]; exact Finset.sum_congr rfl fun _ _ => by simp
    rw [h2]
    by_cases hA : A = ∅
    · rw [hA]; simp
    · rw [ite_eq_right hA]
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      exact Finset.prod_eq_zero hp (by norm_num)
  have hrew : (∑ s ∈ N.primeFactors.powerset, if (∏ p ∈ s, p) ∣ u then (-1 : ℂ) ^ s.card else 0) =
      ∑ s ∈ A.powerset, (-1 : ℂ) ^ s.card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsN, hdvd⟩
      rw [prod_primes_dvd_iff fun p hp => Nat.prime_of_mem_primeFactors (hsN hp)] at hdvd
      intro p hp; exact Finset.mem_filter.mpr ⟨hsN hp, hdvd p hp⟩
    · intro hsA
      have hsN : s ⊆ N.primeFactors := hsA.trans (Finset.filter_subset _ _)
      refine ⟨hsN, (prod_primes_dvd_iff fun p hp => Nat.prime_of_mem_primeFactors (hsN hp)).mpr ?_⟩
      intro p hp; exact (Finset.mem_filter.mp (hsA hp)).2
  rw [hrew, hsum_A]
  by_cases h : u.Coprime N
  · rw [ite_eq_left h, ite_eq_left (hcop_iff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hcop_iff.mpr h)]

/-- Helper: GRH non-principal character sum over multiples `m ∣ u` in `Ioc A B` weighted by
a monotone or antitone real function `w`. -/
private lemma norm_sum_Ioc_dvd_cpow_char_le {C_grh : ℝ} (hC : 0 < C_grh)
    (hGRH_Ioc : ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (A B : ℕ), A ≤ B → 2 ≤ B →
        ‖∑ n ∈ Finset.Ioc A B, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤
          C_grh * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ))
    {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q} (hχ : χ ≠ 1)
    {N m A B : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (hAB : A ≤ B) (hBN : B ≤ N)
    {w : ℕ → ℝ} {W_max : ℝ} (hW : 0 ≤ W_max) (hw_bd : ∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max)
    (hw_mono : MonotoneOn w (Finset.Ioc A B : Set ℕ) ∨ AntitoneOn w (Finset.Ioc A B : Set ℕ)) :
    ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
      3 * (C_grh + 1) * W_max * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  -- Re-index `u = m * k` for `k ∈ Ioc (A / m) (B / m)`
  have hbij : (∑ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
      (z_c ^ ArithmeticFunction.cardFactors m * χ (m : ZMod Q)) *
        ∑ k ∈ Finset.Ioc (A / m) (B / m),
          (w (m * k) : ℂ) * (z_c ^ ArithmeticFunction.cardFactors k * χ (k : ZMod Q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u / m) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hmu⟩
      rcases Finset.mem_Ioc.mp huI with ⟨hAu, huB⟩
      have hmul : m * (u / m) = u := Nat.mul_div_cancel' hmu
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right huB⟩
      by_contra hle; push Not at hle
      have h1 : m * (u / m) ≤ m * (A / m) := Nat.mul_le_mul_left m hle
      have h2 : m * (A / m) ≤ A := Nat.mul_div_le A m
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2
      rw [← h1, ← h2, heq]
    · intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
      have hA_lt : A < m * k := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hAk
        rw [mul_comm] at this; exact this
      have hB_le : m * k ≤ B := by
        calc m * k ≤ m * (B / m) := Nat.mul_le_mul_left m hkB
          _ ≤ B := Nat.mul_div_le B m
      refine ⟨m * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩, dvd_mul_right m k⟩,
        Nat.mul_div_cancel_left k (by omega)⟩
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hmu⟩
      have hmul : m * (u / m) = u := Nat.mul_div_cancel' hmu
      have hu_pos : 0 < u := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp huI).1
      have hk_ne : u / m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
      have hcf : ArithmeticFunction.cardFactors u =
          ArithmeticFunction.cardFactors m + ArithmeticFunction.cardFactors (u / m) := by
        conv_lhs => rw [← hmul]
        exact ArithmeticFunction.cardFactors_mul (by omega) hk_ne
      have hch : χ (u : ZMod Q) = χ (m : ZMod Q) * χ ((u / m : ℕ) : ZMod Q) := by
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, map_mul]
      rw [hmul, hcf, pow_add, hch]; ring
  rw [hbij, norm_mul]
  have hfac_le : ‖z_c ^ ArithmeticFunction.cardFactors m * χ (m : ZMod Q)‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    have h1 : ‖z_c‖ ^ ArithmeticFunction.cardFactors m ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have h2 : ‖χ (m : ZMod Q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    nlinarith [norm_nonneg (χ (m : ZMod Q)), pow_nonneg (norm_nonneg z_c) (ArithmeticFunction.cardFactors m)]
  refine (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)).trans ?_
  rw [one_mul]
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne Q))) (by norm_num)
  have hN78 : (1 : ℝ) ≤ (N : ℝ) ^ (7 / 8 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  let M_bd : ℝ := (C_grh + 1) * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)
  have hM_nn : 0 ≤ M_bd := by dsimp only [M_bd]; positivity
  by_cases hBm2 : 2 ≤ B / m
  · have hBm_le : B / m ≤ N := (Nat.div_le_self B m).trans hBN
    have hsub_bd : ∀ k, A / m ≤ k → k ≤ B / m →
        ‖∑ n ∈ Finset.Ioc (A / m) k, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q)‖ ≤ M_bd := by
      intro k hk1 hk2
      by_cases hk_ge2 : 2 ≤ k
      · have h1 := hGRH_Ioc z_c hz Q χ hχ (A / m) k hk1 hk_ge2
        have hkN : (k : ℝ) ^ (7 / 8 : ℝ) ≤ (N : ℝ) ^ (7 / 8 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk2.trans hBm_le) (by norm_num)
        calc _ ≤ C_grh * (k : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := h1
          _ ≤ C_grh * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkN hC.le) (by positivity)
          _ ≤ M_bd := by
              dsimp only [M_bd]
              have hnn : 0 ≤ (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by positivity
              nlinarith
      · have hk_le1 : k ≤ 1 := by omega
        have hcard : (Finset.Ioc (A / m) k).card ≤ 1 := by
          rw [Nat.card_Ioc]; exact (Nat.sub_le _ _).trans hk_le1
        calc ‖∑ n ∈ Finset.Ioc (A / m) k, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q)‖
            ≤ ∑ n ∈ Finset.Ioc (A / m) k, ‖z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ioc (A / m) k, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [norm_mul, norm_pow]
              have h1 := pow_le_one₀ (norm_nonneg z_c) hz (n := ArithmeticFunction.cardFactors n)
              have h2 := DirichletCharacter.norm_le_one χ (n : ZMod Q)
              nlinarith [norm_nonneg (χ (n : ZMod Q))]
          _ = ((Finset.Ioc (A / m) k).card : ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast hcard
          _ ≤ M_bd := by
              have hprod : 1 ≤ (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith
              dsimp only [M_bd]; nlinarith
    have hmap_mem : ∀ k ∈ Finset.Ioc (A / m) (B / m), m * k ∈ Finset.Ioc A B := by
      intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
      have hA_lt : A < m * k := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hAk; rw [mul_comm] at this; exact this
      have hB_le : m * k ≤ B := (Nat.mul_le_mul_left m hkB).trans (Nat.mul_div_le B m)
      exact Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩
    rcases hw_mono with hmono | hanti
    · have habel := norm_sum_Ioc_mul_monotone_le (A := A / m) (B := B / m)
        (f := fun n => z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q))
        (w := fun k => w (m * k)) (W := W_max) (M := M_bd)
        (hM := hM_nn) (hW := hW) (hAB := Nat.div_le_div_right hAB)
        (fun k hk => (hw_bd (m * k) (hmap_mem k hk)).1)
        (fun k hk => (hw_bd (m * k) (hmap_mem k hk)).2)
        (fun n hn1 hn2 => hmono (hmap_mem n (Finset.mem_Ioc.mpr ⟨hn1, hn2.le⟩))
          (hmap_mem (n + 1) (Finset.mem_Ioc.mpr ⟨by omega, hn2⟩)) (Nat.mul_le_mul_left m (Nat.le_succ n)))
        hsub_bd
      calc _ ≤ 2 * W_max * M_bd := habel
        _ ≤ 3 * W_max * M_bd := by nlinarith [mul_nonneg hW hM_nn]
        _ = 3 * (C_grh + 1) * W_max * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
            dsimp only [M_bd]; ring
    · have hsplit : (∑ k ∈ Finset.Ioc (A / m) (B / m),
            (w (m * k) : ℂ) * (z_c ^ ArithmeticFunction.cardFactors k * χ (k : ZMod Q))) =
          (W_max : ℂ) * (∑ k ∈ Finset.Ioc (A / m) (B / m),
            z_c ^ ArithmeticFunction.cardFactors k * χ (k : ZMod Q)) -
          ∑ k ∈ Finset.Ioc (A / m) (B / m),
            ((W_max - w (m * k) : ℝ) : ℂ) * (z_c ^ ArithmeticFunction.cardFactors k * χ (k : ZMod Q)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hsplit]
      have h1 : ‖(W_max : ℂ) * ∑ k ∈ Finset.Ioc (A / m) (B / m),
            z_c ^ ArithmeticFunction.cardFactors k * χ (k : ZMod Q)‖ ≤ W_max * M_bd := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW]
        exact mul_le_mul_of_nonneg_left (hsub_bd (B / m) (Nat.div_le_div_right hAB) (le_refl _)) hW
      have h2 := norm_sum_Ioc_mul_monotone_le (A := A / m) (B := B / m)
        (f := fun n => z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q))
        (w := fun k => W_max - w (m * k)) (W := W_max) (M := M_bd)
        (hM := hM_nn) (hW := hW) (hAB := Nat.div_le_div_right hAB)
        (fun k hk => sub_nonneg.mpr (hw_bd (m * k) (hmap_mem k hk)).2)
        (fun k hk => by linarith [(hw_bd (m * k) (hmap_mem k hk)).1])
        (fun n hn1 hn2 => sub_le_sub_left (hanti (hmap_mem n (Finset.mem_Ioc.mpr ⟨hn1, hn2.le⟩))
          (hmap_mem (n + 1) (Finset.mem_Ioc.mpr ⟨by omega, hn2⟩)) (Nat.mul_le_mul_left m (Nat.le_succ n))) W_max)
        hsub_bd
      calc _ ≤ _ + _ := norm_sub_le _ _
        _ ≤ W_max * M_bd + 2 * W_max * M_bd := add_le_add h1 h2
        _ = 3 * (C_grh + 1) * W_max * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
            dsimp only [M_bd]; ring
  · have hBm_le1 : B / m ≤ 1 := by omega
    have hcard : (Finset.Ioc (A / m) (B / m)).card ≤ 1 := by
      rw [Nat.card_Ioc]; exact (Nat.sub_le _ _).trans hBm_le1
    calc ‖∑ k ∈ Finset.Ioc (A / m) (B / m),
            (w (m * k) : ℂ) * (z_c ^ ArithmeticFunction.cardFactors k * χ (k : ZMod Q))‖
        ≤ ∑ k ∈ Finset.Ioc (A / m) (B / m),
            ‖(w (m * k) : ℂ) * (z_c ^ ArithmeticFunction.cardFactors k * χ (k : ZMod Q))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ioc (A / m) (B / m), W_max := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
          have hA_lt : A < m * k := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hAk; rw [mul_comm] at this; exact this
          have hB_le : m * k ≤ B := (Nat.mul_le_mul_left m hkB).trans (Nat.mul_div_le B m)
          have hwk := hw_bd (m * k) (Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩)
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hwk.1]
          have h2 : ‖z_c‖ ^ ArithmeticFunction.cardFactors k * ‖χ (k : ZMod Q)‖ ≤ 1 := by
            have ha := pow_le_one₀ (norm_nonneg z_c) hz (n := ArithmeticFunction.cardFactors k)
            have hb := DirichletCharacter.norm_le_one χ (k : ZMod Q)
            nlinarith [norm_nonneg (χ (k : ZMod Q))]
          exact (mul_le_mul hwk.2 h2 (by positivity) hW).trans_eq (mul_one _)
      _ = ((Finset.Ioc (A / m) (B / m)).card : ℝ) * W_max := by simp
      _ ≤ 1 * W_max := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hW
      _ ≤ 3 * (C_grh + 1) * W_max * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
          have hprod : 1 ≤ (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith
          have hbig : 1 ≤ 3 * (C_grh + 1) * ((N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) := by nlinarith
          have := mul_le_mul_of_nonneg_right hbig hW
          linarith [show 3 * (C_grh + 1) * ((N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) * W_max =
            3 * (C_grh + 1) * W_max * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) by ring]

/-- GRH bound for non-principal character sums over `u ∈ Ioc A B` with `u.Coprime N ∧ Even (N * u)`,
weighted by any nonnegative monotone or antitone `w`. -/
theorem nonprincipal_char_sum_coprime_even_bound (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (N Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 → 2 ≤ N →
      ∀ (A B : ℕ), A ≤ B → B ≤ N →
      ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
        (∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max) →
        (MonotoneOn w (Finset.Ioc A B : Set ℕ) ∨ AntitoneOn w (Finset.Ioc A B : Set ℕ)) →
        ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
          C * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨C_grh, hCgrh, hGRH_Ioc⟩ := norm_sum_Ioc_cpow_cardFactors_mul_char_le hGRH
  obtain ⟨C_om, hCom, hOm⟩ := two_pow_card_primeFactors_le
  refine ⟨3 * (C_grh + 1) * C_om, by positivity, fun z_c hz N Q _ χ hχ hN A B hAB hBN w W_max hW hw_bd hw_mono => ?_⟩
  -- Expand `u.Coprime N` via Möbius inversion over `N.primeFactors.powerset`
  have hexpand : (∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
      ∑ s ∈ N.primeFactors.powerset, (-1 : ℂ) ^ s.card *
        ∑ u ∈ (Finset.Ioc A B).filter (fun u => (if Even N then ∏ p ∈ s, p else 2 * ∏ p ∈ s, p) ∣ u),
          (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q) := by
    have h1 : (∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
          (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
        ∑ u ∈ Finset.Ioc A B,
          (if Even (N * u) then (if u.Coprime N then (1 : ℂ) else 0) else 0) *
            ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp_all
    rw [h1]
    have h2 : ∀ u ∈ Finset.Ioc A B,
        (if Even (N * u) then (if u.Coprime N then (1 : ℂ) else 0) else 0) *
          ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
        ∑ s ∈ N.primeFactors.powerset,
          (-1 : ℂ) ^ s.card *
            (if (if Even N then ∏ p ∈ s, p else 2 * ∏ p ∈ s, p) ∣ u then
              (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q) else 0) := by
      intro u hu
      have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
      rw [coprime_indicator_eq_sum_primeFactors (by omega) hu1]
      by_cases hNev : Even N
      · have hNu : Even (N * u) := hNev.mul_right u
        simp only [hNu, hNev, ite_true, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      · have h2nd : ∀ s ∈ N.primeFactors.powerset, (2 : ℕ).Coprime (∏ p ∈ s, p) := by
          intro s hs
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hpN := Finset.mem_powerset.mp hs hp
          have hpr := Nat.prime_of_mem_primeFactors hpN
          have hp_ne2 : p ≠ 2 := fun h => hNev (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors hpN))
          exact (Nat.coprime_primes Nat.prime_two hpr).mpr hp_ne2.symm
        have hev_iff : Even (N * u) ↔ 2 ∣ u := by
          rw [even_iff_two_dvd, Nat.Prime.dvd_mul Nat.prime_two]
          have h2nN : ¬ 2 ∣ N := fun h => hNev (even_iff_two_dvd.mpr h)
          simp [h2nN]
        simp only [hNev, ite_false]
        by_cases h2u : 2 ∣ u
        · rw [ite_eq_left (hev_iff.mpr h2u), Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hdvd2 : 2 * (∏ p ∈ s, p) ∣ u ↔ (∏ p ∈ s, p) ∣ u :=
            ⟨fun h => dvd_trans (dvd_mul_left _ _) h, fun h => (h2nd s hs).mul_dvd_of_dvd_of_dvd h2u h⟩
          simp only [hdvd2]
          split_ifs <;> ring
        · rw [ite_eq_right (mt hev_iff.mp h2u), zero_mul]
          symm
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnd : ¬ (2 * ∏ p ∈ s, p) ∣ u := fun hd => h2u (dvd_trans (dvd_mul_right 2 _) hd)
          rw [ite_eq_right hnd, mul_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, ← Finset.sum_filter]
  rw [hexpand]
  have hN_exp : (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (7 / 8 : ℝ) ≤ (N : ℝ) ^ (89 / 100 : ℝ) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega))]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  calc ‖∑ s ∈ N.primeFactors.powerset, (-1 : ℂ) ^ s.card *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => (if Even N then ∏ p ∈ s, p else 2 * ∏ p ∈ s, p) ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖
      ≤ ∑ s ∈ N.primeFactors.powerset,
          ‖(-1 : ℂ) ^ s.card *
            ∑ u ∈ (Finset.Ioc A B).filter (fun u => (if Even N then ∏ p ∈ s, p else 2 * ∏ p ∈ s, p) ∣ u),
              (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ N.primeFactors.powerset,
          3 * (C_grh + 1) * W_max * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hm1 : 1 ≤ (if Even N then ∏ p ∈ s, p else 2 * ∏ p ∈ s, p) := by
          have h1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)).one_le
          split_ifs <;> omega
        exact norm_sum_Ioc_dvd_cpow_char_le hCgrh hGRH_Ioc hz hχ hN hm1 hAB hBN hW hw_bd hw_mono
    _ = ((2 : ℝ) ^ N.primeFactors.card) *
          (3 * (C_grh + 1) * W_max * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (C_om * (N : ℝ) ^ (1 / 100 : ℝ)) *
          (3 * (C_grh + 1) * W_max * (N : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hOm N (by omega)) (by positivity)
    _ = (3 * (C_grh + 1) * C_om * W_max * (Q : ℝ) ^ (1 / 1000 : ℝ)) *
          ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (7 / 8 : ℝ)) := by ring
    _ ≤ (3 * (C_grh + 1) * C_om * W_max * (Q : ℝ) ^ (1 / 1000 : ℝ)) * (N : ℝ) ^ (89 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hN_exp (by positivity)
    _ = _ := by ring

/-- Non-principal character sum over `u ∈ Ioc A B` with `u ⊥ N`, `Even (N * u)`, and avoiding
a finite set `P` of odd primes coprime to `N`, via Bonferroni of even order `2 * R`. -/
theorem nonprincipal_char_sum_avoid_primes_bound (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (N Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 → 2 ≤ N →
      ∀ (A B : ℕ), A ≤ B → B ≤ N →
      ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ p.Coprime N) →
      ∀ (R : ℕ),
      ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
        (∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max) →
        (MonotoneOn w (Finset.Ioc A B : Set ℕ) ∨ AntitoneOn w (Finset.Ioc A B : Set ℕ)) →
        ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ ∀ p ∈ P, ¬ p ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
          W_max * (((B - A : ℕ) : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) +
            ((P.powersetCard (2 * R)).card : ℝ)) +
          C * ((P.powerset.filter (fun s => s.card ≤ 2 * R)).card : ℝ) *
            W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨C_np, hCnp, hNP⟩ := nonprincipal_char_sum_coprime_even_bound hGRH
  refine ⟨C_np, hCnp, fun z_c hz N Q _ χ hχ hN A B hAB hBN P hP R w W_max hW hw_bd hw_mono => ?_⟩
  set S_bonf := P.powerset.filter (fun s => s.card ≤ 2 * R)
  let B_ind : ℕ → ℝ := fun u =>
    ∑ s ∈ S_bonf, if (∏ p ∈ s, p) ∣ u then (-1 : ℝ) ^ s.card else 0
  let Main_sum : ℂ := ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
      (B_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))
  -- Step 1: Bound difference between exact indicator and `B_ind` via `bonferroni_avoid_primes`
  have hdiff_le :
      ‖(∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ ∀ p ∈ P, ¬ p ∣ u),
          (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) - Main_sum‖ ≤
        W_max * (((B - A : ℕ) : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) +
          ((P.powersetCard (2 * R)).card : ℝ)) := by
    have hrew :
        (∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ ∀ p ∈ P, ¬ p ∣ u),
          (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) - Main_sum =
        ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
          (((if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) - B_ind u : ℝ) : ℂ) *
            ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) := by
      have hfilt : (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ ∀ p ∈ P, ¬ p ∣ u) =
          ((Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))).filter (fun u => ∀ p ∈ P, ¬ p ∣ u) := by
        ext u; simp [and_assoc]
      rw [hfilt, Finset.sum_filter]
      dsimp only [Main_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by
        by_cases h : ∀ p ∈ P, ¬ p ∣ u
        · rw [ite_eq_left h, ite_eq_left h]; push_cast; ring
        · rw [ite_eq_right h, ite_eq_right h]; push_cast; ring
    rw [hrew]
    have hpt : ∀ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
        ‖(((if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) - B_ind u : ℝ) : ℂ) *
            ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))‖ ≤
          W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
      intro u hu
      have huI := (Finset.mem_filter.mp hu).1
      have hwu := hw_bd u huI
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hwu.1, norm_pow]
      have h1 := bonferroni_avoid_primes (fun p hp => (hP p hp).1) R u
      have h2 : w u * ‖z_c‖ ^ ArithmeticFunction.cardFactors u * ‖χ (u : ZMod Q)‖ ≤ W_max := by
        have ha : ‖z_c‖ ^ ArithmeticFunction.cardFactors u ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
        have hb : ‖χ (u : ZMod Q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hab : ‖z_c‖ ^ ArithmeticFunction.cardFactors u * ‖χ (u : ZMod Q)‖ ≤ 1 := by
          nlinarith [norm_nonneg (χ (u : ZMod Q))]
        calc w u * ‖z_c‖ ^ ArithmeticFunction.cardFactors u * ‖χ (u : ZMod Q)‖
            = w u * (‖z_c‖ ^ ArithmeticFunction.cardFactors u * ‖χ (u : ZMod Q)‖) := by ring
          _ ≤ W_max * 1 := mul_le_mul hwu.2 hab (by positivity) hW
          _ = W_max := mul_one _
      calc |(if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) - B_ind u| *
              (w u * ‖z_c‖ ^ ArithmeticFunction.cardFactors u * ‖χ (u : ZMod Q)‖)
          ≤ (∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0) * W_max :=
            mul_le_mul h1 h2 (mul_nonneg (mul_nonneg hwu.1 (by positivity)) (norm_nonneg _))
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        _ = _ := mul_comm _ _
    have hdvd_cnt : ∀ d : ℕ, 1 ≤ d →
        ((Finset.Ioc A B).filter (fun u => d ∣ u)).card ≤ (B - A) / d + 1 := by
      intro d hd
      have hcard_eq : ((Finset.Ioc A B).filter (fun u => d ∣ u)).card = (Finset.Ioc (A / d) (B / d)).card := by
        refine Finset.card_bij (fun u _ => u / d) ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huI, hdu⟩
          rcases Finset.mem_Ioc.mp huI with ⟨hAu, huB⟩
          have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdu
          refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right huB⟩
          by_contra hle; push Not at hle
          have h1 : d * (u / d) ≤ d * (A / d) := Nat.mul_le_mul_left d hle
          have h2 : d * (A / d) ≤ A := Nat.mul_div_le A d
          omega
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2
          have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2
          rw [← h1, ← h2, heq]
        · intro k hk
          rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
          have hA_lt : A < d * k := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hAk; rw [mul_comm] at this; exact this
          have hB_le : d * k ≤ B := (Nat.mul_le_mul_left d hkB).trans (Nat.mul_div_le B d)
          exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩, dvd_mul_right d k⟩,
            Nat.mul_div_cancel_left k (by omega)⟩
      rw [hcard_eq, Nat.card_Ioc]
      -- `B / d - A / d ≤ (B - A) / d + 1`
      have h1 : B / d ≤ (B - A) / d + A / d + 1 := by
        have hB : B = (B - A) + A := (Nat.sub_add_cancel hAB).symm
        have hlt1 : B - A < ((B - A) / d + 1) * d := by
          have := Nat.lt_div_mul_add (a := B - A) (by omega : 0 < d); linarith
        have hlt2 : A < (A / d + 1) * d := by
          have := Nat.lt_div_mul_add (a := A) (by omega : 0 < d); linarith
        have hsum : B < ((B - A) / d + A / d + 2) * d := by nlinarith
        have hdiv := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsum)
        omega
      exact Nat.sub_le_of_le_add (by omega)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * R) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmult : ∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) := by
      rw [le_div_iff₀ hfac_pos, mul_comm]
      have hrew_prod : ∀ s ∈ P.powersetCard (2 * R),
          (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := fun s _ => by
        rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ => (one_div _).symm
      rw [Finset.sum_congr rfl hrew_prod]
      exact sum_powersetCard_prod_le (fun _ _ => by positivity) (2 * R)
    calc ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
            (((if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) - B_ind u : ℝ) : ℂ) *
              ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))‖
        ≤ ∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)),
            W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ ≤ ∑ u ∈ Finset.Ioc A B,
            W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      _ = W_max * ∑ s ∈ P.powersetCard (2 * R),
            (((Finset.Ioc A B).filter (fun u => (∏ p ∈ s, p) ∣ u)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_filter]; simp
      _ ≤ W_max * ∑ s ∈ P.powersetCard (2 * R),
            (((B - A : ℕ) : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
          have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp =>
            (hP p ((Finset.mem_powersetCard.mp hs).1 hp)).1.one_le
          have h1 : (((Finset.Ioc A B).filter (fun u => (∏ p ∈ s, p) ∣ u)).card : ℝ) ≤
              (((B - A) / (∏ p ∈ s, p) : ℕ) : ℝ) + 1 := by exact_mod_cast hdvd_cnt (∏ p ∈ s, p) hd1
          have h2 : (((B - A) / (∏ p ∈ s, p) : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hd1)]
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (B - A) (∏ p ∈ s, p))
          linarith
      _ = W_max * (((B - A : ℕ) : ℝ) * (∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
            ((P.powersetCard (2 * R)).card : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 2; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ W_max * (((B - A : ℕ) : ℝ) * ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
            ((P.powersetCard (2 * R)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (Nat.cast_nonneg _)) le_rfl) hW
      _ = _ := by ring
  -- Step 2: Bound `‖Main_sum‖` by swapping `s ∈ S_bonf` outside and calling `hNP`
  have hmain_le : ‖Main_sum‖ ≤ C_np * (S_bonf.card : ℝ) * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
    have hswap : Main_sum = ∑ s ∈ S_bonf, (-1 : ℂ) ^ s.card *
        ∑ u ∈ ((Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))).filter (fun u => (∏ p ∈ s, p) ∣ u),
          (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q) := by
      dsimp only [Main_sum, B_ind]
      simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter (s := (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u)))]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [mul_assoc]
    rw [hswap]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s ∈ S_bonf,
          ‖(-1 : ℂ) ^ s.card *
            ∑ u ∈ ((Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))).filter (fun u => (∏ p ∈ s, p) ∣ u),
              (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖
        ≤ ∑ _s ∈ S_bonf, C_np * W_max * (N : ℝ) ^ (89 / 100 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have hsP : s ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
          set r := ∏ p ∈ s, p
          have hr1 : 1 ≤ r := Finset.one_le_prod fun p hp => (hP p (hsP hp)).1.one_le
          have hr_copN : r.Coprime N := Nat.Coprime.prod_left fun p hp => (hP p (hsP hp)).2.2
          have hr_odd : Odd r := by
            rw [Nat.odd_iff]
            have h2nd : ¬ 2 ∣ r := by
              intro h2r
              obtain ⟨p, hp, h2p⟩ := prime_dvd_finset_prod' Nat.prime_two h2r
              have hp_gt2 := (hP p (hsP hp)).2.1
              have hpeq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p (hsP hp)).1).mp h2p
              omega
            omega
          -- Re-index `u = r * u'` for `u' ∈ (Ioc (A / r) (B / r)).filter (fun u' => u'.Coprime N ∧ Even (N * u'))`
          have hbij : (∑ u ∈ ((Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u))).filter (fun u => r ∣ u),
                (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
              (z_c ^ ArithmeticFunction.cardFactors r * χ (r : ZMod Q)) *
                ∑ u' ∈ (Finset.Ioc (A / r) (B / r)).filter (fun u' => u'.Coprime N ∧ Even (N * u')),
                  (w (r * u') : ℂ) * z_c ^ ArithmeticFunction.cardFactors u' * χ (u' : ZMod Q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun u _ => u / r) ?_ ?_ ?_ ?_
            · intro u hu
              rcases Finset.mem_filter.mp hu with ⟨hu1, hru⟩
              rcases Finset.mem_filter.mp hu1 with ⟨huI, huN, huEv⟩
              rcases Finset.mem_Ioc.mp huI with ⟨hAu, huB⟩
              have hmul : r * (u / r) = u := Nat.mul_div_cancel' hru
              have hA_lt : A / r < u / r := by
                by_contra hle; push Not at hle
                have h1 : r * (u / r) ≤ r * (A / r) := Nat.mul_le_mul_left r hle
                have h2 : r * (A / r) ≤ A := Nat.mul_div_le A r
                omega
              have hcop' : (u / r).Coprime N := (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ huN)).2
              have hev' : Even (N * (u / r)) := by
                have h1 : Even (r * (N * (u / r))) := by
                  have : r * (N * (u / r)) = N * u := by rw [mul_left_comm, hmul]
                  rwa [this]
                rcases (Nat.even_mul.mp h1) with hr_ev | hnu_ev
                · exact absurd hr_ev (Nat.not_even_iff_odd.mpr hr_odd)
                · exact hnu_ev
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA_lt, Nat.div_le_div_right huB⟩, hcop', hev'⟩
            · intro u₁ hu₁ u₂ hu₂ heq
              have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2
              have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2
              rw [← h1, ← h2, heq]
            · intro u' hu'
              rcases Finset.mem_filter.mp hu' with ⟨hu'I, hu'N, hu'Ev⟩
              rcases Finset.mem_Ioc.mp hu'I with ⟨hAu', hu'B⟩
              have hA_lt : A < r * u' := by
                have := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp hAu'; rw [mul_comm] at this; exact this
              have hB_le : r * u' ≤ B := (Nat.mul_le_mul_left r hu'B).trans (Nat.mul_div_le B r)
              have hev : Even (N * (r * u')) := by
                have : N * (r * u') = r * (N * u') := by ring
                rw [this]; exact hu'Ev.mul_left r
              exact ⟨r * u', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩, hr_copN.mul_left hu'N, hev⟩, dvd_mul_right r u'⟩,
                Nat.mul_div_cancel_left u' (by omega)⟩
            · intro u hu
              rcases Finset.mem_filter.mp hu with ⟨hu1, hru⟩
              have huI := (Finset.mem_filter.mp hu1).1
              have hmul : r * (u / r) = u := Nat.mul_div_cancel' hru
              have hu_pos : 0 < u := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp huI).1
              have hu'_ne : u / r ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
              have hcf : ArithmeticFunction.cardFactors u =
                  ArithmeticFunction.cardFactors r + ArithmeticFunction.cardFactors (u / r) := by
                conv_lhs => rw [← hmul]
                exact ArithmeticFunction.cardFactors_mul (by omega) hu'_ne
              have hch : χ (u : ZMod Q) = χ (r : ZMod Q) * χ ((u / r : ℕ) : ZMod Q) := by
                conv_lhs => rw [← hmul]; rw [Nat.cast_mul, map_mul]
              rw [hmul, hcf, pow_add, hch]; ring
          rw [hbij, norm_mul]
          have hfac_le : ‖z_c ^ ArithmeticFunction.cardFactors r * χ (r : ZMod Q)‖ ≤ 1 := by
            rw [norm_mul, norm_pow]
            have ha := pow_le_one₀ (norm_nonneg z_c) hz (n := ArithmeticFunction.cardFactors r)
            have hb := DirichletCharacter.norm_le_one χ (r : ZMod Q)
            nlinarith [norm_nonneg (χ (r : ZMod Q))]
          refine (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)).trans ?_
          rw [one_mul]
          have hmap_mem : ∀ u' ∈ Finset.Ioc (A / r) (B / r), r * u' ∈ Finset.Ioc A B := by
            intro u' hu'
            rcases Finset.mem_Ioc.mp hu' with ⟨hAu', hu'B⟩
            have hA_lt : A < r * u' := by
              have := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp hAu'; rw [mul_comm] at this; exact this
            have hB_le : r * u' ≤ B := (Nat.mul_le_mul_left r hu'B).trans (Nat.mul_div_le B r)
            exact Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩
          have hw'_mono : MonotoneOn (fun u' => w (r * u')) (Finset.Ioc (A / r) (B / r) : Set ℕ) ∨
              AntitoneOn (fun u' => w (r * u')) (Finset.Ioc (A / r) (B / r) : Set ℕ) := by
            rcases hw_mono with hm | ha
            · exact Or.inl fun x hx y hy hxy => hm (hmap_mem x hx) (hmap_mem y hy) (Nat.mul_le_mul_left r hxy)
            · exact Or.inr fun x hx y hy hxy => ha (hmap_mem x hx) (hmap_mem y hy) (Nat.mul_le_mul_left r hxy)
          exact hNP z_c hz N Q χ hχ hN (A / r) (B / r) (Nat.div_le_div_right hAB)
            ((Nat.div_le_self B r).trans hBN) (fun u' => w (r * u')) W_max hW
            (fun u' hu' => hw_bd (r * u') (hmap_mem u' hu')) hw'_mono
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Combine Step 1 and Step 2 by triangle inequality
  have htri := norm_le_norm_add_norm_sub'
    (∑ u ∈ (Finset.Ioc A B).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ ∀ p ∈ P, ¬ p ∣ u),
      (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))
    Main_sum
  linarith [htri, hdiff_le, hmain_le]

end

end KcOmegaTargetModmV2.CharProgZ
