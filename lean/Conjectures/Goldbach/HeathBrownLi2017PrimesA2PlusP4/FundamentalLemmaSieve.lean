import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.ComparisonSequenceWeighted

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-!
# Fundamental Lemma of the Combinatorial Sieve (Brun's Pure Sieve)

Compares the sifted sums of `repCount X` and `compSeq X` over `siftSet X z`
via Brun's pure sieve (Bonferroni inclusion-exclusion truncated at level `2k` and `2k+1`).
Because `repCount X` and `compSeq X` share the exact local density `rho d / d` and
total mass `mainTermA X`, the main sieve sums up to `omega(d) <= 2k` cancel identically,
leaving only the single layer `omega(d) = 2k + 1` plus the two Type I error sums.
-/

/-- Every integer represented by `oddPrimePairs X` is odd, so `repCount X n = 0` for even `n`. -/
lemma repCount_eq_zero_of_even {X n : ℕ} (hn : 2 ∣ n) : repCount X n = 0 := by
  unfold repCount
  rw [Finset.card_eq_zero]
  ext ap
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨hap, hsum⟩
  simp only [oddPrimePairs, Finset.mem_filter] at hap
  rcases hap.2 with ⟨heven, hprime, hne2, _, _⟩
  have hp_odd : Odd ap.2 := hprime.odd_of_ne_two hne2
  have ha2_even : Even (ap.1 ^ 2) := heven.pow_of_ne_zero (by norm_num)
  have hp4_odd : Odd (ap.2 ^ 4) := hp_odd.pow
  have hsum_odd : Odd (ap.1 ^ 2 + ap.2 ^ 4) := by
    rcases ha2_even with ⟨k, hk⟩
    rcases hp4_odd with ⟨m, hm⟩
    exact ⟨k + m, by omega⟩
  rw [hsum] at hsum_odd
  rcases hsum_odd with ⟨m, hm⟩
  rcases hn with ⟨t, ht⟩
  omega

/-- `compSeq X n = 0` for every even `n`. -/
lemma compSeq_eq_zero_of_even {X n : ℕ} (hn : 2 ∣ n) : compSeq X n = 0 := by
  unfold compSeq compWeightRaw
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [if_neg hn0]
    rcases hn with ⟨k, rfl⟩
    have hrho : rhoCM (2 * k) = 0 := by
      rw [rhoCM_mul, rhoCM_prime Nat.prime_two]
      simp
    simp [hrho]

/-- Alternating sum of binomial coefficients:
sum_{j=0}^r (-1)^j * C(m, j) = (-1)^r * C(m - 1, r) for m >= 1. -/
lemma alt_sum_choose_eq {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) =
      (-1 : ℤ) ^ r * (Nat.choose (m - 1) r : ℤ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
    ring

/-- Brun's pure sieve (Bonferroni) upper and lower bounds for the empty-set indicator
of a finite set `S`. -/
lemma brun_pure_sieve_subset_bounds (S : Finset ℕ) (k : ℕ) :
    (∑ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * k + 1), (-1 : ℝ) ^ T.card) ≤
      (if S = ∅ then (1 : ℝ) else 0) ∧
    (if S = ∅ then (1 : ℝ) else 0) ≤
      (∑ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * k), (-1 : ℝ) ^ T.card) := by
  have hsum_eq : ∀ r : ℕ,
      ∑ T ∈ S.powerset.filter (fun T => T.card ≤ r), (-1 : ℝ) ^ T.card =
        ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) := by
    intro r
    have hmap : ∀ T ∈ S.powerset.filter (fun T => T.card ≤ r), T.card ∈ Finset.range (r + 1) := by
      intro T hT
      simp only [Finset.mem_filter] at hT
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl
    intro j hj
    have hfilt : (S.powerset.filter (fun T => T.card ≤ r)).filter (fun T => T.card = j) =
        S.powersetCard j := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.mem_range] at hj ⊢
      constructor
      · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, by omega⟩, hcard⟩
    rw [hfilt]
    have hconst : ∀ T ∈ S.powersetCard j, (-1 : ℝ) ^ T.card = (-1 : ℝ) ^ j := by
      intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]
  rw [hsum_eq (2 * k + 1), hsum_eq (2 * k)]
  by_cases hS : S = ∅
  · subst hS
    simp only [Finset.card_empty, ↓reduceIte]
    have hzero : ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ) = 1 := by
      intro r
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [this]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [hzero (2 * k + 1), hzero (2 * k)]
    exact ⟨le_rfl, le_rfl⟩
  · rw [if_neg hS]
    have hm : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hcast : ∀ r : ℕ,
        ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) =
          (-1 : ℝ) ^ r * (Nat.choose (S.card - 1) r : ℝ) := by
      intro r
      have hz := alt_sum_choose_eq hm r
      have hr : ((∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (Nat.choose S.card j : ℤ) : ℤ) : ℝ) =
          (((-1 : ℤ) ^ r * (Nat.choose (S.card - 1) r : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz
      push_cast at hr
      exact hr
    rw [hcast (2 * k + 1), hcast (2 * k)]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hodd, heven]
    constructor
    · have : (0 : ℝ) ≤ (Nat.choose (S.card - 1) (2 * k + 1) : ℝ) := Nat.cast_nonneg _
      linarith
    · have : (0 : ℝ) ≤ (Nat.choose (S.card - 1) (2 * k) : ℝ) := Nat.cast_nonneg _
      linarith

/-- Elementary symmetric sum bound: for any nonnegative weights `w : ℕ → ℝ` on a finite set `P`,
the sum of products over all `r`-subsets of `P` is at most `(sum_{p in P} w p)^r / r!`. -/
lemma sum_powersetCard_prod_le (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (r : ℕ) :
    ∑ T ∈ P.powersetCard r, (∏ p ∈ T, w p) ≤ (∑ p ∈ P, w p) ^ r / (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hfac_pos : (0 : ℝ) < ((r + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r + 1)
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    -- Double-count pairs (T, p) with T in P.powersetCard (r+1) and p in T
    have hdouble : ((r + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (r + 1), (∏ p ∈ T, w p) =
        ∑ p ∈ P, w p * ∑ T' ∈ (P.erase p).powersetCard r, (∏ q ∈ T', w q) := by
      have hlhs : ((r + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (r + 1), (∏ p ∈ T, w p) =
          ∑ T ∈ P.powersetCard (r + 1), ∑ _p ∈ T, (∏ q ∈ T, w q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T hT
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hT).2]
      rw [hlhs]
      -- Swap order using sigma bijections
      set A := (P.powersetCard (r + 1)).sigma (fun T => T)
      set B := P.sigma (fun p => (P.erase p).powersetCard r)
      have hA : ∑ T ∈ P.powersetCard (r + 1), ∑ _p ∈ T, (∏ q ∈ T, w q) =
          ∑ x ∈ A, ∏ q ∈ x.1, w q := Finset.sum_sigma' _ _ _
      have hB : ∑ p ∈ P, w p * ∑ T' ∈ (P.erase p).powersetCard r, (∏ q ∈ T', w q) =
          ∑ y ∈ B, w y.1 * ∏ q ∈ y.2, w q := by
        calc ∑ p ∈ P, w p * ∑ T' ∈ (P.erase p).powersetCard r, (∏ q ∈ T', w q)
            = ∑ p ∈ P, ∑ T' ∈ (P.erase p).powersetCard r, w p * ∏ q ∈ T', w q := by
                apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
          _ = ∑ y ∈ B, w y.1 * ∏ q ∈ y.2, w q := Finset.sum_sigma' _ _ _
      rw [hA, hB]
      refine Finset.sum_bij (fun x _ => (⟨x.2, x.1.erase x.2⟩ : Σ _ : ℕ, Finset ℕ)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [A, B, Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
        refine ⟨hx.1.1 hx.2, ?_, ?_⟩
        · intro q hq
          rw [Finset.mem_erase] at hq ⊢
          exact ⟨hq.1, hx.1.1 hq.2⟩
        · rw [Finset.card_erase_of_mem hx.2, hx.1.2]; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [A, Finset.mem_sigma] at hx₁ hx₂
        have h2 : x₁.2 = x₂.2 := congrArg Sigma.fst heq
        have herase : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := by
          have h := congrArg Sigma.snd heq
          simpa using h
        have h1 : x₁.1 = x₂.1 := by
          rw [← Finset.insert_erase hx₁.2, ← Finset.insert_erase hx₂.2, herase, h2]
        cases x₁; cases x₂; simp only at h1 h2; subst h1; subst h2; rfl
      · intro y hy
        simp only [B, Finset.mem_sigma, Finset.mem_powersetCard] at hy
        have hnotmem : y.1 ∉ y.2 := fun h => (Finset.mem_erase.mp (hy.2.1 h)).1 rfl
        refine ⟨⟨insert y.1 y.2, y.1⟩, ?_, ?_⟩
        · simp only [A, Finset.mem_sigma, Finset.mem_powersetCard]
          refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self y.1 y.2⟩
          · intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq2
            · exact hy.1
            · exact (Finset.mem_erase.mp (hy.2.1 hq2)).2
          · rw [Finset.card_insert_of_notMem hnotmem, hy.2.2]
        · cases y; simp [Finset.erase_insert hnotmem]
      · intro x hx
        simp only [A, Finset.mem_sigma] at hx
        exact (Finset.mul_prod_erase x.1 w hx.2).symm
    have hstep : ∑ p ∈ P, w p * ∑ T' ∈ (P.erase p).powersetCard r, (∏ q ∈ T', w q) ≤
        (∑ p ∈ P, w p) * ∑ T' ∈ P.powersetCard r, (∏ q ∈ T', w q) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (hw p hp)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro T' hT'
        simp only [Finset.mem_powersetCard] at hT' ⊢
        exact ⟨hT'.1.trans (Finset.erase_subset p P), hT'.2⟩
      · intro T' hT' _
        exact Finset.prod_nonneg (fun q hq => hw q ((Finset.mem_powersetCard.mp hT').1 hq))
    have hle_mul : ((r + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (r + 1), (∏ p ∈ T, w p) ≤
        (∑ p ∈ P, w p) ^ (r + 1) / (r.factorial : ℝ) := by
      have hS_nn : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hw
      calc ((r + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (r + 1), (∏ p ∈ T, w p)
          = ∑ p ∈ P, w p * ∑ T' ∈ (P.erase p).powersetCard r, (∏ q ∈ T', w q) := hdouble
        _ ≤ (∑ p ∈ P, w p) * ∑ T' ∈ P.powersetCard r, (∏ q ∈ T', w q) := hstep
        _ ≤ (∑ p ∈ P, w p) * ((∑ p ∈ P, w p) ^ r / (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left ih hS_nn
        _ = (∑ p ∈ P, w p) ^ (r + 1) / (r.factorial : ℝ) := by rw [pow_succ']; ring
    rw [le_div_iff₀ hfac_pos]
    have hfac_eq : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hr_fac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    rw [hfac_eq, ← mul_assoc, mul_comm _ ((r + 1 : ℕ) : ℝ), mul_assoc]
    have h2 := (le_div_iff₀ hr_fac_pos).mp hle_mul
    linarith

/-- Odd primes strictly less than `z`. -/
def oddPrimesLt (z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (z - 1)).filter Nat.Prime

/-- Product of a finite set of odd primes is odd, squarefree, and bounded by `z ^ T.card`. -/
lemma prod_oddPrimesLt_props {z : ℕ} {T : Finset ℕ} (hT : T ⊆ oddPrimesLt z) :
    Odd (∏ p ∈ T, p) ∧ Squarefree (∏ p ∈ T, p) ∧ 1 ≤ (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ z ^ T.card := by
  have hpr : ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p ∧ p < z := by
    intro p hp
    have hmem := hT hp
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hmem
    exact ⟨hmem.2, hmem.1.1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Odd
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_pr := hpr a (Finset.mem_insert_self a s)
      have ha_odd : Odd a := ha_pr.1.odd_of_ne_two (by omega)
      exact ha_odd.mul (ih (fun p hp => hT (Finset.mem_insert_of_mem hp))
        (fun p hp => hpr p (Finset.mem_insert_of_mem hp)))
  · -- Squarefree
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_pr := (hpr a (Finset.mem_insert_self a s)).1
      have hs_sqf := ih (fun p hp => hT (Finset.mem_insert_of_mem hp))
        (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_pr := (hpr p (Finset.mem_insert_of_mem hp)).1
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (Nat.coprime_primes ha_pr hp_pr).mpr hne
      exact (Nat.squarefree_mul hcop).mpr ⟨ha_pr.squarefree, hs_sqf⟩
  · -- >= 1
    exact Finset.prod_pos (fun p hp => (hpr p hp).1.pos)
  · -- <= z ^ T.card
    calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, z := Finset.prod_le_prod' (fun p hp => (hpr p hp).2.2.le)
      _ = z ^ T.card := by rw [Finset.prod_const]

/-- Injectivity of the product map on subsets of `oddPrimesLt z`. -/
lemma prod_oddPrimesLt_inj {z : ℕ} :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) ((oddPrimesLt z).powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  have hpr1 : ∀ p ∈ T₁, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hT₁ hp)).2
  have hpr2 : ∀ p ∈ T₂, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hT₂ hp)).2
  have hprime_dvd_prod : ∀ (p : ℕ) (S : Finset ℕ), Nat.Prime p →
      p ∣ (∏ q ∈ S, q) → ∃ q ∈ S, p ∣ q := by
    intro p S hp
    induction S using Finset.induction_on with
    | empty => intro h; simp at h; exact absurd h hp.ne_one
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · rcases ih h2 with ⟨q, hq, hpq⟩
        exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
  dsimp only at heq
  ext p
  constructor
  · intro hp
    have hdvd : p ∣ ∏ q ∈ T₂, q := by rw [← heq]; exact Finset.dvd_prod_of_mem id hp
    rcases hprime_dvd_prod p T₂ (hpr1 p hp) hdvd with ⟨q, hq, hpq⟩
    have hqp : p = q := ((hpr2 q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hpr1 p hp).ne_one
    exact hqp ▸ hq
  · intro hp
    have hdvd : p ∣ ∏ q ∈ T₁, q := by rw [heq]; exact Finset.dvd_prod_of_mem id hp
    rcases hprime_dvd_prod p T₁ (hpr2 p hp) hdvd with ⟨q, hq, hpq⟩
    have hqp : p = q := ((hpr1 q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hpr2 p hp).ne_one
    exact hqp ▸ hq

/-- Divisibility by a product of distinct primes is equivalent to divisibility by each prime. -/
lemma prod_oddPrimesLt_dvd_iff {z n : ℕ} {T : Finset ℕ} (hT : T ⊆ oddPrimesLt z) :
    (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  have hpr : ∀ p ∈ T, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hT hp)).2
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_pr := hpr p (Finset.mem_insert_of_mem hp)
      exact (Nat.coprime_primes ha_pr hp_pr).mpr (fun h => ha (h ▸ hp))
    have hmul_iff : (a * ∏ p ∈ s, p) ∣ n ↔ a ∣ n ∧ (∏ p ∈ s, p) ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right a _).trans h, (dvd_mul_left _ a).trans h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    have hih : (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n :=
      ih (fun p hp => hT (Finset.mem_insert_of_mem hp))
        (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
    rw [hmul_iff, hih]
    simp

/-- Brun's pure sieve upper and lower bounds for any nonnegative sequence `f : ℕ → ℝ`
vanishing on even integers, summed over `siftSet X z`. -/
lemma brun_sift_sum_bounds {X z k : ℕ} (hz : 3 ≤ z) (f : ℕ → ℝ)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_even : ∀ n, 2 ∣ n → f n = 0) :
    (∑ T ∈ (oddPrimesLt z).powerset.filter (fun T => T.card ≤ 2 * k + 1),
        (-1 : ℝ) ^ T.card * ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (∏ p ∈ T, p) ∣ n), f n) ≤
      (∑ n ∈ siftSet X z, f n) ∧
    (∑ n ∈ siftSet X z, f n) ≤
      (∑ T ∈ (oddPrimesLt z).powerset.filter (fun T => T.card ≤ 2 * k),
        (-1 : ℝ) ^ T.card * ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (∏ p ∈ T, p) ∣ n), f n) := by
  -- Express sum over siftSet X z as sum over Icc 2 X of f n * 1_{S(n) = ∅}
  set S : ℕ → Finset ℕ := fun n => (oddPrimesLt z).filter (fun p => p ∣ n)
  have hmem_sift : ∀ n : ℕ, n ∈ siftSet X z ↔
      n ∈ Finset.Icc 2 X ∧ ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ n := by
    intro n; unfold siftSet; simp only [Finset.mem_filter]
  have hsift_eq : ∑ n ∈ siftSet X z, f n =
      ∑ n ∈ Finset.Icc 2 X, f n * (if S n = ∅ then (1 : ℝ) else 0) := by
    have h1 : ∑ n ∈ siftSet X z, f n =
        ∑ n ∈ Finset.Icc 2 X, if n ∈ siftSet X z then f n else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext n
      simp only [Finset.mem_filter]
      exact ⟨fun hn => ⟨(hmem_sift n).mp hn |>.1, hn⟩, fun h => h.2⟩
    rw [h1]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h2 : 2 ∣ n
    · rw [hf_even n h2, zero_mul]; split_ifs <;> rfl
    · have hiff : n ∈ siftSet X z ↔ S n = ∅ := by
        rw [hmem_sift n]
        constructor
        · rintro ⟨_, hall⟩
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          simp only [S, oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp
          exact hall p hp.1.2 (by omega) hp.2
        · intro hemp
          refine ⟨hn, ?_⟩
          intro q hq hqz hqn
          have hq_ne2 : q ≠ 2 := fun h => h2 (h ▸ hqn)
          have hq3 : 3 ≤ q := by have := hq.two_le; omega
          have hmem : q ∈ S n := by
            simp only [S, oddPrimesLt, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨⟨hq3, by omega⟩, hq⟩, hqn⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty q hmem
      split_ifs with hA hB hB
      · ring
      · exact absurd (hiff.mp hA) hB
      · exact absurd (hiff.mpr hB) hA
      · ring
  -- Swap sum identity for any level r
  have hswap : ∀ r : ℕ,
      ∑ n ∈ Finset.Icc 2 X, f n * (∑ T ∈ (S n).powerset.filter (fun T => T.card ≤ r), (-1 : ℝ) ^ T.card) =
        ∑ T ∈ (oddPrimesLt z).powerset.filter (fun T => T.card ≤ r),
          (-1 : ℝ) ^ T.card * ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (∏ p ∈ T, p) ∣ n), f n := by
    intro r
    have hinner : ∀ n ∈ Finset.Icc 2 X,
        f n * (∑ T ∈ (S n).powerset.filter (fun T => T.card ≤ r), (-1 : ℝ) ^ T.card) =
          ∑ T ∈ (oddPrimesLt z).powerset.filter (fun T => T.card ≤ r),
            if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card * f n else 0 := by
      intro n _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hsub_eq : ((oddPrimesLt z).powerset.filter (fun T => T.card ≤ r)).filter (fun T => (∏ p ∈ T, p) ∣ n) =
          (S n).powerset.filter (fun T => T.card ≤ r) := by
        ext T
        simp only [S, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨hTsub, hTcard⟩, hdvd⟩
          refine ⟨?_, hTcard⟩
          intro p hp
          exact Finset.mem_filter.mpr ⟨hTsub hp, (prod_oddPrimesLt_dvd_iff hTsub).mp hdvd p hp⟩
        · rintro ⟨hTsub, hTcard⟩
          have hTsub' : T ⊆ oddPrimesLt z := fun p hp => (Finset.mem_filter.mp (hTsub hp)).1
          refine ⟨⟨hTsub', hTcard⟩, (prod_oddPrimesLt_dvd_iff hTsub').mpr ?_⟩
          intro p hp
          exact (Finset.mem_filter.mp (hTsub hp)).2
      rw [hsub_eq]
      apply Finset.sum_congr rfl; intro T _; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hsift_eq, ← hswap (2 * k + 1), ← hswap (2 * k)]
  constructor
  · apply Finset.sum_le_sum; intro n _
    exact mul_le_mul_of_nonneg_left (brun_pure_sieve_subset_bounds (S n) k).1 (hf_nn n)
  · apply Finset.sum_le_sum; intro n _
    exact mul_le_mul_of_nonneg_left (brun_pure_sieve_subset_bounds (S n) k).2 (hf_nn n)

/-- Core comparison inequality from Brun's pure sieve:
for `z >= 3`, `k : ℕ`, and `D >= z^(2k+1)`, the difference between the sifted sums of
`repCount X` and `compSeq X` is bounded by the single layer `omega(d) = 2k + 1`
times `mainTermA X`, plus the two Type I error sums up to `D`. -/
theorem sift_sum_brun_comparison {X z k D : ℕ} (hz : 3 ≤ z) (hD : z ^ (2 * k + 1) ≤ D) :
    |(∑ n ∈ siftSet X z, (repCount X n : ℝ)) - (∑ n ∈ siftSet X z, compSeq X n)| ≤
      mainTermA X * ((∑ p ∈ oddPrimesLt z, (2 : ℝ) / (p : ℝ)) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ)) +
      (∑ d ∈ oddSqfModuli D,
        |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), repCount X n : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * mainTermA X|) +
      (∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), compSeq X n) -
          ((rho d : ℝ) / (d : ℝ)) * mainTermA X|) := by
  have hA := brun_sift_sum_bounds (X := X) (z := z) (k := k) hz (fun n => (repCount X n : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun n hn => by rw [repCount_eq_zero_of_even hn]; simp)
  have hB := brun_sift_sum_bounds (X := X) (z := z) (k := k) hz (fun n => compSeq X n)
    (fun n => compSeq_nonneg X n) (fun n hn => compSeq_eq_zero_of_even hn)
  set P := oddPrimesLt z
  set L_odd := P.powerset.filter (fun T => T.card ≤ 2 * k + 1)
  set L_even := P.powerset.filter (fun T => T.card ≤ 2 * k)
  set ErrA := ∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), repCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * mainTermA X|
  set ErrB := ∑ d ∈ oddSqfModuli D,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), compSeq X n) -
        ((rho d : ℝ) / (d : ℝ)) * mainTermA X|
  set MainSum : Finset (Finset ℕ) → ℝ := fun L =>
      ∑ T ∈ L, (-1 : ℝ) ^ T.card * (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * mainTermA X)
  -- Helper: error between Brun sum over L and MainSum L is at most Err
  have hL_sub_odd : ∀ L : Finset (Finset ℕ), L ⊆ L_odd →
      L.image (fun T => ∏ p ∈ T, p) ⊆ oddSqfModuli D := by
    intro L hL d hd
    rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
    have hT' := Finset.mem_filter.mp (hL hT)
    have hsub := Finset.mem_powerset.mp hT'.1
    have hprops := prod_oddPrimesLt_props hsub
    have hpow_le : z ^ T.card ≤ D :=
      (Nat.pow_le_pow_right (by omega : 0 < z) hT'.2).trans hD
    simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hprops.2.2.1, hprops.2.2.2.trans hpow_le⟩, hprops.1, hprops.2.1⟩
  have hL_inj : ∀ L : Finset (Finset ℕ), L ⊆ L_odd →
      Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (L : Set (Finset ℕ)) := by
    intro L hL
    exact prod_oddPrimesLt_inj.mono (fun T hT => Finset.mem_coe.mpr (Finset.mem_filter.mp (hL hT)).1)
  have herr_bound : ∀ (f : ℕ → ℝ) (L : Finset (Finset ℕ)), L ⊆ L_odd →
      |(∑ T ∈ L, (-1 : ℝ) ^ T.card * ∑ n ∈ (Finset.Icc 2 X).filter (fun n => (∏ p ∈ T, p) ∣ n), f n) -
        MainSum L| ≤
      ∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
          ((rho d : ℝ) / (d : ℝ)) * mainTermA X| := by
    intro f L hL
    set g : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
    set F : ℕ → ℝ := fun d =>
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), f n) -
        ((rho d : ℝ) / (d : ℝ)) * mainTermA X|
    dsimp only [MainSum]
    rw [← Finset.sum_sub_distrib]
    have hstep1 : |∑ T ∈ L, ((-1 : ℝ) ^ T.card * (∑ n ∈ (Finset.Icc 2 X).filter (fun n => g T ∣ n), f n) -
          (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * mainTermA X))| ≤
        ∑ T ∈ L, F (g T) := by
      calc |∑ T ∈ L, ((-1 : ℝ) ^ T.card * (∑ n ∈ (Finset.Icc 2 X).filter (fun n => g T ∣ n), f n) -
              (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * mainTermA X))|
          ≤ ∑ T ∈ L, |(-1 : ℝ) ^ T.card * (∑ n ∈ (Finset.Icc 2 X).filter (fun n => g T ∣ n), f n) -
              (-1 : ℝ) ^ T.card * (((rho (g T) : ℝ) / ((g T : ℕ) : ℝ)) * mainTermA X)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ T ∈ L, F (g T) := by
              apply Finset.sum_congr rfl; intro T _
              dsimp only [F]
              rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hstep2 : ∑ T ∈ L, F (g T) = ∑ d ∈ L.image g, F d :=
      (Finset.sum_image (fun T₁ hT₁ T₂ hT₂ h => hL_inj L hL hT₁ hT₂ h)).symm
    have hstep3 : ∑ d ∈ L.image g, F d ≤ ∑ d ∈ oddSqfModuli D, F d :=
      Finset.sum_le_sum_of_subset_of_nonneg (hL_sub_odd L hL) (fun _ _ _ => abs_nonneg _)
    exact hstep1.trans (hstep2.le.trans hstep3)
  have hLeven_sub : L_even ⊆ L_odd := by
    intro T hT
    simp only [L_even, L_odd, Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, by omega⟩
  -- Difference MainSum L_even - MainSum L_odd is the single layer T.card = 2k + 1
  have hlayer_diff : MainSum L_even - MainSum L_odd =
      mainTermA X * ∑ T ∈ P.powersetCard (2 * k + 1),
        ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
    dsimp only [MainSum]
    have hsdiff : L_odd \ L_even = P.powersetCard (2 * k + 1) := by
      ext T
      simp only [L_odd, L_even, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, hle⟩, hnot⟩
        exact ⟨hsub, by by_contra hne; exact hnot ⟨hsub, by omega⟩⟩
      · rintro ⟨hsub, heq⟩
        exact ⟨⟨hsub, by omega⟩, fun h => by omega⟩
    rw [← Finset.sum_sdiff hLeven_sub, hsdiff]
    have hsub_eq : (∑ T ∈ L_even, (-1 : ℝ) ^ T.card *
          (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * mainTermA X)) -
        ((∑ T ∈ P.powersetCard (2 * k + 1), (-1 : ℝ) ^ T.card *
          (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * mainTermA X)) +
        ∑ T ∈ L_even, (-1 : ℝ) ^ T.card *
          (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * mainTermA X)) =
        -(∑ T ∈ P.powersetCard (2 * k + 1), (-1 : ℝ) ^ T.card *
          (((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * mainTermA X)) := by ring
    rw [hsub_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hodd]; ring
  -- Bound the single layer by (sum_{p in P} 2/p)^(2k+1) / (2k+1)!
  have hlayer_le : ∑ T ∈ P.powersetCard (2 * k + 1),
        ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) ≤
      (∑ p ∈ P, (2 : ℝ) / (p : ℝ)) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    have hterm : ∀ T ∈ P.powersetCard (2 * k + 1),
        ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) ≤ ∏ p ∈ T, ((2 : ℝ) / (p : ℝ)) := by
      intro T hT
      have hsub := (Finset.mem_powersetCard.mp hT).1
      have hprops := prod_oddPrimesLt_props hsub
      have hrho_prod : (rho (∏ p ∈ T, p) : ℝ) ≤ ∏ _p ∈ T, (2 : ℝ) := by
        rw [← rhoCM_eq_rho_of_odd_sqf hprops.1 hprops.2.1]
        have hcm_prod : ∀ s : Finset ℕ, s ⊆ P → (rhoCM (∏ p ∈ s, p) : ℝ) ≤ ∏ _p ∈ s, (2 : ℝ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp [rhoCM_one]
          | @insert a t ha ih =>
            intro hst
            rw [Finset.prod_insert ha, Finset.prod_insert ha, rhoCM_mul, Nat.cast_mul]
            have ha_pr : Nat.Prime a := (Finset.mem_filter.mp (hst (Finset.mem_insert_self a t))).2
            have ha_le : (rhoCM a : ℝ) ≤ 2 := by
              rw [rhoCM_prime ha_pr]; split_ifs <;> norm_num
            exact mul_le_mul ha_le (ih (fun p hp => hst (Finset.mem_insert_of_mem hp)))
              (Nat.cast_nonneg _) (by norm_num)
        exact hcm_prod T hsub
      rw [Finset.prod_div_distrib, ← Nat.cast_prod]
      exact div_le_div_of_nonneg_right hrho_prod (Nat.cast_nonneg _)
    calc ∑ T ∈ P.powersetCard (2 * k + 1), ((rho (∏ p ∈ T, p) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))
        ≤ ∑ T ∈ P.powersetCard (2 * k + 1), ∏ p ∈ T, ((2 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum hterm
      _ ≤ (∑ p ∈ P, (2 : ℝ) / (p : ℝ)) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
          sum_powersetCard_prod_le P (fun p => (2 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) (2 * k + 1)
  have hmain_nn : 0 ≤ mainTermA X := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hdiff_le : MainSum L_even - MainSum L_odd ≤
      mainTermA X * ((∑ p ∈ P, (2 : ℝ) / (p : ℝ)) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
    rw [hlayer_diff]
    exact mul_le_mul_of_nonneg_left hlayer_le hmain_nn
  -- Combine upper and lower bounds for A - B and B - A
  have herrA_even := herr_bound (fun n => (repCount X n : ℝ)) L_even hLeven_sub
  have herrA_odd := herr_bound (fun n => (repCount X n : ℝ)) L_odd subset_rfl
  have herrB_even := herr_bound (fun n => compSeq X n) L_even hLeven_sub
  have herrB_odd := herr_bound (fun n => compSeq X n) L_odd subset_rfl
  have hcast_errA : ∑ d ∈ oddSqfModuli D,
        |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), (repCount X n : ℝ)) -
          ((rho d : ℝ) / (d : ℝ)) * mainTermA X| = ErrA := by
    apply Finset.sum_congr rfl; intro d _
    rw [Nat.cast_sum]
  rw [hcast_errA] at herrA_even herrA_odd
  have hA_ub : ∑ n ∈ siftSet X z, (repCount X n : ℝ) ≤ MainSum L_even + ErrA := by
    linarith [hA.2, (abs_le.mp herrA_even).2]
  have hA_lb : MainSum L_odd - ErrA ≤ ∑ n ∈ siftSet X z, (repCount X n : ℝ) := by
    linarith [hA.1, (abs_le.mp herrA_odd).1]
  have hB_ub : ∑ n ∈ siftSet X z, compSeq X n ≤ MainSum L_even + ErrB := by
    linarith [hB.2, (abs_le.mp herrB_even).2]
  have hB_lb : MainSum L_odd - ErrB ≤ ∑ n ∈ siftSet X z, compSeq X n := by
    linarith [hB.1, (abs_le.mp herrB_odd).1]
  rw [abs_le]
  constructor <;> linarith

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
