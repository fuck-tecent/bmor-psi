import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic

open scoped BigOperators Classical
open Finset Filter Topology GaussianChen ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Divisor Bound and Counting Roots of `r^2 ≡ -1 (mod d)` -/

/-- Helper: rpow of a finite product of nonnegative reals. -/
lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hf a (Finset.mem_cons_self a s))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]

/-- Helper: sum over a `biUnion` of a nonnegative function is bounded by the double sum. -/
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have hsub : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := (Finset.union_sdiff_self_eq_union).symm
      rw [hsub, Finset.sum_union Finset.disjoint_sdiff]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x _ _ => hf x)
    linarith

/-- Elementary divisor bound: for any `ε > 0`, `∃ C > 0`, `∀ n ≥ 1`, `(Nat.divisors n).card ≤ C * n ^ ε`. -/
lemma card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hbase : ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℕ, B ≤ p → (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    have ht : Tendsto (fun x : ℝ => x ^ ε) atTop atTop := tendsto_rpow_atTop hε
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (ht.eventually (eventually_ge_atTop (2 : ℝ)))
    refine ⟨max 2 ⌈M⌉₊, le_max_left _ _, fun p hp => ?_⟩
    exact hM (p : ℝ) ((Nat.le_ceil M).trans (by exact_mod_cast le_trans (le_max_right _ _) hp))
  obtain ⟨B, hB2, hB⟩ := hbase
  have h2k_le : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      have hm : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast at ih ⊢
      linarith
  have hpow_rpow : ∀ p k : ℕ, ((p ^ k : ℕ) : ℝ) ^ ε = ((p : ℝ) ^ ε) ^ k := by
    intro p k
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((p : ℝ) ^ ε) k, ← Real.rpow_mul (by positivity), mul_comm]
  have hprime_large : ∀ p k : ℕ, Nat.Prime p → B ≤ p →
      ((k + 1 : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
    intro p k hp hBp
    rw [hpow_rpow]
    exact (h2k_le k).trans (pow_le_pow_left₀ (by norm_num) (hB p hBp) k)
  have hprime_small : ∃ M : ℝ, 1 ≤ M ∧ ∀ p k : ℕ, Nat.Prime p →
      ((k + 1 : ℕ) : ℝ) ≤ M * ((p ^ k : ℕ) : ℝ) ^ ε := by
    have h2eps : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
    set δ := (2 : ℝ) ^ ε - 1 with hδ_def
    have hδ : 0 < δ := sub_pos.2 h2eps
    refine ⟨max 1 (1 / δ + 1), le_max_left _ _, fun p k hp => ?_⟩
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpe : (1 : ℝ) + δ ≤ (p : ℝ) ^ ε := by
      have : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
      linarith
    have hbern : (1 : ℝ) + (k : ℝ) * δ ≤ ((p : ℝ) ^ ε) ^ k := by
      have h1 : (1 : ℝ) + (k : ℝ) * δ ≤ (1 + δ) ^ k := one_add_mul_le_pow (by linarith) k
      exact h1.trans (pow_le_pow_left₀ (by linarith) hpe k)
    rw [hpow_rpow]
    have hMge : 1 / δ + 1 ≤ max 1 (1 / δ + 1) := le_max_right _ _
    have h1le : (1 : ℝ) ≤ ((p : ℝ) ^ ε) ^ k := one_le_pow₀ (by linarith)
    have hk_le : (k : ℝ) ≤ (1 / δ) * ((p : ℝ) ^ ε) ^ k := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
      linarith
    push_cast
    nlinarith
  obtain ⟨M, hM1, hM⟩ := hprime_small
  let C : ℝ := M ^ B
  refine ⟨C, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hn_fac : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.cast_prod]
    rfl
  have hn_rpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε := by
    rw [hn_fac, finset_prod_rpow _ _ (fun _ _ => by positivity)]
  rw [hn_rpow]
  have hsplit : n.primeFactors =
      n.primeFactors.filter (fun p => p < B) ∪ n.primeFactors.filter (fun p => ¬ p < B) :=
    (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint (n.primeFactors.filter (fun p => p < B))
      (n.primeFactors.filter (fun p => ¬ p < B)) :=
    Finset.disjoint_filter_filter_not _ _ _
  have hle_small : ∏ p ∈ n.primeFactors.filter (fun p => p < B),
        ((n.factorization p + 1 : ℕ) : ℝ) ≤
      C * ∏ p ∈ n.primeFactors.filter (fun p => p < B),
        ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε := by
    have h1 : ∏ p ∈ n.primeFactors.filter (fun p => p < B),
          ((n.factorization p + 1 : ℕ) : ℝ) ≤
        ∏ p ∈ n.primeFactors.filter (fun p => p < B),
          (M * ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε) := by
      gcongr with p hp
      exact hM p (n.factorization p) (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hcard : (n.primeFactors.filter (fun p => p < B)).card ≤ B := by
      have hsub : n.primeFactors.filter (fun p => p < B) ⊆ Finset.range B :=
        fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hMpow : M ^ (n.primeFactors.filter (fun p => p < B)).card ≤ C :=
      pow_le_pow_right₀ hM1 hcard
    exact h1.trans (mul_le_mul_of_nonneg_right hMpow (Finset.prod_nonneg fun _ _ => by positivity))
  have hle_large : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B),
        ((n.factorization p + 1 : ℕ) : ℝ) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B),
        ((p ^ (n.factorization p) : ℕ) : ℝ) ^ ε := by
    gcongr with p hp
    rcases Finset.mem_filter.1 hp with ⟨hpf, hge⟩
    exact hprime_large p (n.factorization p) (Nat.prime_of_mem_primeFactors hpf) (by omega)
  conv_lhs => rw [hsplit, Finset.prod_union hdisj]
  conv_rhs => rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
  exact mul_le_mul hle_small hle_large (Finset.prod_nonneg fun _ _ => by positivity)
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))

/-- Number of solutions `r ∈ [0, d)` to `r^2 + 1 ≡ 0 (mod d)`. -/
def rhoSqNegOne (d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0)).card

/-- Predicate for odd squarefree moduli whose prime factors are all `≡ 1 (mod 4)`. -/
def IsGoodModulus (d : ℕ) : Prop :=
  1 ≤ d ∧ Squarefree d ∧ ∀ p : ℕ, Nat.Prime p → p ∣ d → p % 4 = 1

/-- Weighted sum over `admissiblePairs X` restricted to `d ∣ l^2 + m^2`. -/
def divMass (X d : ℕ) : ℝ :=
  ∑ p ∈ (admissiblePairs X).filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p

/-- Unconstrained weighted sum over `oddEvenPairs X` restricted to `d ∣ l^2 + m^2`. -/
def divMass0 (X d : ℕ) : ℝ :=
  ∑ p ∈ (oddEvenPairs X).filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p

lemma isGoodModulus_odd {d : ℕ} (hd : IsGoodModulus d) : d % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
  have := hd.2.2 2 Nat.prime_two h2
  omega

/-- For a prime `p ≡ 1 (mod 4)`, there are exactly `2` roots of `r^2 + 1 ≡ 0 (mod p)`. -/
lemma rhoSqNegOne_prime {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    rhoSqNegOne p = 2 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  rcases hsq with ⟨r, hr⟩
  have hr2 : r ^ 2 = -1 := by simpa [sq] using hr.symm
  have hr_ne : r ≠ -r := by
    intro heq
    have h2r : (2 : ZMod p) * r = 0 := by
      have : r + r = 0 := by linear_combination heq
      linear_combination this
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h0
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
      have hge2 : 2 ≤ p := hp.two_le
      omega
    have hr0 : r = 0 := (mul_eq_zero.1 h2r).resolve_left h2ne
    rw [hr0, zero_pow two_ne_zero] at hr2
    have h10 : (1 : ZMod p) = 0 := by linear_combination hr2
    exact one_ne_zero h10
  have hset : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ^ 2 + 1 = 0) = {r, -r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hfac : (x - r) * (x + r) = 0 := by
        calc (x - r) * (x + r) = x ^ 2 - r ^ 2 := by ring
          _ = x ^ 2 + 1 := by rw [hr2]; ring
          _ = 0 := hx
      rcases mul_eq_zero.1 hfac with h1 | h2
      · left; exact sub_eq_zero.1 h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    · rintro (rfl | rfl)
      · rw [hr2]; ring
      · rw [neg_sq, hr2]; ring
  have hcard_zmod : ((Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p => x ^ 2 + 1 = 0)).card = 2 := by
    rw [hset, Finset.card_pair hr_ne]
  rw [← hcard_zmod]
  unfold rhoSqNegOne
  refine Finset.card_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hdvd : p ∣ a ^ 2 + 1 := Nat.dvd_of_mod_eq_zero ha.2
    have h0 : ((a ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
    simpa using h0
  · intro a1 ha1 a2 ha2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at ha1 ha2
    have h1 := (ZMod.natCast_eq_natCast_iff' a1 a2 p).1 heq
    rw [Nat.mod_eq_of_lt ha1.1, Nat.mod_eq_of_lt ha2.1] at h1
    exact h1
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨x.val_lt, ?_⟩
    have h0 : ((x.val ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      simpa [ZMod.natCast_zmod_val] using hx
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).1 h0)

/-- Multiplicativity of `rhoSqNegOne` on coprime moduli. -/
lemma rhoSqNegOne_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    rhoSqNegOne (a * b) = rhoSqNegOne a * rhoSqNegOne b := by
  unfold rhoSqNegOne
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % a, r % b)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have hdvd : a * b ∣ r ^ 2 + 1 := Nat.dvd_of_mod_eq_zero hr.2
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt r (by omega)), ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt r (by omega)), ?_⟩⟩
    · have ha_dvd : a ∣ r ^ 2 + 1 := dvd_trans (dvd_mul_right a b) hdvd
      have hmod : ((r % a) ^ 2 + 1) % a = (r ^ 2 + 1) % a := by
        simp [Nat.add_mod, Nat.pow_mod]
      rw [hmod, Nat.mod_eq_zero_of_dvd ha_dvd]
    · have hb_dvd : b ∣ r ^ 2 + 1 := dvd_trans (dvd_mul_left b a) hdvd
      have hmod : ((r % b) ^ 2 + 1) % b = (r ^ 2 + 1) % b := by
        simp [Nat.add_mod, Nat.pow_mod]
      rw [hmod, Nat.mod_eq_zero_of_dvd hb_dvd]
  · intro r1 hr1 r2 hr2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have h1 : r1 % a = r2 % a := congrArg Prod.fst heq
    have h2 : r1 % b = r2 % b := congrArg Prod.snd heq
    have hmod_ab : r1 ≡ r2 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2⟩
    change r1 % (a * b) = r2 % (a * b) at hmod_ab
    rw [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at hmod_ab
    exact hmod_ab
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hxy
    let crt := Nat.chineseRemainder hcop x y
    refine ⟨crt.val % (a * b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by nlinarith), ?_⟩
      have hma : (crt.val % (a * b)) % a = x := by
        rw [Nat.mod_mul_right_mod, crt.property.1, Nat.mod_eq_of_lt hxy.1.1]
      have hmb : (crt.val % (a * b)) % b = y := by
        rw [Nat.mod_mul_left_mod, crt.property.2, Nat.mod_eq_of_lt hxy.2.1]
      have hdvd_a : a ∣ (crt.val % (a * b)) ^ 2 + 1 := by
        apply Nat.dvd_of_mod_eq_zero
        have : ((crt.val % (a * b)) ^ 2 + 1) % a = (x ^ 2 + 1) % a := by
          simp [Nat.add_mod, Nat.pow_mod, hma]
        rw [this, hxy.1.2]
      have hdvd_b : b ∣ (crt.val % (a * b)) ^ 2 + 1 := by
        apply Nat.dvd_of_mod_eq_zero
        have : ((crt.val % (a * b)) ^ 2 + 1) % b = (y ^ 2 + 1) % b := by
          simp [Nat.add_mod, Nat.pow_mod, hmb]
        rw [this, hxy.2.2]
      exact Nat.mod_eq_zero_of_dvd (hcop.mul_dvd_of_dvd_of_dvd hdvd_a hdvd_b)
    · ext
      · rw [Nat.mod_mul_right_mod, crt.property.1, Nat.mod_eq_of_lt hxy.1.1]
      · rw [Nat.mod_mul_left_mod, crt.property.2, Nat.mod_eq_of_lt hxy.2.1]

/-- For every good modulus `d`, `rhoSqNegOne d = 2 ^ d.primeFactors.card`. -/
lemma rhoSqNegOne_eq_two_pow {d : ℕ} (hd : IsGoodModulus d) :
    rhoSqNegOne d = 2 ^ d.primeFactors.card := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      simp only [rhoSqNegOne, Nat.primeFactors_one, Finset.card_empty, pow_zero]
      have h1 : (Finset.range 1).filter (fun r => (r ^ 2 + 1) % 1 = 0) = {0} := by
        ext x; simp [Nat.mod_one]
      rw [h1, Finset.card_singleton]
    · set p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hd1
      have hpdvd : p ∣ d := Nat.minFac_dvd d
      obtain ⟨m, hm_eq⟩ := hpdvd
      rw [hm_eq] at hd ⊢
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exfalso; have := hd.1; omega
        · exact hpos
      have hcop : Nat.Coprime p m := by
        refine hp.coprime_iff_not_dvd.2 fun hpm => ?_
        have hp2 : p * p ∣ p * m := mul_dvd_mul_left p hpm
        have hu : IsUnit p := hd.2.1 p hp2
        exact hp.ne_one (Nat.isUnit_iff.1 hu)
      have hm_good : IsGoodModulus m := by
        refine ⟨hm1, hd.2.1.of_mul_right, fun q hq hqm => hd.2.2 q hq (dvd_mul_of_dvd_right hqm p)⟩
      have hm_lt : m < d := by rw [hm_eq]; nlinarith [hp.two_le]
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
        simp
      have hp_not_m : p ∉ m.primeFactors := by
        intro hmem
        exact (hp.coprime_iff_not_dvd.1 hcop) (Nat.dvd_of_mem_primeFactors hmem)
      rw [rhoSqNegOne_mul hp.pos hm1 hcop, rhoSqNegOne_prime hp (hd.2.2 p hp (dvd_mul_right p m)),
        ih m hm_lt hm_good, hpf, Finset.card_insert_of_notMem hp_not_m, pow_succ']

/-! ### Part 2: Dropping `gcd(l, m) = 1` and Total Mass `A(X)` -/

/-- Total weight of non-coprime odd-even pairs `(l, m)` is `O(√X (log X)^3)`. -/
lemma sum_noncoprime_oddEven_le (X : ℕ) (hX : 4 ≤ X) :
    ∑ p ∈ (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2), pairWeight p ≤
      8 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  let L := Nat.sqrt X
  have hL_le_sqrt : (L : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (by positivity) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
  let S := (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2 ∧ IsPrimePow p.1)
  have hrew : ∑ p ∈ (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2), pairWeight p =
      ∑ p ∈ S, pairWeight p := by
    symm
    refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnot => ?_)
    · simp only [S, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    · simp only [S, Finset.mem_filter] at hp hnot
      have hnp : ¬ IsPrimePow p.1 := fun h => hnot ⟨hp.1, hp.2, h⟩
      exact vonMangoldt_eq_zero_iff.2 hnp
  rw [hrew]
  -- Group by l = q^k (prime power ≤ L), where ¬ Coprime l m ↔ q ∣ m
  let T := ((Finset.Icc 2 L).filter IsPrimePow).biUnion (fun l =>
    ((Finset.Icc 1 L).filter (fun m => l.minFac ∣ m)).image (fun m => (l, m)))
  have hsub : S ⊆ T := by
    intro p hp
    simp only [S, Finset.mem_filter, mem_oddEvenPairs] at hp
    have hl2 : 2 ≤ p.1 := by
      have := hp.2.2.two_le
      exact this
    have hlL : p.1 ≤ L := Nat.le_sqrt.2 (by nlinarith [hp.1.2.2.2.2])
    have hmL : p.2 ≤ L := Nat.le_sqrt.2 (by nlinarith [hp.1.2.2.2.2])
    have hq_dvd_m : p.1.minFac ∣ p.2 := by
      rcases (isPrimePow_nat_iff p.1).1 hp.2.2 with ⟨q, k, hqp, hk, hqk⟩
      have hmin : p.1.minFac = q := by
        rw [← hqk]
        have h1 : (q ^ k).minFac ∣ q ^ k := Nat.minFac_dvd _
        have h2 : Nat.Prime (q ^ k).minFac := Nat.minFac_prime (by
          have := pow_pos hqp.pos k
          have : 1 < q ^ k := one_lt_pow₀ hqp.one_lt (by omega)
          omega)
        have h3 : (q ^ k).minFac ∣ q := h2.dvd_of_dvd_pow h1
        exact (Nat.prime_dvd_prime_iff_eq h2 hqp).1 h3
      rw [hmin]
      by_contra hnot
      have hcopq : Nat.Coprime q p.2 := hqp.coprime_iff_not_dvd.2 hnot
      have hcopl : Nat.Coprime p.1 p.2 := by rw [← hqk]; exact hcopq.pow_left k
      exact hp.2.1 hcopl
    refine Finset.mem_biUnion.2 ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hl2, hlL⟩, hp.2.2⟩, ?_⟩
    exact Finset.mem_image.2 ⟨p.2, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hmL⟩, hq_dvd_m⟩, rfl⟩
  have hsum1 : ∑ p ∈ S, pairWeight p ≤ ∑ p ∈ T, pairWeight p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pairWeight_nonneg _)
  have hsum2 : ∑ p ∈ T, pairWeight p ≤
      ∑ l ∈ (Finset.Icc 2 L).filter IsPrimePow,
        (((Finset.Icc 1 L).filter (fun m => l.minFac ∣ m)).card : ℝ) * vonMangoldt l := by
    refine (sum_biUnion_le_of_nonneg _ _ _ pairWeight_nonneg).trans ?_
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp only [pairWeight, Finset.sum_const, nsmul_eq_mul]
    exact le_rfl
  have hcard_mult : ∀ l : ℕ, 2 ≤ l →
      (((Finset.Icc 1 L).filter (fun m => l.minFac ∣ m)).card : ℝ) ≤ (L : ℝ) / (l.minFac : ℝ) := by
    intro l hl
    have hqpos : 0 < l.minFac := (Nat.minFac_prime (by omega)).pos
    have hsubm : (Finset.Icc 1 L).filter (fun m => l.minFac ∣ m) ⊆
        (Finset.Icc 1 (L / l.minFac)).image (fun t => t * l.minFac) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2 with ⟨t, rfl⟩
      refine Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨?_, ?_⟩, mul_comm _ _⟩
      · rcases Nat.eq_zero_or_pos t with rfl | ht
        · omega
        · exact ht
      · exact (Nat.le_div_iff_mul_le hqpos).2 (by linarith [hm.1.2])
    have hc : ((Finset.Icc 1 L).filter (fun m => l.minFac ∣ m)).card ≤ L / l.minFac := by
      refine (Finset.card_le_card hsubm).trans (Finset.card_image_le.trans ?_)
      simp
    have hdiv : ((L / l.minFac : ℕ) : ℝ) ≤ (L : ℝ) / (l.minFac : ℝ) :=
      Nat.cast_div_le
    exact (by exact_mod_cast hc : (((Finset.Icc 1 L).filter (fun m => l.minFac ∣ m)).card : ℝ) ≤
      ((L / l.minFac : ℕ) : ℝ)).trans hdiv
  have hsum3 : ∑ l ∈ (Finset.Icc 2 L).filter IsPrimePow,
        (((Finset.Icc 1 L).filter (fun m => l.minFac ∣ m)).card : ℝ) * vonMangoldt l ≤
      (L : ℝ) * ∑ l ∈ (Finset.Icc 2 L).filter IsPrimePow, vonMangoldt l / (l.minFac : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    have hl2 : 2 ≤ l := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).1
    calc (((Finset.Icc 1 L).filter (fun m => l.minFac ∣ m)).card : ℝ) * vonMangoldt l
        ≤ ((L : ℝ) / (l.minFac : ℝ)) * vonMangoldt l :=
          mul_le_mul_of_nonneg_right (hcard_mult l hl2) vonMangoldt_nonneg
      _ = (L : ℝ) * (vonMangoldt l / (l.minFac : ℝ)) := by ring
  -- Bound ∑_{l ≤ L, IsPrimePow l} Λ(l) / minFac(l) ≤ (Nat.log 2 L + 1) * (∑_{q ≤ L} log q / q) ≤ 8 (log X)^2
  have hsum4 : ∑ l ∈ (Finset.Icc 2 L).filter IsPrimePow, vonMangoldt l / (l.minFac : ℝ) ≤
      8 * (Real.log (X : ℝ)) ^ 3 := by
    have hle_log : ∀ l ∈ (Finset.Icc 2 L).filter IsPrimePow,
        vonMangoldt l / (l.minFac : ℝ) ≤ Real.log (X : ℝ) / (l.minFac : ℝ) := by
      intro l hl
      have hlL : l ≤ L := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
      have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).1; omega : 0 < l)
      have hleX : (l : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hlL.trans (Nat.sqrt_le_self X))
      exact div_le_div_of_nonneg_right ((vonMangoldt_le_log).trans (Real.log_le_log hlpos hleX)) (by positivity)
    have h1 : ∑ l ∈ (Finset.Icc 2 L).filter IsPrimePow, vonMangoldt l / (l.minFac : ℝ) ≤
        Real.log (X : ℝ) * ∑ l ∈ (Finset.Icc 2 L).filter IsPrimePow, (1 : ℝ) / (l.minFac : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have := hle_log l hl
      linarith [show Real.log (X : ℝ) * ((1 : ℝ) / (l.minFac : ℝ)) = Real.log (X : ℝ) / (l.minFac : ℝ) by ring]
    -- For each prime q ≤ L, at most Nat.log 2 L powers q^k ≤ L have minFac = q
    let Q := ((Finset.Icc 2 L).filter Nat.Prime) ×ˢ (Finset.Icc 1 (Nat.log 2 L + 1))
    have hsubQ : (Finset.Icc 2 L).filter IsPrimePow ⊆ Q.image (fun qk => qk.1 ^ qk.2) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl
      rcases (isPrimePow_nat_iff l).1 hl.2 with ⟨q, k, hqp, hk, rfl⟩
      have hqL : q ≤ L := (Nat.le_self_pow (by omega) q).trans hl.1.2
      have hkL : k ≤ Nat.log 2 L + 1 := by
        have h2k : 2 ^ k ≤ L := (Nat.pow_le_pow_left hqp.two_le k).trans hl.1.2
        have := Nat.le_log_of_pow_le (by norm_num) h2k
        omega
      exact Finset.mem_image.2 ⟨(q, k), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hqp.two_le, hqL⟩, hqp⟩,
        Finset.mem_Icc.2 ⟨by omega, hkL⟩⟩, rfl⟩
    have h2 : ∑ l ∈ (Finset.Icc 2 L).filter IsPrimePow, (1 : ℝ) / (l.minFac : ℝ) ≤
        ((Nat.log 2 L + 1 : ℕ) : ℝ) * ∑ q ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
      calc ∑ l ∈ (Finset.Icc 2 L).filter IsPrimePow, (1 : ℝ) / (l.minFac : ℝ)
          ≤ ∑ l ∈ Q.image (fun qk => qk.1 ^ qk.2), (1 : ℝ) / (l.minFac : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)
        _ ≤ ∑ qk ∈ Q, (1 : ℝ) / ((qk.1 ^ qk.2).minFac : ℝ) :=
            Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
        _ = ∑ q ∈ (Finset.Icc 2 L).filter Nat.Prime,
              ∑ k ∈ Finset.Icc 1 (Nat.log 2 L + 1), (1 : ℝ) / ((q ^ k).minFac : ℝ) :=
            Finset.sum_product _ _ _
        _ = ∑ q ∈ (Finset.Icc 2 L).filter Nat.Prime,
              ∑ _k ∈ Finset.Icc 1 (Nat.log 2 L + 1), (1 : ℝ) / (q : ℝ) := by
            refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun k hk => ?_
            have hqp := (Finset.mem_filter.1 hq).2
            have hk1 := (Finset.mem_Icc.1 hk).1
            have hmin : (q ^ k).minFac = q := by
              have h1' : (q ^ k).minFac ∣ q ^ k := Nat.minFac_dvd _
              have h2' : Nat.Prime (q ^ k).minFac := Nat.minFac_prime (by
                have : 1 < q ^ k := one_lt_pow₀ hqp.one_lt (by omega)
                omega)
              exact (Nat.prime_dvd_prime_iff_eq h2' hqp).1 (h2'.dvd_of_dvd_pow h1')
            rw [hmin]
        _ = ((Nat.log 2 L + 1 : ℕ) : ℝ) * ∑ q ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              ← Finset.mul_sum]
    -- Harmonic sum bound: ∑_{q ∈ Icc 2 L} 1/q ≤ 1 + log L ≤ 2 log X (for X ≥ 4)
    have hharm : ∑ q ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hsubI : (Finset.Icc 2 L).filter Nat.Prime ⊆ Finset.Icc 2 L := Finset.filter_subset _ _
      have h1' : ∑ q ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
          ∑ n ∈ Finset.Icc 2 L, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => by positivity)
      have h2' : ∑ n ∈ Finset.Icc 2 L, (1 : ℝ) / (n : ℝ) ≤ Real.log (L : ℝ) := by
        -- Each 1/n ≤ ∫_{n-1}^n 1/t dt = log(n) - log(n-1), telescoping to log L - log 1 = log L
        have hstep : ∀ n ∈ Finset.Icc 2 L, (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
          intro n hn
          have hn2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
          have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← Real.log_div hnpos.ne' hnm1.ne']
          have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hnpos hnm1)
          rw [inv_div] at hlog
          have heq : 1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
            rw [hsub1]; field_simp [hnpos.ne']; ring
          linarith
        calc ∑ n ∈ Finset.Icc 2 L, (1 : ℝ) / (n : ℝ)
            ≤ ∑ n ∈ Finset.Icc 2 L, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hstep
          _ ≤ Real.log (L : ℝ) := by
              have htel_all : ∀ M : ℕ, 2 ≤ M →
                  ∑ n ∈ Finset.Icc 2 M, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
                    Real.log (M : ℝ) - Real.log 1 := by
                intro M hM
                induction M, hM using Nat.le_induction with
                | base => norm_num
                | succ k hk ih =>
                  rw [Finset.sum_Icc_succ_top (by omega), ih]
                  simp
              by_cases hL2 : 2 ≤ L
              · rw [htel_all L hL2, Real.log_one, sub_zero]
              · have : Finset.Icc 2 L = ∅ := Finset.Icc_eq_empty (by omega)
                rw [this, Finset.sum_empty]
                have hL1 : 1 ≤ L := Nat.le_sqrt.2 (by omega)
                exact Real.log_nonneg (by exact_mod_cast hL1)
      have hLleX : Real.log (L : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (Nat.sqrt_pos.2 (by omega) : 0 < L))
          (by exact_mod_cast Nat.sqrt_le_self X)
      linarith
    have hlog2L : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 4 * Real.log (X : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 L) ≤ (L : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.sqrt_pos.2 (by omega)))
      have hLleX : (L : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le_self X
      have hlog_pow : (Nat.log 2 L : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (by positivity) (hpow.trans hLleX)
        rwa [Real.log_pow] at this
      have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
        have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        have hl4 : (1 : ℝ) ≤ Real.log 4 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          linarith [Real.log_two_gt_d9]
        exact hl4.trans (Real.log_le_log (by norm_num) h4)
      push_cast
      nlinarith
    calc ∑ l ∈ (Finset.Icc 2 L).filter IsPrimePow, vonMangoldt l / (l.minFac : ℝ)
        ≤ Real.log (X : ℝ) * (((Nat.log 2 L + 1 : ℕ) : ℝ) *
            ∑ q ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hlogX_pos.le)
      _ ≤ Real.log (X : ℝ) * (4 * Real.log (X : ℝ) * (2 * Real.log (X : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hlogX_pos.le
          exact mul_le_mul hlog2L hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 8 * (Real.log (X : ℝ)) ^ 3 := by ring
  calc ∑ p ∈ S, pairWeight p ≤ (L : ℝ) * (8 * (Real.log (X : ℝ)) ^ 3) :=
        hsum1.trans (hsum2.trans (hsum3.trans (mul_le_mul_of_nonneg_left hsum4 (by positivity))))
    _ ≤ 8 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
        have h3 : 0 ≤ (Real.log (X : ℝ)) ^ 3 := pow_nonneg hlogX_pos.le 3
        nlinarith [hL_le_sqrt, h3]

/-- Dropping `Nat.Coprime l m` across ALL divisors `d ∈ [1, D]` changes `divMass` by `O(X^{3/4})`. -/
lemma coprime_drop_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X D : ℕ, 4 ≤ X →
      ∑ d ∈ Finset.Icc 1 D, |divMass X d - divMass0 X d| ≤
        C * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 8) (by norm_num)
  refine ⟨8 * Cd, by positivity, fun X D hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hdiff : ∀ d : ℕ, |divMass X d - divMass0 X d| =
      ∑ p ∈ ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)).filter
          (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p := by
    intro d
    unfold divMass divMass0
    have hsplit : (oddEvenPairs X).filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2) =
        (admissiblePairs X).filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2) ∪
        ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)).filter
          (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, mem_oddEvenPairs, mem_admissiblePairs]
      tauto
    have hdisj : Disjoint ((admissiblePairs X).filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2))
        (((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)).filter
          (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, mem_admissiblePairs] at hp1 hp2
      exact hp2.1.2 hp1.1.2.2.2.2.1
    rw [hsplit, Finset.sum_union hdisj, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => pairWeight_nonneg _)]
  simp_rw [hdiff]
  let NC := (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)
  calc ∑ d ∈ Finset.Icc 1 D, ∑ p ∈ NC.filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p
      = ∑ p ∈ NC, pairWeight p * (((Finset.Icc 1 D).filter (fun d => d ∣ p.1 ^ 2 + p.2 ^ 2)).card : ℝ) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ NC, pairWeight p * (Cd * (X : ℝ) ^ (1 / 8 : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (pairWeight_nonneg p)
        have hp_oe := (Finset.mem_filter.1 hp).1
        rcases mem_oddEvenPairs.1 hp_oe with ⟨h1, h2, _, _, hleX⟩
        have hnpos : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith
        have hsub : (Finset.Icc 1 D).filter (fun d => d ∣ p.1 ^ 2 + p.2 ^ 2) ⊆
            Nat.divisors (p.1 ^ 2 + p.2 ^ 2) := by
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd
          exact Nat.mem_divisors.2 ⟨hd.2, by omega⟩
        have hc : (((Finset.Icc 1 D).filter (fun d => d ∣ p.1 ^ 2 + p.2 ^ 2)).card : ℝ) ≤
            ((Nat.divisors (p.1 ^ 2 + p.2 ^ 2)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have h18 := hdiv (p.1 ^ 2 + p.2 ^ 2) hnpos
        have hpow_le : ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hleX) (by norm_num)
        exact hc.trans (h18.trans (mul_le_mul_of_nonneg_left hpow_le hCd.le))
    _ = (∑ p ∈ NC, pairWeight p) * (Cd * (X : ℝ) ^ (1 / 8 : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (8 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) * (Cd * (X : ℝ) ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_noncoprime_oddEven_le X hX) (by positivity)
    _ = 8 * Cd * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
        have h58 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) = (X : ℝ) ^ (5 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; norm_num
        calc (8 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) * (Cd * (X : ℝ) ^ (1 / 8 : ℝ))
            = 8 * Cd * (Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by ring
          _ = 8 * Cd * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by rw [h58]

/-- Quarter-circle Riemann sum: `|∑_{l=1}^{sqrt X} √(X - l^2) - (π / 4) * X| ≤ 2 * √X`. -/
lemma sum_sqrt_quarter_circle (X : ℕ) (hX : 1 ≤ X) :
    |(∑ l ∈ Finset.Icc 1 (Nat.sqrt X), Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) -
      (Real.pi / 4) * (X : ℝ)| ≤ 2 * Real.sqrt (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  let R : ℝ := Real.sqrt (X : ℝ)
  have hRpos : 0 < R := Real.sqrt_pos.2 hXpos
  have hRsq : R ^ 2 = (X : ℝ) := Real.sq_sqrt hXpos.le
  let f : ℝ → ℝ := fun t => Real.sqrt (max 0 ((X : ℝ) - t ^ 2))
  have hf_anti : AntitoneOn f (Set.Icc 0 R) := by
    intro a ha b hb hab
    dsimp only [f]
    refine Real.sqrt_le_sqrt (max_le_max le_rfl ?_)
    nlinarith [ha.1, hb.1, hab]
  have hf_cont : Continuous f := by
    dsimp only [f]; fun_prop
  have hf_int : ∫ t in (0 : ℝ)..R, f t = (Real.pi / 4) * (X : ℝ) := by
    have hcongr : ∫ t in (0 : ℝ)..R, f t = ∫ t in (0 : ℝ)..R, Real.sqrt (R ^ 2 - t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hRpos.le] at ht
      dsimp only [f]
      rw [hRsq, max_eq_right (by nlinarith [ht.1, ht.2, hRsq])]
    rw [hcongr]
    -- Substitute t = R * sin θ on [0, π/2]
    have hsub : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (R ^ 2 - (R * Real.sin θ) ^ 2) * (R * Real.cos θ) =
        ∫ t in (R * Real.sin 0)..(R * Real.sin (Real.pi / 2)), Real.sqrt (R ^ 2 - t ^ 2) := by
      refine intervalIntegral.integral_comp_mul_deriv
        (g := fun t => Real.sqrt (R ^ 2 - t ^ 2)) (f := fun θ => R * Real.sin θ)
        (f' := fun θ => R * Real.cos θ) (a := 0) (b := Real.pi / 2) ?_ ?_ ?_
      · intro θ _; exact (Real.hasDerivAt_sin θ).const_mul R
      · exact (Real.continuous_cos.const_mul R).continuousOn
      · fun_prop
    simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at hsub
    rw [← hsub]
    have htrig : ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sqrt (R ^ 2 - (R * Real.sin θ) ^ 2) * (R * Real.cos θ) =
        R ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ
        nlinarith
      rw [hsq, Real.sqrt_sq (mul_nonneg hRpos.le hcos_nn)]
      ring
    rw [htrig, integral_cos_sq]
    simp only [Real.sin_zero, Real.cos_pi_div_two, mul_zero, zero_mul, add_zero, sub_zero, zero_add]
    rw [hRsq]
    ring
  let L := Nat.sqrt X
  have hL_le : (L : ℝ) ≤ R := by
    rw [Real.le_sqrt (by positivity) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
  have hR_lt : R < (L : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hlt : X < (L + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt X
    exact_mod_cast hlt
  have hf_eq : ∀ l ∈ Finset.Icc 1 L, Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) = f (l : ℝ) := by
    intro l hl
    have hlL : (l : ℝ) ≤ R := (by exact_mod_cast (Finset.mem_Icc.1 hl).2 : (l : ℝ) ≤ (L : ℝ)).trans hL_le
    dsimp only [f]
    rw [max_eq_right (by nlinarith [hRsq])]
  rw [Finset.sum_congr rfl hf_eq, ← hf_int]
  -- Compare monotone decreasing Riemann sum with ∫_0^R f
  have hlower : ∫ t in (0 : ℝ)..(L : ℝ), f t ≤ (∑ l ∈ Finset.Icc 1 L, f (l : ℝ)) + R := by
    have hsplit : ∫ t in (0 : ℝ)..(L : ℝ), f t =
        ∑ k ∈ Finset.range L, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
        (f := f) (μ := MeasureTheory.volume) (n := L) (fun k _ => hf_cont.intervalIntegrable _ _)
      simpa using h.symm
    rw [hsplit]
    have hstep : ∀ k ∈ Finset.range L,
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t ≤ f (k : ℝ) := by
      intro k hk
      have hkL : (k : ℝ) ≤ R := (by exact_mod_cast (Finset.mem_range.1 hk).le : (k : ℝ) ≤ (L : ℝ)).trans hL_le
      have hk1L : ((k + 1 : ℕ) : ℝ) ≤ R := (by exact_mod_cast (Finset.mem_range.1 hk) : ((k + 1 : ℕ) : ℝ) ≤ (L : ℝ)).trans hL_le
      calc ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t
          ≤ ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (k : ℝ) := by
            refine intervalIntegral.integral_mono_on (by push_cast; linarith)
              (hf_cont.intervalIntegrable _ _) intervalIntegrable_const fun t ht => ?_
            exact hf_anti ⟨by positivity, hkL⟩ ⟨by linarith [ht.1], ht.2.trans hk1L⟩ ht.1
        _ = f (k : ℝ) := by simp
    have hsum1 : ∑ k ∈ Finset.range L, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t ≤
        ∑ k ∈ Finset.range L, f (k : ℝ) := Finset.sum_le_sum hstep
    have hf0 : f 0 = R := by simp [f, R, hXpos.le]
    have hsum_shift : ∑ k ∈ Finset.range L, f (k : ℝ) ≤ R + ∑ l ∈ Finset.Icc 1 L, f (l : ℝ) := by
      rcases Nat.eq_zero_or_pos L with hL0 | hLpos
      · rw [hL0]; simp [hRpos.le]
      · have hsplit_r : Finset.range L = insert 0 (Finset.Icc 1 (L - 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit_r, Finset.sum_insert (by simp), Nat.cast_zero, hf0]
        refine add_le_add le_rfl ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          (fun _ _ _ => Real.sqrt_nonneg _)
    linarith
  have htail_int : ∫ t in (L : ℝ)..R, f t ≤ R := by
    calc ∫ t in (L : ℝ)..R, f t
        ≤ ∫ _t in (L : ℝ)..R, R := by
          refine intervalIntegral.integral_mono_on hL_le (hf_cont.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht => ?_
          dsimp only [f]
          have : max 0 ((X : ℝ) - t ^ 2) ≤ (X : ℝ) := max_le hXpos.le (by nlinarith)
          exact (Real.sqrt_le_sqrt this)
      _ = (R - (L : ℝ)) * R := by simp
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right (by linarith) hRpos.le
      _ = R := one_mul R
  have hupper : ∑ l ∈ Finset.Icc 1 L, f (l : ℝ) ≤ ∫ t in (0 : ℝ)..R, f t := by
    have hstep : ∀ l ∈ Finset.Icc 1 L,
        f (l : ℝ) ≤ ∫ t in ((l - 1 : ℕ) : ℝ)..(l : ℝ), f t := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
      have hlR : (l : ℝ) ≤ R := (by exact_mod_cast (Finset.mem_Icc.1 hl).2 : (l : ℝ) ≤ (L : ℝ)).trans hL_le
      have hsub1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl1, Nat.cast_one]
      calc f (l : ℝ) = ∫ _t in ((l - 1 : ℕ) : ℝ)..(l : ℝ), f (l : ℝ) := by
            simp [hsub1]
        _ ≤ ∫ t in ((l - 1 : ℕ) : ℝ)..(l : ℝ), f t := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hf_cont.intervalIntegrable _ _) fun t ht => ?_
            exact hf_anti ⟨by linarith [ht.1], ht.2.trans hlR⟩ ⟨by positivity, hlR⟩ ht.2
    have hsum1 : ∑ l ∈ Finset.Icc 1 L, f (l : ℝ) ≤
        ∑ l ∈ Finset.Icc 1 L, ∫ t in ((l - 1 : ℕ) : ℝ)..(l : ℝ), f t := Finset.sum_le_sum hstep
    have hsum_eq : ∑ l ∈ Finset.Icc 1 L, ∫ t in ((l - 1 : ℕ) : ℝ)..(l : ℝ), f t =
        ∫ t in (0 : ℝ)..(L : ℝ), f t := by
      have hbij : ∑ l ∈ Finset.Icc 1 L, ∫ t in ((l - 1 : ℕ) : ℝ)..(l : ℝ), f t =
          ∑ k ∈ Finset.range L, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
        refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
        · intro l hl; simp only [Finset.mem_Icc] at hl; simp only [Finset.mem_range]; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          refine ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro l hl; simp only [Finset.mem_Icc] at hl; congr 1; exact_mod_cast (by omega : l = l - 1 + 1)
      rw [hbij]
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
        (f := f) (μ := MeasureTheory.volume) (n := L) (fun k _ => hf_cont.intervalIntegrable _ _)
      simpa using h
    have hrem_nn : 0 ≤ ∫ t in (L : ℝ)..R, f t :=
      intervalIntegral.integral_nonneg hL_le fun _ _ => Real.sqrt_nonneg _
    have hadd_int : (∫ t in (0 : ℝ)..(L : ℝ), f t) + (∫ t in (L : ℝ)..R, f t) =
        ∫ t in (0 : ℝ)..R, f t :=
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _)
        (hf_cont.intervalIntegrable _ _)
    linarith
  have hadd_int : (∫ t in (0 : ℝ)..(L : ℝ), f t) + (∫ t in (L : ℝ)..R, f t) =
      ∫ t in (0 : ℝ)..R, f t :=
    intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _)
  rw [abs_le]
  constructor <;> linarith

/-- Weighted quarter-circle sum: `|∑_{l ≤ √X, l odd} Λ(l) √(X - l^2) - (π / 4) * X| ≤ C X^{3/4} (log X)^2`. -/
lemma sum_odd_vonMangoldt_sqrt_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      |(∑ l ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun l => l % 2 = 1),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) - (Real.pi / 4) * (X : ℝ)| ≤
        C * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨Cg, hCg, hgrh⟩ := grh_progression_bound
  refine ⟨100 * Cg + 100, by positivity, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
    have hl4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    exact hl4.trans (Real.log_le_log (by norm_num) h4)
  let L := Nat.sqrt X
  have hL4 : 4 ≤ L := Nat.le_sqrt.2 (by omega)
  let f : ℕ → ℝ := fun l => Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)
  let a : ℕ → ℝ := fun l => if l % 2 = 1 then vonMangoldt l else 0
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 1), a k
  have hS_err : ∀ n : ℕ, n ≤ L →
      |S n - (n : ℝ)| ≤ (16 * Cg + 4) * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro n hn
    have hX14_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    by_cases hn2 : n < 2
    · have hS0 : S n = 0 := by
        interval_cases n
        · simp [S, a]
        · simp [S, a, Finset.sum_range_succ, vonMangoldt_apply_one]
      rw [hS0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
      have hlogsq : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
      have hprod1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by nlinarith
      nlinarith [hprod1, hCg]
    · push Not at hn2
      have hSne : S n = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % 2 = 1 % 2), vonMangoldt k := by
        simp [S, a, Finset.sum_filter]
      have hgrh_n := hgrh 2 1 n (by norm_num) (by norm_num) hn2
      rw [← hSne, Nat.totient_two, Nat.cast_one, div_one] at hgrh_n
      have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt (X : ℝ) := by
        have h1 : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hn
        have h2 : (L : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt (by positivity) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
        exact h1.trans h2
      have hsqrt_n : Real.sqrt (n : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt (Real.sqrt (X : ℝ)) := Real.sqrt_le_sqrt hn_le_sqrt
          _ = (X : ℝ) ^ (1 / 4 : ℝ) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; norm_num
      have hlog_n : Real.log (2 * (2 : ℝ) * (n : ℝ)) ≤ 4 * Real.log (X : ℝ) := by
        have h4n : 2 * (2 : ℝ) * (n : ℝ) ≤ (X : ℝ) ^ 4 := by
          have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hn.trans (Nat.sqrt_le_self X))
          have hX4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
          nlinarith [sq_nonneg ((X : ℝ) - 1)]
        have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 4 * n) : 0 < 2 * (2 : ℝ) * (n : ℝ)) h4n
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) * (n : ℝ)) := by
        have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        exact Real.log_nonneg (by linarith)
      have hlogsq : (Real.log (2 * (2 : ℝ) * (n : ℝ))) ^ 2 ≤ 16 * (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ hlog_nn hlog_n 2
        linarith
      calc |S n - (n : ℝ)|
          ≤ Cg * Real.sqrt (n : ℝ) * (Real.log (2 * (2 : ℝ) * (n : ℝ))) ^ 2 := hgrh_n
        _ ≤ Cg * (X : ℝ) ^ (1 / 4 : ℝ) * (16 * (Real.log (X : ℝ)) ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_n hCg.le) hlogsq (by positivity) (by positivity)
        _ ≤ (16 * Cg + 4) * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
            have : 0 ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
            linarith
  -- Abel summation comparing ∑_{l=1}^L a l * f l against ∑_{l=1}^L f l
  have habel : ∀ M : ℕ, 1 ≤ M → ∀ g : ℕ → ℝ, g 0 = 0 →
      (∑ l ∈ Finset.Icc 1 M, (g l - g (l - 1)) * f l) =
      g M * f M + ∑ l ∈ Finset.Icc 1 (M - 1), g l * (f l - f (l + 1)) := by
    intro M hM g hg0
    induction M, hM using Nat.le_induction with
    | base =>
      simp [hg0]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      by_cases hk1 : k = 1
      · subst hk1
        simp only [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero,
          Finset.Icc_self, Finset.sum_singleton]
        ring
      · have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
  have hS0 : S 0 = 0 := by simp [S, a]
  have hdiff_eq : (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
        vonMangoldt l * f l) - (∑ l ∈ Finset.Icc 1 L, f l) =
      (S L - (L : ℝ)) * f L +
        ∑ l ∈ Finset.Icc 1 (L - 1), (S l - (l : ℝ)) * (f l - f (l + 1)) := by
    have h1 : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l * f l =
        ∑ l ∈ Finset.Icc 1 L, (S l - S (l - 1)) * f l := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
      have hstep : S l - S (l - 1) = a l := by
        have hl_eq : (l - 1) + 1 = l := by omega
        have hs : S ((l - 1) + 1) - S (l - 1) = a ((l - 1) + 1) := by
          simp [S, Finset.sum_range_succ]
        rwa [hl_eq] at hs
      rw [hstep]
      by_cases hodd : l % 2 = 1 <;> simp [a, hodd]
    have h2 : ∑ l ∈ Finset.Icc 1 L, f l =
        ∑ l ∈ Finset.Icc 1 L, ((l : ℝ) - ((l - 1 : ℕ) : ℝ)) * f l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
      rw [Nat.cast_sub hl1, Nat.cast_one]
      ring
    rw [h1, h2, habel L (by omega) S hS0, habel L (by omega) (fun n => (n : ℝ)) (by simp)]
    rw [← sub_add_sub_comm, ← Finset.sum_sub_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l _ => by ring
  have hf_dec : ∀ l ∈ Finset.Icc 1 (L - 1), 0 ≤ f l - f (l + 1) := by
    intro l hl
    dsimp only [f]
    have hl1 : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : l ≤ l + 1)
    have hsq : (l : ℝ) ^ 2 ≤ ((l + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have : Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2) ≤ Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have htel : f L + ∑ l ∈ Finset.Icc 1 (L - 1), (f l - f (l + 1)) = f 1 := by
    have htel_all : ∀ M : ℕ, 2 ≤ M → f M + ∑ l ∈ Finset.Icc 1 (M - 1), (f l - f (l + 1)) = f 1 := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsub1 : k + 1 - 1 = k := by omega
        rw [hsub1]
        have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        linarith
    exact htel_all L (by omega)
  have hf1_le : f 1 ≤ Real.sqrt (X : ℝ) := by
    dsimp only [f]; exact Real.sqrt_le_sqrt (by norm_num)
  have hE := (16 * Cg + 4) * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2
  have habel_bd : |(∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l * f l) -
        ∑ l ∈ Finset.Icc 1 L, f l| ≤
      (16 * Cg + 4) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    rw [hdiff_eq]
    have htri : |(S L - (L : ℝ)) * f L +
          ∑ l ∈ Finset.Icc 1 (L - 1), (S l - (l : ℝ)) * (f l - f (l + 1))| ≤
        |S L - (L : ℝ)| * f L +
          ∑ l ∈ Finset.Icc 1 (L - 1), |S l - (l : ℝ)| * (f l - f (l + 1)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        rw [abs_mul, abs_of_nonneg (hf_dec l hl)]
    have hbound_E : |S L - (L : ℝ)| * f L +
          ∑ l ∈ Finset.Icc 1 (L - 1), |S l - (l : ℝ)| * (f l - f (l + 1)) ≤
        ((16 * Cg + 4) * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) * f 1 := by
      rw [← htel, mul_add, Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_right (hS_err L le_rfl) (Real.sqrt_nonneg _)) ?_
      refine Finset.sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_right (hS_err l (by have := (Finset.mem_Icc.1 hl).2; omega)) (hf_dec l hl)
    have h34 : (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; norm_num
    calc |(S L - (L : ℝ)) * f L +
            ∑ l ∈ Finset.Icc 1 (L - 1), (S l - (l : ℝ)) * (f l - f (l + 1))|
        ≤ ((16 * Cg + 4) * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) * f 1 :=
          htri.trans hbound_E
      _ ≤ ((16 * Cg + 4) * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hf1_le (by positivity)
      _ = (16 * Cg + 4) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          rw [← h34]; ring
  have hqc := sum_sqrt_quarter_circle X (by omega)
  have hsqrt_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have h1 : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have htri2 := abs_sub_le
    (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l * f l)
    (∑ l ∈ Finset.Icc 1 L, f l) ((Real.pi / 4) * (X : ℝ))
  have hX34_nn : 0 ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
  have h16_le : (16 * Cg + 4) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 +
      2 * ((X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤
      (100 * Cg + 100) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    nlinarith [hCg, hX34_nn]
  linarith [htri2, habel_bd, hqc, hsqrt_le, h16_le]


end

end FouvryIwaniec1997
