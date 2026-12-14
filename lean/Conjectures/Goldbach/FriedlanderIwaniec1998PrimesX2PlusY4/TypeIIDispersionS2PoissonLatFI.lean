import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonLat2FI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonLatOddFI

/-!
# Type II Dispersion `S₂`: Global CRT Sheared Sublattice Decomposition (FI 1998)

Combines the 2-adic decomposition (`TypeIIDispersionS2PoissonLat2FI`) and the odd-prime
decompositions (`TypeIIDispersionS2PoissonLatOddFI`) via coprime CRT (`SignedShearedLat.crtList`)
to prove the master theorem `exists_s2_sheared_lattice_decomp`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Arithmetic Helpers for CRT Assembly -/

/-- Prime-power factorization of `n ≠ 0` into `2^(v₂ n)` times the product over any finset `P`
containing all odd prime factors of `n`. -/
private lemma eq_two_pow_mul_prod_odd_primes {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hodd_P : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hsub : n.primeFactors.filter Odd ⊆ P) :
    2 ^ padicValNat 2 n * ∏ p ∈ P, p ^ padicValNat p n = n := by
  have hval : ∀ p : ℕ, p.Prime → padicValNat p n = n.factorization p := fun p hp => by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def n hp, ← padicValNat_def']
  have hprod_pf : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have h2_notin : 2 ∉ P := fun h => by
    have := (hodd_P 2 h).2; rcases this with ⟨t, ht⟩; omega
  have hsub_all : n.primeFactors ⊆ insert 2 P := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hp2 : p = 2
    · subst hp2; exact Finset.mem_insert_self 2 P
    · refine Finset.mem_insert_of_mem (hsub (Finset.mem_filter.mpr ⟨hp, ?_⟩))
      exact hp_prime.odd_of_ne_two hp2
  have hprod_eq : ∏ p ∈ insert 2 P, p ^ n.factorization p = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    symm
    refine Finset.prod_subset hsub_all fun p _ hnot => ?_
    have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hd; apply hnot
      have hp_prime : p.Prime := by
        rcases Finset.mem_insert.mp ‹_› with rfl | hpP
        · exact Nat.prime_two
        · exact (hodd_P p hpP).1
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, hd, hn⟩)
    rw [h0, pow_zero]
  rw [Finset.prod_insert h2_notin] at hprod_eq
  rw [hval 2 Nat.prime_two]
  have hcongr : ∏ p ∈ P, p ^ padicValNat p n = ∏ p ∈ P, p ^ n.factorization p :=
    Finset.prod_congr rfl fun p hp => by rw [hval p (hodd_P p hp).1]
  rw [hcongr, hprod_eq, hprod_pf]

/-- `∏ p ∈ P, (padicValNat p n + 1) ≤ n.divisors.card` for `n ≠ 0` and any finset `P` of primes. -/
private lemma prod_padicValNat_succ_le_card_divisors {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (padicValNat p n + 1) ≤ n.divisors.card := by
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hn
  rw [hcard]
  have hcongr : ∏ p ∈ P, (padicValNat p n + 1) = ∏ p ∈ P, (n.factorization p + 1) :=
    Finset.prod_congr rfl fun p hp => by
      haveI : Fact p.Prime := ⟨hP p hp⟩
      rw [Nat.factorization_def n (hP p hp), ← padicValNat_def']
  rw [hcongr]
  have hsplit : ∏ p ∈ P, (n.factorization p + 1) = ∏ p ∈ P ∩ n.primeFactors, (n.factorization p + 1) := by
    symm
    refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
    have hnot_pf : p ∉ n.primeFactors := fun h => hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
    have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      hnot_pf (Nat.mem_primeFactors.mpr ⟨hP p hp, hd, hn⟩))
    rw [h0, zero_add]
  rw [hsplit]
  exact Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right (fun _ _ _ => Nat.succ_pos _)

/-- `validBS2` decomposes identically into `validB2` and `∀ p ∈ relPrimesS2, validBOddP`. -/
lemma validBS2_iff_validB2_and_validBOddP {P₀ k : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p ∧ p ≤ P₀)
    {z₁ z₂ : GaussianInt} (hz₁_odd : Odd z₁.norm) (hz₂_odd : Odd z₂.norm)
    (hΔ : gCross z₁ z₂ ≠ 0) (b₁ b₂ : ℤ) :
    validBS2 P₀ k S z₁ z₂ b₁ b₂ ↔
      validB2 k z₁ z₂ b₁ b₂ ∧ ∀ p ∈ relPrimesS2 P₀ S z₁ z₂, validBOddP P₀ S z₁ z₂ p b₁ b₂ := by
  set Δ := gCross z₁ z₂
  have hΔN : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hz1_ne : z₁.norm.natAbs ≠ 0 := by
    intro h0; have h1 : z₁.norm = 0 := Int.natAbs_eq_zero.mp h0
    rw [h1] at hz₁_odd; rcases hz₁_odd with ⟨t, ht⟩; omega
  have hz2_ne : z₂.norm.natAbs ≠ 0 := by
    intro h0; have h1 : z₂.norm = 0 := Int.natAbs_eq_zero.mp h0
    rw [h1] at hz₂_odd; rcases hz₂_odd with ⟨t, ht⟩; omega
  have hrel_odd : ∀ p ∈ relPrimesS2 P₀ S z₁ z₂, p.Prime ∧ Odd p := by
    intro p hp
    unfold relPrimesS2 at hp
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors] at hp
    rcases hp with (h1 | ⟨⟨hp', _, _⟩, hodd, _⟩) | ⟨⟨hp', _, _⟩, hodd⟩
    · exact ⟨(hS p h1).1, (hS p h1).2.1⟩
    · exact ⟨hp', hodd⟩
    · exact ⟨hp', hodd⟩
  have hΔ_fact : 2 ^ padicValNat 2 Δ.natAbs * ∏ p ∈ relPrimesS2 P₀ S z₁ z₂, p ^ padicValNat p Δ.natAbs = Δ.natAbs :=
    eq_two_pow_mul_prod_odd_primes hΔN hrel_odd Finset.subset_union_right
  -- Helper: divisibility by `∏ q ∈ Q, q^(e q)` ↔ divisibility by each `q^(e q)` (distinct primes!)
  have hdvd_prod_primes : ∀ (Q : Finset ℕ) (f : ℕ → ℕ) (a : ℤ),
      (∀ q ∈ Q, q.Prime) →
      (((∏ q ∈ Q, q ^ f q : ℕ) : ℤ) ∣ a ↔ ∀ q ∈ Q, ((q ^ f q : ℕ) : ℤ) ∣ a) := by
    intro Q f a
    induction Q using Finset.induction_on with
    | empty => intro _; simp
    | @insert q Q hq ih =>
      intro hprim
      rw [Finset.prod_insert hq, Nat.cast_mul]
      have hqP : q.Prime := hprim q (Finset.mem_insert_self q Q)
      have hQP : ∀ r ∈ Q, r.Prime := fun r hr => hprim r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime (q ^ f q) (∏ r ∈ Q, r ^ f r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hrP : r.Prime := hQP r hr
        have hne : q ≠ r := fun h => hq (h ▸ hr)
        exact ((hqP.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hqP hrP).mp hd)).pow_left _).pow_right _
      have hcopZ : IsCoprime ((q ^ f q : ℕ) : ℤ) ((∏ r ∈ Q, r ^ f r : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr hcop
      constructor
      · intro hd r hr
        rcases Finset.mem_insert.mp hr with rfl | hrQ
        · exact dvd_trans (dvd_mul_right _ _) hd
        · exact (ih hQP).mp (dvd_trans (dvd_mul_left _ _) hd) r hrQ
      · intro hall
        exact hcopZ.mul_dvd (hall q (Finset.mem_insert_self q Q))
          ((ih hQP).mpr (fun r hr => hall r (Finset.mem_insert_of_mem hr)))
  -- Helper: `p` odd prime implies `p^r ∣ 4^k * x ↔ p^r ∣ x`
  have hodd_drop_4k : ∀ {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (x : ℤ),
      ((p ^ r : ℕ) : ℤ) ∣ (4 ^ k : ℤ) * x ↔ ((p ^ r : ℕ) : ℤ) ∣ x := by
    intro p r hp hodd x
    have hp2 : p ≠ 2 := by rcases hodd with ⟨t, ht⟩; omega
    have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have hcop4k : Nat.Coprime (p ^ r) (4 ^ k) := by
      have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      rw [h4]; exact (hcop2.pow_left r).pow_right (2 * k)
    have hcopZ : IsCoprime ((p ^ r : ℕ) : ℤ) (4 ^ k : ℤ) := by
      simpa using Nat.isCoprime_iff_coprime.mpr hcop4k
    exact ⟨fun h => hcopZ.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  -- Helper: `Δ ∣ x ↔ 2^(v₂) ∣ x ∧ ∀ p ∈ relPrimesS2, p^(e_p) ∣ x`
  have hdvd_Δ_iff : ∀ x : ℤ,
      Δ ∣ x ↔ ((2 ^ padicValNat 2 Δ.natAbs : ℤ) ∣ x ∧
        ∀ p ∈ relPrimesS2 P₀ S z₁ z₂, ((p ^ padicValNat p Δ.natAbs : ℕ) : ℤ) ∣ x) := by
    intro x
    have hΔ_abs : Δ ∣ x ↔ ((Δ.natAbs : ℕ) : ℤ) ∣ x := Int.natAbs_dvd.symm
    conv_lhs => rw [hΔ_abs, ← hΔ_fact, Nat.cast_mul]
    have hcop2 : Nat.Coprime (2 ^ padicValNat 2 Δ.natAbs)
        (∏ p ∈ relPrimesS2 P₀ S z₁ z₂, p ^ padicValNat p Δ.natAbs) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hodd := (hrel_odd p hp).2
      have hnot2 : ¬ 2 ∣ p := by rcases hodd with ⟨t, ht⟩; omega
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left _).pow_right _
    have hcop2Z : IsCoprime ((2 ^ padicValNat 2 Δ.natAbs : ℕ) : ℤ)
        ((∏ p ∈ relPrimesS2 P₀ S z₁ z₂, p ^ padicValNat p Δ.natAbs : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop2
    rw [show ((2 ^ padicValNat 2 Δ.natAbs : ℕ) : ℤ) = (2 ^ padicValNat 2 Δ.natAbs : ℤ) by push_cast; rfl] at hcop2Z
    conv_lhs => rw [show ((2 ^ padicValNat 2 Δ.natAbs : ℕ) : ℤ) = (2 ^ padicValNat 2 Δ.natAbs : ℤ) by push_cast; rfl]
    constructor
    · intro h
      refine ⟨dvd_trans (dvd_mul_right _ _) h, ?_⟩
      exact (hdvd_prod_primes _ _ _ (fun p hp => (hrel_odd p hp).1)).mp (dvd_trans (dvd_mul_left _ _) h)
    · rintro ⟨h2, hodd⟩
      exact hcop2Z.mul_dvd h2 ((hdvd_prod_primes _ _ _ (fun p hp => (hrel_odd p hp).1)).mpr hodd)
  -- Helper: given `Δ ∣ num`, for odd prime `p`, `p ∣ (num / Δ) ↔ p^(e_p + 1) ∣ num`!
  have hdvd_div_iff : ∀ {p : ℕ} (hp : p.Prime) {num : ℤ} (hnum : Δ ∣ num),
      (p : ℤ) ∣ (num / Δ) ↔ ((p ^ (padicValNat p Δ.natAbs + 1) : ℕ) : ℤ) ∣ num := by
    intro p hp num hnum
    have hmul : Δ * (num / Δ) = num := Int.mul_ediv_cancel' hnum
    obtain ⟨hpeN, hpep1N⟩ := pow_padicValNat_dvd_and_not_dvd hp hΔN
    set e := padicValNat p Δ.natAbs
    set q := Δ.natAbs / p ^ e
    have hΔq : p ^ e * q = Δ.natAbs := Nat.mul_div_cancel' hpeN
    have hnot_pq : ¬ p ∣ q := by
      intro ⟨t, ht⟩; apply hpep1N; refine ⟨t, ?_⟩
      rw [← hΔq, ht, pow_succ]; ring
    have hcop_pq : IsCoprime ((p ^ (e + 1) : ℕ) : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((hp.coprime_iff_not_dvd.mpr hnot_pq).pow_left _)
    have hΔabs : ((Δ.natAbs : ℕ) : ℤ) ∣ num := Int.natAbs_dvd.mpr hnum
    have hdiv_abs : (p : ℤ) ∣ (num / Δ) ↔ (p : ℤ) * ((Δ.natAbs : ℕ) : ℤ) ∣ num := by
      constructor
      · intro hp_d
        have h1 : (p : ℤ) * Δ ∣ Δ * (num / Δ) := by
          have := mul_dvd_mul_left Δ hp_d; convert this using 1; ring
        rw [hmul] at h1
        have h2 : (p : ℤ) * ((Δ.natAbs : ℕ) : ℤ) ∣ (p : ℤ) * Δ := by
          have : ((Δ.natAbs : ℕ) : ℤ) ∣ Δ := Int.natAbs_dvd.mpr (dvd_refl Δ)
          exact mul_dvd_mul_left _ this
        exact dvd_trans h2 h1
      · intro h1
        have h2 : (p : ℤ) * Δ ∣ Δ * (num / Δ) := by
          rw [hmul]
          have : Δ ∣ ((Δ.natAbs : ℕ) : ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
          exact dvd_trans (mul_dvd_mul_left _ this) h1
        have h3 : Δ * (p : ℤ) ∣ Δ * (num / Δ) := by rwa [mul_comm] at h2
        exact (mul_dvd_mul_iff_left hΔ).mp h3
    rw [hdiv_abs, ← hΔq, Nat.cast_mul]
    have hrew : (p : ℤ) * (((p ^ e : ℕ) : ℤ) * (q : ℤ)) = ((p ^ (e + 1) : ℕ) : ℤ) * (q : ℤ) := by
      rw [pow_succ]; push_cast; ring
    rw [hrew]
    constructor
    · intro h; exact dvd_trans (dvd_mul_right _ _) h
    · intro h
      have hq_dvd : (q : ℤ) ∣ num :=
        dvd_trans (by rw [← hΔq, Nat.cast_mul]; exact dvd_mul_left _ _) hΔabs
      exact hcop_pq.mul_dvd h hq_dvd
  -- Now prove both directions of `validBS2_iff_validB2_and_validBOddP`!
  constructor
  · rintro ⟨ho1, ho2, hd1, hd2, hprim, hbonf, hnp1, hnp2⟩
    refine ⟨?_, ?_⟩
    · rw [validB2_iff_of_dvd_gCross hΔ hd1 hd2]
      exact ⟨ho1, ho2, hprim⟩
    · intro p hp
      obtain ⟨hp_prime, hp_odd⟩ := hrel_odd p hp
      have hp2 : p ≠ 2 := by rcases hp_odd with ⟨t, ht⟩; omega
      unfold validBOddP; dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases h1 : p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm
        · exact Or.inr (hnp1 p hp_prime hp2 h1.1 h1.2)
        · exact Or.inl h1
      · by_cases h2 : p ≤ P₀ ∧ (p : ℤ) ∣ z₂.norm
        · exact Or.inr (hnp2 p hp_prime hp2 h2.1 h2.2)
        · exact Or.inl h2
      · by_cases hpS : p ∈ S
        · rw [if_pos hpS]
          have hd_w : (p : ℤ) ∣ (wMapInt k z₁ z₂ b₁ b₂).re := (hbonf p hpS).1
          have hd_num := (hdvd_div_iff hp_prime hd1).mp hd_w
          have hd_neg := (hodd_drop_4k hp_prime hp_odd _).mp hd_num
          have hEq : -(b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re) = b₁ ^ 2 * z₂.re - b₂ ^ 2 * z₁.re := by ring
          rw [← hEq]; exact dvd_neg.mpr hd_neg
        · rw [if_neg hpS, add_zero]
          have hd_num := (hdvd_Δ_iff _).mp hd1 |>.2 p hp
          have hd_neg := (hodd_drop_4k hp_prime hp_odd _).mp hd_num
          have hEq : -(b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re) = b₁ ^ 2 * z₂.re - b₂ ^ 2 * z₁.re := by ring
          rw [← hEq]; exact dvd_neg.mpr hd_neg
      · by_cases hpS : p ∈ S
        · rw [if_pos hpS]
          have hd_w : (p : ℤ) ∣ (wMapInt k z₁ z₂ b₁ b₂).im := (hbonf p hpS).2
          have hd_num := (hdvd_div_iff hp_prime hd2).mp hd_w
          exact (hodd_drop_4k hp_prime hp_odd _).mp hd_num
        · rw [if_neg hpS, add_zero]
          have hd_num := (hdvd_Δ_iff _).mp hd2 |>.2 p hp
          exact (hodd_drop_4k hp_prime hp_odd _).mp hd_num
  · rintro ⟨hv2, hvodd⟩
    have hd1 : Δ ∣ (4 ^ k : ℤ) * (b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re) := by
      rw [hdvd_Δ_iff]
      refine ⟨hv2.2.2.1, fun p hp => ?_⟩
      obtain ⟨hp_prime, hp_odd⟩ := hrel_odd p hp
      rw [hodd_drop_4k hp_prime hp_odd]
      have h1 := (hvodd p hp).2.2.1
      have hle : padicValNat p Δ.natAbs ≤ padicValNat p Δ.natAbs + if p ∈ S then 1 else 0 := Nat.le_add_right _ _
      have hpow : ((p ^ padicValNat p Δ.natAbs : ℕ) : ℤ) ∣
          ((p ^ (padicValNat p Δ.natAbs + if p ∈ S then 1 else 0) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p hle
      have h2 := dvd_trans hpow h1
      have hEq : -(b₁ ^ 2 * z₂.re - b₂ ^ 2 * z₁.re) = b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re := by ring
      rw [← hEq]; exact dvd_neg.mpr h2
    have hd2 : Δ ∣ (4 ^ k : ℤ) * (b₁ ^ 2 * z₂.im - b₂ ^ 2 * z₁.im) := by
      rw [hdvd_Δ_iff]
      refine ⟨hv2.2.2.2.1, fun p hp => ?_⟩
      obtain ⟨hp_prime, hp_odd⟩ := hrel_odd p hp
      rw [hodd_drop_4k hp_prime hp_odd]
      have h1 := (hvodd p hp).2.2.2
      have hle : padicValNat p Δ.natAbs ≤ padicValNat p Δ.natAbs + if p ∈ S then 1 else 0 := Nat.le_add_right _ _
      exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p hle) h1
    have h2_eq := (validB2_iff_of_dvd_gCross hΔ hd1 hd2).mp hv2
    refine ⟨h2_eq.1, h2_eq.2.1, hd1, hd2, h2_eq.2.2, ?_, ?_, ?_⟩
    · intro p hpS
      have hp_rel : p ∈ relPrimesS2 P₀ S z₁ z₂ := Finset.mem_union_left _ (Finset.mem_union_left _ hpS)
      obtain ⟨hp_prime, hp_odd⟩ := hrel_odd p hp_rel
      have hvp := hvodd p hp_rel
      unfold validBOddP at hvp; dsimp only at hvp; rw [if_pos hpS] at hvp
      constructor
      · unfold wMapInt; dsimp only
        rw [hdvd_div_iff hp_prime hd1, hodd_drop_4k hp_prime hp_odd]
        have hEq : -(b₁ ^ 2 * z₂.re - b₂ ^ 2 * z₁.re) = b₂ ^ 2 * z₁.re - b₁ ^ 2 * z₂.re := by ring
        rw [← hEq]; exact dvd_neg.mpr hvp.2.2.1
      · unfold wMapInt; dsimp only
        rw [hdvd_div_iff hp_prime hd2, hodd_drop_4k hp_prime hp_odd]
        exact hvp.2.2.2
    · intro p hp_prime hp2 hpP0 hpdvd
      have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
      have hp_rel : p ∈ relPrimesS2 P₀ S z₁ z₂ := by
        unfold relPrimesS2
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, ?_, mul_ne_zero hz1_ne hz2_ne⟩, hp_odd, hpP0⟩
        exact dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mp hpdvd) _
      rcases (hvodd p hp_rel).1 with h | h
      · exact absurd ⟨hpP0, hpdvd⟩ h
      · exact h
    · intro p hp_prime hp2 hpP0 hpdvd
      have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
      have hp_rel : p ∈ relPrimesS2 P₀ S z₁ z₂ := by
        unfold relPrimesS2
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, ?_, mul_ne_zero hz1_ne hz2_ne⟩, hp_odd, hpP0⟩
        exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hpdvd) _
      rcases (hvodd p hp_rel).2.1 with h | h
      · exact absurd ⟨hpP0, hpdvd⟩ h
      · exact h

/-! ### Section 2: Master Global CRT Sheared Sublattice Decomposition -/

/-- Master global CRT sheared sublattice decomposition for `validBS2 P₀ k S z₁ z₂`. -/
theorem exists_s2_sheared_lattice_decomp {P₀ k : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p ∧ p ≤ P₀)
    {z₁ z₂ : GaussianInt}
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂)
    (hz₁_odd : Odd z₁.norm) (hz₂_odd : Odd z₂.norm)
    (hΔ : gCross z₁ z₂ ≠ 0) :
    let Δ := gCross z₁ z₂
    let Q_bad : ℕ := ∏ p ∈ S ∪ ((z₁.norm.natAbs * z₂.norm.natAbs).primeFactors.filter
        (fun p => Odd p ∧ p ≤ P₀)), p
    ∃ L : List SignedShearedLat,
      L.length ≤ 1024 * 16 ^ k * Q_bad ^ 2 * (Δ.natAbs.divisors.card) ^ 3 ∧
      (∀ b₁ b₂ : ℤ,
        (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
        if validBS2 P₀ k S z₁ z₂ b₁ b₂ then (1 : ℝ) else 0) ∧
      (L.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum =
        ((validWMod2 k 3 z₁ z₂).card : ℝ) * oddLocalDensityS2 P₀ S z₁ z₂ / (4 * (Δ.natAbs : ℝ)) ∧
      (∀ Λ ∈ L,
        (Λ.sgn = 1 ∨ Λ.sgn = -1) ∧
        Odd Λ.E ∧ Odd Λ.g ∧
        Λ.E * Λ.g ^ 2 ∣ Δ.natAbs ∧
        Λ.E * Δ.natAbs ≤ 4 ^ k * Λ.det ∧
        Λ.g * Λ.a₂₂ ≤ 32 * 4 ^ k * Q_bad * Δ.natAbs ∧
        Δ.natAbs ≤ 4 ^ k * Λ.g * Λ.a₂₂ ∧
        (∀ m₁ m₂ : ℤ,
          let h₁ : ℤ := (Λ.q : ℤ) * m₁ - Λ.μ * m₂
          Δ ∣ ((8 * 4 ^ k * Q_bad * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * z₁.re - m₂ ^ 2 * z₂.re) ∧
          Δ ∣ ((8 * 4 ^ k * Q_bad * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * z₁.im - m₂ ^ 2 * z₂.im)) ∧
        (∀ n : ℤ × ℤ,
          (Λ.E : ℤ) ∣ (Λ.pt n).1 ∧ (Λ.E : ℤ) ∣ (Λ.pt n).2 ∧
          ((Λ.E * Δ.natAbs : ℕ) : ℤ) ∣ (4 ^ k : ℤ) * ((Λ.pt n).2 ^ 2 * z₁.re - (Λ.pt n).1 ^ 2 * z₂.re) ∧
          ((Λ.E * Δ.natAbs : ℕ) : ℤ) ∣ (4 ^ k : ℤ) * ((Λ.pt n).1 ^ 2 * z₂.im - (Λ.pt n).2 ^ 2 * z₁.im))) := by
  set Δ := gCross z₁ z₂
  set v₂ := padicValNat 2 Δ.natAbs
  set badSet : Finset ℕ := S ∪ ((z₁.norm.natAbs * z₂.norm.natAbs).primeFactors.filter (fun p => Odd p ∧ p ≤ P₀))
  set Q_bad : ℕ := ∏ p ∈ badSet, p
  have hΔN : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hz1_ne : z₁.norm.natAbs ≠ 0 := by
    intro h0; have h1 : z₁.norm = 0 := Int.natAbs_eq_zero.mp h0
    rw [h1] at hz₁_odd; rcases hz₁_odd with ⟨t, ht⟩; omega
  have hz2_ne : z₂.norm.natAbs ≠ 0 := by
    intro h0; have h1 : z₂.norm = 0 := Int.natAbs_eq_zero.mp h0
    rw [h1] at hz₂_odd; rcases hz₂_odd with ⟨t, ht⟩; omega
  have hrel_odd : ∀ p ∈ relPrimesS2 P₀ S z₁ z₂, p.Prime ∧ Odd p := by
    intro p hp
    unfold relPrimesS2 at hp
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors] at hp
    rcases hp with (h1 | ⟨⟨hp', _, _⟩, hodd, _⟩) | ⟨⟨hp', _, _⟩, hodd⟩
    · exact ⟨(hS p h1).1, (hS p h1).2.1⟩
    · exact ⟨hp', hodd⟩
    · exact ⟨hp', hodd⟩
  -- For any `p ∈ relPrimesS2`, `isBadP p ↔ p ∈ badSet`!
  have hisBad_iff : ∀ p ∈ relPrimesS2 P₀ S z₁ z₂,
      (p ∈ S ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm * z₂.norm)) ↔ p ∈ badSet := by
    intro p hp
    obtain ⟨hp_prime, hp_odd⟩ := hrel_odd p hp
    dsimp only [badSet]
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro (h | ⟨hpP0, hd⟩)
      · exact Or.inl h
      · right
        refine ⟨⟨hp_prime, ?_, mul_ne_zero hz1_ne hz2_ne⟩, hp_odd, hpP0⟩
        have hN : p ∣ (z₁.norm * z₂.norm).natAbs := Int.ofNat_dvd_left.mp hd
        rwa [Int.natAbs_mul] at hN
    · rintro (h | ⟨⟨_, hd, _⟩, _, hpP0⟩)
      · exact Or.inl h
      · right; refine ⟨hpP0, ?_⟩
        rw [← Int.natAbs_mul] at hd
        exact Int.ofNat_dvd_left.mpr hd
  -- Inductive CRT assembly over any subset `P ⊆ relPrimesS2`!
  have hind_P : ∀ P : Finset ℕ, P ⊆ relPrimesS2 P₀ S z₁ z₂ →
      let M_P : ℕ := 2 ^ v₂ * ∏ p ∈ P, p ^ padicValNat p Δ.natAbs
      let Q_P : ℕ := ∏ p ∈ P, (if p ∈ badSet then p else 1)
      ∃ L : List SignedShearedLat,
        L.length ≤ 1024 * 16 ^ k * Q_P ^ 2 * (∏ p ∈ P, (padicValNat p Δ.natAbs + 1) ^ 3) ∧
        (∀ b₁ b₂ : ℤ,
          (L.map (fun Λ => (Λ.sgn : ℝ) * if Λ.mem b₁ b₂ then (1 : ℝ) else 0)).sum =
          if validB2 k z₁ z₂ b₁ b₂ ∧ ∀ p ∈ P, validBOddP P₀ S z₁ z₂ p b₁ b₂ then (1 : ℝ) else 0) ∧
        (L.map (fun Λ => (Λ.sgn : ℝ) / (Λ.det : ℝ))).sum =
          (((validWMod2 k 3 z₁ z₂).card : ℝ) / (4 * (2 ^ v₂ : ℝ))) *
            (∏ p ∈ P, localS2Factor P₀ S z₁ z₂ p / ((p : ℝ) ^ padicValNat p Δ.natAbs)) ∧
        (∀ Λ ∈ L,
          (Λ.sgn = 1 ∨ Λ.sgn = -1) ∧
          Λ.a₂₂ ∣ 2 ^ (v₂ + 3) * ∏ p ∈ P, p ^ (padicValNat p Δ.natAbs + 1) ∧
          Odd Λ.E ∧ Odd Λ.g ∧
          Λ.E * Λ.g ^ 2 ∣ M_P ∧
          Λ.E * M_P ≤ 4 ^ k * Λ.det ∧
          Λ.g * Λ.a₂₂ ≤ 32 * 4 ^ k * Q_P * M_P ∧
          M_P ≤ 4 ^ k * Λ.g * Λ.a₂₂ ∧
          (∀ m₁ m₂ : ℤ,
            let h₁ : ℤ := (Λ.q : ℤ) * m₁ - Λ.μ * m₂
            ((M_P : ℕ) : ℤ) ∣ ((8 * 4 ^ k * Q_P * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * z₁.re - m₂ ^ 2 * z₂.re) ∧
            ((M_P : ℕ) : ℤ) ∣ ((8 * 4 ^ k * Q_P * Λ.E * Λ.g ^ 2 : ℕ) : ℤ) * (h₁ ^ 2 * z₁.im - m₂ ^ 2 * z₂.im)) ∧
          (∀ n : ℤ × ℤ,
            (Λ.E : ℤ) ∣ (Λ.pt n).1 ∧ (Λ.E : ℤ) ∣ (Λ.pt n).2 ∧
            ((Λ.E * M_P : ℕ) : ℤ) ∣ (4 ^ k : ℤ) * ((Λ.pt n).2 ^ 2 * z₁.re - (Λ.pt n).1 ^ 2 * z₂.re) ∧
            ((Λ.E * M_P : ℕ) : ℤ) ∣ (4 ^ k : ℤ) * ((Λ.pt n).1 ^ 2 * z₂.im - (Λ.pt n).2 ^ 2 * z₁.im))) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨hlen2, hind2, hdens2, hinv2⟩ := latList2_spec (k := k) hz₁ hz₁_odd hz₂_odd hΔ
      refine ⟨latList2 k z₁ z₂, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.prod_empty, one_pow, mul_one]; exact hlen2
      · intro b₁ b₂
        simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
        exact (hind2 b₁ b₂).symm
      · simp only [Finset.prod_empty, mul_one]; exact hdens2
      · intro Λ hΛ
        obtain ⟨hsgn, hE1, hg1, ha22_div, ha22_ub, ha22_lb, hdet_lb, hpt_val, hdual2⟩ := hinv2 Λ hΛ
        refine ⟨hsgn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using ha22_div
        · rw [hE1]; exact odd_one
        · rw [hg1]; exact odd_one
        · rw [hE1, hg1]; simp
        · rw [hE1]; simpa using hdet_lb
        · rw [hg1]; simp only [Finset.prod_empty, mul_one, one_mul]; exact ha22_ub
        · rw [hg1]; simp only [Finset.prod_empty, mul_one]; exact ha22_lb
        · intro m₁ m₂
          rw [hE1, hg1]
          simp only [Finset.prod_empty, mul_one, one_pow]
          have hd := hdual2 m₁ m₂
          exact ⟨by simpa using hd.1, by simpa using hd.2⟩
        · intro n; rw [hE1]
          have hv := hpt_val n
          refine ⟨by simp, by simp, ?_, ?_⟩
          · simpa using hv.2.2.1
          · simpa using hv.2.2.2.1
    | @insert p P hp_notin ih =>
      intro hsub
      have hp_rel : p ∈ relPrimesS2 P₀ S z₁ z₂ := hsub (Finset.mem_insert_self p P)
      have hP_sub : P ⊆ relPrimesS2 P₀ S z₁ z₂ := Finset.Subset.trans (Finset.subset_insert p P) hsub
      obtain ⟨hp_prime, hp_odd⟩ := hrel_odd p hp_rel
      obtain ⟨L₁, hlen1, hind1, hdens1, hinv1⟩ := ih hP_sub
      obtain ⟨hlen2, hind2, hdens2, hinv2⟩ := latListOddP_spec hp_prime hp_odd hz₁ hz₂ hΔ hp_rel
      have hpt_dvd2 := latListOddP_pt_dvd_pow (P₀ := P₀) (S := S) hp_prime hz₁ hz₂ hΔ
      set L₂ := latListOddP P₀ S z₁ z₂ p
      set e := padicValNat p Δ.natAbs
      set M_P : ℕ := 2 ^ v₂ * ∏ q ∈ P, q ^ padicValNat q Δ.natAbs
      set Q_P : ℕ := ∏ q ∈ P, (if q ∈ badSet then q else 1)
      set q_p : ℕ := if p ∈ badSet then p else 1
      have hbad_eq : (if p ∈ S ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm * z₂.norm) then p else 1) = q_p := by
        dsimp only [q_p]
        by_cases h : p ∈ badSet
        · rw [if_pos ((hisBad_iff p hp_rel).mpr h), if_pos h]
        · rw [if_neg (fun h' => h ((hisBad_iff p hp_rel).mp h')), if_neg h]
      have hbad_sq : (if p ∈ S ∨ (p ≤ P₀ ∧ (p : ℤ) ∣ z₁.norm * z₂.norm) then p ^ 2 else 1) = q_p ^ 2 := by
        dsimp only [q_p]
        by_cases h : p ∈ badSet
        · rw [if_pos ((hisBad_iff p hp_rel).mpr h), if_pos h]
        · rw [if_neg (fun h' => h ((hisBad_iff p hp_rel).mp h')), if_neg h, one_pow]
      -- Coprimality between `p` and `2`, and between `p` and every `q ∈ P`
      have hcop_p_2 : Nat.Coprime 2 p :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hp_odd with ⟨t, ht⟩; omega)
      have hcop_P_p : ∀ r : ℕ, Nat.Coprime (2 ^ (v₂ + 3) * ∏ q ∈ P, q ^ (padicValNat q Δ.natAbs + 1)) (p ^ r) := by
        intro r
        refine Nat.Coprime.mul_left ((hcop_p_2.pow_left _).pow_right _) ?_
        refine Nat.Coprime.prod_left fun q hq => ?_
        have hqP := (hrel_odd q (hP_sub hq)).1
        have hne : q ≠ p := fun h => hp_notin (h ▸ hq)
        exact ((hqP.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hqP hp_prime).mp hd)).pow_left _).pow_right _
      have hcop_MP_p : ∀ r : ℕ, Nat.Coprime M_P (p ^ r) := by
        intro r
        have hdiv : M_P ∣ 2 ^ (v₂ + 3) * ∏ q ∈ P, q ^ (padicValNat q Δ.natAbs + 1) := by
          dsimp only [M_P]
          exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega))
            (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.pow_dvd_pow q (Nat.le_succ _))
        exact (hcop_P_p r).coprime_dvd_left hdiv
      have hcop_L : ∀ Λ₁ ∈ L₁, ∀ Λ₂ ∈ L₂, Nat.Coprime Λ₁.a₂₂ Λ₂.a₂₂ := fun Λ₁ h1 Λ₂ h2 =>
        (hcop_P_p (e + 1)).coprime_dvd_left (hinv1 Λ₁ h1).2.1 |>.coprime_dvd_right (hinv2 Λ₂ h2).2.1
      refine ⟨SignedShearedLat.crtList L₁ L₂, ?_, ?_, ?_, ?_⟩
      · -- Length bound
        rw [SignedShearedLat.crtList_length, Finset.prod_insert hp_notin, Finset.prod_insert hp_notin]
        rw [hbad_sq] at hlen2
        have h1 : L₁.length * L₂.length ≤
            (1024 * 16 ^ k * Q_P ^ 2 * ∏ q ∈ P, (padicValNat q Δ.natAbs + 1) ^ 3) *
            (q_p ^ 2 * (e + 1) ^ 3) := Nat.mul_le_mul hlen1 hlen2
        calc L₁.length * L₂.length ≤ _ := h1
          _ = 1024 * 16 ^ k * (q_p * Q_P) ^ 2 * ((e + 1) ^ 3 * ∏ q ∈ P, (padicValNat q Δ.natAbs + 1) ^ 3) := by ring
      · -- Indicator identity
        intro b₁ b₂
        rw [SignedShearedLat.crtList_indicator_sum hcop_L b₁ b₂, hind1 b₁ b₂, hind2 b₁ b₂]
        simp only [Finset.mem_insert, forall_eq_or_imp]
        by_cases h1 : validB2 k z₁ z₂ b₁ b₂ ∧ ∀ q ∈ P, validBOddP P₀ S z₁ z₂ q b₁ b₂
        · by_cases h2 : validBOddP P₀ S z₁ z₂ p b₁ b₂
          · rw [if_pos h1, if_pos h2, mul_one, if_pos ⟨h1.1, h2, h1.2⟩]
          · rw [if_pos h1, if_neg h2, mul_zero, if_neg (fun h => h2 h.2.1)]
        · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.1, h.2.2⟩)]
      · -- Density identity
        rw [SignedShearedLat.crtList_density_sum, hdens1, hdens2, Finset.prod_insert hp_notin]
        ring
      · -- Per-lattice invariants
        intro Λ hΛ
        rcases SignedShearedLat.mem_crtList_iff.mp hΛ with ⟨Λ₁, h1, Λ₂, h2, rfl⟩
        have hcop_a22 : Nat.Coprime Λ₁.a₂₂ Λ₂.a₂₂ := hcop_L Λ₁ h1 Λ₂ h2
        obtain ⟨hsgn1, ha22_1, hEodd1, hgodd1, hEg2_1, hdet1, hub1, hlb1, hdual1, hpt1⟩ := hinv1 Λ₁ h1
        obtain ⟨hsgn2, ha22_2, hE2, hEg2_2, hub2, hlb2, hdet2, hEp2, hdual2⟩ := hinv2 Λ₂ h2
        have hpt2_pe := hpt_dvd2 Λ₂ h2
        rw [hbad_eq] at hub2
        have hEodd2 : Odd Λ₂.E := by
          rcases hE2 with h | h
          · rw [h]; exact odd_one
          · rw [h]; exact hp_odd
        have hgodd2 : Odd Λ₂.g := by
          have hg2_dvd : Λ₂.g ^ 2 ∣ p ^ e := dvd_trans (dvd_mul_left _ _) hEg2_2
          have hodd_pe : Odd (p ^ e) := hp_odd.pow
          have hnot2 : ¬ 2 ∣ Λ₂.g := fun h => by
            have h2pe : 2 ∣ p ^ e := dvd_trans (dvd_trans h (dvd_pow_self _ (by norm_num))) hg2_dvd
            rcases hodd_pe with ⟨t, ht⟩; rcases h2pe with ⟨u, hu⟩; omega
          exact Nat.odd_iff.mpr (by omega)
        have hMP_ins : 2 ^ v₂ * ∏ q ∈ insert p P, q ^ padicValNat q Δ.natAbs = M_P * p ^ e := by
          rw [Finset.prod_insert hp_notin]; dsimp only [M_P, e]; ring
        have hQP_ins : (∏ q ∈ insert p P, if q ∈ badSet then q else 1) = q_p * Q_P :=
          Finset.prod_insert hp_notin
        have hcrt_sgn : (SignedShearedLat.crt Λ₁ Λ₂).sgn = Λ₁.sgn * Λ₂.sgn := rfl
        have hcrt_E : (SignedShearedLat.crt Λ₁ Λ₂).E = Λ₁.E * Λ₂.E := rfl
        have hcrt_g : (SignedShearedLat.crt Λ₁ Λ₂).g = Λ₁.g * Λ₂.g := rfl
        have hcrt_q : (SignedShearedLat.crt Λ₁ Λ₂).q = Λ₁.q * Λ₂.q := rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcrt_sgn]; rcases hsgn1 with h | h <;> rcases hsgn2 with h' | h' <;> simp [h, h']
        · rw [SignedShearedLat.crt_a₂₂, Finset.prod_insert hp_notin]
          have hmul := Nat.mul_dvd_mul ha22_1 ha22_2
          convert hmul using 1; dsimp only [e]; ring
        · rw [hcrt_E]; exact hEodd1.mul hEodd2
        · rw [hcrt_g]; exact hgodd1.mul hgodd2
        · rw [hMP_ins, hcrt_E, hcrt_g]
          have hmul := Nat.mul_dvd_mul hEg2_1 hEg2_2
          convert hmul using 1; ring
        · rw [hMP_ins, hcrt_E, SignedShearedLat.crt_det]
          have hmul := Nat.mul_le_mul hdet1 hdet2
          calc Λ₁.E * Λ₂.E * (M_P * p ^ e) = (Λ₁.E * M_P) * (Λ₂.E * p ^ e) := by ring
            _ ≤ (4 ^ k * Λ₁.det) * Λ₂.det := hmul
            _ = 4 ^ k * (Λ₁.det * Λ₂.det) := by ring
        · rw [hMP_ins, hQP_ins, hcrt_g, SignedShearedLat.crt_a₂₂]
          have hmul := Nat.mul_le_mul hub1 hub2
          calc Λ₁.g * Λ₂.g * (Λ₁.a₂₂ * Λ₂.a₂₂) = (Λ₁.g * Λ₁.a₂₂) * (Λ₂.g * Λ₂.a₂₂) := by ring
            _ ≤ (32 * 4 ^ k * Q_P * M_P) * (q_p * p ^ e) := hmul
            _ = 32 * 4 ^ k * (q_p * Q_P) * (M_P * p ^ e) := by ring
        · rw [hMP_ins, hcrt_g, SignedShearedLat.crt_a₂₂]
          have hmul := Nat.mul_le_mul hlb1 hlb2
          calc M_P * p ^ e ≤ (4 ^ k * Λ₁.g * Λ₁.a₂₂) * (Λ₂.g * Λ₂.a₂₂) := hmul
            _ = 4 ^ k * (Λ₁.g * Λ₂.g) * (Λ₁.a₂₂ * Λ₂.a₂₂) := by ring
        · -- Dual congruence propagation!
          intro m₁ m₂
          rw [hMP_ins, hQP_ins, hcrt_E, hcrt_g, hcrt_q]
          obtain ⟨hμ1, hμ2⟩ := SignedShearedLat.crt_μ_spec hcop_a22
          obtain ⟨r₁, hr1⟩ := hμ1
          obtain ⟨r₂, hr2⟩ := hμ2
          set h₁ : ℤ := ((Λ₁.q * Λ₂.q : ℕ) : ℤ) * m₁ - (SignedShearedLat.crt Λ₁ Λ₂).μ * m₂
          have hh1_1 : h₁ = (Λ₁.q : ℤ) * ((Λ₂.q : ℤ) * m₁ - r₁ * m₂) - Λ₁.μ * m₂ := by
            dsimp only [h₁]
            have hμ_eq : (SignedShearedLat.crt Λ₁ Λ₂).μ = Λ₁.μ + (Λ₁.q : ℤ) * r₁ := by linarith
            rw [hμ_eq, Nat.cast_mul]; ring
          have hh1_2 : h₁ = (Λ₂.q : ℤ) * ((Λ₁.q : ℤ) * m₁ - r₂ * m₂) - Λ₂.μ * m₂ := by
            dsimp only [h₁]
            have hμ_eq : (SignedShearedLat.crt Λ₁ Λ₂).μ = Λ₂.μ + (Λ₂.q : ℤ) * r₂ := by linarith
            rw [hμ_eq, Nat.cast_mul]; ring
          have hd1 := hdual1 ((Λ₂.q : ℤ) * m₁ - r₁ * m₂) m₂
          have hd2 := hdual2 ((Λ₁.q : ℤ) * m₁ - r₂ * m₂) m₂
          have hcop_MPZ : IsCoprime ((M_P : ℕ) : ℤ) ((p ^ e : ℕ) : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr (hcop_MP_p e)
          have hC1_dvd : (8 * 4 ^ k * Q_P * Λ₁.E * Λ₁.g ^ 2) ∣
              (8 * 4 ^ k * (q_p * Q_P) * (Λ₁.E * Λ₂.E) * (Λ₁.g * Λ₂.g) ^ 2) :=
            ⟨q_p * Λ₂.E * Λ₂.g ^ 2, by ring⟩
          have hC2_dvd : ((if p ∈ S then p else 1) * Λ₂.E * Λ₂.g ^ 2) ∣
              (8 * 4 ^ k * (q_p * Q_P) * (Λ₁.E * Λ₂.E) * (Λ₁.g * Λ₂.g) ^ 2) := by
            have hSp : (if p ∈ S then p else 1) ∣ q_p := by
              dsimp only [q_p]
              by_cases hpS : p ∈ S
              · rw [if_pos hpS, if_pos (Finset.mem_union_left _ hpS)]
              · rw [if_neg hpS]; exact one_dvd _
            obtain ⟨t, ht⟩ := hSp
            exact ⟨8 * 4 ^ k * t * Q_P * Λ₁.E * Λ₁.g ^ 2, by rw [ht]; ring⟩
          rw [Nat.cast_mul]
          constructor
          · refine hcop_MPZ.mul_dvd ?_ ?_
            · rw [hh1_1]
              exact dvd_trans hd1.1 (mul_dvd_mul_right (by exact_mod_cast hC1_dvd) _)
            · rw [hh1_2]
              exact dvd_trans hd2.1 (mul_dvd_mul_right (by exact_mod_cast hC2_dvd) _)
          · refine hcop_MPZ.mul_dvd ?_ ?_
            · rw [hh1_1]
              exact dvd_trans hd1.2 (mul_dvd_mul_right (by exact_mod_cast hC1_dvd) _)
            · rw [hh1_2]
              exact dvd_trans hd2.2 (mul_dvd_mul_right (by exact_mod_cast hC2_dvd) _)
        · -- `E`-divisibility propagation!
          intro n
          rw [hMP_ins, hcrt_E]
          have hmem : (SignedShearedLat.crt Λ₁ Λ₂).mem
              ((SignedShearedLat.crt Λ₁ Λ₂).pt n).1 ((SignedShearedLat.crt Λ₁ Λ₂).pt n).2 :=
            (SignedShearedLat.mem_iff_exists_pt (SignedShearedLat.crt Λ₁ Λ₂) _ _).mpr ⟨n, rfl⟩
          obtain ⟨hmem1, hmem2⟩ := (SignedShearedLat.crt_mem_iff hcop_a22 _ _).mp hmem
          obtain ⟨n₁, hn1⟩ := (SignedShearedLat.mem_iff_exists_pt Λ₁ _ _).mp hmem1
          obtain ⟨n₂, hn2⟩ := (SignedShearedLat.mem_iff_exists_pt Λ₂ _ _).mp hmem2
          have hp1 := hpt1 n₁; rw [hn1] at hp1
          have hp2_pe := hpt2_pe n₂; rw [hn2] at hp2_pe
          -- Coprimality of `Λ₁.E * M_P` and `Λ₂.E * p^e`
          have hE1_dvd_MP : Λ₁.E ∣ M_P := dvd_trans (dvd_mul_right _ _) hEg2_1
          have hE2_dvd_p : Λ₂.E ∣ p := by rcases hE2 with h | h; rw [h]; exact one_dvd _; rw [h]
          have hcop_E12 : Nat.Coprime Λ₁.E Λ₂.E :=
            ((hcop_MP_p 1).coprime_dvd_left hE1_dvd_MP).coprime_dvd_right (by simpa using hE2_dvd_p)
          have hcop_EM : Nat.Coprime (Λ₁.E * M_P) (Λ₂.E * p ^ e) := by
            have h1 : Λ₁.E * M_P ∣ M_P * M_P := Nat.mul_dvd_mul_right hE1_dvd_MP M_P
            have h2 : Λ₂.E * p ^ e ∣ p ^ (e + 1) := by
              rw [pow_succ']; exact Nat.mul_dvd_mul_right hE2_dvd_p (p ^ e)
            exact (((hcop_MP_p (e + 1)).mul_left (hcop_MP_p (e + 1))).coprime_dvd_left h1).coprime_dvd_right h2
          have hcop_E12Z : IsCoprime (Λ₁.E : ℤ) (Λ₂.E : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_E12
          have hcop_EMZ : IsCoprime ((Λ₁.E * M_P : ℕ) : ℤ) ((Λ₂.E * p ^ e : ℕ) : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr hcop_EM
          have h2_b12 : (Λ₂.E : ℤ) ∣ ((SignedShearedLat.crt Λ₁ Λ₂).pt n).1 ∧
              (Λ₂.E : ℤ) ∣ ((SignedShearedLat.crt Λ₁ Λ₂).pt n).2 ∧
              ((Λ₂.E * p ^ e : ℕ) : ℤ) ∣
                (4 ^ k : ℤ) * (((SignedShearedLat.crt Λ₁ Λ₂).pt n).2 ^ 2 * z₁.re -
                              ((SignedShearedLat.crt Λ₁ Λ₂).pt n).1 ^ 2 * z₂.re) ∧
              ((Λ₂.E * p ^ e : ℕ) : ℤ) ∣
                (4 ^ k : ℤ) * (((SignedShearedLat.crt Λ₁ Λ₂).pt n).1 ^ 2 * z₂.im -
                              ((SignedShearedLat.crt Λ₁ Λ₂).pt n).2 ^ 2 * z₁.im) := by
            rcases hE2 with hE2_1 | hE2_p
            · rw [hE2_1, Nat.cast_one, one_mul]
              refine ⟨one_dvd _, one_dvd _, ?_, ?_⟩
              · have hEq : -( ((SignedShearedLat.crt Λ₁ Λ₂).pt n).1 ^ 2 * z₂.re -
                              ((SignedShearedLat.crt Λ₁ Λ₂).pt n).2 ^ 2 * z₁.re) =
                    ((SignedShearedLat.crt Λ₁ Λ₂).pt n).2 ^ 2 * z₁.re -
                    ((SignedShearedLat.crt Λ₁ Λ₂).pt n).1 ^ 2 * z₂.re := by ring
                rw [← hEq]; exact dvd_mul_of_dvd_right (dvd_neg.mpr hp2_pe.1) _
              · exact dvd_mul_of_dvd_right hp2_pe.2 _
            · have hp2_ep1 := (hEp2 hE2_p).2 n₂
              rw [hn2] at hp2_ep1
              rw [hE2_p, ← pow_succ']
              refine ⟨hp2_ep1.1, hp2_ep1.2.1, ?_, ?_⟩
              · have hEq : -( ((SignedShearedLat.crt Λ₁ Λ₂).pt n).1 ^ 2 * z₂.re -
                              ((SignedShearedLat.crt Λ₁ Λ₂).pt n).2 ^ 2 * z₁.re) =
                    ((SignedShearedLat.crt Λ₁ Λ₂).pt n).2 ^ 2 * z₁.re -
                    ((SignedShearedLat.crt Λ₁ Λ₂).pt n).1 ^ 2 * z₂.re := by ring
                rw [← hEq]; exact dvd_mul_of_dvd_right (dvd_neg.mpr hp2_ep1.2.2.1) _
              · exact dvd_mul_of_dvd_right hp2_ep1.2.2.2 _
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Nat.cast_mul]; exact hcop_E12Z.mul_dvd hp1.1 h2_b12.1
          · rw [Nat.cast_mul]; exact hcop_E12Z.mul_dvd hp1.2.1 h2_b12.2.1
          · have hrew : ((Λ₁.E * Λ₂.E * (M_P * p ^ e) : ℕ) : ℤ) =
                ((Λ₁.E * M_P : ℕ) : ℤ) * ((Λ₂.E * p ^ e : ℕ) : ℤ) := by push_cast; ring
            rw [hrew]; exact hcop_EMZ.mul_dvd hp1.2.2.1 h2_b12.2.2.1
          · have hrew : ((Λ₁.E * Λ₂.E * (M_P * p ^ e) : ℕ) : ℤ) =
                ((Λ₁.E * M_P : ℕ) : ℤ) * ((Λ₂.E * p ^ e : ℕ) : ℤ) := by push_cast; ring
            rw [hrew]; exact hcop_EMZ.mul_dvd hp1.2.2.2 h2_b12.2.2.2
  -- Now instantiate `P = relPrimesS2 P₀ S z₁ z₂`!
  obtain ⟨L, hlen, hind, hdens, hinv⟩ := hind_P (relPrimesS2 P₀ S z₁ z₂) Finset.Subset.rfl
  have hM_eq : 2 ^ v₂ * ∏ p ∈ relPrimesS2 P₀ S z₁ z₂, p ^ padicValNat p Δ.natAbs = Δ.natAbs :=
    eq_two_pow_mul_prod_odd_primes hΔN hrel_odd Finset.subset_union_right
  have hQ_eq : (∏ p ∈ relPrimesS2 P₀ S z₁ z₂, if p ∈ badSet then p else 1) = Q_bad := by
    rw [← Finset.prod_filter]
    have hfilt : (relPrimesS2 P₀ S z₁ z₂).filter (fun p => p ∈ badSet) = badSet := by
      ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hp; exact Finset.mem_union_left _ hp
    rw [hfilt]
  have hdiv_cube : (∏ p ∈ relPrimesS2 P₀ S z₁ z₂, (padicValNat p Δ.natAbs + 1) ^ 3) ≤
      (Δ.natAbs.divisors.card) ^ 3 := by
    have hprod_eq : (∏ p ∈ relPrimesS2 P₀ S z₁ z₂, (padicValNat p Δ.natAbs + 1) ^ 3) =
        (∏ p ∈ relPrimesS2 P₀ S z₁ z₂, (padicValNat p Δ.natAbs + 1)) ^ 3 := by
      rw [Finset.prod_pow]
    rw [hprod_eq]
    exact Nat.pow_le_pow_left (prod_padicValNat_succ_le_card_divisors hΔN (fun p hp => (hrel_odd p hp).1)) 3
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · rw [hQ_eq] at hlen
    exact le_trans hlen (Nat.mul_le_mul_left _ hdiv_cube)
  · intro b₁ b₂
    rw [hind b₁ b₂]
    have hiff := validBS2_iff_validB2_and_validBOddP (k := k) hS hz₁_odd hz₂_odd hΔ b₁ b₂
    by_cases h : validBS2 P₀ k S z₁ z₂ b₁ b₂
    · rw [if_pos (hiff.mp h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mpr h')), if_neg h]
  · rw [hdens, Finset.prod_div_distrib]
    change (((validWMod2 k 3 z₁ z₂).card : ℝ) / (4 * (2 ^ v₂ : ℝ))) *
      (oddLocalDensityS2 P₀ S z₁ z₂ / ∏ p ∈ relPrimesS2 P₀ S z₁ z₂, (p : ℝ) ^ padicValNat p Δ.natAbs) = _
    have hM_eqR : (2 ^ v₂ : ℝ) * ∏ p ∈ relPrimesS2 P₀ S z₁ z₂, (p : ℝ) ^ padicValNat p Δ.natAbs = (Δ.natAbs : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hM_eq
      push_cast at this; exact this
    have h2ne : (2 ^ v₂ : ℝ) ≠ 0 := by positivity
    have hPne : (∏ p ∈ relPrimesS2 P₀ S z₁ z₂, (p : ℝ) ^ padicValNat p Δ.natAbs) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hrel_odd p hp).1.pos
      positivity
    have hΔne : (Δ.natAbs : ℝ) ≠ 0 := by exact_mod_cast hΔN
    field_simp [h2ne, hPne, hΔne]
    rw [← hM_eqR]; ring
  · intro Λ hΛ
    obtain ⟨hsgn, _, hEodd, hgodd, hEg2, hdet, hub, hlb, hdual, hpt⟩ := hinv Λ hΛ
    rw [hM_eq] at hEg2 hdet hub hlb hdual hpt
    rw [hQ_eq] at hub hdual
    refine ⟨hsgn, hEodd, hgodd, hEg2, hdet, hub, hlb, ?_, hpt⟩
    intro m₁ m₂
    have hd := hdual m₁ m₂
    exact ⟨Int.natAbs_dvd.mp hd.1, Int.natAbs_dvd.mp hd.2⟩

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
