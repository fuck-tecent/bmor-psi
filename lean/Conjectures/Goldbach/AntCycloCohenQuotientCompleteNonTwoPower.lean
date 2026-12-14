import Mathlib

theorem Conjectures.Goldbach.AntCycloCohenQuotientCompleteNonTwoPower : (by
  classical
  exact ∀ (n : ℕ) [NeZero n],
    (∀ k : ℕ, n ≠ 2 ^ k) →
    ∀ I : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)),
      I ≠ ⊥ →
      ∀ a : NumberField.RingOfIntegers (CyclotomicField n ℚ) ⧸ I,
        ∃ u v : NumberField.RingOfIntegers (CyclotomicField n ℚ) ⧸ I,
          IsUnit u ∧ IsUnit v ∧ u + v = a) := by
  classical
  have oddf : ∀ (n : ℕ) [NeZero n],
    (∃ p : ℕ, p.Prime ∧ Nat.mod p 2 = 1 ∧ p ∣ n) →
    ∀ P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)),
      P.IsPrime → P.absNorm ≠ 2 := by
    intro n _ ⟨p, hp, hodd, hpn⟩ P hP hn
    have hF : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1 : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne n⟩
    have h2 := CyclotomicField.isCyclotomicExtension n ℚ
    have hmax : (Ideal.span {((2 : ℕ) : ℤ)}).IsMaximal := by
      apply PrincipalIdealRing.isMaximal_of_irreducible
      exact Int.prime_two.irreducible
    have hmem : ((2 : ℕ) : NumberField.RingOfIntegers (CyclotomicField n ℚ)) ∈ P := by
      have := Ideal.absNorm_mem P
      rwa [hn] at this
    have hl : P.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := by
      constructor
      apply hmax.eq_of_le
      · exact (Ideal.IsPrime.under ℤ P).ne_top
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        show algebraMap ℤ (NumberField.RingOfIntegers (CyclotomicField n ℚ)) ((2 : ℕ) : ℤ) ∈ P
        simpa using hmem
    have h2n : (Ideal.span {((2 : ℕ) : ℤ)}).absNorm = 2 := by
      rw [Ideal.absNorm_span_singleton]
      simp
    have hPn := Ideal.absNorm_pow_inertiaDeg (Ideal.span {((2 : ℕ) : ℤ)}) P
    rw [h2n, hn] at hPn
    have hf : P.inertiaDeg ℤ = 1 := by
      have := Nat.pow_right_injective (le_refl 2) (hPn.trans (pow_one 2).symm)
      exact this
    have key : ∀ m : ℕ, orderOf ((2 : ℕ) : ZMod m) = 1 → m = 1 := by
      intro m hm
      rw [orderOf_eq_one_iff] at hm
      have h3 : ((1 : ℕ) : ZMod m) = 0 := by
        have : ((2 : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) + 1 := by push_cast; ring
        rw [this] at hm
        push_cast
        simpa using hm
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact Nat.dvd_one.mp h3
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 3 with h | h
      · interval_cases p; norm_num at hodd
      · exact h
    obtain ⟨v, m, hmo, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
    rcases v with _ | k
    · rw [pow_zero, one_mul] at hnm
      have hdeg := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := n) (p := 2)
        (hp := hF) (K := CyclotomicField n ℚ) (P := P) (hP₁ := hP) (hP₂ := hl) (hK := h2)
        (by rw [hnm]; exact hmo.not_two_dvd_nat)
      rw [hf] at hdeg
      have := key n hdeg.symm
      rw [this] at hpn
      have := Nat.le_of_dvd one_pos hpn
      omega
    · have hdeg := @IsCyclotomicExtension.Rat.inertiaDeg_eq n m 2 k hF (CyclotomicField n ℚ)
        _ _ P hP hl h2 hnm
        hmo.not_two_dvd_nat
      rw [hf] at hdeg
      have := key m hdeg.symm
      rw [this, mul_one] at hnm
      rw [hnm] at hpn
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpn)
      omega
  have pp : ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) (k : ℕ),
    P.IsPrime → P ≠ ⊥ → 1 ≤ k →
    ((∀ a : NumberField.RingOfIntegers K ⧸ (P ^ k),
        ∃ u v : NumberField.RingOfIntegers K ⧸ (P ^ k), IsUnit u ∧ IsUnit v ∧ u + v = a) ↔
      P.absNorm ≠ 2) := by
    intro K _ _ P k hP hP0 hk
    have hPm : P.IsMaximal := hP.isMaximal hP0
    have hk0 : k ≠ 0 := by omega
    have hU : ∀ x : NumberField.RingOfIntegers K,
        IsUnit (Ideal.Quotient.mk (P ^ k) x) ↔ x ∉ P :=
      fun x => Ideal.Quotient.isUnit_mk_pow_iff_notMem P hk0
    have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ P) = P.absNorm := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have hN0 : P.absNorm ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hP0
    have hN1 : P.absNorm ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
    have hfin : Finite (NumberField.RingOfIntegers K ⧸ P) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hN0)
    let _ : Fintype (NumberField.RingOfIntegers K ⧸ P) := Fintype.ofFinite _
    constructor
    · intro h hn2
      obtain ⟨u, v, hu, hv, huv⟩ := h 1
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
      rw [hU] at hu hv
      have hcard2 : Nat.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by rw [hcard, hn2]
      have hne : (0 : NumberField.RingOfIntegers K ⧸ P) ≠ 1 := by
        intro h
        have hs : Subsingleton (NumberField.RingOfIntegers K ⧸ P) := subsingleton_of_zero_eq_one h
        have := Nat.card_unique (α := NumberField.RingOfIntegers K ⧸ P)
        omega
      have huniv : (Finset.univ : Finset (NumberField.RingOfIntegers K ⧸ P)) = {0, 1} := by
        symm
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hne, ← Nat.card_eq_fintype_card, hcard2]
      have hall : ∀ z : NumberField.RingOfIntegers K ⧸ P, z = 0 ∨ z = 1 := by
        intro z
        have hz : z ∈ (Finset.univ : Finset _) := Finset.mem_univ z
        rw [huniv] at hz
        simpa using hz
      have hx1 : Ideal.Quotient.mk P x = 1 := by
        rcases hall (Ideal.Quotient.mk P x) with h | h
        · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h) hu
        · exact h
      have hy1 : Ideal.Quotient.mk P y = 1 := by
        rcases hall (Ideal.Quotient.mk P y) with h | h
        · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h) hv
        · exact h
      rw [← map_add, ← map_one (Ideal.Quotient.mk (P ^ k)), Ideal.Quotient.eq] at huv
      have h1 : x + y - 1 ∈ P := Ideal.pow_le_self hk0 huv
      have h2 := congrArg (Ideal.Quotient.mk P) (show x + y - 1 = x + y - 1 from rfl)
      rw [← Ideal.Quotient.eq_zero_iff_mem] at h1
      rw [map_sub, map_add, hx1, hy1, map_one] at h1
      apply hne
      rw [← h1]
      ring
    · intro hn2 a
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hc3 : 3 ≤ Fintype.card (NumberField.RingOfIntegers K ⧸ P) := by
        rw [← Nat.card_eq_fintype_card, hcard]
        omega
      obtain ⟨r, hr⟩ : ∃ r : NumberField.RingOfIntegers K ⧸ P,
          r ≠ 0 ∧ r ≠ Ideal.Quotient.mk P z := by
        by_contra hcon
        push Not at hcon
        have hsub : (Finset.univ : Finset (NumberField.RingOfIntegers K ⧸ P)) ⊆
            {0, Ideal.Quotient.mk P z} := by
          intro r _
          by_cases h0 : r = 0
          · simp [h0]
          · simp [hcon r h0]
        have := Finset.card_le_card hsub
        have := Finset.card_le_two (a := (0 : NumberField.RingOfIntegers K ⧸ P))
          (b := Ideal.Quotient.mk P z)
        rw [Finset.card_univ] at *
        omega
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      refine ⟨Ideal.Quotient.mk (P ^ k) x, Ideal.Quotient.mk (P ^ k) (z - x), ?_, ?_, ?_⟩
      · rw [hU]
        intro hx
        exact hr.1 (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
      · rw [hU]
        intro hx
        apply hr.2
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        have := P.neg_mem_iff.mpr hx
        simpa using this
      · rw [← map_add]
        congr 1
        ring
  intro n _ hn I hI a
  have hodd : ∃ p : ℕ, p.Prime ∧ Nat.mod p 2 = 1 ∧ p ∣ n := by
    obtain ⟨v, m, hmo, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
    have hm1 : m ≠ 1 := by
      intro h
      exact hn v (by rw [hnm, h, mul_one])
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    refine ⟨q, hq, ?_, hnm ▸ Dvd.dvd.mul_left hqm _⟩
    exact Nat.odd_iff.mp (Odd.of_dvd_nat hmo hqm)
  have hcomp : ∀ P : (UniqueFactorizationMonoid.factors I).toFinset,
      ∀ b : NumberField.RingOfIntegers (CyclotomicField n ℚ) ⧸
        ((P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ))) ^
          (Multiset.count (P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)))
            (UniqueFactorizationMonoid.factors I))),
      ∃ u v : NumberField.RingOfIntegers (CyclotomicField n ℚ) ⧸
        ((P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ))) ^
          (Multiset.count (P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)))
            (UniqueFactorizationMonoid.factors I))),
        IsUnit u ∧ IsUnit v ∧ u + v = b := by
    intro P b
    have hmem := Multiset.mem_toFinset.mp P.prop
    have hPp := UniqueFactorizationMonoid.prime_of_factor _ hmem
    have hPi := Ideal.isPrime_of_prime hPp
    have hP0 : (P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ))) ≠ ⊥ := hPp.ne_zero
    have hc : 1 ≤ Multiset.count (P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)))
        (UniqueFactorizationMonoid.factors I) := Multiset.count_pos.mpr hmem
    exact (pp _ _ _ hPi hP0 hc).mpr (oddf n hodd _ hPi) b
  choose U V hU hV hUV using hcomp
  let e := IsDedekindDomain.quotientEquivPiFactors hI
  refine ⟨e.symm (fun P => U P (e a P)), e.symm (fun P => V P (e a P)), ?_, ?_, ?_⟩
  · exact (Pi.isUnit_iff.mpr (fun P => hU P _)).map e.symm
  · exact (Pi.isUnit_iff.mpr (fun P => hV P _)).map e.symm
  · rw [← map_add]
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    funext P
    simp [hUV]
