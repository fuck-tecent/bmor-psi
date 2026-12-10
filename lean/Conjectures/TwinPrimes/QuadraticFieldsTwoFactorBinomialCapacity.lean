import Mathlib

theorem Conjectures.TwinPrimes.QuadraticFieldsTwoFactorBinomialCapacity : (by
  classical
  exact
    ∀ X M : ℕ, 0<M →
      (∀ p≤X, p.Prime → ∀ q r : ℕ, q.Prime → r.Prime → q<r → p+2=q*r → q∣M ∧ r∣M) →
      let W := (Finset.Icc 1 X).filter (fun p => p.Prime ∧
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ p+2=q*r)
      W.card ≤ Nat.choose M.primeFactors.card 2) := by
  classical
  intro X M hM hdiv
  let pairs := M.primeFactors.powersetCard 2
  let value (s : Finset ℕ) := s.prod id - 2
  apply le_trans (b := (pairs.image value).card)
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hpX, hpPrime, q, r, hq, hr, hqr, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqM, hrM⟩ := hdiv p (Finset.mem_Icc.mp hpX).2 hpPrime q r hq hr hqr heq
    have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hqM, hM.ne'⟩
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrM, hM.ne'⟩
    refine Finset.mem_image.mpr ⟨{q, r}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hqmem hrmem
    · simp [hqr.ne]
    · simp [value, hqr.ne, ← heq]
  · exact Finset.card_image_le.trans (Finset.card_powersetCard 2 M.primeFactors).le
