import Mathlib

theorem Conjectures.Goldbach.R20SemidomainNatpolyPrimeEvalIrreducible : (by
    classical
    exact ∀ (f : Polynomial ℕ), f.coeff 0 ≠ 0 → (f.eval 1).Prime → Irreducible f) := by
  -- A polynomial over ℕ with nonzero constant term and coefficient sum 1 is the constant 1.
  have key : ∀ a : Polynomial ℕ, a.coeff 0 ≠ 0 → a.eval 1 = 1 → a = 1 := by
    intro a h0 h1
    have hs : a.eval 1 = ∑ i ∈ Finset.range (a.natDegree + 1), a.coeff i := by
      rw [Polynomial.eval_eq_sum_range]; simp
    have hd : a.natDegree = 0 := by
      by_contra hne
      have ha : a ≠ 0 := by rintro rfl; simp at h0
      have hlc : a.coeff a.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha
      have hsub : ({0, a.natDegree} : Finset ℕ) ⊆ Finset.range (a.natDegree + 1) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_range]
        omega
      have hle := Finset.sum_le_sum_of_subset (f := a.coeff) hsub
      rw [Finset.sum_pair (Ne.symm hne)] at hle
      omega
    have hc : a.coeff 0 = 1 := by
      rw [hs, hd] at h1; simpa using h1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc, map_one]
  intro f h0 hp
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [Nat.isUnit_iff] at hr
    subst hr
    simp at hp
    exact Nat.not_prime_one hp
  · intro a b hab
    subst hab
    rw [Polynomial.eval_mul] at hp
    rw [Polynomial.mul_coeff_zero] at h0
    obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp h0
    rcases Nat.prime_mul_iff.mp hp with ⟨_, hb⟩ | ⟨_, ha⟩
    · right; rw [key b hb0 hb]; exact isUnit_one
    · left; rw [key a ha0 ha]; exact isUnit_one
