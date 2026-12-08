import Mathlib.Algebra.Polynomial.FieldDivision

theorem Conjectures.Goldbach.R20SemidomainNatpolyUnits : (by
    classical
    exact ∀ (f : Polynomial ℕ), IsUnit f ↔ f = 1) := by
  intro f
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hu
    have nat_mul_one : ∀ a b : ℕ, a * b = 1 → a = 1 := by
      intro a b hab
      rcases a with _ | _ | a
      · simp at hab
      · rfl
      · rcases b with _ | b
        · simp at hab
        · exfalso
          have : 2 ≤ (a + 1 + 1) * (b + 1) := by nlinarith
          omega
    have h0 : f.coeff 0 * g.coeff 0 = 1 := by
      simpa [Polynomial.mul_coeff_zero] using congrArg (fun p : Polynomial ℕ => p.coeff 0) hg
    have hf0 : f.coeff 0 = 1 := nat_mul_one _ _ h0
    have h1 : f.eval 1 * g.eval 1 = 1 := by
      simpa [Polynomial.eval_mul] using congrArg (Polynomial.eval 1) hg
    have hf1 : f.eval 1 = 1 := nat_mul_one _ _ h1
    have hs : f.eval 1 = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i := by
      rw [Polynomial.eval_eq_sum_range]; simp
    have hd : f.natDegree = 0 := by
      by_contra hne
      have hne0 : f ≠ 0 := by rintro rfl; simp at hf0
      have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne0
      have hsub : ({0, f.natDegree} : Finset ℕ) ⊆ Finset.range (f.natDegree + 1) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_range]
        omega
      have hle := Finset.sum_le_sum_of_subset (f := f.coeff) hsub
      rw [Finset.sum_pair (Ne.symm hne)] at hle
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hf0, map_one]
  · rintro rfl
    exact isUnit_one
