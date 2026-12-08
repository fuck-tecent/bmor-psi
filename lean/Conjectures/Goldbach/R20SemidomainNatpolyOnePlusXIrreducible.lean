import Mathlib

theorem Conjectures.Goldbach.R20SemidomainNatpolyOnePlusXIrreducible : (by
    classical
    exact Irreducible ((1 : Polynomial ℕ) + Polynomial.X)) := by
  have hdeg : ((1 : Polynomial ℕ) + Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · simp
  have hne : ((1 : Polynomial ℕ) + Polynomial.X) ≠ 0 := by
    intro h
    have h' := congrArg Polynomial.natDegree h
    rw [hdeg] at h'
    simp at h'
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨r, hr, hcr⟩ := Polynomial.isUnit_iff.mp hu
    have h : (Polynomial.C r).natDegree = ((1 : Polynomial ℕ) + Polynomial.X).natDegree := by
      rw [hcr]
    rw [Polynomial.natDegree_C, hdeg] at h
    exact Nat.zero_ne_one h
  · intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hne hab
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hne hab
    have hd : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha hb, ← hab, hdeg]
    have hcoeff : a.coeff 0 * b.coeff 0 = 1 := by
      have h0 : (a * b).coeff 0 = 1 := by
        rw [← hab]
        simp
      rw [Polynomial.coeff_mul] at h0
      simpa using h0
    rcases Nat.eq_zero_or_pos a.natDegree with ha0 | ha0
    · left
      have hc : a.coeff 0 = 1 := Nat.eq_one_of_mul_eq_one_right hcoeff
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, hc, Polynomial.C_1]
      exact isUnit_one
    · right
      have hb0 : b.natDegree = 0 := by omega
      have hc : b.coeff 0 = 1 := Nat.eq_one_of_mul_eq_one_left hcoeff
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, hc, Polynomial.C_1]
      exact isUnit_one
