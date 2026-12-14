import Mathlib

theorem Conjectures.Goldbach.AntOkpolyMonicSumUnequalDegrees : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (f g h : Polynomial (NumberField.RingOfIntegers K)),
    f.Monic → g.Monic → h.Monic → f = g + h →
    g.natDegree ≠ h.natDegree) := by
  intro K _ _ f g h hf hg hh hfgh heq
  have h2 : (2 : NumberField.RingOfIntegers K) ≠ 0 := two_ne_zero
  have h21 : (2 : NumberField.RingOfIntegers K) ≠ 1 := by
    intro h3
    have h4 : (1 : NumberField.RingOfIntegers K) + 1 = 1 + 0 := by
      rw [one_add_one_eq_two, h3, add_zero]
    exact one_ne_zero (add_left_cancel h4)
  have hc : f.coeff g.natDegree = 2 := by
    rw [hfgh, Polynomial.coeff_add, hg.coeff_natDegree, heq, hh.coeff_natDegree,
      one_add_one_eq_two]
  have hle : f.natDegree ≤ g.natDegree := by
    rw [hfgh]
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [heq, max_self]
  have hdeg : f.natDegree = g.natDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact h2)
  have h5 := hf.coeff_natDegree
  rw [hdeg, hc] at h5
  exact h21 h5
