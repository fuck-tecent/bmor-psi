import Mathlib

theorem Conjectures.PlanarJacobian.FiniteValueRamification : (by
  classical
  exact
    ∀ (d p q g : ℕ) (pole : Fin p → ℤ) (finite : Fin q → ℤ),
      3 ≤ d → 1 ≤ p → (∀ i, 1 ≤ pole i) → (∀ i, 1 ≤ finite i) →
      Finset.univ.sum pole = (d : ℤ) →
      Finset.univ.sum (fun i => pole i - 1) + Finset.univ.sum (fun i => finite i - 1) =
        2 * (d : ℤ) + 2 * (g : ℤ) - 2 →
      Finset.univ.sum (fun i => finite i - 1) = (d : ℤ) + (p : ℤ) + 2 * (g : ℤ) - 2 ∧
        ∃ i, 1 < finite i) := by
  intro d p q g pole finite hd hp hpole hfinite hsum hRH
  have h1 : Finset.univ.sum (fun i : Fin p => pole i - 1) = (d : ℤ) - (p : ℤ) := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hgoal : Finset.univ.sum (fun i : Fin q => finite i - 1) =
      (d : ℤ) + (p : ℤ) + 2 * (g : ℤ) - 2 := by
    linarith
  constructor
  · exact hgoal
  · by_contra h
    push_neg at h
    have hle : Finset.univ.sum (fun i : Fin q => finite i - 1) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      have := h i
      linarith
    have hpos : (0 : ℤ) < (d : ℤ) + (p : ℤ) + 2 * (g : ℤ) - 2 := by
      have hd3 : (3 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hg0 : (0 : ℤ) ≤ (g : ℤ) := by exact_mod_cast Nat.zero_le g
      linarith
    linarith
