import Mathlib

theorem Conjectures.Goldbach.AcantDensityS06 : (by
  classical
  exact schnirelmannDensity {n : ℕ | 1 ≤ n} = 1) := by
  rw [schnirelmannDensity_eq_one_iff]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  simp only [Set.mem_ofPred_eq]
  omega
