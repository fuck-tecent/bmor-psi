import Mathlib

theorem Conjectures.Goldbach.BealKernel : (by
  classical
  exact
    ∀ (K : Type) [Field K] (m n : ℕ) (L : (Fin n → K) →ₗ[K] (Fin m → K)), m < n → ∃ v, v ≠ 0 ∧ L v = 0) := by
  intro K _ m n L hmn
  have h : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hmn
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp h
  exact ⟨v, hne, LinearMap.mem_ker.mp hv⟩
