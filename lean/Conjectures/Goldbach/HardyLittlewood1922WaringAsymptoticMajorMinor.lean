import Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor.Bounds

theorem Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor : (letI := Classical.propDecidable;
∀ k s : ℕ, 2 ≤ k → 2 ^ k + 1 ≤ s →
  ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧
    ∀ N : ℕ, N0 ≤ N →
      let r : ℝ :=
        (Nat.card {x : Fin s → ℕ // Finset.sum Finset.univ (fun i : Fin s => (x i) ^ k) = N} : ℝ)
      c1 * ((N : ℝ) ^ (((s : ℝ) / (k : ℝ)) - 1)) ≤ r ∧
      r ≤ c2 * ((N : ℝ) ^ (((s : ℝ) / (k : ℝ)) - 1))) := by
  intro k s hk hs
  exact WaringBounds.twoSided hk (by omega)
