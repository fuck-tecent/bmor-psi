import Conjectures.Goldbach.BdgWooley2016VinogradovMeanValueMainConjecture.CriticalBound

theorem Conjectures.Goldbach.BdgWooley2016VinogradovMeanValueMainConjecture : (letI := Classical.propDecidable;
∀ (k s : ℕ) (ε : ℝ),
  1 ≤ k → 1 ≤ s → 0 < ε →
  ∃ C_vmvt : ℝ, 0 < C_vmvt ∧
    ∀ X : ℕ, 1 ≤ X →
      ((((Finset.univ : Finset ((Fin s → Fin X) × (Fin s → Fin X))).filter
          (fun xy : (Fin s → Fin X) × (Fin s → Fin X) =>
            ∀ j ∈ Finset.Icc 1 k,
              (∑ i : Fin s, (((xy.1 i).val + 1) ^ j)) =
              (∑ i : Fin s, (((xy.2 i).val + 1) ^ j)))).card : ℝ)) ≤
        C_vmvt * ((X : ℝ) ^ ε) *
          (((X : ℝ) ^ s) +
           ((X : ℝ) ^ ((2 * (s : ℝ)) - ((((k * (k + 1) : ℕ) : ℝ)) / 2))))) := by
  intro k s ε hk _ hε
  by_cases hlinear : k = 1
  · subst k
    simpa [GoldbachVMVT.solutionCount] using GoldbachVMVT.solutionCount_bound_linear s hε
  · obtain ⟨C, hC, hcritical⟩ := GoldbachVMVT.solutionCount_bound_critical (by omega : 0 < k) hε
    exact GoldbachVMVT.solutionCount_bound_of_critical hk hε hC hcritical s
