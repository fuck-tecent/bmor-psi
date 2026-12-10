import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Assembly

theorem Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2 : (by
  classical
  exact
    let count := fun (M n : ℕ) (W : ℝ) =>
      ((Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime ∧
        |(p : ℝ) - (M : ℝ)/2| ≤ W ∧ |((n-p : ℕ) : ℝ) - (M : ℝ)/2| ≤ W)).card
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ M ≥ M₀, Even M →
        let ℓ := Real.log (3*(M : ℝ))
        let W := C*Real.sqrt (M : ℝ)*ℓ
        ∀ plus : Bool, ∃ r : ℕ, r.Prime ∧ 2*r^d ≤ M ∧ (r^d : ℝ) ≤ W ∧
          let n := if plus then M+2*r^d else M-2*r^d
          c*W/ℓ^2 ≤ (count M n W : ℝ)) :=
  KcSqrtLogReduction.conditional_reduction KcSqrtLogReduction.mean_estimate
