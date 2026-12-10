import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.Assemble

theorem Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount : (by
  classical
  exact
    let count := fun (M n : ℕ) (W : ℝ) =>
      ((Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime ∧
        |(p : ℝ) - (M : ℝ)/2| ≤ W ∧ |((n-p : ℕ) : ℝ) - (M : ℝ)/2| ≤ W)).card
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ d : ℕ, 2≤d → ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ M₀ : ℕ, 4≤M₀ ∧ ∀ M≥M₀, Even M →
      let ℓ := Real.log (3*(M : ℝ))
      let s : ℕ := if d=2 then 4 else 2^(d+1)+2
      let κ := 5*s+4
      let Yd := Real.sqrt (M : ℝ)*ℓ^κ
      let W := (2 : ℝ)^(d+5) * Yd
      let Y := Real.rpow Yd ((d : ℝ)⁻¹)
      let P := (Finset.Icc (1 : ℕ) ⌊(2*Y)⌋₊).filter (fun (r : ℕ) => r.Prime ∧ Y < (r : ℝ))
      let good := fun r : ℕ => 2*r^d≤M ∧
        c*W/ℓ^2 ≤ (count M (M-2*r^d) W : ℝ) ∧
        c*W/ℓ^2 ≤ (count M (M+2*r^d) W : ℝ)
      (P.filter good).Nonempty ∧ ((P.filter (fun r => ¬good r)).card : ℝ) ≤ C*(P.card : ℝ)/ℓ) := by
  intro count _hGRH
  exact KcSqrtPair.main_all
