import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev075
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Height.NumberField

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Statement -/
section
open NumberField Height Real

namespace Matveev

noncomputable def C (n : ℕ) : ℝ := 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ)

noncomputable def CReal (n : ℕ) : ℝ := 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ)

theorem matveev {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {n : ℕ} (hn : 0 < n) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ ‖Complex.log (σ (α i))‖ ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B)
    (hΛ : ∏ i, α i ^ b i ≠ 1) :
    let D : ℝ := Module.finrank ℚ K;
    -(C n * D ^ 2 * (1 + log D) * (1 + log (n * B)) * ∏ i, A i)
      < log ‖σ (∏ i, α i ^ b i) - 1‖ := by
  intro D
  exact matveev_of_cor23 σ hn α hα b A hA B hB hΛ

theorem matveev_real {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    {n : ℕ} (hn : 0 < n) (α : Fin n → K) (hα : ∀ i, 0 < σ (α i)) (b : Fin n → ℤ)
    (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ |log (σ (α i))| ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B)
    (hΛ : ∏ i, α i ^ b i ≠ 1) :
    let D : ℝ := Module.finrank ℚ K;
    -(CReal n * D ^ 2 * (1 + log D) * (1 + log B) * ∏ i, A i)
      < log |σ (∏ i, α i ^ b i) - 1| := by
  intro D
  exact matveev_real_of_cor23 σ hn α hα b A hA B hB hΛ

end Matveev
end
