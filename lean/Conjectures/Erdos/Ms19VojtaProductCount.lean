import Mathlib
import Conjectures.Erdos.Ms19VojtaProductCount.Table

/-!
For each arity and field degree bound we compute the depth of a finite
test. The product of its nonzero polynomials cuts out the exceptional
set. The same depth gives the additive constant for all the fields.
-/

open OAI.NumberTheory.EffectiveVojta.Product

theorem Conjectures.Erdos.Ms19VojtaProductCount : (by
  classical
  exact
    ∃ C L : ℕ × ℕ → ℕ, Computable C ∧ Computable L ∧
    ∀ m D : ℕ, 1 ≤ m → 1 ≤ D →
    ∃ P : MvPolynomial (Fin m) ℚ, P ≠ 0 ∧ P.totalDegree ≤ L (m,D) ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
    ∀ t : Fin m → K, (∀ i, t i ≠ 0 ∧ t i ≠ 1) → MvPolynomial.aeval t P ≠ 0 →
    let n := (Module.finrank ℚ K : ℝ)
    let S := {w : NumberField.FinitePlace K |
      ∃ i : Fin m, w (t i) ≠ 1 ∨ w (t i - 1) < 1}
    ∃ T : Finset (NumberField.FinitePlace K), (T : Set _) = S ∧
    (∑ i : Fin m, Height.logHeight ![t i, (1 : K)] / n) / 2 ≤
      Real.log |(NumberField.discr K : ℝ)| / n +
      (∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / n) + (C (m,D) : ℝ)) := by
  classical
  refine ⟨depth, (fun p => degreeCap p.1 (depth p)), computable_depth, computable_cap, ?_⟩
  intro m D _ _
  exact ⟨avoid m (depth (m,D)), avoid_ne_zero _ _, avoid_degree _ _,
    standard_bound (sufficient consistent m D)⟩
