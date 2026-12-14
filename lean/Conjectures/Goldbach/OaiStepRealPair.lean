import Mathlib

theorem Conjectures.Goldbach.OaiStepRealPair : (by
  classical
  exact
    ∀ a b : ℝ, AlgebraicIndependent ℚ ![(a : ℂ), (b : ℂ)] → AlgebraicIndependent ℚ ![a,b]) := by
  intro a b h
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have e : (IsScalarTower.toAlgHom ℚ ℝ ℂ) ∘ ![a,b] = ![(a : ℂ), (b : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  exact e.symm ▸ h
