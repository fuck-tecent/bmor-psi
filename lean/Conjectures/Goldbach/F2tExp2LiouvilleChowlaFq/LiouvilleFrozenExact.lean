import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleStatement
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFinalAssembly

namespace LiouvilleFrozenExact
open Polynomial LiouvilleFinalInputs

/-- The exact frozen estimate follows from the two local Gram inequalities. -/
theorem from_gram (H : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → K[X]), Function.Injective h → GramBounds h hL) :
∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let q : ℕ := Fintype.card K; let _muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let lamK : Polynomial K → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card); let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let _degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (1 / (q : ℝ) ^ n) * |((∑ c : Fin n → K, ∏ i : Fin L, lamK (monicPoly n c + h i) : ℤ) : ℝ)| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  apply LiouvilleStatement.from_bound
  intro K _ _ _ L hL h hinj
  exact LiouvilleFinalAssembly.fixed h hL hinj (H K L hL h hinj)

end LiouvilleFrozenExact
