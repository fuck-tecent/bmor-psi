import Mathlib
import Conjectures.Goldbach.AlreadManyFold

theorem Conjectures.Erdos.AlpogeErdosSzemeredi : ((∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
    (letI : DecidableEq F := (Classical.decEq F);
     letI : Add (Finset F) := (Finset.add);
     letI : Mul (Finset F) := (Finset.mul);
     ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
       Finset.card A ≤ N → Finset.card B ≤ N → Finset.card C ≤ N →
       (fun y : ℕ => 2 ^ y)^[9] (10 ^ 9 * (n + 1) ^ 2 + d) ≤ N →
       (Finset.card A * Finset.card B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < Finset.card (A + B) ∨
         (Finset.card A * Finset.card C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < Finset.card (A * C))) ∧
  (∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
    (letI : DecidableEq F := (Classical.decEq F);
     ∀ A : Finset F, A.Nonempty →
       (Finset.card A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
         (fun y : ℕ => 2 ^ y)^[9] (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) *
           max (Finset.card ((Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i) : ℝ)
               (Finset.card ((Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i) : ℝ)))) := by
  have bounds := Corollaries.SumProduct.ExplicitConstantsForm.sumProductAndManyTerms
  unfold Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets
    Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms at bounds
  rw [Corollaries.SumProduct.ExplicitConstantsForm.towerIterate] at bounds
  exact bounds
