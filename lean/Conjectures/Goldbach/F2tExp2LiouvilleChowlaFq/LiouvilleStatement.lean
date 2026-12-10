import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFrozenClosure

namespace LiouvilleStatement
open Polynomial Finset

set_option maxHeartbeats 1200000 in
/-- The fixed-shift correlation estimate on coefficient vectors is exactly the frozen statement. -/
theorem from_bound (H : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L →
    ∀ h : Fin L → K[X], Function.Injective h → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    |LiouvilleCorrelation.weightedSum h (fun _ : Fin n → K => 1) LiouvilleSquare.lambda|/(Fintype.card K:ℝ)^n ≤ C*Real.log (n:ℝ)^2/(n:ℝ)^2) :
∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let q : ℕ := Fintype.card K; let _muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let lamK : Polynomial K → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card); let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let _degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (1 / (q : ℝ) ^ n) * |((∑ c : Fin n → K, ∏ i : Fin L, lamK (monicPoly n c + h i) : ℤ) : ℝ)| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  intro K _ _ _ L hL h hinj
  obtain ⟨C,hC,hs⟩ := H K L hL h hinj
  refine ⟨C,hC,?_⟩
  intro n hn
  have ht := hs n hn
  dsimp only
  rw [one_div_mul_eq_div]
  simp only [Int.cast_sum,Int.cast_prod]
  simp only [LiouvilleCorrelation.weightedSum, one_mul, LiouvilleSquare.lambda, LiouvilleTail.P] at ht
  convert! ht using 15
  congr 1

end LiouvilleStatement
