import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic

theorem Conjectures.Goldbach.ExploreAdditiveEnergyRepresentationL2CauchyLower : (letI := Classical.propDecidable;
∀ (A : Finset ℕ), let P := A ×ˢ A; let S := P.image (fun p => p.1 + p.2); let r := fun s : ℕ => (P.filter (fun p => p.1 + p.2 = s)).card; Finset.sum S r = A.card ^ 2 ∧ (A.card : ℝ) ^ 4 ≤ (S.card : ℝ) * Finset.sum S (fun s => (r s : ℝ) ^ 2)) := by
  let _ := Classical.propDecidable
  intro A P S r
  let addPair := fun p : ℕ × ℕ => p.1 + p.2
  have mass : S.sum r = A.card ^ 2 := by
    calc
      S.sum r = P.card := (Finset.card_eq_sum_card_fiberwise
        (f := addPair) (s := P) (t := S) (by intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)).symm
      _ = A.card ^ 2 := by simp [P, pow_two]
  have massReal : S.sum (fun s => (r s : ℝ)) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast mass
  refine ⟨mass, ?_⟩
  calc
    (A.card : ℝ) ^ 4 = ((A.card : ℝ) ^ 2) ^ 2 := by rw [← pow_mul]
    _ = (S.sum (fun s => (r s : ℝ))) ^ 2 := by rw [massReal]
    _ ≤ _ := sq_sum_le_card_mul_sum_sq (s := S) (f := fun s => (r s : ℝ))
