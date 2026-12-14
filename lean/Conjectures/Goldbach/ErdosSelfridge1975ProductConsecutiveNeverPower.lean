import Mathlib
import Conjectures.Goldbach.ErdosSelfridge1975ConsecutiveProductNeverPower

theorem Conjectures.Goldbach.ErdosSelfridge1975ProductConsecutiveNeverPower : (
letI := Classical.propDecidable;
∀ (n k l m : ℕ), 2 ≤ k → 2 ≤ l →
  (∏ j ∈ Finset.range k, (n + j + 1)) ≠ m ^ l
) := by
  intro n k l m hk hl
  have h : (∏ j ∈ Finset.range k, (n + j + 1)) = ∏ j ∈ Finset.range k, (n + 1 + j) :=
    Finset.prod_congr rfl (fun j _ => by omega)
  rw [h]
  exact Conjectures.Goldbach.ErdosSelfridge1975ConsecutiveProductNeverPower (n + 1) k l m (by omega) hk hl
