import Mathlib
import Conjectures.Goldbach.Sylvester1892Schur1929PrimeDivisorConsecutive

theorem Conjectures.Goldbach.Sylvester1892Schur1929PrimeInKConsecutive : (
letI := Classical.propDecidable;
∀ (n k : ℕ), 1 ≤ k → k ≤ n →
  ∃ (p : ℕ), Nat.Prime p ∧ k < p ∧ p ∣ (∏ j ∈ Finset.range k, (n + j + 1))
) := by
  intro n k hk hkn
  obtain ⟨p, hp, hpk, hdvd⟩ :=
    Conjectures.Goldbach.Sylvester1892Schur1929PrimeDivisorConsecutive k (n + 1) hk (by omega)
  refine ⟨p, hp, hpk, ?_⟩
  have h : (∏ j ∈ Finset.range k, (n + j + 1)) = ∏ j ∈ Finset.range k, (n + 1 + j) :=
    Finset.prod_congr rfl (fun j _ => by omega)
  rw [h]
  exact hdvd
