import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.BuchstabSieve

theorem Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2 : (letI := Classical.propDecidable;
∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
  ((((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧
    ∃ l m : ℕ, Nat.Prime l ∧ l ^ 2 + m ^ 2 = p)).card : ℝ)
    ≥ c * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)) := by
  obtain ⟨c, hc, X₀, hX₀, h⟩ := FouvryIwaniec1997.targetPrimes_lower_of_primeSum
    FouvryIwaniec1997.primeSum_lower_bound
  refine ⟨c, hc, X₀, hX₀, fun X hX => ?_⟩
  have h1 := h X hX
  dsimp only [FouvryIwaniec1997.targetPrimes] at h1
  convert h1 using 3
  ext p
  simp
