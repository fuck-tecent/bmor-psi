import Conjectures.Erdos.Oai14Beal
import Mathlib

theorem Conjectures.Erdos.BealBakerConditionalV2 : (
(let B := fun R : ℕ => let k := R.primeFactors.card; (6/5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ))^k / (Nat.factorial k : ℝ); (∀ U V W : ℕ, 0 < U → 0 < V → U+V=W → Nat.Coprime U V → 2 < (∏ p ∈ (U*V*W).primeFactors, p) → (W : ℝ) < B (∏ p ∈ (U*V*W).primeFactors, p)) → ∀ A D C x y z : ℕ, 0 < A → 0 < D → 0 < C → 3 ≤ x → 3 ≤ y → 3 ≤ z → A^x + D^y = C^z → ∃ p : ℕ, Nat.Prime p ∧ p ∣ A ∧ p ∣ D ∧ p ∣ C)
) := by
  intro B _
  exact Conjectures.Erdos.Oai14Beal
