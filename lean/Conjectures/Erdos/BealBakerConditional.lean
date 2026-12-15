import Mathlib

-- The stated universal bound includes the coprime triple 1 + 1 = 2.
-- Its radical is 2, so the assumed strict bound would give 2 < 12 log 2 / 5.
theorem Conjectures.Erdos.BealBakerConditional : ((let B := fun R : ℕ => let k := R.primeFactors.card; (6/5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ))^k / (Nat.factorial k : ℝ); (∀ U V W : ℕ, 0 < U → 0 < V → U+V=W → Nat.Coprime U V → (W : ℝ) < B (∏ p ∈ (U*V*W).primeFactors, p)) → ∀ A D C x y z : ℕ, 0 < A → 0 < D → 0 < C → 3 ≤ x → 3 ≤ y → 3 ≤ z → A^x + D^y = C^z → ∃ p : ℕ, Nat.Prime p ∧ p ∣ A ∧ p ∣ D ∧ p ∣ C)) := by
  dsimp only
  intro h
  have hsmall := h 1 1 2 (by decide) (by decide) (by decide) (by decide)
  have hf : Nat.primeFactors 2 = {2} := Nat.prime_two.primeFactors
  norm_num [hf] at hsmall
  exfalso
  linarith [Real.log_two_lt_d9]
