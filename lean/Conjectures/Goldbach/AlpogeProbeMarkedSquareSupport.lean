import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeMarkedSquareSupport : (by
  classical
  exact
    let R : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
    ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → R ((a*b*(a+b))^2) = R a * R b * R (a+b)) := by
  intro R a b _ _ h
  have l : Nat.Coprime a (a+b) := Nat.coprime_self_add_right.mpr h
  have r : Nat.Coprime b (a+b) := Nat.coprime_add_self_right.mpr h.symm
  have u : Nat.Coprime (a*b) (a+b) := l.mul_left r
  dsimp only [R]
  rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0),u.primeFactors_mul,
      Finset.prod_union u.disjoint_primeFactors,h.primeFactors_mul,
      Finset.prod_union h.disjoint_primeFactors]
