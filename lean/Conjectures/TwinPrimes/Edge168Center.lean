import Mathlib

theorem Conjectures.TwinPrimes.Edge168Center : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)],
    let u := fun a : ZMod p => (1 - (p : ℝ) * (if a = 0 then 1 else 0)) / ((p : ℝ)-1)
    ∀ h : ZMod p, (∑ a : ZMod p, u (a+h)) = 0) := by
  intro p hp u h
  have hshift : (∑ a : ZMod p, u (a+h)) = ∑ a : ZMod p, u a :=
    Fintype.sum_equiv (Equiv.addRight h) _ _ (fun a => rfl)
  rw [hshift]
  simp only [u]
  rw [← Finset.sum_div]
  have hnum : (∑ a : ZMod p, (1 - (p:ℝ) * (if a = 0 then 1 else 0))) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_ite_eq', ZMod.card]
  rw [hnum, zero_div]
