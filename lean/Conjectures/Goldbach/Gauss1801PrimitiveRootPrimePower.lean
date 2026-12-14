import Mathlib

theorem Conjectures.Goldbach.Gauss1801PrimitiveRootPrimePower : (letI := Classical.propDecidable;
∀ (p k : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ k →
  ∃ (g : ℕ), Nat.gcd g (p ^ k) = 1 ∧ orderOf (g : ZMod (p ^ k)) = Nat.totient (p ^ k)) := by
  intro p k hp hp2 hk
  haveI hne : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  haveI hcyc : IsCyclic (ZMod (p ^ k))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (p ^ k))ˣ)
  refine ⟨(u : ZMod (p ^ k)).val, ?_, ?_⟩
  · exact ZMod.val_coe_unit_coprime u
  · rw [ZMod.natCast_zmod_val]
    rw [show orderOf ((u : ZMod (p ^ k))) = orderOf u from orderOf_units (G := ZMod (p ^ k)) (y := u)]
    rw [hu, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
