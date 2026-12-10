import Mathlib.NumberTheory.LSeries.PrimesInAP

theorem Conjectures.Goldbach.R32QnPrimeClassesDirichlet : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ x : ZMod n,
      Q n x ↔ ∃ q : ℕ, q.Prime ∧ (q : ZMod n) = x) := by
  dsimp only
  intro n _ _ x
  constructor
  · rintro (hx | ⟨q, hq, _, hqx⟩)
    · obtain ⟨p, _, hp, hpx⟩ := Nat.forall_exists_prime_gt_and_eq_mod hx 0
      exact ⟨p, hp, hpx⟩
    · exact ⟨q, hq, hqx⟩
  · rintro ⟨p, hp, rfl⟩
    by_cases h : p ∣ n
    · exact Or.inr ⟨p, hp, h, rfl⟩
    · exact Or.inl ((ZMod.isUnit_iff_coprime p n).mpr ((hp.coprime_iff_not_dvd).mpr h))
