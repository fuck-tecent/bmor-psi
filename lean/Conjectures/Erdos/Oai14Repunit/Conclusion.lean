import Mathlib.Data.Nat.Factorization.Basic

namespace RepunitProof

theorem prime_order_of_not_full (N : ℕ)
    (h : ¬ (∀ p : ℕ, p.Prime → p ∣ N → p ^ 3 ∣ N)) :
    ∃ p : ℕ, p.Prime ∧ (N.factorization p = 1 ∨ N.factorization p = 2) := by
  classical
  have hN : N ≠ 0 := by
    rintro rfl
    exact h (by intro p _ _; exact dvd_zero (p ^ 3))
  by_contra hh
  apply h
  intro p hp hpd
  have hv : 1 ≤ N.factorization p := (hp.dvd_iff_one_le_factorization hN).mp hpd
  apply (hp.pow_dvd_iff_le_factorization hN).mpr
  have h1 : N.factorization p ≠ 1 := by
    intro e
    exact hh ⟨p, hp, Or.inl e⟩
  have h2 : N.factorization p ≠ 2 := by
    intro e
    exact hh ⟨p, hp, Or.inr e⟩
  omega

end RepunitProof
