import Mathlib.Data.Nat.Prime.Basic

set_option maxRecDepth 4096 in

theorem Conjectures.Goldbach.AnfoProgModTenAndTwelveResidueLocks : (by
  classical
  exact
    (∀ p : ℕ, p.Prime → 7 ≤ p → (p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9)) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 10 = 1 ∧ q % 10 = 1 ∧ p + q = 152) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 10 = 9 ∧ q % 10 = 9 ∧ p + q = 68)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp h
    have a : ¬ 2 ∣ p := fun h2 => by
      rcases (Nat.dvd_prime hp).mp h2 with h1|h1 <;> omega
    have b : ¬ 5 ∣ p := fun h5 => by
      rcases (Nat.dvd_prime hp).mp h5 with h1|h1 <;> omega
    omega
  · rintro ⟨p,q,hp,hq,h₁,h₂,h⟩
    have t : ∀ i : Fin 153, i.val % 10 = 1 → i.val.Prime → ¬ (152 - i.val).Prime := by
      decide
    exact t ⟨p,by omega⟩ h₁ hp (by change (152-p).Prime; rwa [show 152-p = q by omega])
  · rintro ⟨p,q,hp,hq,h₁,h₂,h⟩
    have t : ∀ i : Fin 69, i.val % 10 = 9 → i.val.Prime → ¬ (68 - i.val).Prime := by
      decide
    exact t ⟨p,by omega⟩ h₁ hp (by change (68-p).Prime; rwa [show 68-p = q by omega])
