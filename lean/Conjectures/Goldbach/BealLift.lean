import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.BealLift : (by
  classical
  exact
    ∀ a b c : ℕ, 3 ≤ a → 3 ≤ b → 3 ≤ c → (∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x^a+y^b=z^c → (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)) → ∀ r s t x y z : ℕ, 0 < r → 0 < s → 0 < t → 0 < x → 0 < y → 0 < z → x^(a*r)+y^(b*s)=z^(c*t) → (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)) := by
  intro a b c _ _ _ H r s t x y z _ _ _ hx hy hz e
  have E : (x^r)^a + (y^s)^b = (z^t)^c := by
    simpa only [Nat.mul_comm a r, Nat.mul_comm b s, Nat.mul_comm c t, pow_mul] using e
  obtain ⟨p,hp,h1,h2,h3⟩ := H (x^r) (y^s) (z^t) (pow_pos hx r) (pow_pos hy s) (pow_pos hz t) E
  exact ⟨p,hp,hp.dvd_of_dvd_pow h1,hp.dvd_of_dvd_pow h2,hp.dvd_of_dvd_pow h3⟩
