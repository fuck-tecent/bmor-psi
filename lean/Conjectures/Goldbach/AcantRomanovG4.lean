import Mathlib

theorem Conjectures.Goldbach.AcantRomanovG4 : (by
  classical
  exact ∀ n p q k : ℕ, p.Prime → q.Prime → n=p+2^k → (n+q-p)=q+2^k) := by
  intro n p q k hp hq hn
  subst hn
  rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm]
