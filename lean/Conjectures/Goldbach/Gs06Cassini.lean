import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Gs06Cassini : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    ∀ i : ℕ, (A i : ℤ)*A (i+2)-(A (i+1):ℤ)^2=2*(-1)^i) := by
  intro A i
  have step (n : ℕ) : (A (n+2) : ℤ) = 2 * (A (n+1) : ℤ) + A n := by
    have h : A (n+2) = 2 * A (n+1) + A n := rfl
    rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ (-1 : ℤ) i, ← mul_assoc, ← ih, step (i+1), step i]
    ring
