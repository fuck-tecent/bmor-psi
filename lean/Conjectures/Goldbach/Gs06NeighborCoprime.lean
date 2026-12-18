import Mathlib.Data.Nat.GCD.Basic

theorem Conjectures.Goldbach.Gs06NeighborCoprime : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    ∀ i : ℕ, Nat.Coprime (A i) (A (i+1))) := by
  let P := fun i : ℕ => Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun _ z => (z.2, 2 * z.2 + z.1)) i
  change ∀ i : ℕ, Nat.Coprime (P i).1 (P i).2
  intro i
  induction i with
  | zero => exact Nat.coprime_one_left 1
  | succ i ih =>
    exact (Nat.coprime_mul_right_add_right (P i).2 (P i).1 2).mpr ih.symm
