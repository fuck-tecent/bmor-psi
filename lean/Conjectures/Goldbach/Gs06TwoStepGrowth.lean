import Mathlib

theorem Conjectures.Goldbach.Gs06TwoStepGrowth : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    ∀ i : ℕ, 2*A (i+1)<A (i+2)) := by
  let B := fun i : ℕ => Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i
  have pos : ∀ n, 0 < (B n).1 ∧ 0 < (B n).2 := by
    intro n
    induction n with
    | zero => exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
    | succ n ih =>
      exact ⟨ih.2, Nat.add_pos_right (2 * (B n).2) ih.1⟩
  intro A i
  change 2 * (B i).2 < 2 * (B i).2 + (B i).1
  exact Nat.lt_add_of_pos_right (pos i).1
