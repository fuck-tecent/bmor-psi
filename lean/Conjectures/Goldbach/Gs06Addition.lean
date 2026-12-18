import Mathlib

theorem Conjectures.Goldbach.Gs06Addition : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    ∀ i j : ℕ, 2*A (i+j)=2*A i*A j+(A (i+1)-A i)*(A (j+1)-A j)) := by
  intro A i j
  let D := fun n => A (n+1) - A n
  have recA (n : ℕ) : A (n+2) = 2*A (n+1) + A n := rfl
  have monoA (n : ℕ) : A n ≤ A (n+1) := by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [recA n]; omega
  have recD (n : ℕ) : D (n+2) = 2*D (n+1) + D n := by
    unfold D
    have := monoA n
    change A (n+3) - A (n+2) = 2*(A (n+2) - A (n+1)) + (A (n+1) - A n)
    rw [recA (n+1), recA n]
    omega
  let P := fun n => 2*A (i+n) = 2*A i*A n + D i*D n
  have h : P j ∧ P (j+1) := by
    induction j with
    | zero =>
      change 2*A i = 2*A i*1 + D i*0 ∧ 2*A (i+1) = 2*A i*1 + D i*2
      unfold D
      have := monoA i
      omega
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change 2*A (i+j+2) = 2*A i*A (j+2) + D i*D (j+2)
      have a : 2*A (i+j) = _ := ih.1
      have b : 2*A (i+j+1) = _ := ih.2
      rw [recA (i+j), recA j, recD j]
      linear_combination 2*b + a
  exact h.1
