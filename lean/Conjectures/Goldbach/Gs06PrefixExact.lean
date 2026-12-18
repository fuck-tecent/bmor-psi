import Mathlib.Algebra.BigOperators.Intervals

theorem Conjectures.Goldbach.Gs06PrefixExact : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    let V := fun S : Finset ℕ => ∑ i ∈ S, A i
    ∀ j : ℕ, 2*V (Finset.Icc 1 j)+2=A j+A (j+1)) := by
  intro A V j
  induction j with
  | zero =>
    change 2 * (∑ i ∈ Finset.Icc 1 0, A i) + 2 = 1 + 1
    rw [Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), Finset.sum_empty]
    rfl
  | succ j ih =>
    have step : A (j + 1 + 1) = 2 * A (j + 1) + A j := rfl
    have hsum : V (Finset.Icc 1 (j + 1)) = V (Finset.Icc 1 j) + A (j + 1) :=
      Finset.sum_Icc_succ_top (Nat.succ_pos j) A
    rw [hsum, step, Nat.mul_add]
    omega
