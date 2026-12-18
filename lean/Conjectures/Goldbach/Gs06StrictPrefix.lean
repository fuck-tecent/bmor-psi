import Mathlib.Algebra.BigOperators.Intervals

theorem Conjectures.Goldbach.Gs06StrictPrefix : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    let V := fun S : Finset ℕ => ∑ i ∈ S, A i
    ∀ j : ℕ, 2≤j → 2*V (Finset.Ico 1 j)+A (j-1)+2≤2*A j) := by
  intro A V j hj
  have step (n : ℕ) : A (n+2) = 2 * A (n+1) + A n := by rfl
  have hsum (n : ℕ) : 2 * V (Finset.Ico 1 (n+1)) + 2 = A (n+1) + A n := by
    induction n with
    | zero =>
      change 2 * (∑ i ∈ Finset.Ico 1 1, A i) + 2 = 1 + 1
      rw [Finset.Ico_self, Finset.sum_empty] <;> rfl
    | succ n ih =>
      have hs : V (Finset.Ico 1 (n+2)) = V (Finset.Ico 1 (n+1)) + A (n+1) :=
        Finset.sum_Ico_succ_top (Nat.succ_pos n) A
      have hr := step n
      change 2 * V (Finset.Ico 1 (n+2)) + 2 = A (n+2) + A (n+1)
      omega
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j-2, by omega⟩
  have hp := hsum (n+1)
  change 2 * V (Finset.Ico 1 (n+2)) + 2 = A (n+2) + A (n+1) at hp
  rw [show n+2-1 = n+1 by omega]
  have hr := step n
  omega
