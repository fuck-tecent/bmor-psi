import Mathlib

theorem Conjectures.Goldbach.Gs06BinaryCutoff : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    let V := fun S : Finset ℕ => ∑ i ∈ S, A i
    ∀ k : ℕ, ∀ S : Finset ℕ, 0∉S → V S<2^k → S ⊆ Finset.Icc 1 k) := by
  intro A V k S hzero hsum i hi
  have grow (n : ℕ) : 2^n ≤ A (n+1) := by
    induction n with
    | zero => exact Nat.le_refl 1
    | succ n ih =>
      rw [pow_succ, Nat.mul_comm]
      change 2 * 2^n ≤ 2 * A (n+1) + A n
      exact (Nat.mul_le_mul_left 2 ih).trans (Nat.le_add_right _ _)
  have single : A i ≤ V S :=
    Finset.single_le_sum (f := A) (fun j _ => Nat.zero_le _) hi
  apply Finset.mem_Icc.mpr
  cases i with
  | zero => exact (hzero hi).elim
  | succ n =>
    refine ⟨Nat.succ_pos _, ?_⟩
    by_contra! h
    have hkn : k ≤ n := by omega
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hkn).trans
      ((grow n).trans single))) hsum
