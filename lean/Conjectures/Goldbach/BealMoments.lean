import Mathlib

theorem Conjectures.Goldbach.BealMoments : (by
  classical
  exact
    ∀ R : ℕ, 3 * (∑ i ∈ Finset.range (R+1), ∑ j ∈ Finset.range (R-i+1), (i+j)) = 2*R*Nat.choose (R+2) 2) := by
  intro R
  have hc (n : ℕ) : 2*n*Nat.choose (n+2) 2 = n*((n+2)*(n+1)) := by
    have h := Nat.add_one_mul_choose_eq (n+1) 1
    rw [Nat.choose_one_right] at h
    rw [show n+2 = n+1+1 by rfl, h]
    ring
  rw [hc]
  induction R with
  | zero => simp
  | succ R ih =>
    have hrow : (∑ i ∈ Finset.range (R+1),
        ∑ j ∈ Finset.range (R+1-i+1), (i+j)) =
        ∑ i ∈ Finset.range (R+1),
          ((∑ j ∈ Finset.range (R-i+1), (i+j)) + (R+1)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show R+1-i+1 = R-i+1+1 by omega, Finset.sum_range_succ,
        show i+(R-i+1) = R+1 by omega]
    rw [Finset.sum_range_succ, hrow, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.sub_self]
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.add_zero]
    rw [mul_add, mul_add, ih]
    ring
