import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem Conjectures.TwinPrimes.Edge168Gcd : (by
  classical
  exact
    ∀ u N : ℕ, 0 < u → (∑ v ∈ Finset.Icc 1 N, Nat.gcd u v) ≤ N * u.divisors.card) := by
  intro u N hu
  calc
    _ ≤ ∑ v ∈ Finset.Icc 1 N, ∑ d ∈ u.divisors, if d ∣ v then d else 0 := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hm : Nat.gcd u v ∈ u.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hu.ne'⟩
      exact le_trans (le_of_eq (if_pos (Nat.gcd_dvd_right u v) :
        (if Nat.gcd u v ∣ v then Nat.gcd u v else 0) = Nat.gcd u v).symm)
        (Finset.single_le_sum (f := fun d => if d ∣ v then d else 0) (fun _ _ => Nat.zero_le _) hm)
    _ ≤ ∑ _ ∈ u.divisors, N := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have he : (Finset.Icc 1 N).filter (d ∣ ·) =
          (Finset.range N.succ).filter (fun v => v ≠ 0 ∧ d ∣ v) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        omega
      rw [he, Nat.card_multiples']
      exact Nat.div_mul_le_self _ _
    _ = _ := by simp [mul_comm]
