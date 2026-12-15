import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-
SPDX-License-Identifier: Apache-2.0
Exact factorial identities for the p-adic supercongruence foundation.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_p3r3_supercongruences.md
-/

open scoped BigOperators
open Finset

namespace Bala

/-- The product of the positive integers at most `N` that are indivisible by `p`. -/
def unitFactorial (p N : ℕ) : ℕ :=
  ∏ k ∈ (Ico 1 (N + 1)).filter (fun k => ¬ p ∣ k), k

/-- Splitting the factorial into its multiples of `p` and its remaining factors. -/
theorem factorial_eq_pow_mul_factorial_mul_unitFactorial (p N : ℕ) (hp : 0 < p) :
    N.factorial = p ^ (N / p) * (N / p).factorial * unitFactorial p N := by
  have hmul :
      (∏ k ∈ (Ico 1 (N + 1)).filter (fun k => p ∣ k), k) =
        ∏ j ∈ Ico 1 (N / p + 1), p * j := by
    symm
    apply Finset.prod_bij (fun j _ => p * j)
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have hjN : j ≤ N / p := by omega
      have hbound : j * p ≤ N := (Nat.le_div_iff_mul_le hp).mp hjN
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.succ_le_of_lt (Nat.mul_pos hp (by omega)),
          by simpa [Nat.mul_comm] using Nat.lt_succ_of_le hbound⟩, dvd_mul_right p j⟩
    · intro i hi j hj hij
      exact Nat.mul_left_cancel hp hij
    · intro k hk
      obtain ⟨hkI, hkdiv⟩ := Finset.mem_filter.mp hk
      obtain ⟨j, rfl⟩ := hkdiv
      have hk' := Finset.mem_Ico.mp hkI
      have hjpos : 1 ≤ j := by
        by_contra hj
        have : j = 0 := by omega
        simp [this] at hk'
      have hjbound : j ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by
        simpa [Nat.mul_comm] using (show p * j ≤ N by omega))
      exact ⟨j, Finset.mem_Ico.mpr ⟨hjpos, by omega⟩, rfl⟩
    · intro j hj
      rfl
  have hmul' :
      (∏ k ∈ (Ico 1 (N + 1)).filter (fun k => p ∣ k), k) =
        p ^ (N / p) * (N / p).factorial := by
    rw [hmul, Finset.prod_mul_distrib]
    simp
  calc
    N.factorial = ∏ k ∈ Ico 1 (N + 1), k :=
      (Finset.prod_Ico_id_eq_factorial N).symm
    _ = (∏ k ∈ (Ico 1 (N + 1)).filter (fun k => p ∣ k), k) *
        unitFactorial p N := by
      exact (Finset.prod_filter_mul_prod_filter_not
        (Ico 1 (N + 1)) (fun k => p ∣ k) (fun k => k)).symm
    _ = p ^ (N / p) * (N / p).factorial * unitFactorial p N := by rw [hmul']

/-- The exact natural-number version of Bala's first gamma-factorial identity. -/
theorem choose_mul_unitFactorial (p A B : ℕ) (hp : 0 < p) (hBA : B ≤ A) :
    (p * A).choose (p * B) * unitFactorial p (p * B) *
        unitFactorial p (p * (A - B)) =
      A.choose B * unitFactorial p (p * A) := by
  have hfact (M : ℕ) :
      (p * M).factorial = p ^ M * M.factorial * unitFactorial p (p * M) := by
    simpa [Nat.mul_div_cancel_left M hp] using
      factorial_eq_pow_mul_factorial_mul_unitFactorial p (p * M) hp
  have hsum : B + (A - B) = A := Nat.add_sub_of_le hBA
  have hpA : p ^ A = p ^ B * p ^ (A - B) := by rw [← pow_add, hsum]
  have hscaled : p * B ≤ p * A := Nat.mul_le_mul_left p hBA
  have hchoose :
      (p * A).choose (p * B) * (p * B).factorial *
          (p * (A - B)).factorial = (p * A).factorial := by
    simpa [Nat.mul_sub_left_distrib] using
      Nat.choose_mul_factorial_mul_factorial hscaled
  apply Nat.mul_right_cancel
    (Nat.mul_pos (Nat.mul_pos (pow_pos hp A) B.factorial_pos) (A - B).factorial_pos)
  calc
    ((p * A).choose (p * B) * unitFactorial p (p * B) *
        unitFactorial p (p * (A - B))) *
        (p ^ A * B.factorial * (A - B).factorial) =
      (p * A).choose (p * B) *
        (p ^ B * B.factorial * unitFactorial p (p * B)) *
        (p ^ (A - B) * (A - B).factorial * unitFactorial p (p * (A - B))) := by
          rw [hpA]
          ac_rfl
    _ = (p * A).factorial := by rw [← hfact B, ← hfact (A - B), hchoose]
    _ = p ^ A * A.factorial * unitFactorial p (p * A) := hfact A
    _ = (A.choose B * unitFactorial p (p * A)) *
        (p ^ A * B.factorial * (A - B).factorial) := by
      rw [← Nat.choose_mul_factorial_mul_factorial hBA]
      ac_rfl

end Bala
