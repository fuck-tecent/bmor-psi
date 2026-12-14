import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

private lemma goldbachOrderTwoFirst (f : ℕ → ℝ) (X : ℕ) :
    (Finset.Icc 1 X).sum (fun n => f n * ((X : ℝ) - (n : ℝ) + 1)) =
      (Finset.Icc 1 X).sum (fun m => (Finset.Icc 1 m).sum f) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le X)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le X))]
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le X)) f]
    simp only [sub_self, zero_add, mul_one, Nat.cast_succ]
    rw [← ih]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    have h : (∑ n ∈ Finset.Icc 1 X, f n * ((X : ℝ) + 1 - (n : ℝ) + 1)) =
        ∑ n ∈ Finset.Icc 1 X, (f n * ((X : ℝ) - (n : ℝ) + 1) + f n) := by
      apply Finset.sum_congr rfl
      intro n hn
      ring
    rw [h]

private lemma goldbachOrderTwoSecond (f : ℕ → ℝ) (X : ℕ) :
    (Finset.Icc 1 (X+1)).sum (fun n =>
        f n * (((X+1 : ℕ) : ℝ) - (n : ℝ)) * (((X+1 : ℕ) : ℝ) - (n : ℝ) + 1)) =
      2 * (Finset.Icc 1 X).sum (fun k =>
        (Finset.Icc 1 k).sum (fun m => (Finset.Icc 1 m).sum f)) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le (X+1)))
      (fun n => f n * (((X+1+1 : ℕ) : ℝ) - (n : ℝ)) * (((X+1+1 : ℕ) : ℝ) - (n : ℝ) + 1))]
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le X))
      (fun k => (Finset.Icc 1 k).sum (fun m => (Finset.Icc 1 m).sum f))]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    rw [mul_add, ← ih, ← goldbachOrderTwoFirst f (X+1), Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    push_cast
    ring

theorem Conjectures.Goldbach.AnfCesaroOrder2BinomialBridge : (by
  classical
  exact
    ∀ (f : ℕ → ℝ) (X : ℕ), 2 ≤ X →
      (Finset.Icc 1 X).sum (fun n =>
        f n * ((X : ℝ) - (n : ℝ)) * ((X : ℝ) - (n : ℝ) + 1)) =
      2 * (Finset.Icc 1 (X - 1)).sum (fun k =>
        (Finset.Icc 1 k).sum (fun m => (Finset.Icc 1 m).sum f))) := by
  intro f X hX
  cases X with
  | zero => exact (Nat.not_succ_le_zero 1 hX).elim
  | succ X => simpa using goldbachOrderTwoSecond f X
