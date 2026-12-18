import Mathlib
import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.BinomialMomentCore

section
/-!
# Signed radial contractions with integer forward differences

Only the first K+1 polynomial values are needed, even when the vector has
many more entries. The common integer denominator is left to the caller.
-/

namespace Physical186.PackedNat
open Finset Polynomial fwdDiff

def difference (z : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ range (k+1), (-1:ℤ)^(k-j) * k.choose j * z j

def newtonSum (w K x : ℕ) (z : ℕ → ℤ) : ℤ :=
  let y := taylor w (K+1) x
  ∑ k ∈ range (K+1), difference z k * binDigit w k y

theorem newton_eval {P : ℝ[X]} {K : ℕ} (hP : P.natDegree ≤ K) (i : ℕ) :
    P.eval (i:ℝ) = ∑ k ∈ range (K+1), (i.choose k:ℝ) * Δ_[1] ^[k] P.eval 0 := by
  have he := shift_eq_sum_fwdDiff_iter (1:ℝ) P.eval i 0
  simp only [nsmul_eq_mul,mul_one,zero_add] at he
  rw [he]
  rcases le_total i K with h|h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro k _ hk
    have hki : i < k := by simp at hk; omega
    rw [Nat.choose_eq_zero_of_lt hki,Nat.cast_zero,zero_mul]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro k _ hk
    have hki : P.natDegree < k := by simp at hk; omega
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hki, Pi.zero_apply,mul_zero]

theorem difference_correct {P : ℝ[X]} {K : ℕ} {d : ℝ} {z : ℕ → ℤ}
    (hz : ∀ j ≤ K, P.eval (j:ℝ) = (z j:ℝ) / d) {k : ℕ} (hk : k ≤ K) :
    Δ_[1] ^[k] P.eval 0 = (difference z k:ℝ) / d := by
  simp only [fwdDiff_iter_eq_sum_shift,difference,nsmul_eq_mul,mul_one,zero_add,
    Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,sum_div]
  apply sum_congr rfl
  intro j hj
  rw [hz _ (by have := mem_range.mp hj; omega),zsmul_eq_mul]
  push_cast
  ring

theorem newtonSum_correct {P : ℝ[X]} {K n w : ℕ} {d : ℝ} {z : ℕ → ℤ}
    {a : ℕ → ℕ} (hw : 0 < w)
    (h : (∑ i ∈ range n, a i) * n^K < 2^w - 1)
    (hP : P.natDegree ≤ K) (hz : ∀ j ≤ K, P.eval (j:ℝ) = (z j:ℝ) / d) :
    (∑ i ∈ range n, P.eval (i:ℝ) * (a i:ℝ)) =
      (newtonSum w K (pack (2^w) n a) z : ℝ) / d := by
  simp only [newtonSum,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_div,
    newton_eval hP,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ K := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [binDigit_taylor hw h hk',difference_correct hz hk',binMoment]
  simp only [Nat.cast_sum,Nat.cast_mul,mul_sum,sum_div]
  exact sum_congr rfl fun _ _ => by ring

end Physical186.PackedNat
end

