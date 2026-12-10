import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleTruncatedCorrelation
import Mathlib

namespace LiouvilleTupleBudget
open Polynomial Finset LiouvilleTail LiouvilleSquare LiouvilleCorrelation

/-- Degree cut giving an inverse-square error for every finite field. -/
def cutoff (q n : ℕ) : ℕ := 2 * Nat.clog q n

theorem tail {K : Type*} [Field K] [Fintype K] {L n : ℕ} (hn : 0 < n)
    (h : Fin L → K[X]) (hh : ∀ i, (h i).natDegree < n)
    (w : (Fin n → K) → ℝ) (hw : ∀ c, |w c| ≤ 1) :
    |weightedSum h w lambda - weightedSum h w (truncated (cutoff (Fintype.card K) n))| /
      (Fintype.card K : ℝ)^n ≤ (L:ℝ)/(n:ℝ)^2 := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hqR : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  let j := Nat.clog q n
  have hj : (n : ℝ) ≤ (q:ℝ)^j := by exact_mod_cast Nat.le_pow_clog hq n
  have hp : (n:ℝ)^2 ≤ (q:ℝ)^(cutoff q n) := by
    rw [cutoff, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) hj 2
  have hd : (n:ℝ)^2 ≤ (q:ℝ)^(cutoff q n) * (q-1) :=
    hp.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hs : (q:ℝ)⁻¹ ^ (cutoff q n) / (q-1) ≤ 1/(n:ℝ)^2 := by
    rw [inv_pow, ← one_div, div_div]
    exact one_div_le_one_div_of_le (by positivity) hd
  exact (truncation_bound h hh _ w hw).trans ((mul_le_mul_of_nonneg_left hs
    (Nat.cast_nonneg L)).trans_eq (by ring))

/-- Even before removing incompatible tuples, a simultaneous short square-divisor
box has polynomial size `q^(3L) n^(2L)`. -/
theorem card_short_tuples {K : Type*} [Field K] [Fintype K] {L n : ℕ} (hn : 2 ≤ n)
    (T : Finset (Fin L → K[X]))
    (hT : ∀ d ∈ T, ∀ i, (d i).natDegree ≤ cutoff (Fintype.card K) n) :
    T.card ≤ (Fintype.card K)^(3*L) * n^(2*L) := by
  classical
  let q := Fintype.card K
  let B := cutoff q n
  let j := Nat.clog q n
  let enc (d : T) : Fin L → Fin (B+1) → K := fun i t => (d.val i).coeff t
  have hinj : Function.Injective enc := by
    intro a b hab
    apply Subtype.ext
    funext i
    ext t
    by_cases ht : t < B+1
    · exact congrFun (congrFun hab i) ⟨t,ht⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hT _ a.property i) (by omega : B<t)),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hT _ b.property i) (by omega : B<t))]
  have hcard := Fintype.card_le_of_injective enc hinj
  have hc : T.card ≤ (q^(B+1))^L := by simpa [q] using hcard
  have hq : 1 < q := Fintype.one_lt_card
  have hj : 0 < j := Nat.clog_pos hq hn
  have hp : q^j ≤ q*n := by
    calc q^j = q^(j.pred+1) := by exact congrArg (fun e : ℕ => q^e) (Nat.succ_pred_eq_of_pos hj).symm
         _ = q*q^j.pred := by rw [pow_succ, Nat.mul_comm]
         _ ≤ q*n := Nat.mul_le_mul_left q (Nat.pow_pred_clog_lt_self q hn).le
  have hb : q^(B+1) ≤ q^3 * n^2 := by
    calc q^(B+1) = (q^j)^2 * q := by dsimp only [B,cutoff,j]; rw [pow_succ, Nat.mul_comm 2, pow_mul]
         _ ≤ (q*n)^2 * q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hp 2)
         _ = _ := by ring
  exact hc.trans ((Nat.pow_le_pow_left hb L).trans_eq (by rw [mul_pow, ← pow_mul, ← pow_mul]))

end LiouvilleTupleBudget
