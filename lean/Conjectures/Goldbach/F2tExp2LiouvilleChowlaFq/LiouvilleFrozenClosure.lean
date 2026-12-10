import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleTruncatedCorrelation
import Mathlib

namespace LiouvilleFrozenClosure
open LiouvilleCorrelation LiouvilleSquare LiouvilleTail Finset Filter Polynomial
open scoped Topology

variable {K : Type*} [Field K] [Fintype K]

theorem trivial {L : ℕ} (h : Fin L → K[X]) (n : ℕ) :
    |weightedSum h (fun _ : Fin n → K => 1) lambda|/(Fintype.card K:ℝ)^n ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  unfold weightedSum
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _ : Fin n → K, (1:ℝ) := by
              apply sum_le_sum
              intro c _
              rw [one_mul, abs_prod]
              apply prod_le_one₀ (fun _ _ => abs_nonneg _)
              intro i _
              exact_mod_cast abs_lambda_le_one (P n c+h i)
       _ = _ := by simp

/-- Finitely many degrees can be covered explicitly, including degrees below
those of some of the shifts, where a shifted polynomial can vanish. -/
theorem from_eventually {L : ℕ} (h : Fin L → K[X]) (A : ℝ) (hA : 0 ≤ A)
    (H : ∀ᶠ n : ℕ in atTop,
      |weightedSum h (fun _ : Fin n → K => 1) lambda| / (Fintype.card K:ℝ)^n ≤
        A*Real.log (n:ℝ)^2 / (n:ℝ)^2) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2 ≤ n →
      |weightedSum h (fun _ : Fin n → K => 1) lambda| / (Fintype.card K:ℝ)^n ≤
        C*Real.log (n:ℝ)^2 / (n:ℝ)^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let C := A+((N:ℝ)+1)^2/(Real.log 2)^2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNA : 0 < ((N:ℝ)+1)^2/(Real.log 2)^2 := by positivity
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl' : Real.log 2 ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hn'
  have hs : (Real.log 2)^2 ≤ (Real.log (n:ℝ))^2 := pow_le_pow_left₀ hl.le hl' 2
  by_cases hm : N ≤ n
  · exact (hN n hm).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _)) (sq_nonneg _))
  · apply (trivial h n).trans
    rw [le_div_iff₀ (by positivity)]
    have hsm : (n:ℝ) ≤ N+1 := by exact_mod_cast (by omega : n ≤ N+1)
    have hnN := pow_le_pow_left₀ (Nat.cast_nonneg n) hsm 2
    have hcut : ((N:ℝ)+1)^2 ≤ C*(Real.log 2)^2 := by
      dsimp [C]
      rw [add_mul,div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hl))]
      exact le_add_of_nonneg_left (mul_nonneg hA (sq_nonneg _))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    simpa using hnN.trans (hcut.trans (mul_le_mul_of_nonneg_left hs hC))

end LiouvilleFrozenClosure
