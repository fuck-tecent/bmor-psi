import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.MeanExtraction
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.Explicit

open Finset MeasureTheory
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase)
open KcWPM

namespace KcSqrtLogReduction

theorem window_coefficient_le_weight (M n : ℕ) (W : ℝ) :
    RΦ M W n ≤ Weight n (bumpW ((M:ℝ)/2) W) := by
  classical
  let f := bumpW ((M:ℝ)/2) W
  let b := fun p : ℕ => f p * KcNPS.w p
  have hb (p : ℕ) : 0 ≤ b p := mul_nonneg (bump_nonneg _) (KcNPS.reduce_w_nonneg p)
  let I := winI M W
  have row (p : ℕ) : (∑ t ∈ I, if p+t=n then b p*b t else 0) ≤
        if p ∈ range (n+1) then b p*b (n-p) else 0 := by
    by_cases hp : p ≤ n
    · rw [if_pos (Finset.mem_range.mpr (by omega))]
      by_cases ht : n-p ∈ I
      · rw [sum_eq_single (n-p), if_pos (by omega)]
        · intro t _ hne
          rw [if_neg (by omega)]
        · exact fun h => (h ht).elim
      · rw [sum_eq_zero (fun t h => if_neg (show p+t ≠ n by
          intro he
          exact ht (show n-p ∈ I from (by convert h using 1; omega))))]
        exact mul_nonneg (hb _) (hb _)
    · rw [if_neg (show p ∉ range (n+1) by simp only [mem_range]; omega)]
      exact le_of_eq (sum_eq_zero (fun _ _ => if_neg (by omega)))
  calc RΦ M W n ≤ ∑ p ∈ I, if p ∈ range (n+1) then b p*b (n-p) else 0 :=
        sum_le_sum (fun p _ => row p)
    _ = ∑ p ∈ (range (n+1)).filter (fun p => p ∈ I), b p*b (n-p) := by
        rw [← sum_filter]
        congr 1
        ext p
        simp only [mem_filter, and_comm]
    _ ≤ ∑ p ∈ range (n+1), b p*b (n-p) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => mul_nonneg (hb _) (hb _))
    _ = Weight n f := by
        unfold Weight
        rw [sum_filter]
        refine sum_congr rfl fun p _ => ?_
        dsimp only [b, KcNPS.w]
        split_ifs <;> first | tauto | ring

theorem meanLower_of_window_coefficients {M d : ℕ} {plus : Bool} {c W : ℝ}
    (hW : 0 < W) (R : Finset ℕ) (u : ℕ → ℝ)
    (hmem : ∀ r ∈ R, r.Prime ∧ 2*r^d ≤ M ∧ (r^d : ℝ) ≤ W)
    (hu : ∀ r ∈ R, 0 ≤ u r) (hmass : 0 < ∑ r ∈ R, u r)
    (hmain : c*W*(∑ r ∈ R, u r) ≤ ∑ r ∈ R, u r * RΦ M W (Shift M d r plus)) :
    MeanLower d M c W plus := by
  apply meanLower_of_weighted_sum R u (bumpW ((M:ℝ)/2) W) hmem
    (fun x => ⟨bump_nonneg _, bump_le_one _⟩) _ hu hmass
  · exact hmain.trans (sum_le_sum (fun r hr =>
      mul_le_mul_of_nonneg_left (window_coefficient_le_weight _ _ _) (hu r hr)))
  · intro x hx
    apply bump_eq_zero_of_abs_ge
    rw [abs_div, abs_of_pos hW, le_div_iff₀ hW, one_mul]
    exact hx.le

end KcSqrtLogReduction
