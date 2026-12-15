import Conjectures.Goldbach.Anon16Fermat5p19.PrimeBatch0
import Conjectures.Goldbach.Anon16Fermat5p19.PrimeBatch1
import Conjectures.Goldbach.Anon16Fermat5p19.PrimeBatch2
import Conjectures.Goldbach.Anon16Fermat5p19.PrimeBatch3
import Mathlib.Algebra.BigOperators.Intervals

namespace Fermat519.Analytic
open Real

private theorem group_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    groupScore a c = groupScore a b + groupScore b c := by
  simp_rw [groupScore, Finset.sum_filter]
  exact (Finset.sum_Ico_consecutive _ hab hbc).symm

theorem prime_score_exact : groupScore 2 8192 = 141270660 := by
  rw [group_split (a:=2) (b:=514) (c:=8192) (by decide) (by decide), batch0]
  rw [group_split (a:=514) (b:=1026) (c:=8192) (by decide) (by decide), batch1]
  rw [group_split (a:=1026) (b:=1538) (c:=8192) (by decide) (by decide), batch2]
  rw [group_split (a:=1538) (b:=2050) (c:=8192) (by decide) (by decide), batch3]
  rw [group_split (a:=2050) (b:=2562) (c:=8192) (by decide) (by decide), batch4]
  rw [group_split (a:=2562) (b:=3074) (c:=8192) (by decide) (by decide), batch5]
  rw [group_split (a:=3074) (b:=3586) (c:=8192) (by decide) (by decide), batch6]
  rw [group_split (a:=3586) (b:=4098) (c:=8192) (by decide) (by decide), batch7]
  rw [group_split (a:=4098) (b:=4610) (c:=8192) (by decide) (by decide), batch8]
  rw [group_split (a:=4610) (b:=5122) (c:=8192) (by decide) (by decide), batch9]
  rw [group_split (a:=5122) (b:=5634) (c:=8192) (by decide) (by decide), batch10]
  rw [group_split (a:=5634) (b:=6146) (c:=8192) (by decide) (by decide), batch11]
  rw [group_split (a:=6146) (b:=6658) (c:=8192) (by decide) (by decide), batch12]
  rw [group_split (a:=6658) (b:=7170) (c:=8192) (by decide) (by decide), batch13]
  rw [group_split (a:=7170) (b:=7682) (c:=8192) (by decide) (by decide), batch14]
  rw [batch15]
  norm_num

theorem prime_sum_lower :
    141270660/10000000 ≤
      ∑ p ∈ (Finset.Ico 2 8192).filter (fun p => Nat.Prime p ∧ p % 19≠1),
        ∑ m ∈ (Finset.Icc 1 12).filter (fun m => p^m < 8192), primeTerm p m := by
  have h : (∑ p ∈ (Finset.Ico 2 8192).filter (fun p => Nat.Prime p ∧ p % 19≠1),
    ∑ m ∈ (Finset.Icc 1 12).filter (fun m => p^m < 8192), (score p m:ℝ)/10000000) ≤
      ∑ p ∈ (Finset.Ico 2 8192).filter (fun p => Nat.Prime p ∧ p % 19≠1),
        ∑ m ∈ (Finset.Icc 1 12).filter (fun m => p^m < 8192), primeTerm p m := by
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro m hm
    exact score_le (show 0 < p from (by decide : 0 < 2).trans_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
  simp_rw [← Finset.sum_div, ← Int.cast_sum] at h
  change (groupScore 2 8192:ℝ)/10000000 ≤ _ at h
  rw [prime_score_exact] at h
  norm_num at h ⊢
  exact h

end Fermat519.Analytic
