import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BCSplit
open MeasureTheory Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace MarkerConst

lemma grouped (j k : ℕ) (b : ℝ) :
    (∫ w, segment (j+1) k b w) =
      (((j+1).factorial:ℝ) * (k+1).factorial) * term (j+1+k+1) (j+1) b := by
  let I := Set.Icc (((j+1:ℕ):ℝ)*ν) (min b (1-((k+1:ℕ):ℝ)*ν))
  have hj : j+1 ≠ 0 := by omega
  have hk : ¬j+1+k+1 ≤ j+1 := by omega
  rw [regroup,term,ite_eq_right hj,ite_eq_right hk,
    show j+1+k+1 - (j+1) = k+1 by omega,←integral_const_mul,←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : s ∈ I
  · obtain ⟨hb,hk'⟩ := le_min_iff.mp h.2
    have he : s ≤ 1 := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (k+1)) nu_pos.le]
    have he' : 1-s ≤ 1 := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (j+1)) nu_pos.le,h.1]
    rw [Set.indicator_of_mem h,outer,ite_eq_left hb,kernel_formula j he,kernel_formula k he']
    ring
  rw [Set.indicator_of_notMem h,outer]
  split
  · rename_i hb
    by_cases hm : s < ((j+1:ℕ):ℝ)*ν
    · rw [kernel_zero (k:=j) (t:=s) (fun hn => not_lt_of_ge hn.1 hm),zero_mul]
    have hu : 1-s < ((k+1:ℕ):ℝ)*ν := by
      by_contra! he
      exact h ⟨le_of_not_gt hm,le_min hb (by linarith)⟩
    rw [kernel_zero (k:=k) (t:=1-s) (fun hn => not_lt_of_ge hn.1 hu),mul_zero]
  rw [mul_zero]

end MarkerConst
end
