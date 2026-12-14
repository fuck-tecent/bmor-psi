import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridMajors
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.EndpointBounds
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SplineOuter

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Mesh

theorem row_short_cast (k : ℕ) (hk : k < 192) : (rowQ k:ℝ) =
    (powerQ k:ℝ)*ratioReal k*(1+ratioReal k/3)*(tickQ (shortTick k):ℝ) := by
  simp only [rowQ,ite_eq_left hk,ratioReal]
  push_cast
  rfl

theorem row_long_cast (k : ℕ) (hk : 192 ≤ k) : (rowQ k:ℝ) =
    (powerQ k:ℝ)*ratioReal k*(outerLeft (5/3) (ratioReal k)*
        ((tickQ (leftTick k):ℝ)+(errQ (gridQ k) (gridQ (k+1)):ℝ))+
      outerRight (5/3) (ratioReal k)*((tickQ (rightTick k):ℝ)+(errQ (gridQ k) (gridQ (k+1)):ℝ))) := by
  simp only [rowQ,ite_eq_right (by omega : ¬ k < 192),ratioReal,
    Rat.cast_add,Rat.cast_mul,leftWeight_cast,rightWeight_cast]

theorem cell_bound (ht : EndpointBounds) (k : ℕ) (hk : k < 456) :
    (∫ s in Ioo (gridReal k) (gridReal k*(1+ratioReal k)), outerField Fit.twoInner s) ≤ (rowQ k:ℝ) := by
  let l := gridReal k
  let h := gridReal (k+1)
  let r := ratioReal k
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) (grid_real_bounds _ hk.le).1
  have hh : 0 < h := lt_of_lt_of_le (by norm_num) (grid_real_bounds _ hk).1
  have hr : 0 < r := ratio_pos k
  have h5 : h ≤ 5 := (grid_real_bounds _ hk).2
  have hs : l*(1+r) = h := (grid_real_step k hk).symm
  by_cases hshort : k < 192
  · have H := Fit.twoOuter_short hl hr.le
    dsimp only at H
    rw [hs] at H
    change (∫ s in Ioo l (l*(1+r)), outerField Fit.twoInner s) ≤ _
    rw [hs,row_short_cast k hshort]
    apply H.trans
    change l^(7/12:ℝ)*r*(1+r/3)*Fit.nodeSize l h Fit.B2vec ≤ (powerQ k:ℝ)*r*(1+r/3)*_
    have hA := short_power k hshort
    have hB := ht.short k hshort
    have hn := Fit.nodeSize_nonneg l h Fit.B2vec
    have hp := powQ_pos k
    gcongr
  · have hlong : 192 ≤ k := by omega
    have H := Fit.twoOuter_cell 31 hl hr
    dsimp only at H
    rw [hs] at H
    change (∫ s in Ioo l (l*(1+r)), outerField Fit.twoInner s) ≤ _
    rw [hs,row_long_cast k hlong]
    apply H.trans
    let e := Fit.innerLoss 31 h+Fit.outerLoss 31 l h
    let L := outerLeft (5/3) r
    let R := outerRight (5/3) r
    have hL : 0 ≤ L := outerLeft_nonneg (by norm_num) hr.le
    have hR : 0 ≤ R := outerRight_nonneg (by norm_num) hr.le
    have he : 0 ≤ e := add_nonneg (Fit.innerLoss_nonneg _ _) (Fit.outerLoss_nonneg _ _ _)
    have hlp := long_power k hlong hk
    have hle := ht.left k hlong hk
    have hre := ht.right k hlong hk
    have hee : e ≤ (errQ (gridQ k) (gridQ (k+1)):ℝ) := by
      rw [err_cast]
      exact total_loss l h hh.le h5
    have hn : 0 ≤ L*(Fit.innerNodes 31 l h l+e)+R*(Fit.innerNodes 31 l h h+e) := by
      exact add_nonneg (mul_nonneg hL (add_nonneg (Fit.innerNodes_nonneg ..) he))
        (mul_nonneg hR (add_nonneg (Fit.innerNodes_nonneg ..) he))
    change l^(-(17/12):ℝ)*r*(L*(Fit.innerNodes 31 l h l+e)+R*(Fit.innerNodes 31 l h h+e)) ≤
      (powerQ k:ℝ)*r*(L*((tickQ (leftTick k):ℝ)+_)+R*((tickQ (rightTick k):ℝ)+_))
    apply mul_le_mul (mul_le_mul_of_nonneg_right hlp hr.le) _ hn (mul_nonneg (powQ_pos _) hr.le)
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hle hee) hL)
      (mul_le_mul_of_nonneg_left (add_le_add hre hee) hR)

theorem tail_bound :
    (∫ s in Ioo 0 (1/4096:ℝ), outerField Fit.twoInner s) ≤ (tailQ:ℝ) := by
  apply (Fit.twoOuter_tail (by norm_num : (0:ℝ) < 1/4096)).trans
  have hop : Fit.nodeOp (1/4096) ≤ 203/100 := op_bound (by norm_num) (by norm_num)
  have hB := B2_cap
  have hP := tail_power
  unfold tailQ
  push_cast
  gcongr

theorem total_cost : (∑ k ∈ Finset.range 456, (costQ k:ℝ)) =
    (((gridTotalTicks:ℚ)/costUnit:ℚ):ℝ) := by
  unfold costQ
  push_cast
  rw [← Finset.sum_div,← Nat.cast_sum,tick_sum]

theorem two_integral_bound (ht : EndpointBounds) :
    (∫ s in Ioo 0 (5:ℝ), outerField Fit.twoInner s) ≤
      ((tailQ+(gridTotalTicks:ℚ)/costUnit:ℚ):ℝ) := by
  rw [Rat.cast_add,← total_cost]
  apply grid_majorant Fit.two_mark_outer_integrable tail_bound
  intro k hk
  exact (cell_bound ht k hk).trans (Rat.cast_le.mpr (row_check ⟨k,hk⟩))

end Mesh
end AquilaSpline
