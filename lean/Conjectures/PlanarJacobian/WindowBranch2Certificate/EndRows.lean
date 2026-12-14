import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt01
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt02
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt03
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt04
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt05
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt06
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt07
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt08
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt09
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt10
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt11
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt12
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt13
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt14
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt15
import Conjectures.PlanarJacobian.WindowBranch2Certificate.Receipt16

namespace W2Projection
theorem candidateRows4 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0)
    (m : Nat) (lo : 2≤m) (hi : m≤12) : W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 m=(if m=2 then 1 else 0) := by
  interval_cases m
  · exact candRow4_2 u r s h H
  · exact candRow4_3 u r s h H
  · exact candRow4_4 u r s h H
  · exact candRow4_5 u r s h H
  · exact candRow4_6 u r s h H
  · exact candRow4_7 u r s h H
  · exact candRow4_8 u r s h H
  · exact candRow4_9 u r s h H
  · exact candRow4_10 u r s h H
  · exact candRow4_11 u r s h H
  · exact candRow4_12 u r s h H
theorem candidateRows3 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0)
    (m : Nat) (lo : 2≤m) (hi : m≤19) : W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 m=0 := by
  interval_cases m
  · exact candRow3_2 u r s h H
  · exact candRow3_3 u r s h H
  · exact candRow3_4 u r s h H
  · exact candRow3_5 u r s h H
  · exact candRow3_6 u r s h H
  · exact candRow3_7 u r s h H
  · exact candRow3_8 u r s h H
  · exact candRow3_9 u r s h H
  · exact candRow3_10 u r s h H
  · exact candRow3_11 u r s h H
  · exact candRow3_12 u r s h H
  · exact candRow3_13 u r s h H
  · exact candRow3_14 u r s h H
  · exact candRow3_15 u r s h H
  · exact candRow3_16 u r s h H
  · exact candRow3_17 u r s h H
  · exact candRow3_18 u r s h H
  · exact candRow3_19 u r s h H
theorem candidateRows2 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0)
    (m : Nat) (lo : 1≤m) (hi : m≤19) : W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 m=0 := by
  interval_cases m
  · exact candRow2_1 u r s h H
  · exact candRow2_2 u r s h H
  · exact candRow2_3 u r s h H
  · exact candRow2_4 u r s h H
  · exact candRow2_5 u r s h H
  · exact candRow2_6 u r s h H
  · exact candRow2_7 u r s h H
  · exact candRow2_8 u r s h H
  · exact candRow2_9 u r s h H
  · exact candRow2_10 u r s h H
  · exact candRow2_11 u r s h H
  · exact candRow2_12 u r s h H
  · exact candRow2_13 u r s h H
  · exact candRow2_14 u r s h H
  · exact candRow2_15 u r s h H
  · exact candRow2_16 u r s h H
  · exact candRow2_17 u r s h H
  · exact candRow2_18 u r s h H
  · exact candRow2_19 u r s h H
theorem candidateRows1 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0)
    (m : Nat) (lo : 1≤m) (hi : m≤12) : W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 m=0 := by
  interval_cases m
  · exact candRow1_1 u r s h H
  · exact candRow1_2 u r s h H
  · exact candRow1_3 u r s h H
  · exact candRow1_4 u r s h H
  · exact candRow1_5 u r s h H
  · exact candRow1_6 u r s h H
  · exact candRow1_7 u r s h H
  · exact candRow1_8 u r s h H
  · exact candRow1_9 u r s h H
  · exact candRow1_10 u r s h H
  · exact candRow1_11 u r s h H
  · exact candRow1_12 u r s h H
theorem endAll {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0)
    (j113 : W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 13=0)
    (j114 : W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 14=0)
    (j02 : W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 0 2=0)
    (j04 : W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 0 4=0) :
    ∀ i : Fin 4, W2Terminal.w2Eqn i u r s h=0 := by
  intro i
  fin_cases i
  · exact endZero0 u r s h H j113
  · exact endZero1 u r s h H j114
  · exact endZero2 u r s h H j02
  · exact endZero3 u r s h H j04
end W2Projection
