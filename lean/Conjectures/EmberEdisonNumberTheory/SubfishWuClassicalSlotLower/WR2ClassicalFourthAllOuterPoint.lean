import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFourthIntegerConditions
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalCumulativeDivision

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalFourthAllOuterPoint.lean
-/

namespace WuPaper.ClassicalFourthConditions
/-- Every outer sample is paid by its defining ceiling; no pointwise checks are needed. -/
theorem all_OuterPoint (i : ℕ) (hi : i < 10541) : OuterPoint (i) := by
  have hi' : i ≤ 10540 := by omega
  have hd : 0 < (12000+i)*(5308000-200*(12000+i)) :=
    Nat.mul_pos (by omega) (by omega)
  unfold OuterPoint ClassicalFourthData.outerq tail
  rw [ite_eq_left hi']
  exact ClassicalCumulativeDivision.ceilDiv_paid _ _ hd
end WuPaper.ClassicalFourthConditions
