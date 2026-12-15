import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionTableCheck

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalEighthCorrectionGridBlock023.lean
-/

noncomputable section
namespace WuPaper.ClassicalEighthCorrection

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem conditions_023 : ∀ j : Fin 16, TableCheck.condition (16*23+j.val) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem grid_block_023 (j : Fin 16) : step*payment (16*23+j.val) ≤ cellPayment (point (16*23+j.val)) (point ((16*23+j.val)+1)) :=
  TableCheck.condition_sound (conditions_023 j)

end WuPaper.ClassicalEighthCorrection
