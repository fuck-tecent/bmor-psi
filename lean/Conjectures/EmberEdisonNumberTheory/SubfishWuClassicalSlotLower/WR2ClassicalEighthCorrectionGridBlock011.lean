import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthCorrectionTableCheck

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalEighthCorrectionGridBlock011.lean
-/

noncomputable section
namespace WuPaper.ClassicalEighthCorrection

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem conditions_011 : ∀ j : Fin 16, TableCheck.condition (16*11+j.val) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem grid_block_011 (j : Fin 16) : step*payment (16*11+j.val) ≤ cellPayment (point (16*11+j.val)) (point ((16*11+j.val)+1)) :=
  TableCheck.condition_sound (conditions_011 j)

end WuPaper.ClassicalEighthCorrection
