import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalNinthTableCheck

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalNinthGridBlock005.lean
-/

namespace WuPaper.ClassicalNinth
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem grid_block_005 (j : Fin 64) : upperValue ((point (64*5+j.val)+point ((64*5+j.val)+1))/2) ≤ payment (64*5+j.val) := by
  apply ClassicalNinthTableCheck.condition_sound
  exact (by unfold ClassicalNinthTableCheck.condition; decide +kernel :
    ∀ j : Fin 64, ClassicalNinthTableCheck.condition (64*5+j.val)) j
end WuPaper.ClassicalNinth
