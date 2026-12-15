import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthCompactTail.DirectCheck

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthGridBlock11.lean
-/

noncomputable section
namespace WuPaper.R2Xi.SixthContinuous

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem direct_block_11 : ∀ j : Fin 32,
    DirectCheck.condition (32*11+j.val) := by
  decide +kernel

theorem grid_block_11 (j : Fin 32) : payment (32*11+j.val) ≤ panelBound (32*11+j.val) :=
  DirectCheck.condition_sound (direct_block_11 j)

end WuPaper.R2Xi.SixthContinuous
