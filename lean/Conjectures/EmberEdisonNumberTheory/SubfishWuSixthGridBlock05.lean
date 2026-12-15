import Mathlib
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock05.GridBlock

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthGridBlock05.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock05 :
    ∀ j : Fin 32, WuPaper.R2Xi.SixthContinuous.payment (32 * 5 + j.val) ≤ WuPaper.R2Xi.SixthContinuous.panelBound (32 * 5 + j.val) := by
  intro j
  exact WuPaper.R2Xi.SixthContinuous.grid_block_05 j
