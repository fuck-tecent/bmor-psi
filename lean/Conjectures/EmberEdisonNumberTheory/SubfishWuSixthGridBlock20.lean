import Mathlib
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock20.GridBlock

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthGridBlock20.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSixthGridBlock20 :
    ∀ j : Fin 32, WuPaper.R2Xi.SixthContinuous.payment (32 * 20 + j.val) ≤ WuPaper.R2Xi.SixthContinuous.panelBound (32 * 20 + j.val) := by
  intro j
  exact WuPaper.R2Xi.SixthContinuous.grid_block_20 j
