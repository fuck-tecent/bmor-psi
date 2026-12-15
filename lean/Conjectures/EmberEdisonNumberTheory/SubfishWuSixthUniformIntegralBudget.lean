import Mathlib
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthUniformIntegralBudget.Assemble

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) the subfish-zhou/goldbach-lean authors. Adapted for Goldbach Proofs.
https://github.com/subfish-zhou/goldbach-lean/blob/591d56c105533ea4416870944e63dbdb6edc124e/research/wu2008/src/WR2XiSixthCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SubfishWuSixthUniformIntegralBudget :
    (283 : ℝ) / 5000 ≤ WuPaper.R2Xi.SixthContinuous.continuousIntegral := by
  exact WuPaper.R2Xi.SixthContinuous.sixth_gain_lower
