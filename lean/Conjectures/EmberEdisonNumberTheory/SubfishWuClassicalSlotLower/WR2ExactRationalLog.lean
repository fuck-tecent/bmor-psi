import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ExactRationalLogData
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WSrcFourEnclosureLogs

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ExactRationalLog.lean
-/


/-! Exact rational evaluation of the existing twelve-term logarithm bounds.
The cast identities preserve the real formulas, including their remainders.
Finite certificates use kernel reduction of rational inequalities. -/

namespace WuPaper.ExactRational
open Finset

@[simp] theorem cast_logLo (t : ℚ) :
    (logLo t : ℝ) = WuSource.SrcFourEnclosure.logLo (t : ℝ) := by
  simp [logLo, WuSource.SrcFourEnclosure.logLo]

@[simp] theorem cast_logHi (t : ℚ) :
    (logHi t : ℝ) = WuSource.SrcFourEnclosure.logHi (t : ℝ) := by
  simp [logHi, WuSource.SrcFourEnclosure.logHi]

end WuPaper.ExactRational
