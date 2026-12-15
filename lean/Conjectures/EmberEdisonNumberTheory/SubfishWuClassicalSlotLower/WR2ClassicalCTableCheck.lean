import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalCUniform
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ExactRationalLog

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalCTableCheck.lean
-/


namespace WuPaper.ClassicalCTableCheck
open ExactRational

def splitLower (t : ℚ) : ℚ := logLo ((1+t)/2)+logLo (2*t/(1+t))
def value (u : ℚ) : ℚ := splitLower (u-1)/u*splitLower ((1327/200-1)/(u+1))

@[simp] theorem cast_splitLower (t : ℚ) :
    (splitLower t : ℝ) = ClassicalLogSplit.lower 1 (t : ℝ) := by
  simp [splitLower, ClassicalLogSplit.lower]

@[simp] theorem cast_value (u : ℚ) :
    (value u : ℝ) = ClassicalC.lowerKernel 1 (1327/200) (u : ℝ) := by
  simp [value, ClassicalC.lowerKernel]

end WuPaper.ClassicalCTableCheck
