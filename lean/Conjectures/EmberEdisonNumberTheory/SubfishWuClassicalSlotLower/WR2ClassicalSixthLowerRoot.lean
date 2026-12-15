import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSixthLowerPayments
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSixthIntegerSoundness

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalSixthLowerRoot.lean
-/

namespace WuPaper.ClassicalSixthRational
open WuSource.SrcSixthGain ClassicalSixthQuadrature

theorem all_lower_paid (i : ℕ) (hindex : i < 4096) : lowerPayment i ≤
    lowerValue ((point 2 split 4096 i+point 2 split 4096 (i+1))/2) :=
  ClassicalSixthTableCheck.lowerCondition_sound (SixthIntegerPayment.lower_paid hindex)

end WuPaper.ClassicalSixthRational
