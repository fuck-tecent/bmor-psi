import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSixthUpperPayments
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSixthIntegerSoundness

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalSixthUpperRoot.lean
-/

namespace WuPaper.ClassicalSixthRational
open WuSource.SrcSixthGain ClassicalSixthQuadrature

theorem all_upper_paid (i : ℕ) (hindex : i < 4096) : upperPayment i ≤
    upperValue ((point split endpoint 4096 i+point split endpoint 4096 (i+1))/2) :=
  ClassicalSixthTableCheck.upperCondition_sound (SixthIntegerPayment.upper_paid hindex)

end WuPaper.ClassicalSixthRational
