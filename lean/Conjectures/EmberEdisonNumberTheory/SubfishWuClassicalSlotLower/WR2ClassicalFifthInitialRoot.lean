import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFifthInitialPayments
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFifthIntegerSoundness

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalFifthInitialRoot.lean
-/

noncomputable section
namespace WuPaper.ClassicalFifthRational
open ClassicalFifthSource ClassicalUniformMidpoint
set_option maxHeartbeats 4000000 in
theorem all_initial_paid (i : ℕ) (hindex : i < 1024) : initialPayment i ≤
    initialValue ((point lo 4 1024 i+point lo 4 1024 (i+1))/2) := by
  simpa only [initialPayment, initialNumerator] using
    FifthIntegerPayment.initial_payment_sound hindex
end WuPaper.ClassicalFifthRational
