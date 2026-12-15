import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFifthTerminalPayments
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFifthIntegerSoundness

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalFifthTerminalRoot.lean
-/

noncomputable section
namespace WuPaper.ClassicalFifthRational
open ClassicalFifthSource ClassicalUniformMidpoint
set_option maxHeartbeats 4000000 in
theorem all_terminal_paid (i : ℕ) (hindex : i < 1024) : terminalPayment i ≤
    terminalValue ((point cut hi 1024 i+point cut hi 1024 (i+1))/2) := by
  simpa only [terminalPayment, terminalNumerator] using
    FifthIntegerPayment.terminal_payment_sound hindex
end WuPaper.ClassicalFifthRational
