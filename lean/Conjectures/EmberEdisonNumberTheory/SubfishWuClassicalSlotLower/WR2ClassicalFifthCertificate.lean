import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFifthInitialRoot
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFifthMiddleRoot
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalFifthTerminalRoot

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalFifthCertificate.lean
-/

noncomputable section
namespace WuPaper.ClassicalFifthRational

theorem fifth_main_lower : (165533:ℝ)/100000 ≤ Wu08TerminalAlignment.fifthMain :=
  ClassicalFifthAssembly.fifth_lower_of_payments initialPayment middlePayment terminalPayment
    all_initial_paid all_middle_paid all_terminal_paid initial_total middle_total terminal_total

end WuPaper.ClassicalFifthRational
