import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSixthLowerRoot
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalSixthUpperRoot

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalSixthCertificate.lean
-/

noncomputable section
namespace WuPaper.ClassicalSixthRational

theorem sixth_main_lower : (381909:ℝ)/100000 ≤ Wu08TerminalAlignment.sixthMain :=
  ClassicalSixthAssembly.sixth_lower_of_payments lowerPayment upperPayment
    all_lower_paid all_upper_paid lower_total upper_total

end WuPaper.ClassicalSixthRational
