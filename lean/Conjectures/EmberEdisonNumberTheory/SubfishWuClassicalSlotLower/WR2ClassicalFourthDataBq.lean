import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2IntegerLogUpper

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalFourthDataBq.lean
-/

namespace WuPaper.ClassicalFourthData
open IntegerLogUpper

def BqRawNumerator (i : ℕ) : ℕ :=
  1000000000000000*4000*(hiNumerator i (16000+i)*hiDenominator i (16000+3*i)+
    hiNumerator i (16000+3*i)*hiDenominator i (16000+i))
def BqRawDenominator (i : ℕ) : ℕ :=
  (8000+i)*hiDenominator i (16000+i)*hiDenominator i (16000+3*i)
def Bq (i : ℕ) : ℕ :=
  if i ≤ 10540 then ClassicalCumulativeDivision.ceilDiv (BqRawNumerator i) (BqRawDenominator i) else 0
end WuPaper.ClassicalFourthData
