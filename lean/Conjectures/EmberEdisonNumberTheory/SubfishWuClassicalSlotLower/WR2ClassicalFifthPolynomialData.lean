import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Mathlib.Algebra.Order.Field.Rat

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalFifthPolynomialData.lean
-/


namespace WuPaper.ClassicalFifthTableCheck

def cPoly (y : ℚ) : ℚ := (1/36:ℚ)*y^3+(-1/48:ℚ)*y^4+(1/80:ℚ)*y^5+(-31/4320:ℚ)*y^6+(1621/544320:ℚ)*y^7+(-4759/4354560:ℚ)*y^8+(4553/13063680:ℚ)*y^9+(-403/5225472:ℚ)*y^10+(13/870912:ℚ)*y^11+(-1/497664:ℚ)*y^12

end WuPaper.ClassicalFifthTableCheck
