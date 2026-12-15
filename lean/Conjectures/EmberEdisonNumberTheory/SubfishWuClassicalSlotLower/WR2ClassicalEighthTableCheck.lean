import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ClassicalEighthRawPayments
import Conjectures.EmberEdisonNumberTheory.SubfishWuClassicalSlotLower.WR2ExactRationalLog

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source: research/wu2008/src/WR2ClassicalEighthTableCheck.lean
-/


namespace WuPaper.ClassicalEighthTableCheck
open ExactRational

def value (t : ℚ) : ℚ := logHi (2-3*t)/(t*(1-t))

@[simp] theorem cast_value (t : ℚ) :
    (value t : ℝ) = ClassicalEighth.upperValue (t : ℝ) := by
  simp [value, ClassicalEighth.upperValue]

def condition (i : ℕ) : Prop :=
  value (midpoint (100/1327) (1/3) 2048 i) ≤
    (ClassicalEighth.numerator i : ℚ)/1000000000000

theorem condition_sound {i : ℕ} (h : condition i) :
    ClassicalEighth.upperValue ((ClassicalEighth.point i+ClassicalEighth.point (i+1))/2) ≤
      ClassicalEighth.payment i := by
  have hh := Rat.cast_le (K := ℝ) |>.mpr h
  simpa [ClassicalEighth.payment, ExactRational.midpoint, ClassicalEighth.point,
    ClassicalEighth.step, ClassicalEighth.lowerEndpoint, Wu2008DoubleSieve.SeventhEighth.alpha] using hh

end WuPaper.ClassicalEighthTableCheck
