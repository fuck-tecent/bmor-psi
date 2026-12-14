import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortMulFrugal

/-! Retain a window and the check bit of a long record, alongside an
unrestricted following record. The high tail of the first record need
only be used in the computation that produced the second record. -/
noncomputable section
namespace PrimeAP.RecordPair
open Pilot Pilot.CheckP PrimeAP.Frugal

def store (E n x y : Nat) : Nat := tag (fldAt 0 E x + (y <<< E)) (ckTop n x)

theorem pass {E n x y r : Nat} (h : r = store E n x y)
    (hok : taggedOk r = true) : ckTop n x = true := by
  rw [h, store, get_tag] at hok
  exact hok

theorem left {E n x y r : Nat} (h : r = store E n x y) :
    fldAt 0 E (r / 2) = fldAt 0 E x := by
  rw [h, store, half_tag]
  unfold fldAt lowMask
  simp only [Nat.shiftRight_zero, Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right,
    Nat.mod_mod]

theorem right {E n x y r : Nat} (h : r = store E n x y) :
    (r / 2) >>> E = y := by
  rw [h, store, half_tag]
  unfold fldAt lowMask
  simp only [Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos E), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos E)), Nat.zero_add]

end PrimeAP.RecordPair
end

namespace PrimeAP.RecordPair
open Pilot Pilot.CheckP

theorem leftExact {E x y r : Nat} (h : r = store E E x y) (ho : ckTop E x = true) :
    fldAt 0 E (r / 2) = x := by
  rw [left h]
  have hlt : x < 2 ^ E := PrimeAP.ShortMul.test_ok (beq_iff_eq.mp ho)
  simp only [fldAt, lowMask, Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

end PrimeAP.RecordPair
