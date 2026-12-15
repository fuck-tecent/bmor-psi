import Mathlib.Data.ZMod.Basic
/- Adapted from Anon16Fermat5p13.BTests. -/

/- Adapted for exponent 43 from Anon16Fermat5p11, Part 015. -/
namespace F543Twist

variable {q : ℕ}

abbrev test (n : ℕ) (t : ZMod q) : Prop := t = 0 ∨ t^n = 4^n

def coord (r p : ZMod q) (a : Fin 43) : ZMod q :=
  (r^2 + 5^84 + 2*(2*p-1)*5^83) * p^a.val

def axis (v p : ZMod q) (a : Fin 43) : ZMod q :=
  2*v * p^a.val



set_option maxHeartbeats 40000000 in
theorem pass431 : ∀ t : ZMod 431, test 10 (4*t^43) := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem check431 : ∀ a : Fin 43, ∀ r : ZMod 431,
    test 10 (coord r 91 a) → test 10 (coord r 341 a) → a=0 ∨ a=3 ∨ a=6 ∨ a=12 ∨ a=16 ∨ a=17 ∨ a=31 ∨ a=40 := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem check431zero : ∀ a : Fin 43, ∀ v : ZMod 431, v ≠ 0 →
    test 10 (axis v 91 a) → test 10 (axis v 341 a) → a=0 := by decide +kernel


set_option maxHeartbeats 40000000 in
theorem pass1291 : ∀ t : ZMod 1291, test 30 (4*t^43) := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem check1291 : ∀ a : Fin 43, (a=3 ∨ a=6 ∨ a=12 ∨ a=16 ∨ a=17 ∨ a=31 ∨ a=40) → ∀ r : ZMod 1291,
    test 30 (coord r 664 a) → test 30 (coord r 628 a) → a=3 := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem check1291zero : ∀ a : Fin 43, (a=3 ∨ a=6 ∨ a=12 ∨ a=16 ∨ a=17 ∨ a=31 ∨ a=40) → ∀ v : ZMod 1291, v ≠ 0 →
    test 30 (axis v 664 a) → test 30 (axis v 628 a) → False := by decide +kernel


set_option maxHeartbeats 40000000 in
theorem pass1549 : ∀ t : ZMod 1549, test 36 (4*t^43) := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem check1549 : ∀ a : Fin 43, a=3 → ∀ r : ZMod 1549,
    test 36 (coord r 1020 a) → test 36 (coord r 530 a) → False := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem check1549zero : ∀ a : Fin 43, a=3 → ∀ v : ZMod 1549, v ≠ 0 →
    test 36 (axis v 1020 a) → test 36 (axis v 530 a) → False := by decide +kernel

end F543Twist
