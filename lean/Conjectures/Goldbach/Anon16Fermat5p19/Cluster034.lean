import Mathlib.Data.ZMod.Basic

/-! Local tests in the split quadratic algebra at 191, 571 and 19². -/
namespace F519Twist

variable {q : ℕ}

abbrev test (n : ℕ) (t : ZMod q) : Prop := t = 0 ∨ t^n = 4^n

def coord (r p : ZMod q) (a : Fin 19) : ZMod q :=
  (r^2 + 5^36 + 2*(2*p-1)*5^35) * p^a.val

def axis (v p : ZMod q) (a : Fin 19) : ZMod q :=
  2*v * p^a.val

abbrev subset191 (a : Fin 19) : Prop :=
  a = 0 ∨ a = 1 ∨ a = 4 ∨ a = 5 ∨ a = 8 ∨ a = 11 ∨ a = 14 ∨ a = 18

set_option maxHeartbeats 2000000 in
theorem pass191 : ∀ t : ZMod 191, test 10 (4*t^19) := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem pass571 : ∀ t : ZMod 571, test 30 (4*t^19) := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem pass361 : ∀ t : ZMod 361, test 18 (4*t^19) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check191 : ∀ a : Fin 19, ∀ r : ZMod 191,
    test 10 (coord r 89 a) → test 10 (coord r 103 a) → subset191 a := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check191zero : ∀ a : Fin 19, ∀ v : ZMod 191, v ≠ 0 →
    test 10 (axis v 89 a) → test 10 (axis v 103 a) → a = 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check571 : ∀ a : Fin 19, subset191 a → ∀ r : ZMod 571,
    test 30 (coord r 274 a) → test 30 (coord r 298 a) → False := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check571zero : ∀ a : Fin 19, subset191 a → ∀ v : ZMod 571, v ≠ 0 →
    test 30 (axis v 274 a) → test 30 (axis v 298 a) → a = 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check361 : ∀ r : ZMod 361,
    test 18 (coord r 43 0) → test 18 (coord r 319 0) → False := by decide +kernel

end F519Twist
