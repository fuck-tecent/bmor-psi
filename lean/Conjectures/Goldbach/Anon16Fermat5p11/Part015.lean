import Mathlib.Data.ZMod.Basic

/-! Finite local tests at split primes in the real quadratic descent. -/
namespace F511Twist

variable {q : ℕ}

abbrev test (n : ℕ) (t : ZMod q) : Prop := t = 0 ∨ t^n = 4^n

def coord (r p : ZMod q) (a : Fin 11) : ZMod q :=
  (r^2 + 5^20 + 2*(2*p-1)*5^19) * p^a.val

def axis (v p : ZMod q) (a : Fin 11) : ZMod q :=
  2*v * p^a.val

set_option maxHeartbeats 2000000 in
theorem pass89 : ∀ t : ZMod 89, test 8 (4*t^11) := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem pass419 : ∀ t : ZMod 419, test 38 (4*t^11) := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem pass121 : ∀ t : ZMod 121, test 10 (4*t^11) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check89 : ∀ a : Fin 11, ∀ r : ZMod 89,
    test 8 (coord r 10 a) → test 8 (coord r 80 a) → a = 0 ∨ a = 7 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check89zero : ∀ a : Fin 11, ∀ v : ZMod 89, v ≠ 0 →
    test 8 (axis v 10 a) → test 8 (axis v 80 a) → a = 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check419 : ∀ r : ZMod 419,
    test 38 (coord r 21 7) → test 38 (coord r 399 7) → False := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check419zero : ∀ v : ZMod 419, v ≠ 0 →
    test 38 (axis v 21 7) → test 38 (axis v 399 7) → False := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check121 : ∀ r : ZMod 121,
    test 10 (coord r 37 0) → test 10 (coord r 85 0) → False := by decide +kernel

end F511Twist
