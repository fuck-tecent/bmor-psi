import Mathlib.Data.ZMod.Basic

/- Adapted for exponent 13 from Anon16Fermat5p11, Part 015. -/
namespace F513Twist

variable {q : ℕ}

abbrev test (n : ℕ) (t : ZMod q) : Prop := t = 0 ∨ t^n = 4^n

def coord (r p : ZMod q) (a : Fin 13) : ZMod q :=
  (r^2 + 5^24 + 2*(2*p-1)*5^23) * p^a.val

def axis (v p : ZMod q) (a : Fin 13) : ZMod q :=
  2*v * p^a.val



set_option maxHeartbeats 3500000 in
theorem pass79 : ∀ t : ZMod 79, test 6 (4*t^13) := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem check79 : ∀ a : Fin 13, ∀ r : ZMod 79,
    test 6 (coord r 30 a) → test 6 (coord r 50 a) → a=0 ∨ a=2 ∨ a=4 ∨ a=9 ∨ a=11 := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem check79zero : ∀ a : Fin 13, ∀ v : ZMod 79, v ≠ 0 →
    test 6 (axis v 30 a) → test 6 (axis v 50 a) → a=0 := by decide +kernel


set_option maxHeartbeats 3500000 in
theorem pass131 : ∀ t : ZMod 131, test 10 (4*t^13) := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem check131 : ∀ a : Fin 13, (a=2 ∨ a=4 ∨ a=9 ∨ a=11) → ∀ r : ZMod 131,
    test 10 (coord r 12 a) → test 10 (coord r 120 a) → a=4 := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem check131zero : ∀ a : Fin 13, (a=2 ∨ a=4 ∨ a=9 ∨ a=11) → ∀ v : ZMod 131, v ≠ 0 →
    test 10 (axis v 12 a) → test 10 (axis v 120 a) → False := by decide +kernel


set_option maxHeartbeats 3500000 in
theorem pass859 : ∀ t : ZMod 859, test 66 (4*t^13) := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem check859 : ∀ a : Fin 13, a=4 → ∀ r : ZMod 859,
    test 66 (coord r 277 a) → test 66 (coord r 583 a) → False := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem check859zero : ∀ a : Fin 13, a=4 → ∀ v : ZMod 859, v ≠ 0 →
    test 66 (axis v 277 a) → test 66 (axis v 583 a) → False := by decide +kernel

end F513Twist
