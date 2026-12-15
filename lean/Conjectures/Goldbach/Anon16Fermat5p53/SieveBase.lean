import Mathlib.Data.ZMod.Basic

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
namespace F553Twist
variable {q : ℕ}

abbrev test (n : ℕ) (t : ZMod q) : Prop := t = 0 ∨ t^n = 4^n

def coord (r p : ZMod q) (a : Fin 53) : ZMod q :=
  (r^2 + 5^104 + 2*(2*p-1)*5^103) * p^a.val

def axis (v p : ZMod q) (a : Fin 53) : ZMod q :=
  2*v * p^a.val

def Admissible (a : Fin 53) (n : ℕ) (p r : ZMod q) : Prop :=
  (∃ v : ZMod q, v ≠ 0 ∧ test n (axis v p a) ∧ test n (axis v r a)) ∨
  ∃ x : ZMod q, test n (coord x p a) ∧ test n (coord x r a)

end F553Twist
