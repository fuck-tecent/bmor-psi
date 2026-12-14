import Conjectures.Goldbach.Anon13Eventual.ApGateDefs
import Conjectures.Goldbach.Anon13Eventual.ApBaseC
import Conjectures.Goldbach.Anon13Eventual.ApGate

namespace AP.Q

private theorem first_vector (e : Env) (k : ℕ) (A Z : Fin k → ℂ) :
    readV (setV (setV e 0 k A) k k Z) 0 k = A := by
  rw [readV_before _ k k Z 0 k (by simp), readV_setV]

theorem sat_validC (e : Env) (c v : List ℤ) :
    Sat e (validC (c,v)) ↔ ∃ A Z : Fin c.length → ℂ, Base c v A Z := by
  simp only [validC, sat_someV, sat_baseC, arr_vars, first_vector, readV_setV]

theorem sat_yesC (e : Env) (c v : List ℤ) (M : ℕ) :
    Sat e (classifyC true ((c,v),M)) ↔ Accept c v M := by
  simp only [classifyC, ite_true, sat_someV, sat_andC, sat_baseC, arr_vars, sat_allN,
    sat_choiceC, first_vector, readV_setV]
  rfl

theorem sat_noC (e : Env) (c v : List ℤ) (M : ℕ) :
    Sat e (classifyC false ((c,v),M)) ↔ Reject c v M := by
  simp only [classifyC, Bool.false_eq_true, ite_false, sat_someV, sat_andC, sat_baseC,
    arr_vars, sat_anyN, sat_choiceC, first_vector, readV_setV]
  rfl

end AP.Q
