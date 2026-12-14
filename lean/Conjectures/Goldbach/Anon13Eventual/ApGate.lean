import Conjectures.Goldbach.Anon13Eventual.ApGateDefs
import Conjectures.Goldbach.Anon13Eventual.ApElim
import Conjectures.Goldbach.Anon13Eventual.ApBlockC
import Conjectures.Goldbach.Anon13Eventual.ApPassC

namespace AP.Q

theorem sat_testC (e : Env) (pos : Bool) (i j m M : ℕ) (h : i+m+m ≤ j) :
    Sat e (testC pos (i,j,m,M)) ↔ Test pos (readV e i m) (readV e (i+m) m) M := by
  cases pos
  · simp [testC, Test, sat_notC, sat_passC, arr_vars]
  · have h' : i + m ≤ j := by omega
    simp only [testC, Test, ite_true, sat_notC, sat_someV, sat_failsC, arr_vars,
      readV_setV, readV_before _ _ _ _ _ _ h, readV_before _ _ _ _ _ _ h',
      Good, not_exists, not_and, not_not]

private theorem readAt_one (e : Env) (i : ℕ) (f : Fin 1 → ℂ) :
    readAt (setV e i 1 f) i = f 0 := by
  exact congrFun (readV_setV e i 1 f) 0

theorem sat_gateC (e : Env) (pos : Bool) (k m d r M : ℕ) :
    Sat e (gateC pos ((k,m,d,r),M)) ↔
      ∃ (ρ : ℝ) (a w : Fin m → ℂ) (b y : Fin d → ℂ),
        Block r (readV e 0 k) (readV e k k) ρ a w b y ∧ Test pos a w M := by
  simp (disch := omega) only [gateC, sat_someV, sat_andC, sat_blockC, sat_testC,
    arr_vars, ← ce_re, ce_cv, readV_setV, readV_before, readAt_before, readAt_one]
  constructor
  · rintro ⟨f, h⟩
    exact ⟨(f 0).re, h⟩
  · rintro ⟨ρ, h⟩
    exact ⟨fun _ => (ρ : ℂ), h⟩

theorem sat_choiceC (e : Env) (pos : Bool) (k M r : ℕ) :
    Sat e (choiceC pos (k,M,r)) ↔ GoodAt (@Test pos) M r (readV e 0 k) (readV e k k) := by
  simp only [choiceC, sat_anyN, Nat.lt_succ_iff, sat_gateC, GoodAt]

end AP.Q
