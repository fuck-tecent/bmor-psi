import Mathlib

theorem Conjectures.Goldbach.AnfoWindowCentralThirdFortyfourAndQuarterMisses : (by
  classical
  exact
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 22 ∧ p + q = 44 ∧ 3 * (22 - p) < 22) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 58 ∧ p + q = 116 ∧ 4 * (58 - p) < 58)) := by
  constructor
  · rintro ⟨p,q,hp,hq,h,e,w⟩
    have lo : 15 ≤ p := by omega
    have eq : q = 44 - p := by omega
    subst q
    interval_cases p <;> exact absurd (And.intro hp hq) (by decide)
  · rintro ⟨p,q,hp,hq,h,e,w⟩
    have lo : 44 ≤ p := by omega
    have eq : q = 116 - p := by omega
    subst q
    interval_cases p <;> exact absurd (And.intro hp hq) (by decide)
