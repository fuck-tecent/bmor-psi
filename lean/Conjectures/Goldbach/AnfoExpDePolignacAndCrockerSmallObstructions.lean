import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

theorem Conjectures.Goldbach.AnfoExpDePolignacAndCrockerSmallObstructions : (by
  classical
  exact
    (¬ ∃ p a : ℕ, p.Prime ∧ p + 2 ^ a = 127) ∧
    (¬ ∃ p a : ℕ, p.Prime ∧ p + 2 ^ a = 149) ∧
    (¬ ∃ p a : ℕ, p.Prime ∧ p + 2 ^ a = 509)) := by
  have bound (a : ℕ) (h : 2 ^ a ≤ 509) : a ≤ 8 := by
    by_contra! hh
    have hle : (2 : ℕ)^9 ≤ 2^a := Nat.pow_le_pow_right (by decide) hh
    omega
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rintro ⟨p, a, hp, ha⟩
    have h8 := bound a (by omega)
    have eq := Nat.eq_sub_of_add_eq ha
    subst p
    interval_cases a <;> norm_num at hp
