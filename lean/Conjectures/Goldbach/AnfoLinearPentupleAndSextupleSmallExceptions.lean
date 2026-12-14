import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfoLinearPentupleAndSextupleSmallExceptions : (by
  classical
  exact
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p + 5 * q = 24) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 6 * q = 13)) := by
  constructor
  · rintro ⟨p, q, hp, hq, h₁, h₂, h₃⟩
    have nh : q ≠ 4 := by
      intro h
      subst q
      exact (by decide : ¬ Nat.Prime 4) hq
    have hn : p = 9 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 9) hp
  · rintro ⟨p, q, hp, hq, h⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    omega
