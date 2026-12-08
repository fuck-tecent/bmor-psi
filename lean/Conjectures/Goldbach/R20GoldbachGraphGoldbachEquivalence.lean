import Mathlib

theorem Conjectures.Goldbach.R20GoldbachGraphGoldbachEquivalence : (by
    classical
    exact (∀ (N : ℕ), 6 ≤ N → Even N →
        ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p + q = N) ↔
      (∀ (v : ℕ), 6 ≤ v → Even v →
        ∃ b : ℕ, Even b ∧ b ≤ v ∧
          Odd ((v + b) / 2) ∧ ((v + b) / 2).Prime ∧
          Odd (Nat.dist v b / 2) ∧ (Nat.dist v b / 2).Prime)) := by
  classical
  constructor
  · intro hG v hv hev
    rcases hG v hv hev with ⟨p, q, hp, hop, hq, hoq, hpq⟩
    have hcases : ∃ p' q' : ℕ, p'.Prime ∧ Odd p' ∧ q'.Prime ∧ Odd q' ∧ p' + q' = v ∧ q' ≤ p' := by
      by_cases hle : q ≤ p
      · exact ⟨p, q, hp, hop, hq, hoq, hpq, hle⟩
      · exact ⟨q, p, hq, hoq, hp, hop, by omega, by omega⟩
    rcases hcases with ⟨p', q', hp', hop', hq', hoq', hpq', hle⟩
    refine ⟨p' - q', ?_, by omega, ?_, ?_, ?_, ?_⟩
    · rcases hop' with ⟨kp, hkp⟩
      rcases hoq' with ⟨kq, hkq⟩
      exact ⟨kp - kq, by omega⟩
    · have h1 : (v + (p' - q')) / 2 = p' := by omega
      rwa [h1]
    · have h1 : (v + (p' - q')) / 2 = p' := by omega
      rwa [h1]
    · have h2 : Nat.dist v (p' - q') / 2 = q' := by
        rw [Nat.dist_eq_sub_of_le_right (by omega)]
        omega
      rwa [h2]
    · have h2 : Nat.dist v (p' - q') / 2 = q' := by
        rw [Nat.dist_eq_sub_of_le_right (by omega)]
        omega
      rwa [h2]
  · intro hGraph N hN hev
    rcases hGraph N hN hev with ⟨b, hbe, hbv, ho1, hp1, ho2, hp2⟩
    refine ⟨(N + b) / 2, Nat.dist N b / 2, hp1, ho1, hp2, ho2, ?_⟩
    rw [Nat.dist_eq_sub_of_le_right hbv]
    rcases hev with ⟨kN, hkN⟩
    rcases hbe with ⟨kb, hkb⟩
    omega
