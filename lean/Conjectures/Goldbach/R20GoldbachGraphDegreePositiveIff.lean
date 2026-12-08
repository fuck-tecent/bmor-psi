import Mathlib

theorem Conjectures.Goldbach.R20GoldbachGraphDegreePositiveIff : (by
    classical
    exact ∀ (v : ℕ) (_ : 6 ≤ v) (_ : Even v),
      (∃ b : ℕ, Even b ∧ b ≤ v ∧
        Odd ((v + b) / 2) ∧ ((v + b) / 2).Prime ∧
        Odd (Nat.dist v b / 2) ∧ (Nat.dist v b / 2).Prime) ↔
      (∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p + q = v)) := by
  intro v _ hv
  simp only [Nat.dist]
  constructor
  · rintro ⟨b, hb, hbv, ho1, hp1, ho2, hp2⟩
    obtain ⟨k, hk⟩ := hv
    obtain ⟨m, hm⟩ := hb
    refine ⟨(v + b) / 2, (v - b + (b - v)) / 2, hp1, ho1, hp2, ho2, ?_⟩
    omega
  · rintro ⟨p, q, hp, hpo, hq, hqo, hpq⟩
    rcases le_total p q with h | h
    · have hb : Even (q - p) := Nat.Odd.sub_odd hqo hpo
      have e1 : (v + (q - p)) / 2 = q := by omega
      have e2 : (v - (q - p) + (q - p - v)) / 2 = p := by omega
      refine ⟨q - p, hb, by omega, ?_, ?_, ?_, ?_⟩
      · rw [e1]; exact hqo
      · rw [e1]; exact hq
      · rw [e2]; exact hpo
      · rw [e2]; exact hp
    · have hb : Even (p - q) := Nat.Odd.sub_odd hpo hqo
      have e1 : (v + (p - q)) / 2 = p := by omega
      have e2 : (v - (p - q) + (p - q - v)) / 2 = q := by omega
      refine ⟨p - q, hb, by omega, ?_, ?_, ?_, ?_⟩
      · rw [e1]; exact hpo
      · rw [e1]; exact hp
      · rw [e2]; exact hqo
      · rw [e2]; exact hq
