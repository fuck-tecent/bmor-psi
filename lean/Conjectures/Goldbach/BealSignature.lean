import Mathlib

theorem Conjectures.Goldbach.BealSignature : (by
  classical
  exact
    ∀ a b c : ℕ, a ≤ b → b ≤ c → 2 ≤ a → 2 ≤ b → 2 ≤ c → b*c + a*c + a*b < a*b*c → (2 ≤ a ∧ 3 ≤ b ∧ 7 ≤ c) ∨ (2 ≤ a ∧ 4 ≤ b ∧ 5 ≤ c) ∨ (2 ≤ a ∧ 5 ≤ b ∧ 5 ≤ c) ∨ (3 ≤ a ∧ 3 ≤ b ∧ 4 ≤ c) ∨ (3 ≤ a ∧ 4 ≤ b ∧ 4 ≤ c) ∨ (4 ≤ a ∧ 4 ≤ b ∧ 4 ≤ c)) := by
  classical
  intro a b c hab hbc ha hb hc h
  by_cases h4a : 4 ≤ a
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h4a, le_trans h4a hab, le_trans (le_trans h4a hab) hbc⟩))))
  · have ha3 : a ≤ 3 := by omega
    interval_cases a
    · by_cases hb4 : 4 ≤ b
      · have hc5 : 5 ≤ c := by
          by_contra hc5
          have hc4 : c ≤ 4 := by omega
          have hb4' : b ≤ 4 := le_trans hbc hc4
          have hbe : b = 4 := by omega
          have hce : c = 4 := by omega
          subst hbe
          subst hce
          omega
        exact Or.inr (Or.inl ⟨by omega, hb4, hc5⟩)
      · have hb3 : b ≤ 3 := by omega
        interval_cases b
        · exfalso
          omega
        · have hc7 : 7 ≤ c := by
            have h6 : 6 < c := by omega
            omega
          exact Or.inl ⟨by omega, by omega, hc7⟩
    · have hc4 : 4 ≤ c := by
        by_contra hc4
        have hc3 : c ≤ 3 := by omega
        have hb3' : b ≤ 3 := le_trans hbc hc3
        have hbe : b = 3 := by omega
        have hce : c = 3 := by omega
        subst hbe
        subst hce
        omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hc4⟩)))
