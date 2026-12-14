import Mathlib

theorem Conjectures.Goldbach.AgfGringThreePartitionsObstructionSixtyeight : (by
  classical
  exact ¬ ∃ p₁ q₁ p₂ q₂ p₃ q₃ : ℕ,
    p₁.Prime ∧ q₁.Prime ∧ p₂.Prime ∧ q₂.Prime ∧ p₃.Prime ∧ q₃.Prime ∧
    3 ≤ p₁ ∧ p₁ ≤ q₁ ∧ 3 ≤ p₂ ∧ p₂ ≤ q₂ ∧ 3 ≤ p₃ ∧ p₃ ≤ q₃ ∧
    p₁ < p₂ ∧ p₂ < p₃ ∧
    p₁ + q₁ = 68 ∧ p₂ + q₂ = 68 ∧ p₃ + q₃ = 68) := by
  rintro ⟨p₁, q₁, p₂, q₂, p₃, q₃, hp1, hq1, hp2, hq2, hp3, hq3, h31, hle1, h32, hle2, h33, hle3,
    hlt12, hlt23, hs1, hs2, hs3⟩
  have key : ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → p + q = 68 → p = 7 ∨ p = 31 := by
    intro p q hp hq h3 hle hs
    have hq' : q = 68 - p := by omega
    subst hq'
    have hp34 : p ≤ 34 := by omega
    interval_cases p <;> first
      | (left; rfl)
      | (right; rfl)
      | (exfalso; norm_num at hp; done)
      | (exfalso; norm_num at hq; done)
  rcases key _ _ hp1 hq1 h31 hle1 hs1 with h | h <;>
  rcases key _ _ hp2 hq2 h32 hle2 hs2 with h' | h' <;>
  rcases key _ _ hp3 hq3 h33 hle3 hs3 with h'' | h'' <;> omega
