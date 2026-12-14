import Mathlib

theorem Conjectures.Goldbach.AgfHighdegShanksSevenDescartesTpClosure : (by
  classical
  exact
    let tr7 : ℤ → ℤ → ℤ → ℤ := fun a b c => 3 * a - b + 5 * c
    let s27 : ℤ → ℤ → ℤ → ℤ := fun a b c => 3 * a ^ 2 - 2 * a * b + 10 * a * c - 2 * b ^ 2 - b * c + 6 * c ^ 2
    let nm7 : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c + 6 * a * c ^ 2 + b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3
    (nm7 0 1 0 = 1 ∧ nm7 1 1 0 = -1 ∧ nm7 2 0 0 = 8) ∧
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
      0 < tr7 a₁ b₁ c₁ → 0 < tr7 a₂ b₂ c₂ →
      0 < tr7 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂)) ∧
    (∀ a b c : ℤ, Odd (nm7 a b c) ↔ ¬ (Even a ∧ Even b ∧ Even c))) := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩
  · intros
    omega
  · intro a b c
    rw [Int.odd_iff, Int.even_iff, Int.even_iff, Int.even_iff]
    have splitTwo (n : ℤ) : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
    obtain ⟨x, ha'⟩ : ∃ x : ℤ, a = 2 * x ∨ a = 2 * x + 1 := ⟨_, splitTwo a⟩
    obtain ⟨y, hb⟩ : ∃ y : ℤ, b = 2 * y ∨ b = 2 * y + 1 := ⟨_, splitTwo b⟩
    obtain ⟨z, hc⟩ : ∃ z : ℤ, c = 2 * z ∨ c = 2 * z + 1 := ⟨_, splitTwo c⟩
    rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl <;> ring_nf <;> omega
