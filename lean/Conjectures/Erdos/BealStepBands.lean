import Mathlib

theorem Conjectures.Erdos.BealStepBands : ((∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → (3*(a*b*c) < 5*(b*c+a*c+a*b) ↔ (a=3 ∧ (b=3 ∨ (b=4 ∧ c≤59) ∨ (b=5 ∧ c≤14) ∨ (b=6 ∧ c≤9) ∨ (b=7 ∧ c≤8))) ∨ (a=4 ∧ ((b=4 ∧ c≤9) ∨ (b=5 ∧ c≤6)))))) := by
  intro a b c ha hab hbc
  constructor
  · intro hlt
    have ha4 : a ≤ 4 := by
      by_contra hgt
      have h5 : 5 ≤ a := by omega
      have h1 : a * c ≤ b * c := Nat.mul_le_mul_right c hab
      have h2 : a * b ≤ b * c := Nat.mul_le_mul hab hbc
      have h3 : 5 * (b * c) ≤ a * (b * c) := Nat.mul_le_mul_right (b * c) h5
      have h4 : a * b * c = a * (b * c) := Nat.mul_assoc a b c
      omega
    have hcase : a = 3 ∨ a = 4 := by omega
    rcases hcase with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have hb7 : b ≤ 7 := by
        by_contra hgt
        have h8 : 8 ≤ b := by omega
        have h1 : 8 * c ≤ b * c := Nat.mul_le_mul_right c h8
        have h2 : b ≤ c := hbc
        nlinarith
      have hbcases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
      rcases hbcases with rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; exact ⟨rfl, by omega⟩
      · right; right; left; exact ⟨rfl, by omega⟩
      · right; right; right; left; exact ⟨rfl, by omega⟩
      · right; right; right; right; exact ⟨rfl, by omega⟩
    · right; refine ⟨rfl, ?_⟩
      have hb5 : b ≤ 5 := by
        by_contra hgt
        have h6 : 6 ≤ b := by omega
        have h1 : 6 * c ≤ b * c := Nat.mul_le_mul_right c h6
        have h2 : b ≤ c := hbc
        nlinarith
      have hbcases : b = 4 ∨ b = 5 := by omega
      rcases hbcases with rfl | rfl
      · left; exact ⟨rfl, by omega⟩
      · right; exact ⟨rfl, by omega⟩
  · intro h
    rcases h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · rcases hb with rfl | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> nlinarith
    · rcases hb with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> nlinarith
