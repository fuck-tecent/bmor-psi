import Mathlib

theorem Conjectures.Goldbach.AlgfGringLemoineBipartiteModFourInvariant : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (u₃ u₅ v₃ v₅ : H),
    let h : ℕ → H := fun q => v₃ + (((q - 3) / 2 : ℕ) : ℤ) • (v₅ - v₃)
    let f : ℕ → H := fun p =>
      if p % 4 = 3 then u₃ + (((p - 3) / 4 : ℕ) : ℤ) • (v₅ - v₃)
      else u₅ + (((p - 5) / 4 : ℕ) : ℤ) • (v₅ - v₃)
    ∀ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      Odd p₁ → Odd q₁ → Odd p₂ → Odd q₂ →
      p₁ + 2 * q₁ = p₂ + 2 * q₂ →
      p₁ % 4 = p₂ % 4 ∧ f p₁ + h q₁ = f p₂ + h q₂) := by
  intro H inst u₃ u₅ v₃ v₅ h f p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ op₁ oq₁ op₂ oq₂ heq
  have a := hp₁.two_le
  have b := hq₁.two_le
  have c := hp₂.two_le
  have d := hq₂.two_le
  obtain ⟨i, hi⟩ := op₁
  obtain ⟨j, hj⟩ := oq₁
  obtain ⟨k, hk⟩ := op₂
  obtain ⟨l, hl⟩ := oq₂
  have hm : p₁ % 4 = p₂ % 4 := by omega
  refine ⟨hm, ?_⟩
  dsimp only [f, h]
  rw [hm]
  split <;> rw [add_add_add_comm, add_add_add_comm _ _ v₃, ← add_smul, ← add_smul]
  all_goals
    congr 2
    omega
