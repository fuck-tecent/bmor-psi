import Mathlib

theorem Conjectures.Cuts.Refute5245ea0dbb4dd03afe366f39 : ¬ (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (f h : ℕ → H),
    (∀ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      Odd p₁ → Odd q₁ → Odd p₂ → Odd q₂ →
      p₁ + 3 * q₁ = p₂ + 3 * q₂ →
      f p₁ + h q₁ = f p₂ + h q₂) →
    ∃ s : H, 3 • s = h 5 - h 3 ∧
      (∀ q : ℕ, q.Prime → Odd q → h q = h 3 + ((q - 3) / 2) • (h 5 - h 3)) ∧
      (∀ p : ℕ, p.Prime → Odd p → p % 3 = 1 → f p = f 7 + ((p - 7) / 2) • s) ∧
      (∀ p : ℕ, p.Prime → Odd p → p % 3 = 2 → f p = f 5 + ((p - 5) / 2) • s)) := by
  intro claim
  obtain ⟨s, hs, _⟩ := claim ℤ (fun p => ↑(p / 6)) (fun q => ↑(q / 2)) (by
    intro p₁ q₁ p₂ q₂ _ _ _ _ _ h₁ _ h₂ he
    obtain ⟨u, hu⟩ := h₁
    obtain ⟨v, hv⟩ := h₂
    omega)
  norm_num [nsmul_eq_mul] at hs
  omega
