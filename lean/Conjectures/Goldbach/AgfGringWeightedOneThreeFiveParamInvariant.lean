import Mathlib

theorem Conjectures.Goldbach.AgfGringWeightedOneThreeFiveParamInvariant : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (c₀ c₁ c₂ d₀ s : H),
    let h : ℕ → H := fun q => d₀ + (3 * ((q - 3) / 2)) • s
    let f : ℕ → H := fun p =>
      (if p = 3 then c₀ else if p % 3 = 1 then c₁ else c₂) + ((p - 3) / 2) • s
    ∀ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      Odd p₁ → Odd q₁ → Odd p₂ → Odd q₂ →
      p₁ + 3 * q₁ = p₂ + 3 * q₂ →
      f p₁ + h q₁ = f p₂ + h q₂) := by
  intro H _ c₀ c₁ c₂ d₀ s h f p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ op₁ oq₁ op₂ oq₂ hsum
  have hmod : p₁ % 3 = p₂ % 3 := by omega
  have he3 : p₁ = 3 ↔ p₂ = 3 := by
    have h1 := Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp₁
    have h2 := Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp₂
    omega
  have hn : (p₁-3)/2 + 3*((q₁-3)/2) = (p₂-3)/2 + 3*((q₂-3)/2) := by
    have h1 := hp₁.two_le
    have h2 := hp₂.two_le
    have h3 := hq₁.two_le
    have h4 := hq₂.two_le
    obtain ⟨_,h5⟩ := op₁
    obtain ⟨_,h6⟩ := oq₁
    obtain ⟨_,h7⟩ := op₂
    obtain ⟨_,h8⟩ := oq₂
    omega
  unfold f h
  conv_lhs => rw [add_add_add_comm, ← add_smul, hn]
  conv_rhs => rw [add_add_add_comm, ← add_smul]
  simp only [he3, hmod]
