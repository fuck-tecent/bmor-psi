import Mathlib

theorem Conjectures.Goldbach.AgfGringWeightedTwoThreeModTwelveInvariant : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (u₁ u₂ v₁ v₃ s : H),
    let f : ℕ → H := fun p =>
      (if p % 3 = 1 then u₁ else u₂) + (2 * ((p - 5) / 2)) • s
    let h : ℕ → H := fun q =>
      (if q % 4 = 1 then v₁ else v₃) + (3 * ((q - 5) / 2)) • s
    ∀ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      3 < p₁ → 3 < q₁ → 3 < p₂ → 3 < q₂ →
      2 * p₁ + 3 * q₁ = 2 * p₂ + 3 * q₂ →
      f p₁ + h q₁ = f p₂ + h q₂) := by
  intro H _ u₁ u₂ v₁ v₃ s f h a b c d pa pb pc pd ha hb hc hd he
  obtain ⟨i,hi⟩ := pa.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := pb.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := pc.odd_of_ne_two (by omega)
  obtain ⟨l,hl⟩ := pd.odd_of_ne_two (by omega)
  have h3 : a % 3 = c % 3 := by omega
  have h4 : b % 4 = d % 4 := by omega
  have hs : 2*((a-5)/2) + 3*((b-5)/2) = 2*((c-5)/2) + 3*((d-5)/2) := by omega
  unfold f h
  rw [h3,h4,add_add_add_comm,← add_smul,hs,add_smul]
  abel
