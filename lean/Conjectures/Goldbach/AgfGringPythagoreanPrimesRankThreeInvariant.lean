import Mathlib

theorem Conjectures.Goldbach.AgfGringPythagoreanPrimesRankThreeInvariant : (by
  classical
  exact (∀ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime → q₁.Prime → p₂.Prime → q₂.Prime →
      p₁ % 4 = 1 → q₁ % 4 = 1 → p₂ % 4 = 1 → q₂ % 4 = 1 →
      p₁ + q₁ = p₂ + q₂ →
      (if p₁ % 3 = 1 then (1 : ℤ) else 0) + (if q₁ % 3 = 1 then 1 else 0) =
        (if p₂ % 3 = 1 then 1 else 0) + (if q₂ % 3 = 1 then 1 else 0)) ∧
    (∃ p₁ q₁ p₂ q₂ : ℕ,
      p₁.Prime ∧ q₁.Prime ∧ p₂.Prime ∧ q₂.Prime ∧
      p₁ % 4 = 3 ∧ q₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧ q₂ % 4 = 3 ∧
      p₁ + q₁ = p₂ + q₂ ∧
      (if p₁ % 3 = 1 then (1 : ℤ) else 0) + (if q₁ % 3 = 1 then 1 else 0) ≠
        (if p₂ % 3 = 1 then 1 else 0) + (if q₂ % 3 = 1 then 1 else 0))) := by
  constructor
  · have h (p : ℕ) (hp : p.Prime) (hr : p % 4 = 1) : p % 3 ≠ 0 := by
      intro he
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero he)
      omega
    intro a b c d pa pb pc pd ha hb hc hd he
    have ra := h a pa ha
    have rb := h b pb hb
    have rc := h c pc hc
    have rd := h d pd hd
    split_ifs <;> omega
  · exact ⟨3,19,11,11,by decide⟩
