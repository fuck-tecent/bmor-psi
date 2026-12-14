import Mathlib.Data.Nat.Prime.Basic


theorem Conjectures.Goldbach.AnfoWaringHuaFiveSquaresModTwentyfourLock : (by
  classical
  exact
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ^ 2 % 24 = 1) ∧
    (¬ ∃ p₁ p₂ p₃ p₄ p₅ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₅.Prime ∧
      p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = 53)) := by
  have main : ∀ p : ℕ, p.Prime → 5 ≤ p → p ^ 2 % 24 = 1 := by
    intro p hp h
    have a : ¬ 2 ∣ p := fun hd => by
      rcases (Nat.dvd_prime hp).mp hd with e|e <;> omega
    have b : ¬ 3 ∣ p := fun hd => by
      rcases (Nat.dvd_prime hp).mp hd with e|e <;> omega
    have t : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val ^ 2 % 24 = 1 := by decide
    rw [Nat.pow_mod]
    apply t ⟨p % 24,by omega⟩
    · change ¬ 2 ∣ p % 24
      omega
    · change ¬ 3 ∣ p % 24
      omega
  refine ⟨main, ?_⟩
  rintro ⟨a,b,c,d,e,ha,hb,hc,hd,he,h⟩
  have test : ∀ n : ℕ, n.Prime → n ^ 2 = 4 ∨ n ^ 2 = 9 ∨ n ^ 2 = 25 ∨ 49 ≤ n ^ 2 := by
    intro n hn
    by_cases t : 7 ≤ n
    · exact .inr (.inr (.inr (Nat.pow_le_pow_left t 2)))
    have f : ∀ i : Fin 7, i.val.Prime → i.val ^ 2 = 4 ∨ i.val ^ 2 = 9 ∨ i.val ^ 2 = 25 := by decide
    have u : n ^ 2 = 4 ∨ n ^ 2 = 9 ∨ n ^ 2 = 25 := f ⟨n,by omega⟩ hn
    omega
  have xa := test a ha
  have xb := test b hb
  have xc := test c hc
  have xd := test d hd
  have xe := test e he
  omega
