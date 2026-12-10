import Conjectures.Goldbach.KcRadicalPowersExistence.Representation

theorem Conjectures.Goldbach.KcRadicalPowersExistence : (by
  classical
  exact
    let mult8 : ℕ → Prop := fun a => ∃ ps : Finset ℕ, ps.card = 8 ∧ (∀ r ∈ ps, Nat.Prime r) ∧ a = ps.prod id
    ∃ C : ℝ, 0 < C ∧
      (∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∃ p q a : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ mult8 a ∧
        (a : ℝ) ≤ (Real.log ((2 : ℝ) ^ j)) ^ C ∧ p + a * q = (2 : ℕ) ^ j) ∧
      (∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∃ p q a : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ mult8 a ∧
        (a : ℝ) ≤ (Real.log ((10 : ℝ) ^ j)) ^ C ∧ p + a * q = (10 : ℕ) ^ j)) := by
  classical
  obtain ⟨T,h₂,h₁₀⟩ := GoldbachEight.powers
  refine ⟨6300000001,by norm_num,⟨T,?_⟩,⟨T,?_⟩⟩
  · intro j hj
    have h := h₂ j (hj.trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<2))))
    simpa [GoldbachEight.EightRep] using h
  · intro j hj
    have h := h₁₀ j (hj.trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<10))))
    simpa [GoldbachEight.EightRep] using h
