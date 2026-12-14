import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.PintzMontgomeryVaughanBinaryExceptionalSet

theorem Conjectures.Goldbach.ChenPan1980ExceptionalSet099 : (letI := Classical.propDecidable;
∃ (C : ℝ), 0 < C ∧
  ∀ (X : ℕ), 4 ≤ X →
    (((Finset.Ioc 2 X).filter (fun k : ℕ =>
        2 ∣ k ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)).card : ℝ) ≤
      C * ((X : ℝ) ^ ((99 : ℝ) / 100))) := by
  classical
  obtain ⟨C, hC, hMV⟩ := Conjectures.Goldbach.PintzMontgomeryVaughanBinaryExceptionalSet.1
  refine ⟨C, hC, fun X hX => ?_⟩
  by_cases hX6 : 6 ≤ X
  · have h1 := hMV (X : ℝ) (by exact_mod_cast hX6)
    have hpow : (X : ℝ) ^ ((18 : ℝ) / 25) ≤ (X : ℝ) ^ ((99 : ℝ) / 100) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
      norm_num
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_left hpow hC.le))
    norm_cast
    apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Nat.floor_natCast] at hk ⊢
    rcases hk with ⟨⟨hk2, hkX⟩, h2k, hno⟩
    have hk4 : k ≠ 4 := by
      intro h4
      subst h4
      exact hno ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
    refine ⟨⟨by omega, hkX⟩, by omega, ?_⟩
    rintro ⟨p₁, _, p₂, _, hp₁, hp₂, hsum⟩
    exact hno ⟨p₁, p₂, hp₁, hp₂, hsum⟩
  · refine le_trans ?_ (by positivity : (0 : ℝ) ≤ C * ((X : ℝ) ^ ((99 : ℝ) / 100)))
    rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp]
    norm_cast
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
    rcases hk with ⟨⟨hk2, hkX⟩, h2k, hno⟩
    have hk4 : k = 4 := by omega
    subst hk4
    exact hno ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
