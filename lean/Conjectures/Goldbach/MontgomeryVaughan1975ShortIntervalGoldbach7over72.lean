import Conjectures.Goldbach.PintzMontgomeryVaughanBinaryExceptionalSet

theorem Conjectures.Goldbach.MontgomeryVaughan1975ShortIntervalGoldbach7over72 : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (X₀ : ℕ), 4 ≤ X₀ ∧
    ∀ (X : ℕ), X₀ ≤ X →
      ∃ (p₁ p₂ : ℕ),
        Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
        X < p₁ + p₂ ∧
        ((p₁ + p₂ : ℕ) : ℝ) ≤ (X : ℝ) + ((X : ℝ) ^ (((7 : ℝ) / 72) + ε))) := by
  intro ε hε
  have hshort := Conjectures.Goldbach.PintzMontgomeryVaughanBinaryExceptionalSet.2 ε hε
  obtain ⟨X₀r, _hX₀r4, hmain⟩ := hshort
  let X₀n : ℕ := max 4 (Nat.ceil X₀r)
  refine ⟨X₀n, le_max_left 4 (Nat.ceil X₀r), ?_⟩
  intro X hXn
  have hceil : X₀r ≤ (Nat.ceil X₀r : ℝ) := Nat.le_ceil X₀r
  have hceilX : Nat.ceil X₀r ≤ X :=
    le_trans (le_max_right 4 (Nat.ceil X₀r)) hXn
  have hXr : X₀r ≤ (X : ℝ) :=
    hceil.trans (by exact_mod_cast hceilX)
  have hres := hmain (X : ℝ) hXr
  obtain ⟨p₁, _hp₁mem, p₂, _hp₂mem, hp₁, hp₂, hlo, hhi⟩ := hres
  refine ⟨p₁, p₂, hp₁, hp₂, ?_, hhi⟩
  exact Nat.cast_lt.mp hlo
