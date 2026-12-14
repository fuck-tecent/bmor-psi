import Mathlib
import Conjectures.Goldbach.PerelliPintz1993ExceptionalSet7over36

theorem Conjectures.Goldbach.SynthPerelliPintz1993AlmostAllShortIntervalGoldbach1over3 : (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (X H : ℕ), 16 ≤ X → ((X : ℝ) ^ ((1 : ℝ) / 3 + ε)) ≤ (H : ℝ) → H ≤ X →
      (((Finset.Ioc X (X + H)).filter (fun k : ℕ =>
          2 ∣ k ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)).card : ℝ) ≤
        C * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  intro A ε hA hε
  obtain ⟨C, hC, hmain⟩ := Conjectures.Goldbach.PerelliPintz1993ExceptionalSet7over36 A ε hA hε
  refine ⟨C, hC, ?_⟩
  intro X H hX hlen hHX
  have hX4 : 4 ≤ X := by omega
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hexp : ((7 : ℝ) / 36 + ε) ≤ ((1 : ℝ) / 3 + ε) := by linarith
  have hmono : (X : ℝ) ^ ((7 : ℝ) / 36 + ε) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 hexp
  exact hmain X H hX4 (hmono.trans hlen) hHX
