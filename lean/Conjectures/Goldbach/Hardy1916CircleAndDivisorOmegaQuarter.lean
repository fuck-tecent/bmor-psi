import Mathlib
import Conjectures.Goldbach.Hardy1916CircleAndDivisorOmegaQuarter.CircleOmega
import Conjectures.Goldbach.Hardy1916CircleAndDivisorOmegaQuarter.DivisorOmega

theorem Conjectures.Goldbach.Hardy1916CircleAndDivisorOmegaQuarter : (letI := Classical.propDecidable;
∃ γ c : ℝ, 0 < c ∧
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ X : ℕ, 2 ≤ X →
    (∃ N1 : ℕ, X ≤ N1 ∧
      c * (N1 : ℝ) ^ ((1 : ℝ) / 4) ≤
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N1 : ℤ)} : ℝ) -
          Real.pi * (N1 : ℝ)|) ∧
    (∃ N2 : ℕ, X ≤ N2 ∧
      c * (N2 : ℝ) ^ ((1 : ℝ) / 4) ≤
        |(Finset.sum (Finset.Icc 1 N2) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N2 : ℝ) * Real.log (N2 : ℝ) + (2 * γ - 1) * (N2 : ℝ))|)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := Hardy1916Circle.circleOmega
  obtain ⟨c₂, hc₂, h₂⟩ :=
    Hardy1916Divisor.divisorOmega_of_integral Hardy1916Divisor.saw_integral_lower
  refine ⟨Real.eulerMascheroniConstant, min c₁ c₂, lt_min hc₁ hc₂,
    Hardy1916Divisor.harmonic_limit, fun X _ => ?_⟩
  obtain ⟨N₁, hN₁, herror₁⟩ := h₁ X
  obtain ⟨N₂, hN₂, herror₂⟩ := h₂ X
  refine ⟨⟨N₁, hN₁, ?_⟩, ⟨N₂, hN₂, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans herror₁
  · simpa only [Hardy1916Divisor.divisorError, Hardy1916Divisor.divisorMain] using
      (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans herror₂
