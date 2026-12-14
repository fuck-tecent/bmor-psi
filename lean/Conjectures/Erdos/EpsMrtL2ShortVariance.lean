import Conjectures.Erdos.EpsMrtL2ShortVariance.FullCore
import Conjectures.Erdos.EpsMrtL2ShortVariance.PairWindow

theorem Conjectures.Erdos.EpsMrtL2ShortVariance : (letI := Classical.propDecidable;
∃ B : ℝ, 0 < B ∧ ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
  f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
  (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
  ∃ t₀ : ℝ, |t₀| ≤ X ∧
    (intervalIntegral (fun x : ℝ =>
      ‖((1 / H : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊) f -
        (((1 / H : ℝ) : ℂ) * intervalIntegral (fun u : ℝ =>
            Complex.exp (((t₀ * Real.log u : ℝ) : ℂ) * Complex.I)) x (x + H) MeasureTheory.volume) *
        (((1 / X : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊) (fun n : ℕ =>
            f n * Complex.exp (((-t₀ * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)))‖ ^ 2)
      X (2 * X) MeasureTheory.volume) ≤
    B * X * ((Real.log (Real.log H) / Real.log H) ^ 2 + 1 / (Real.log X) ^ (1 / 50 : ℝ))) := by
  simpa only [MrtShortVariance.closedMean, MrtShortVariance.phaseMean,
    MrtShortVariance.errorRate, OAI.TwoPointCorrelations.halaszPowerPhase,
    OAI.TwoPointCorrelations.OneBounded, OAI.TwoPointCorrelations.Multiplicative,
    neg_neg, two_mul] using
      MrtShortVariance.variance_of_shortCore
        (MrtShortVariance.shortCore_of_centeredAffine MrtShortVariance.centeredAffineCore)
