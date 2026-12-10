import Main
import Conjectures.Goldbach.ShortIntervalFourFifthsGrh
import Conjectures.Goldbach.BakerHarmanPintz2001ShortIntervalPrimes21over40.ShortWindow

theorem Conjectures.Goldbach.BakerHarmanPintz2001ShortIntervalPrimes21over40 : (letI := Classical.propDecidable;
(∃ (c_bhp x₀ : ℝ), 0 < c_bhp ∧ 3 ≤ x₀ ∧
  ∀ (x : ℝ), x₀ ≤ x →
    c_bhp * (x ^ ((21 : ℝ) / 40)) / Real.log x ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ x - (x ^ ((21 : ℝ) / 40)) ≤ (p : ℝ))).card : ℝ)) ∧
(∃ P₀ : ℕ, 2 ≤ P₀ ∧
  ∀ p : ℕ, P₀ ≤ p → p.Prime →
    ∃ q ∈ Finset.Icc (p + 1) (2 * p),
      q.Prime ∧ (((q - p : ℕ) : ℝ) ≤ ((p : ℝ) ^ ((21 : ℝ) / 40))))) := by
  exact BakerHarmanPintzShortWindow.fromTheta fun _ ht =>
    Conjectures.Goldbach.FourFifths.shortWindowThetaTail riemannHypothesis ht
