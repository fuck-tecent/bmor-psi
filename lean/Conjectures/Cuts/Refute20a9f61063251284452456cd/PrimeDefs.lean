import Conjectures.Cuts.Refute20a9f61063251284452456cd.Euler

noncomputable section
namespace Shift20

def S (Z h : ℝ) : ℝ :=
  ∑ p ∈ Dir.primes ⌊Z⌋₊, Real.cos (h * Real.log p) / p

def PrimeControl : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
    |S Z 0 - Real.log (Real.log Z)| ≤ C ∧
    (∀ h : ℝ, |h| * Real.log Z ≤ 1 → Real.log (Real.log Z) - C ≤ S Z h) ∧
    (∀ h : ℝ, 0 < |h| → |h| ≤ 14 → S Z h ≤ Real.log (1 + 1 / |h|) + C)

end Shift20
