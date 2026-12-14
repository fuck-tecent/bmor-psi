import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.TauFourier

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCubic.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
Three-variable sums and correlations for the main box estimate.
See D. R. Heath-Brown, *The divisor function d₃(n) in arithmetic
progressions*, Acta Arith. 47 (1986), §§3–4, pp. 34–45.
We work on the group of units for every positive modulus.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Dwork.Tau

variable {q : ℕ} [NeZero q]

def K (r s t : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ,
    phase (r * (x : ZMod q) + s * (y : ZMod q) + t * ((x * y)⁻¹ : (ZMod q)ˣ).val)

def K3 (t : ZMod q) : ℂ := K 1 1 t

def S (k t₁ t₂ : ZMod q) : ℂ :=
  ∑ j : (ZMod q)ˣ, phase (k * (j : ZMod q)) * K3 (t₁ * (j : ZMod q)) *
    conj (K3 (t₂ * (j : ZMod q)))

/-- A single modulus. The extra common divisor in the last estimate is
summable in the two unequal frequencies. -/
structure CubicBounds (q : ℕ) [NeZero q] (C : ℝ) : Prop where
  point : ∀ t : ZMod q, IsUnit t → ‖K3 t‖ ≤ C * q
  zero : ∀ t₁ t₂ : ZMod q, IsUnit t₁ → IsUnit t₂ →
    ‖S 0 t₁ t₂‖ ≤ C * (q : ℝ) ^ 2 * ((t₁ - t₂).val.gcd q : ℝ)
  nonzero : ∀ k t₁ t₂ : ZMod q, k ≠ 0 → IsUnit t₁ → IsUnit t₂ →
    ‖S k t₁ t₂‖ ≤ C * (q : ℝ) ^ (5 / 2 : ℝ) * (k.val.gcd q : ℝ) *
      ((t₁ - t₂).val.gcd q : ℝ)

def CubicEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
    ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q → CubicBounds q (C * (q : ℝ) ^ ε)

end Dwork.Tau
