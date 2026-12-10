import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SwitchMass

/-! Transfer the verified Mertens remainder to the switched prime bands. -/

open Filter MeasureTheory

namespace Dyadic2k.RI

open ErdosStraus.PrimeEstimates.Mertens

private theorem reciprocalPrimePrefix_eq (x : ℝ) :
    reciprocalPrimePrefix x = primeReciprocalSum ⌊x⌋₊ := by
  have h : Nat.primesLE ⌊x⌋₊ = primesUpTo ⌊x⌋₊ := by
    ext p
    simp [Nat.mem_primesLE, mem_primesUpTo, and_comm]
  simp [reciprocalPrimePrefix, primeReciprocalSum, h, one_div]

theorem exponentPrimeMass_uniform {a b : ℝ} (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ t ∈ Set.Icc a b,
      |exponentPrimeMass H a t - (Real.log t - Real.log a)| ≤ ε := by
  obtain ⟨C, hC, h⟩ := mertensSecond
  exact exponentPrimeMass_uniform_of_prefix ha hC.le
    (fun x hx => by simpa only [reciprocalPrimePrefix_eq] using h x hx) ε hε

theorem exponentPrimeWeight_tendsto {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g D : ℝ → ℝ} (hg : ∀ t ∈ Set.uIcc a b, HasDerivAt g (D t) t)
    (hD : ContinuousOn D (Set.Icc a b)) :
    Tendsto (fun H : ℝ => exponentPrimeWeight H a b g) atTop (nhds (∫ t in a..b, g t / t)) :=
  exponentPrimeWeight_tendsto_of_mass ha hab hg hD (exponentPrimeMass_uniform ha)

end Dyadic2k.RI
