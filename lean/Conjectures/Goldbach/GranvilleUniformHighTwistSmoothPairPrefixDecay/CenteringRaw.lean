import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.CenteringDefs
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.RetainedDefs

/-!
Raw bin with two weights, adapted from OpenAI math Family 007, commit 231fff3d,
Apache License 2.0, via DyadicChowlaOai007H1BaseBridge.StridedCentering.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

open Finset Filter

noncomputable def canonicalRawBin (f g : ℕ → ℂ) (h : ℕ) (E : Finset ℕ)
    (W L η X : ℝ) (j : ℤ) : ℂ :=
  let T := X * Real.exp ((j : ℝ) * η)
  ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
    canonicalUncutPrefix f g h E W L (numericalBinEligible L η j) ⌊T⌋₊

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
