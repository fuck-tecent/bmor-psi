import Mathlib
import Conjectures.Goldbach.BealFourBox.B011
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B004
import Conjectures.Goldbach.BealFourBox.B010
import Conjectures.Goldbach.BealFourBox.B012
import Conjectures.Goldbach.BealFourBox.C005
import Conjectures.Goldbach.BealFourBox.D000
import Conjectures.Goldbach.BealFourBox.E003
import Conjectures.Goldbach.BealFourBox.F002
import Conjectures.Goldbach.BealFourBox.G003
import Conjectures.Goldbach.BealFourBox.G005
import Conjectures.Goldbach.BealFourBox.H004
import Conjectures.Goldbach.BealFourBox.J000
import Conjectures.Goldbach.BealFourBox.J001
import Conjectures.Goldbach.BealFourBox.K010
import Conjectures.Goldbach.BealFourBox.R002
import Conjectures.Goldbach.BealFourBox.R003
import Conjectures.Goldbach.BealFourBox.R005
import Conjectures.Goldbach.BealFourBox.T003
import Conjectures.Goldbach.BealFourBox.W003
import Conjectures.Goldbach.BealFourBox.Y000
import Conjectures.Goldbach.BealFourBox.Y001
import Conjectures.Goldbach.BealFourBox.Y002

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.WindowPrice.Existence
section
namespace OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
theorem from_inputs
    [Cone.Costs] [Degree.PenaltyTheory] [UnivBose] [Profiles]
    (g : Gauss.Existence) (h : SensorFormula)
    (K : Type) [Field K] [NumberField K] :
    Nonempty (GHZSystem K) := by
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨S, hs⟩ := g (algebraMap K (AlgebraicClosure K))
  obtain ⟨Z⟩ := Gauss.exists_zoom S
  let v : PPlace K 2 := Classical.ofNonempty
  exact exists_system_of_sheet Z v.val (Z.sheet hs h)
end OAI.NumberTheory.Beal.WindowPrice
end

-- OAI.NumberTheory.Beal.SpectralBound.Inequality
section
namespace OAI.NumberTheory.Beal.Spectral
theorem inequality : SpectralInequality := by
  intro K _ _ _ _ s
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  obtain ⟨P⟩ := WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K
  have := Jets.jets K
  have h := SpectralBound.source P s (NeutralSubstitution.rule PrimeEstimate.result P s)
  exact SpectralBound.bound PrimeEstimate.result h (Calibration.calibrate s P)
end OAI.NumberTheory.Beal.Spectral
end

-- OAI.NumberTheory.Beal.Main
section
namespace OAI.NumberTheory.Beal
open Cyclic
theorem conjecture :
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  have height := global_of_spectral @Spectral.inequality localBridge
  have rationalHeightBound := rationalBounds height
  have degreeSixBound := degreeSix_of_global height
  have degreeTwelveBound := Cyclic.degreeTwelve_of_global height
  exact conjecture_of_signature_families
    (Pair.exclude rationalHeightBound degreeSixBound degreeTwelveBound)
    (exclude33k height)
    (Edwards.exclude345 degreeSixBound degreeTwelveBound)
    (Mordell.exclude34 rationalHeightBound degreeSixBound degreeTwelveBound Klein.finite347)
end OAI.NumberTheory.Beal
end
