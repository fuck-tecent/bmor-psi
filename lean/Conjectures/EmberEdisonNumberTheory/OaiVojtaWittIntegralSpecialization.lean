import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiVojtaWittIntegralSpecialization.ABC_Witt_Specialization

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaWittIntegralSpecialization :
    (∀ (K : Type) [Field K] [NumberField K] (s : ℕ),
      Filter.Frequently (fun p : ℕ => ∃ _ : Fact p.Prime,
        Nonempty (NumberField.RingOfIntegers K →+* OAI.NumberTheory.ABC.Witt.W p s (ZMod p))) Filter.atTop) := by
  exact OAI.NumberTheory.ABC.Witt.frequently_integral_witt
