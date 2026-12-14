import Conjectures.EmberEdisonNumberTheory.OaiVojtaTransportResidueDimension.Unbounded_LinearForms_TransportPrice_Endpoint
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHighDegreeTransportObstruction.Unbounded_LinearForms_TransportPrice_Obstruction

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaHighDegreeTransportObstruction :
    (∀ σ : OAI.NumberTheory.ABC.Scale, ∃ H₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
      (d : OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data K σ), d.Tall H₀ → ¬ d.Decodable) := by
  exact OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.noTransport
