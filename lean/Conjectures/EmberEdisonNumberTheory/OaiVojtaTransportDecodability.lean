import Conjectures.EmberEdisonNumberTheory.OaiVojtaTransportResidueDimension.Unbounded_LinearForms_TransportPrice_Endpoint
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTransportDecodability.Unbounded_LinearForms_TransportPrice_Decodability

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaTransportDecodability :
    (∀ {K : Type} [Field K] [NumberField K] {σ : OAI.NumberTheory.ABC.Scale}
      (d : OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data K σ), d.Decodable →
      (∀ i : Fin σ.N, ∃ B : Matrix d.Col d.Row K,
        B * (d.probe i d.first).map (algebraMap (NumberField.RingOfIntegers K) K) = 1) ∧
      (∀ (i : Fin σ.N) (l : d.Alt), l ≠ d.first → ∃ B : Matrix d.Col d.Row K,
        B * (d.probe i d.first - d.probe i l).map (algebraMap (NumberField.RingOfIntegers K) K) = 1)) := by
  intro K _ _ σ d h
  exact ⟨d.left_inv_first h, d.left_inv_diff h⟩
