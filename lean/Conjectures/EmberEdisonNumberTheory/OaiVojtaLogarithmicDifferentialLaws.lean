import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLogarithmicDifferentialLaws.Geometry_LogDifferential_Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaLogarithmicDifferentialLaws :
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K],
      let dlog : K → KaehlerDifferential k K := fun x => x⁻¹ • KaehlerDifferential.D k K x
      (∀ x y : K, x ≠ 0 → y ≠ 0 → dlog (x * y) = dlog x + dlog y) ∧
      Submodule.span K (Set.range dlog) = ⊤) := by
  intro k K _ _ _
  exact ⟨fun x y hx hy => OAI.NumberTheory.Vojta.Geometry.dlog_mul k hx hy,
    OAI.NumberTheory.Vojta.Geometry.span_dlog k⟩
