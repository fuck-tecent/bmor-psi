import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics.Geo_Point_Local
import Conjectures.EmberEdisonNumberTheory.OaiVojtaFunctionFieldGerms.Scheme_FunctionField

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Scheme/FunctionField.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaFunctionFieldGerms : (∀ (X : AlgebraicGeometry.Scheme.{0}) (x y : X)
      (h : Specializes y x) (s : X.Raw), X.RegAt x s →
      (X.presheaf.stalkSpecializes h).hom (s x) = s y) := by
  intro X x y h s hs
  obtain ⟨U, hx, t, ht⟩ := hs
  have hy := h.mem_open U.isOpen hx
  rw [ht x hx, ht y hy]
  exact X.presheaf.germ_stalkSpecializes_apply hx h t
