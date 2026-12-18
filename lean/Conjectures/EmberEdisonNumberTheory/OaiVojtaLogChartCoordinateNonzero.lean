import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Logarithmic_CanonicalBundle
import Conjectures.EmberEdisonNumberTheory.OaiVojtaFunctionFieldGerms.Scheme_FunctionField
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLogChartCoordinateNonzero.Geometry_Logarithmic_LocalGenerator

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Logarithmic/LocalGenerator.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaLogChartCoordinateNonzero : (∀ (X : AlgebraicGeometry.Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
      (D : Set X) (x : X) (n : ℕ) (z : Fin n → X.Os x),
      (OAI.NumberTheory.Vojta.Geometry.boundaryIdeal D).IsCartier →
      (OAI.NumberTheory.Vojta.Geometry.boundaryIdeal D).stalk x =
        Ideal.span {Finset.univ.prod z} →
      ∀ i : Fin n, X.toFn x (z i) ≠ 0) := by
  intro X _ D x n z hCartier hspan i hi
  have hz : z i = 0 := X.toFn_injective x (by rwa [map_zero])
  obtain ⟨a, ha, hgen⟩ := hCartier.exists_stalk x
  have ha_mem : a ∈ Ideal.span {Finset.univ.prod z} := by
    rw [← hspan, hgen]
    exact Ideal.mem_span_singleton_self a
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha_mem
  have hprod : Finset.univ.prod z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
  rw [hprod, zero_mul] at hb
  exact nonZeroDivisors.ne_zero ha hb
