import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}}

private lemma radical_ker_of_reduced (f : Y ⟶ X) [QuasiCompact f] [AlgebraicGeometry.IsReduced Y] :
    f.ker.radical = f.ker := by
  ext : 1
  funext U
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
  apply Ideal.IsRadical.radical
  rw [RingHom.ker_eq_comap_bot]
  exact Ideal.isRadical_bot.comap _

lemma presentation_iso {Z : Scheme.{0}} {i : Y ⟶ X} {j : Z ⟶ X}
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Z]
    [IsClosedImmersion i] [IsClosedImmersion j] (h : Set.range i = Set.range j) :
    ∃ u : Y ⟶ Z, IsIso u ∧ u ≫ j = i := by
  have hSupp : i.ker.support = j.ker.support := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker, h]
  have hKer : i.ker = j.ker := by
    have hRadical := congrArg Scheme.IdealSheafData.vanishingIdeal hSupp
    simpa only [Scheme.IdealSheafData.vanishingIdeal_support, radical_ker_of_reduced] using hRadical
  let u := IsClosedImmersion.lift j i hKer.ge
  have hu : u ≫ j = i := IsClosedImmersion.lift_fac j i hKer.ge
  exact ⟨u, IsClosedImmersion.isIso_of_ker_eq i j u hu hKer, hu⟩

end OAI.NumberTheory.Vojta.Geometry
