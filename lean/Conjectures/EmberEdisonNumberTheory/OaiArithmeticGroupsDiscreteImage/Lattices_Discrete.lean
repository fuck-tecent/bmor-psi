import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices.Discrete.Construction
theorem discrete_map_of_closedMap
    {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [T2Space A]
    (f : A →* B) (hf : IsClosedMap f) (H : Subgroup A) [DiscreteTopology H] :
    DiscreteTopology (H.map f) := by
  let q : H → H.map f := fun x => ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
  have hq : Function.Surjective q := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hc : IsClosedMap (fun x : H => f x.val) :=
    hf.comp Subgroup.isClosed_of_discreteTopology.isClosedMap_subtype_val
  apply discreteTopology_iff_forall_isClosed.mpr
  intro s
  have hs := (hc (q ⁻¹' s) (isClosed_discrete _)).preimage
    (continuous_subtype_val : Continuous (Subtype.val : H.map f → B))
  convert hs using 1
  ext x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := hq x
    exact ⟨y, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    have hxy : q y = x := Subtype.ext he
    exact hxy ▸ hy

theorem commensurable_map_of_injective
    {A B : Type*} [Group A] [Group B] {H J : Subgroup A}
    (h : H.Commensurable J) (f : A →* B) (hf : Function.Injective f) :
    (H.map f).Commensurable (J.map f) := by
  simpa only [Subgroup.Commensurable, Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
    Subgroup.relIndex_map_map_of_injective _ _ hf] using h


end OAI.NumberTheory.ArithmeticGroups.Lattices.Discrete.Construction
