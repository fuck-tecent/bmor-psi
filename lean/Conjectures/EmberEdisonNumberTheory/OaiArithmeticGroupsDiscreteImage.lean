import Conjectures.EmberEdisonNumberTheory.OaiArithmeticGroupsDiscreteImage.Lattices_Discrete

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiArithmeticGroupsDiscreteImage :
    ((∀ (A B : Type) [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
        [IsTopologicalGroup A] [T2Space A] (f : A →* B) (H : Subgroup A) [DiscreteTopology H],
        IsClosedMap f → DiscreteTopology (H.map f)) ∧
      (∀ (A B : Type) [Group A] [Group B] (H J : Subgroup A) (f : A →* B),
        H.Commensurable J → Function.Injective f → (H.map f).Commensurable (J.map f))) := by
  constructor
  · intro A B _ _ _ _ _ _ f H _ hf
    exact OAI.NumberTheory.ArithmeticGroups.Lattices.Discrete.Construction.discrete_map_of_closedMap f hf H
  · intro A B _ _ H J f h hf
    exact OAI.NumberTheory.ArithmeticGroups.Lattices.Discrete.Construction.commensurable_map_of_injective h f hf
