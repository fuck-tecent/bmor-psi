import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.MainC

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Bridge/Interface.lean
-/

namespace RationalFibre


 
def LemmaPRStatement (k : Type*) [Field k] : Prop :=
  ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F →
    ∀ V ∈ poleSet F G, ∀ f ∈ V, ∃ ψ ∈ baseField F, f - ψ ∈ V.nonunits


 
def LemmaPRWeak (k : Type*) [Field k] : Prop :=
  ∀ F G : Poly2 k, IsKeller F G → ∀ t : FunField k,
    IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤ →
    ∀ V ∈ poleSet F G, t ∈ V → ∃ c ∈ baseField F, t - c ∈ V.nonunits

theorem LemmaPRStatement.weak {k : Type*} [Field k] (h : LemmaPRStatement k) : LemmaPRWeak k :=
  fun F G hK t ht V hV htV => h F G hK ⟨t, ht⟩ V hV t htV


 
def Theorem3PStatement (k : Type*) [Field k] : Prop :=
  ∀ F G : Poly2 k, IsKeller F G → ∀ s : FunField k,
    IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, s} = ⊤ →
    (∃ V ∈ poleSet F G, s ∈ V.nonunits) →
    (∃ V ∈ poleSet F G, s - 1 ∈ V.nonunits) →
    (∃ V ∈ poleSet F G, s ∉ V) →
    F.totalDegree ∣ G.totalDegree

end RationalFibre
