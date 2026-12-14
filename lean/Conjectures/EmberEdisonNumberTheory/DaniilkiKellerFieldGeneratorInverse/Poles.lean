import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Poles.lean
-/

open MvPolynomial

namespace RationalFibre

variable {K : Type*} [Field K]

 
abbrev FunField (K : Type*) [Field K] := FractionRing (Poly2 K)

 
noncomputable def baseField (F : Poly2 K) : IntermediateField K (FunField K) :=
  IntermediateField.adjoin K {algebraMap (Poly2 K) (FunField K) F}












 
def IsFieldGenerator (F : Poly2 K) : Prop :=
  ∃ t : FunField K, IntermediateField.adjoin K {algebraMap (Poly2 K) (FunField K) F, t} = ⊤

 
def IsBirational (F G : Poly2 K) : Prop :=
  IntermediateField.adjoin K
    {algebraMap (Poly2 K) (FunField K) F, algebraMap (Poly2 K) (FunField K) G} = ⊤






 
def poleSet (F G : Poly2 K) : Set (ValuationSubring (FunField K)) :=
  {V | (∀ z ∈ baseField F, z ∈ V) ∧ algebraMap (Poly2 K) (FunField K) G ∉ V}










 
noncomputable def poleCount (F G : Poly2 K) : ℕ := (poleSet F G).ncard

lemma algebraMap_C_mul_pow_mem_baseField (F : Poly2 K) (c : K) (k : ℕ) :
    algebraMap (Poly2 K) (FunField K) (C c * F ^ k) ∈ baseField F := by
  have hF : algebraMap (Poly2 K) (FunField K) F ∈ baseField F :=
    IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
  have hc : algebraMap (Poly2 K) (FunField K) (C c) ∈ baseField F := by
    have e : algebraMap (Poly2 K) (FunField K) (C c) = algebraMap K (FunField K) c := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [e]
    exact (baseField F).algebraMap_mem c
  rw [map_mul, map_pow]
  exact mul_mem hc (pow_mem hF k)


 
theorem poleSet_sub_C_mul_pow (F G : Poly2 K) (c : K) (k : ℕ) :
    poleSet F (G - C c * F ^ k) = poleSet F G := by
  ext V
  simp only [poleSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hV, hG⟩
    refine ⟨hV, fun hG' => hG ?_⟩
    rw [map_sub]
    exact sub_mem hG' (hV _ (algebraMap_C_mul_pow_mem_baseField F c k))
  · rintro ⟨hV, hG⟩
    refine ⟨hV, fun hG' => hG ?_⟩
    have e : algebraMap (Poly2 K) (FunField K) G
        = algebraMap (Poly2 K) (FunField K) (G - C c * F ^ k)
          + algebraMap (Poly2 K) (FunField K) (C c * F ^ k) := by
      rw [← map_add, sub_add_cancel]
    rw [e]
    exact add_mem hG' (hV _ (algebraMap_C_mul_pow_mem_baseField F c k))

theorem poleCount_sub_C_mul_pow (F G : Poly2 K) (c : K) (k : ℕ) :
    poleCount F (G - C c * F ^ k) = poleCount F G := by
  unfold poleCount; rw [poleSet_sub_C_mul_pow]

end RationalFibre
