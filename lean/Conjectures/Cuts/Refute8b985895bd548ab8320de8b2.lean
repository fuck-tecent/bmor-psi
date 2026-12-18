import Mathlib
import Conjectures.Cuts.Refutef121ac33fb29b5c39cfe092d

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 The Formal Conjectures Authors. Statement adapted by Goldbach
-- from Open Problems in Topology II, Chapter 13, problem 339, Tychonoff version.
-- Uses the verified counterexample based on Boaz Tsaban, arXiv 2609.08039v4.

open Set Topology Filter


theorem Conjectures.Cuts.Refute8b985895bd548ab8320de8b2 : ¬ (by
  classical
  exact
    ∀ (X : Type*) (_ : TopologicalSpace X), T35Space X → (∀ C : Set (Set X), ((∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = Set.univ) → C.Countable → (∃ F : Set (Set X), ((∀ U ∈ F, IsOpen U) ∧ ⋃₀ F = Set.univ) ∧ (∀ U ∈ F, ∃ V ∈ C, U ⊆ V) ∧ ∀ x, {U ∈ F | x ∈ U}.Finite)) →
          (∀ C : Set (Set X), ((∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = Set.univ) →
        ∃ F : ℕ → Set (Set X), (∀ n, ((∀ U ∈ (F n), IsOpen U) ∧ ⋃₀ (F n) = Set.univ) ∧ (∀ U ∈ (F n), ∃ V ∈ C, U ⊆ V)) ∧
          ∀ x, ∃ n, {U ∈ F n | x ∈ U}.Finite) → (∀ N : (X) → Set (X), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (X), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  intro h
  apply Conjectures.Cuts.Refutef121ac33fb29b5c39cfe092d
  intro X t h3 hp
  let := h3
  let := hp
  have h35 : T35Space X := inferInstance
  have pf (C : Set (Set X)) (hc : (∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = univ) :
      ∃ F : Set (Set X), ((∀ U ∈ F, IsOpen U) ∧ ⋃₀ F = univ) ∧
        (∀ U ∈ F, ∃ V ∈ C, U ⊆ V) ∧ ∀ x, {U ∈ F | x ∈ U}.Finite := by
    have he : (⋃ i : C, i.val) = univ := by
      rw [← sUnion_range,Subtype.range_coe]
      exact hc.2
    obtain ⟨v,ho,hcov,hfin,hsub⟩ :=
      precise_refinement (fun i : C => i.val) (fun i => hc.1 i.val i.property) he
    refine ⟨range v,⟨forall_mem_range.mpr ho,by rw [sUnion_range]; exact hcov⟩,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨i.val,i.property,hsub i⟩
    · intro x
      apply ((hfin.point_finite x).image v).subset
      rintro _ ⟨⟨i,rfl⟩,hi⟩
      exact mem_image_of_mem _ hi
  refine h X t h35 (fun C hc _ => pf C hc) ?_
  intro C hc
  obtain ⟨F,ho,hs,hf⟩ := pf C hc
  exact ⟨fun _ => F,fun _ => ⟨ho,hs⟩,fun x => ⟨0,hf x⟩⟩
