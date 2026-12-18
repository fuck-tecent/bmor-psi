import Mathlib
import Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 The Formal Conjectures Authors. Statement adapted by Goldbach
-- from Open Problems in Topology II, Chapter 13, problem 338.
-- Uses the verified counterexample based on Boaz Tsaban, arXiv 2609.08039v4.

open Set Topology Filter


theorem Conjectures.BookProblems.BookProblem338 : (by
  classical
  exact
    ∃ (X : Type*) (_ : TopologicalSpace X), T3Space X ∧
          ((∀ C : Set (Set X), ((∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = Set.univ) →
        ∃ F : ℕ → Set (Set X), (⋃ n, ⋃₀ F n) = Set.univ ∧
          ∀ n, (∀ U ∈ (F n), ∃ V ∈ C, U ⊆ V) ∧ (∀ U ∈ F n, IsClosed U) ∧
            ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
              {U ∈ F n | (V ∩ U).Nonempty}.Subsingleton) ∨ ∀ C : Set (Set X), ((∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = Set.univ) → (∃ F : Set (Set X), ((∀ U ∈ F, IsOpen U) ∧ ⋃₀ F = Set.univ) ∧ (∀ U ∈ F, ∃ V ∈ C, U ⊆ V) ∧ ∀ x, {U ∈ F | x ∈ U}.Finite)) ∧
          ¬ (∀ N : (X) → Set (X), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (X), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  classical
  by_contra hn
  apply Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2
  intro X t h3 hl
  let := h3
  let := hl
  by_contra hbad
  apply hn
  refine ⟨X,t,h3,Or.inl ?_,hbad⟩
  rintro C ⟨ho,hc⟩
  have hg : ∀ x : X, ∃ U ∈ C, x ∈ U := by
    intro x
    exact mem_sUnion.mp (hc.symm ▸ mem_univ x)
  choose U hu hmem using hg
  choose K hk hkc hks using fun x =>
    exists_mem_nhds_isClosed_subset ((ho _ (hu x)).mem_nhds (hmem x))
  obtain ⟨s,hs,hcov⟩ := LindelofSpace.elim_nhds_subcover K hk
  obtain ⟨f,hf⟩ := countable_iff_exists_injOn.mp (hs.image K)
  let F := fun n => {A ∈ K '' s | f A = n}
  refine ⟨F,iUnion_eq_univ_iff.mpr ?_,fun n => ⟨?_,?_,?_⟩⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (show x ∈ ⋃ y ∈ s, K y by rw [hcov]; exact mem_univ _)
    exact ⟨f (K y),mem_sUnion.mpr ⟨K y,⟨mem_image_of_mem _ hy,rfl⟩,hxy⟩⟩
  · rintro A ⟨⟨x,hx,rfl⟩,_⟩
    exact ⟨U x,hu x,hks x⟩
  · rintro A ⟨⟨x,hx,rfl⟩,_⟩
    exact hkc x
  · intro x
    refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
    intro A hA B hB
    exact hf hA.1.1 hB.1.1 (hA.1.2.trans hB.1.2.symm)
