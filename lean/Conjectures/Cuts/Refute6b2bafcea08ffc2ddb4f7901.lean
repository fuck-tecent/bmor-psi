import Mathlib
import Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 The Formal Conjectures Authors. Statement adapted by Goldbach
-- from Open Problems in Topology II, Chapter 13, problem 341, Tychonoff version.
-- Uses the verified counterexample based on Boaz Tsaban, arXiv 2609.08039v4.

open Set Topology Filter


theorem Conjectures.Cuts.Refute6b2bafcea08ffc2ddb4f7901 : ¬ (by
  classical
  exact
    ∀ (X : Type*) (_ : TopologicalSpace X), T35Space X → (∀ C : Set (Set X), ((∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = Set.univ) →
        ∃ F : ℕ → Set (Set X), ((∀ U ∈ (⋃ n, F n), IsOpen U) ∧ ⋃₀ (⋃ n, F n) = Set.univ) ∧ (∀ U ∈ (⋃ n, F n), ∃ V ∈ C, U ⊆ V) ∧
          ∀ n, (F n).PairwiseDisjoint id) → (∀ N : (X) → Set (X), (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set (X), IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ)) := by
  intro h
  apply Conjectures.Cuts.Refute0bd8282f269a4891f4576fb2
  intro X t h3 hl
  let := h3
  let := hl
  have h35 : T35Space X := inferInstance
  refine h X t h35 ?_
  rintro C ⟨ho,hc⟩
  have hs : (Set.univ : Set X) ⊆ ⋃ U ∈ C, id U := by
    simpa only [id_eq, ← Set.sUnion_eq_biUnion, hc] using (Set.Subset.rfl : (Set.univ : Set X) ⊆ Set.univ)
  obtain ⟨S,hsc,hcnt,hcov⟩ := isLindelof_univ.elim_countable_subcover_image
    (b := C) (c := id) ho hs
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_injOn.mp hcnt
  let F := fun n => {U ∈ S | f U = n}
  have he : (⋃ n, F n) = S := by ext U; simp [F]
  refine ⟨F,?_,?_,?_⟩
  · rw [he]
    exact ⟨fun U hu => ho U (hsc hu), Set.eq_univ_of_univ_subset (by
      rw [Set.sUnion_eq_biUnion]; exact hcov)⟩
  · rw [he]
    exact fun U hu => ⟨U,hsc hu,Set.Subset.rfl⟩
  · intro n U hu V hv hne
    exact (hne (hf hu.1 hv.1 (hu.2.trans hv.2.symm))).elim
