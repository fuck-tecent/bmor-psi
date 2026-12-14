import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.Rank
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Flat.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/ArtinScalars.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Artin
open Polynomial

variable {k K G : Type} [Field k] [Field K] [Algebra k K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CharZero k] [CharZero K]

variable (k) in
 
theorem exists_character_model [CompactSpace G] [IsAlgClosed k] (B : Artin K G) :
    ∃ A : Artin k G, (A.baseChange K).character = B.character := by
  induction B using Artin.induction_on with
  | zero => exact ⟨.null _ _, (isAdditive_baseChange k G K).base.trans character_null.symm⟩
  | irred B hB =>
    obtain ⟨i, h⟩ := Irr.baseChange_surjective (k := k) K (Irr.ofRep _ hB)
    exact ⟨i.rep, congrArg Irr.character h⟩
  | prod B C hB hC =>
    obtain ⟨A, e⟩ := hB
    obtain ⟨D, e'⟩ := hC
    refine ⟨A.prod D, ((isAdditive_baseChange k G K).prod A D).trans ?_⟩
    rw [e, e', character_prod]
  | iso B C i hB =>
    obtain ⟨A, e⟩ := hB
    exact ⟨A, e.trans (character_iso _ _ i)⟩

variable [CompactSpace G] {A : Artin k G} {B : Artin K G}

open scoped TensorProduct in

 
theorem map_eulerWith
    (h : (A.baseChange K).character = B.character)
    (H : Subgroup G) [CompactSpace H] (g : G) (hg : g ∈ Subgroup.normalizer H) :
    (A.eulerWith H g hg).map (algebraMap k K) = B.eulerWith H g hg := by
  obtain ⟨e⟩ := (iso_iff _ _).mpr h
  let i := (A.invariants H).subtype
  let F : K ⊗[k] (A.invariants H) →ₗ[K] B.V :=
    e.toLinearMap ∘ₗ i.baseChange K
  have equivariant (a : G) :
      B.ρ a ∘ₗ F = e.toLinearMap ∘ₗ (A.ρ a ∘ₗ i).baseChange K := by
    rw [LinearMap.baseChange_comp]
    unfold F
    rw [← LinearMap.comp_assoc, ← e.isIntertwining' a, LinearMap.comp_assoc]
    rfl
  have hF (x) : F x ∈ B.invariants H := by
    rw [mem_invariants]
    intro a ha
    have hid : A.ρ a ∘ₗ i = i :=
      LinearMap.ext fun y => (A.mem_invariants _).mp y.prop a ha
    rw [← LinearMap.comp_apply, equivariant a, hid]
  let f := F.codRestrict _ hF
  have inj : Function.Injective f := by
    have : Function.Injective F :=
      e.toLinearEquiv.injective.comp
        (Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective)
    exact fun _ _ he => this (congrArg Subtype.val he)
  have surj : Function.Surjective f := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj
    rw [Module.finrank_baseChange, ← A.invariants_rank_baseChange H K]
    exact (isAdditive_invariants H).congr h
  let t := LinearEquiv.ofBijective f ⟨inj, surj⟩
  have hc :
      B.onInvariants H g hg = t.conj ((A.onInvariants H g hg).baseChange K) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := t.surjective y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      t.symm_apply_apply]
    apply Subtype.ext
    change (B.ρ g ∘ₗ F) x = _
    rw [equivariant g, show A.ρ g ∘ₗ i = i ∘ₗ A.onInvariants H g hg from rfl,
      LinearMap.baseChange_comp]
    rfl
  rw [eulerWith, eulerWith, hc, t.charpoly_conj, LinearMap.charpoly_baseChange]
  ext
  rw [coeff_map, coeff_reverse, coeff_reverse, natDegree_map, coeff_map]

end OAI.NumberTheory.ExtendedRiemannHypothesis
