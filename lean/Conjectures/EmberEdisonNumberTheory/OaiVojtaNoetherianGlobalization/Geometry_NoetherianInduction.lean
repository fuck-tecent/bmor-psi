import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

 

lemma noetherian_bound {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {B : Set X} {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    (P : X → ι → Prop) (mono : ∀ x, Monotone (P x))
    (step : ∀ Z, IsClosed Z → IsIrreducible Z → ¬ Z ⊆ B →
      ∃ T, IsClosed T ∧ ¬ Z ⊆ T ∧ ∃ i, ∀ x ∈ Z, x ∉ T → P x i) :
    ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x, x ∉ E → P x i := by
  suffices ∀ Z : Closeds X, ∃ E, IsClosed E ∧ E ⊆ B ∧ ∃ i, ∀ x ∈ (Z : Set X), x ∉ E → P x i by
    simpa using this ⊤
  intro Z
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
    by_cases h : (Z : Set X) ⊆ B
    · exact ⟨Z, Z.isClosed, h, Classical.arbitrary _, fun _ hx hn ↦ (hn hx).elim⟩
    have rec' (T : Set X) (ht : IsClosed T) (hn : ¬ (Z : Set X) ⊆ T) :=
      ih ⟨_, Z.isClosed.inter ht⟩ (lt_of_le_not_ge Set.inter_subset_left
        (fun e ↦ hn fun _ hx ↦ (e hx).2))
    by_cases hp : IsPreirreducible (Z : Set X)
    · have hz : (Z : Set X).Nonempty := (Set.sdiff_nonempty.mpr h).mono Set.sdiff_subset
      obtain ⟨T, ht, hn, i, hi⟩ := step Z Z.isClosed ⟨hz, hp⟩ h
      obtain ⟨E, he, he', j, hj⟩ := rec' T ht hn
      refine ⟨E, he, he', i ⊔ j, fun x hx hx' ↦ ?_⟩
      by_cases hxT : x ∈ T
      · exact mono x le_sup_right (hj x ⟨hx, hxT⟩ hx')
      · exact mono x le_sup_left (hi x hx hxT)
    rw [isPreirreducible_iff_isClosed_union_isClosed] at hp
    push Not at hp
    obtain ⟨T, T', ht, ht', hle, hn, hn'⟩ := hp
    obtain ⟨E, he, heB, i, hi⟩ := rec' T ht hn
    obtain ⟨E', he', heB', j, hj⟩ := rec' T' ht' hn'
    refine ⟨_, he.union he', Set.union_subset heB heB', i ⊔ j, fun x hx hx' ↦ ?_⟩
    rcases hle hx with hxT | hxT
    · exact mono x le_sup_left (hi x ⟨hx, hxT⟩ (fun h ↦ hx' (.inl h)))
    · exact mono x le_sup_right (hj x ⟨hx, hxT⟩ (fun h ↦ hx' (.inr h)))

end OAI.NumberTheory.Vojta.Geometry
