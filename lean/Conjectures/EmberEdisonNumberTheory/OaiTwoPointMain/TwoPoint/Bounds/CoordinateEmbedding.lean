import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.Walks.SelectedPairRank
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.TwoPoint.Bounds.FormalDepartures
import Mathlib.LinearAlgebra.Pi

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TwoPoint.Bounds.CoordinateEmbedding

-/

namespace OAI

namespace TwoPointCorrelations

open Finset
open scoped Classical

variable {α β ρ : Type*} [Fintype α] [Fintype β]

lemma extendByZero_basis (e : α → β) (he : Function.Injective e) (a : α) :
    Function.ExtendByZero.linearMap ℝ ℝ e (Pi.basisFun ℝ α a) = Pi.basisFun ℝ β (e a) := by
  classical
  ext b
  by_cases hb : ∃ c, e c = b
  · obtain ⟨c, rfl⟩ := hb
    change Function.extend e (Pi.basisFun ℝ α a) 0 (e c) = _
    rw [he.extend_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, he.eq_iff]
  · change Function.extend e (Pi.basisFun ℝ α a) 0 b = _
    rw [Function.extend_apply' _ _ _ hb]
    have hne : b ≠ e a := fun h => hb ⟨a, h.symm⟩
    simp [Pi.basisFun_apply, hne]

omit [Fintype α] [Fintype β] in
lemma extendByZero_injective (e : α → β) (he : Function.Injective e) :
    Function.Injective (Function.ExtendByZero.linearMap ℝ ℝ e) := by
  intro x y hxy
  funext a
  have h := congrFun hxy (e a)
  change Function.extend e x 0 (e a) = Function.extend e y 0 (e a) at h
  simpa only [he.extend_apply] using h

lemma formalDeparture_extend (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℝ) (n : ℕ) :
    Function.ExtendByZero.linearMap ℝ ℝ e (formalDeparture label coefficient n) =
      formalDeparture (e ∘ label) coefficient n := by
  unfold formalDeparture
  simp only [map_sum, map_smul, extendByZero_basis e he, Function.comp_apply]

theorem selected_rank_rename_iff (e : α → β) (he : Function.Injective e)
    (label : ℕ → α) (coefficient : ℕ → ℝ) (left right : ρ → ℕ) (control : ρ → α) :
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℝ α (control i))) ↔
    LinearIndependent ℝ (Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℝ β (e (control i)))) := by
  let E := Function.ExtendByZero.linearMap ℝ ℝ e
  have hfamily : (E ∘ Sum.elim
      (fun i => formalDeparture label coefficient (left i) - formalDeparture label coefficient (right i))
      (fun i => Pi.basisFun ℝ α (control i))) = Sum.elim
      (fun i => formalDeparture (e ∘ label) coefficient (left i) -
        formalDeparture (e ∘ label) coefficient (right i))
      (fun i => Pi.basisFun ℝ β (e (control i))) := by
    funext i
    rcases i with i | i
    · exact (map_sub E _ _).trans (congrArg₂ (· - ·)
        (formalDeparture_extend e he label coefficient (left i))
        (formalDeparture_extend e he label coefficient (right i)))
    · exact extendByZero_basis e he (control i)
  constructor
  · intro h
    rw [← hfamily]
    exact h.map' E (LinearMap.ker_eq_bot.mpr (extendByZero_injective e he))
  · intro h
    rw [← hfamily] at h
    exact LinearIndependent.of_comp E h

end TwoPointCorrelations

end OAI
