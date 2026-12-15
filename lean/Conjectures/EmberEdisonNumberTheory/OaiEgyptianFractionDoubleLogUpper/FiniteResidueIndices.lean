import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337

 

def residueIndices (α : Type*) [Fintype α] : Finset ℕ :=
  Finset.range (Fintype.card α)

 
def residueEntry {α β : Type*} [Fintype α] [Zero β] (f : α → β) (i : ℕ) : β :=
  if hi : i < Fintype.card α then f ((Fintype.equivFin α).symm ⟨i, hi⟩) else 0

@[simp] theorem residueIndices_card (α : Type*) [Fintype α] :
    (residueIndices α).card = Fintype.card α := by
  simp [residueIndices]

@[simp] theorem mem_residueIndices {α : Type*} [Fintype α] {i : ℕ} :
    i ∈ residueIndices α ↔ i < Fintype.card α := by
  simp [residueIndices]

@[simp] theorem residueEntry_equivFin {α β : Type*} [Fintype α] [Zero β]
    (f : α → β) (a : α) :
    residueEntry f (Fintype.equivFin α a).val = f a := by
  simp [residueEntry]

 
@[simp] theorem residueIndices_nonempty_iff (α : Type*) [Fintype α] :
    (residueIndices α).Nonempty ↔ Nonempty α := by
  rw [← Finset.card_pos, residueIndices_card, Fintype.card_pos_iff]

 
theorem forall_residueEntry_iff {α β : Type*} [Fintype α] [Zero β]
    (f : α → β) (P : β → Prop) :
    (∀ i ∈ residueIndices α, P (residueEntry f i)) ↔ ∀ a, P (f a) := by
  constructor
  · intro h a
    simpa using h (Fintype.equivFin α a).val (by simp)
  · intro h i hi
    have hi' : i < Fintype.card α := mem_residueIndices.mp hi
    simpa [residueEntry, hi'] using h ((Fintype.equivFin α).symm ⟨i, hi'⟩)

 
theorem sum_residueEntry {α β γ : Type*} [Fintype α] [Zero β]
    [AddCommMonoid γ] (f : α → β) (g : β → γ) :
    (∑ i ∈ residueIndices α, g (residueEntry f i)) = ∑ a, g (f a) := by
  rw [residueIndices, ← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin (Fintype.card α), g (residueEntry f i.val)) =
        ∑ a : α, g (residueEntry f (Fintype.equivFin α a).val) :=
      (Equiv.sum_comp (Fintype.equivFin α) _).symm
    _ = ∑ a : α, g (f a) := by simp

 
theorem card_filter_residueEntry {α β : Type*} [Fintype α] [Zero β]
    (f : α → β) (P : β → Prop) [DecidablePred P] :
    ((residueIndices α).filter (fun i => P (residueEntry f i))).card =
      (Finset.univ.filter (fun a : α => P (f a))).card := by
  classical
  rw [Finset.card_filter, Finset.card_filter]
  exact sum_residueEntry f (fun x => if P x then 1 else 0)

 
theorem forall_residueEntry₂_iff {α β γ : Type*} [Fintype α] [Zero β] [Zero γ]
    (f : α → β) (g : α → γ) (P : β → γ → Prop) :
    (∀ i ∈ residueIndices α, P (residueEntry f i) (residueEntry g i)) ↔
      ∀ a, P (f a) (g a) := by
  constructor
  · intro h a
    simpa using h (Fintype.equivFin α a).val (by simp)
  · intro h i hi
    have hi' : i < Fintype.card α := mem_residueIndices.mp hi
    simpa [residueEntry, hi'] using h ((Fintype.equivFin α).symm ⟨i, hi'⟩)

 
@[simp] theorem residueEntry_apply {α β γ : Type*} [Fintype α] [Zero γ]
    (f : α → β → γ) (i : ℕ) (b : β) :
    residueEntry f i b = residueEntry (fun a => f a b) i := by
  unfold residueEntry
  split <;> rfl

 

theorem normalized_sum_residueEntry {α β : Type*} [Fintype α] [Zero β]
    (f : α → β) (phase : β → ℂ) :
    ((residueIndices α).card : ℂ)⁻¹ *
        (∑ i ∈ residueIndices α, phase (residueEntry f i)) =
      (Fintype.card α : ℂ)⁻¹ * ∑ a, phase (f a) := by
  rw [residueIndices_card, sum_residueEntry]

end Problem337

end

end OAI
