import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.BlomerPascadiReduction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

section

open scoped BigOperators

namespace BlomerPascadiResearch

def paired {A : Type*} (h : Fin 4 → A) : Prop :=
  (h 0 = h 1 ∧ h 2 = h 3) ∨ (h 0 = h 2 ∧ h 1 = h 3) ∨
    (h 0 = h 3 ∧ h 1 = h 2)

instance {A : Type*} [DecidableEq A] (h : Fin 4 → A) : Decidable (paired h) := by
  unfold paired
  infer_instance

theorem singleton_of_not_paired {A : Type*} (h : Fin 4 → A) (hn : ¬ paired h) :
    ∃ i, ∀ j, h j = h i → j = i := by
  classical
  unfold paired at hn
  by_cases h01 : h 0 = h 1
  · by_cases h02 : h 0 = h 2
    · refine ⟨3, fun j hj => ?_⟩
      fin_cases j <;> simp_all
    · refine ⟨2, fun j hj => ?_⟩
      fin_cases j <;> simp_all
  · by_cases h02 : h 0 = h 2
    · refine ⟨1, fun j hj => ?_⟩
      fin_cases j <;> simp_all
    · by_cases h03 : h 0 = h 3
      · refine ⟨1, fun j hj => ?_⟩
        fin_cases j <;> simp_all
      · refine ⟨0, fun j hj => ?_⟩
        fin_cases j <;> simp_all

theorem card_paired_le (A : Type*) [Fintype A] [DecidableEq A] :
    (Finset.univ.filter (fun h : Fin 4 → A => paired h)).card ≤ 3 * Fintype.card A ^ 2 := by
  classical
  let w₁ (p : A × A) : Fin 4 → A := ![p.1, p.1, p.2, p.2]
  let w₂ (p : A × A) : Fin 4 → A := ![p.1, p.2, p.1, p.2]
  let w₃ (p : A × A) : Fin 4 → A := ![p.1, p.2, p.2, p.1]
  let w (f : A × A → Fin 4 → A) := Finset.univ.image f
  have hsub : Finset.univ.filter (fun h : Fin 4 → A => paired h) ⊆
      (w w₁ ∪ w w₂) ∪ w w₃ := by
    intro h hm
    rcases (Finset.mem_filter.mp hm).2 with h₁ | h₂ | h₃
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(h 0, h 2), Finset.mem_univ _, ?_⟩
      funext i
      fin_cases i <;> first | rfl | exact h₁.1 | exact h₁.2
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(h 0, h 1), Finset.mem_univ _, ?_⟩
      funext i
      fin_cases i <;> first | rfl | exact h₂.1 | exact h₂.2
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(h 0, h 1), Finset.mem_univ _, ?_⟩
      funext i
      fin_cases i <;> first | rfl | exact h₃.1 | exact h₃.2
  have him (f : A × A → Fin 4 → A) : (w f).card ≤ Fintype.card A ^ 2 := by
    simpa [Fintype.card_prod, pow_two] using
      (Finset.card_image_le (s := (Finset.univ : Finset (A × A))) (f := f))
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (w w₁ ∪ w w₂).card + (w w₃).card := Finset.card_union_le _ _
    _ ≤ ((w w₁).card + (w w₂).card) + (w w₃).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 3 * Fintype.card A ^ 2 := by
      have h₁ := him w₁
      have h₂ := him w₂
      have h₃ := him w₃
      omega

end BlomerPascadiResearch

end
