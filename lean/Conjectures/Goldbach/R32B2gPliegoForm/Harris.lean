import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Prob

/-!
Expectations for finite product weights and the Harris inequality (P2).
-/

namespace PliegoProb

open Finset

variable {U : Finset ℕ} {p : ℕ → ℝ}

/-- Expectation of a real function of the random subset of `U`. -/
noncomputable def expect (U : Finset ℕ) (p : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, wt U p S * f S

lemma wt_insert_of_not_mem {a : ℕ} (ha : a ∉ U) {S : Finset ℕ} (hS : S ⊆ U) :
    wt (insert a U) p S = (1 - p a) * wt U p S := by
  unfold wt
  have haS : a ∉ S := fun h => ha (hS h)
  have h : insert a U \ S = insert a (U \ S) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, by rw [h1]; exact haS⟩
      · exact ⟨Or.inr h1, h2⟩
  rw [h, Finset.prod_insert (fun h' => ha (Finset.mem_sdiff.mp h').1)]
  ring

lemma wt_insert_insert {a : ℕ} (ha : a ∉ U) {S : Finset ℕ} (hS : S ⊆ U) :
    wt (insert a U) p (insert a S) = p a * wt U p S := by
  unfold wt
  have haS : a ∉ S := fun h => ha (hS h)
  have h : insert a U \ insert a S = U \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (Or.inl h1) h2
      · exact ⟨h1, fun h3 => h2 (Or.inr h3)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr h1, ?_⟩
      rintro (h3 | h3)
      · exact ha (h3 ▸ h1)
      · exact h2 h3
  rw [h, Finset.prod_insert haS]
  ring

/-- Splitting an expectation according to whether a new element `a` is present. -/
theorem expect_insert {a : ℕ} (ha : a ∉ U) (f : Finset ℕ → ℝ) :
    expect (insert a U) p f =
      p a * expect U p (fun S => f (insert a S)) + (1 - p a) * expect U p f := by
  unfold expect
  rw [Finset.powerset_insert]
  have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    rw [Finset.mem_image] at hS'
    obtain ⟨T, _, rfl⟩ := hS'
    rw [Finset.mem_powerset] at hS
    exact ha (hS (Finset.mem_insert_self a T))
  rw [Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert a) (U.powerset : Set (Finset ℕ)) := by
    intro S hS T hT hST
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hT
    have h1 : a ∉ S := fun h => ha (hS h)
    have h2 : a ∉ T := fun h => ha (hT h)
    have := congrArg (fun X => X.erase a) hST
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  rw [Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [wt_insert_insert ha hS]; ring
  · apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [wt_insert_of_not_mem ha hS]; ring

theorem expect_empty (f : Finset ℕ → ℝ) : expect ∅ p f = f ∅ := by
  simp [expect, wt]

theorem expect_mono (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {f g : Finset ℕ → ℝ}
    (h : ∀ S, S ⊆ U → f S ≤ g S) : expect U p f ≤ expect U p g := by
  unfold expect
  apply Finset.sum_le_sum
  intro S hS
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (wt_nonneg hp S)

/-- Harris inequality: increasing functions are positively correlated. -/
theorem harris (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (U : Finset ℕ) (f g : Finset ℕ → ℝ)
    (hf : ∀ S T, S ⊆ T → f S ≤ f T) (hg : ∀ S T, S ⊆ T → g S ≤ g T) :
    expect U p f * expect U p g ≤ expect U p (fun S => f S * g S) := by
  induction U using Finset.induction_on generalizing f g with
  | empty => simp [expect_empty]
  | insert a U ha ih =>
    rw [expect_insert ha, expect_insert ha, expect_insert ha]
    have hf1 : ∀ S T, S ⊆ T → f (insert a S) ≤ f (insert a T) :=
      fun S T h => hf _ _ (Finset.insert_subset_insert a h)
    have hg1 : ∀ S T, S ⊆ T → g (insert a S) ≤ g (insert a T) :=
      fun S T h => hg _ _ (Finset.insert_subset_insert a h)
    have i1 := ih (fun S => f (insert a S)) (fun S => g (insert a S)) hf1 hg1
    have i0 := ih f g hf hg
    have df : expect U p f ≤ expect U p (fun S => f (insert a S)) :=
      expect_mono hp (fun S _ => hf _ _ (Finset.subset_insert a S))
    have dg : expect U p g ≤ expect U p (fun S => g (insert a S)) :=
      expect_mono hp (fun S _ => hg _ _ (Finset.subset_insert a S))
    obtain ⟨hp0, hp1⟩ := hp a
    set F1 := expect U p (fun S => f (insert a S))
    set F0 := expect U p f
    set G1 := expect U p (fun S => g (insert a S))
    set G0 := expect U p g
    have key : (p a * F1 + (1 - p a) * F0) * (p a * G1 + (1 - p a) * G0) =
        p a * (F1 * G1) + (1 - p a) * (F0 * G0) - p a * (1 - p a) * ((F1 - F0) * (G1 - G0)) := by
      ring
    have hpos : 0 ≤ p a * (1 - p a) * ((F1 - F0) * (G1 - G0)) := by
      apply mul_nonneg (mul_nonneg hp0 (by linarith))
      exact mul_nonneg (by linarith) (by linarith)
    rw [key]
    have e1 : p a * (F1 * G1) ≤ p a * expect U p (fun S => f (insert a S) * g (insert a S)) :=
      mul_le_mul_of_nonneg_left i1 hp0
    have e0 : (1 - p a) * (F0 * G0) ≤ (1 - p a) * expect U p (fun S => f S * g S) :=
      mul_le_mul_of_nonneg_left i0 (by linarith)
    linarith

end PliegoProb
