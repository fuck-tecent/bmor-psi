import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Harris

/-!
Product decomposition and conditioning on a fixed subset (support for Janson).
-/

namespace PliegoProb

open Finset

variable {p : ℕ → ℝ}

theorem expect_const (U : Finset ℕ) (c : ℝ) : expect U p (fun _ => c) = c := by
  induction U using Finset.induction_on with
  | empty => exact expect_empty _
  | insert a U ha ih => rw [expect_insert ha, ih]; ring

theorem expect_congr {U : Finset ℕ} {f g : Finset ℕ → ℝ} (h : ∀ S, S ⊆ U → f S = g S) :
    expect U p f = expect U p g := by
  unfold expect
  apply Finset.sum_congr rfl
  intro S hS
  rw [h S (Finset.mem_powerset.mp hS)]

theorem expect_add (U : Finset ℕ) (f g : Finset ℕ → ℝ) :
    expect U p (fun S => f S + g S) = expect U p f + expect U p g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _; ring

theorem expect_smul (U : Finset ℕ) (c : ℝ) (f : Finset ℕ → ℝ) :
    expect U p (fun S => c * f S) = c * expect U p f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _; ring

theorem expect_sum {ι : Type*} (U : Finset ℕ) (I : Finset ι) (f : ι → Finset ℕ → ℝ) :
    expect U p (fun S => ∑ i ∈ I, f i S) = ∑ i ∈ I, expect U p (f i) := by
  unfold expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Product decomposition: for disjoint `V`, `W`, the expectation over `V ∪ W` is the iterated
expectation. -/
theorem expect_union (V W : Finset ℕ) (hVW : Disjoint V W) (f : Finset ℕ → ℝ) :
    expect (V ∪ W) p f = expect V p (fun A => expect W p (fun B => f (A ∪ B))) := by
  induction V using Finset.induction_on generalizing f with
  | empty =>
    rw [expect_empty, Finset.empty_union]
    apply expect_congr
    intro S _; rw [Finset.empty_union]
  | insert a V ha ih =>
    have haW : a ∉ W := Finset.disjoint_left.mp hVW (Finset.mem_insert_self a V)
    have hVW' : Disjoint V W := Finset.disjoint_of_subset_left (Finset.subset_insert a V) hVW
    have haVW : a ∉ V ∪ W := by
      rw [Finset.mem_union]; rintro (h | h)
      · exact ha h
      · exact haW h
    rw [Finset.insert_union, expect_insert haVW, expect_insert ha, ih hVW', ih hVW']
    congr 2
    apply expect_congr
    intro A _
    apply expect_congr
    intro B _
    rw [Finset.insert_union]

/-- Conditioning on `T ⊆ S`. -/
theorem expect_indicator (U T : Finset ℕ) (hT : T ⊆ U) (h : Finset ℕ → ℝ) :
    expect U p (fun S => (if T ⊆ S then 1 else 0) * h S) =
      (∏ x ∈ T, p x) * expect (U \ T) p (fun B => h (T ∪ B)) := by
  classical
  have hU : U = T ∪ (U \ T) := (Finset.union_sdiff_of_subset hT).symm
  rw [hU, expect_union T (U \ T) Finset.disjoint_sdiff]
  rw [← hU]
  have h1 : ∀ A, A ⊆ T → expect (U \ T) p (fun B => (if T ⊆ A ∪ B then 1 else 0) * h (A ∪ B)) =
      if A = T then expect (U \ T) p (fun B => h (T ∪ B)) else 0 := by
    intro A hA
    by_cases hAT : A = T
    · rw [if_pos hAT, hAT]
      apply expect_congr
      intro B _
      rw [if_pos Finset.subset_union_left, one_mul]
    · rw [if_neg hAT]
      have : ∀ B, B ⊆ U \ T → (if T ⊆ A ∪ B then (1 : ℝ) else 0) * h (A ∪ B) = 0 := by
        intro B hB
        rw [if_neg, zero_mul]
        intro hsub
        apply hAT
        apply Finset.Subset.antisymm hA
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with h' | h'
        · exact h'
        · exact absurd hx (Finset.mem_sdiff.mp (hB h')).2
      rw [expect_congr this, expect_const]
  rw [expect_congr h1]
  unfold expect
  rw [Finset.sum_eq_single T]
  · simp only [if_pos rfl]
    unfold wt
    rw [Finset.sdiff_self, Finset.prod_empty, mul_one, if_pos trivial]
  · intro A _ hAT; simp only [if_neg hAT, mul_zero]
  · intro hT'; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl T)) hT'

/-- Expectation of the indicator of `T ⊆ S`. -/
theorem expect_indicator_one (U T : Finset ℕ) (hT : T ⊆ U) :
    expect U p (fun S => if T ⊆ S then (1 : ℝ) else 0) = ∏ x ∈ T, p x := by
  have := expect_indicator (p := p) U T hT (fun _ => 1)
  simp only [mul_one, expect_const] at this
  exact this

end PliegoProb
