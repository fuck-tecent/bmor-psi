import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace RivatSargos2001

open Finset

private theorem small_factors_subset {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) {α : ℝ} (ha : 0 < α) (s : Finset ι) (hs : ∀ i ∈ s, w i ≤ α)
    (htot : α ≤ ∑ i ∈ s, w i) :
    ∃ t ⊆ s, α ≤ ∑ i ∈ t, w i ∧ (∑ i ∈ t, w i) ≤ 2*α := by
  induction s using Finset.induction_on with
  | empty => simp at htot; linarith
  | @insert i s hi ih =>
    by_cases h : α ≤ ∑ j ∈ s, w j
    · obtain ⟨t, ht, h₁, h₂⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj)) h
      exact ⟨t, ht.trans (subset_insert _ _), h₁, h₂⟩
    · refine ⟨insert i s, le_rfl, htot, ?_⟩
      rw [sum_insert hi]
      linarith only [hs i (mem_insert_self ..), lt_of_not_ge h]

/-- Section 4 groups the logarithms of the dyadic factors. A marked factor
    is a truncated Möbius variable and has size at most 1/5. The last two
    cases supply a free summation variable for Type I estimates. -/
theorem heath_brown_factor_grouping {ι : Type*} (s : Finset ι) (w : ι → ℝ) (marked : ι → Prop)
    {α : ℝ} (ha : 1/10 ≤ α) (ha' : α ≤ 1/6) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (hmark : ∀ i ∈ s, marked i → w i ≤ 1/5) :
    (∃ t ⊆ s, α ≤ ∑ i ∈ t, w i ∧ (∑ i ∈ t, w i) ≤ 2*α) ∨
      (∃ i ∈ s, ¬marked i ∧ 2*α < w i ∧ w i ≤ 1/3) ∨
      (∃ i ∈ s, ¬marked i ∧ (1-α)/2 ≤ w i) := by
  classical
  by_cases hmid : ∃ i ∈ s, α ≤ w i ∧ w i ≤ 2*α
  · obtain ⟨i, hi, h₁, h₂⟩ := hmid
    exact Or.inl ⟨{i}, singleton_subset_iff.mpr hi, by simpa using h₁, by simpa using h₂⟩
  let small := s.filter (fun i => w i ≤ α)
  let large := s.filter (fun i => ¬ w i ≤ α)
  have parts : (∑ i ∈ small, w i) + (∑ i ∈ large, w i) = 1 :=
    (sum_filter_add_sum_filter_not s (fun i => w i ≤ α) w).trans hsum
  by_cases hsmall : α ≤ ∑ i ∈ small, w i
  · obtain ⟨t, ht, h₁, h₂⟩ := small_factors_subset w (by linarith : 0 < α)
      small (fun i hi => (mem_filter.mp hi).2) hsmall
    exact Or.inl ⟨t, ht.trans (filter_subset _ _), h₁, h₂⟩
  have big (i : ι) (hi : i ∈ large) : 2*α < w i := by
    obtain ⟨his, him⟩ := mem_filter.mp hi
    exact lt_of_not_ge (fun h => hmid ⟨i, his, (lt_of_not_ge him).le, h⟩)
  have unmarked (i : ι) (hi : i ∈ large) : ¬marked i := by
    intro him
    have hm := hmark i (mem_filter.mp hi).1 him
    linarith only [hm, big i hi, ha]
  have hspos : 1-α < ∑ i ∈ large, w i := by linarith only [parts, lt_of_not_ge hsmall]
  have hne : large.Nonempty := by
    by_contra! hempty
    rw [hempty, sum_empty] at hspos
    linarith
  by_cases hm : ∃ i ∈ large, w i ≤ 1/3
  · obtain ⟨i, hi, hw'⟩ := hm
    exact Or.inr (Or.inl ⟨i, (mem_filter.mp hi).1, unmarked i hi, big i hi, hw'⟩)
  have hlower := Finset.sum_lt_sum_of_nonempty hne (fun i hi => lt_of_not_ge (fun h => hm ⟨i,hi,h⟩))
  have hsmall0 : 0 ≤ ∑ i ∈ small, w i := sum_nonneg (fun i hi => hw i (mem_filter.mp hi).1)
  have hcard : (large.card : ℝ) < 3 := by
    simp only [sum_const, nsmul_eq_mul] at hlower
    linarith only [hlower, hsmall0, parts]
  have hcardN : large.card < 3 := by exact_mod_cast hcard
  have hc : (large.card : ℝ) ≤ 2 := by exact_mod_cast (show large.card ≤ 2 by omega)
  right; right
  by_contra! hall
  have hup : (∑ i ∈ large, w i) ≤ ∑ _ ∈ large, (1-α)/2 := by
    apply sum_le_sum; intro i hi
    exact (hall i (mem_filter.mp hi).1 (unmarked i hi)).le
  simp only [sum_const, nsmul_eq_mul] at hup
  have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ (1-α)/2 by linarith)
  linarith only [hup, hmul, hspos]

end RivatSargos2001

