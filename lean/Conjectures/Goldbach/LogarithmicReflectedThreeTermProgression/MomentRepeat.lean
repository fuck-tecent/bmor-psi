import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentDefs

/-! A repeated value costs only one extra power of the pointwise bound. -/

noncomputable section
namespace ShortAP
open Filter Finset
open scoped BigOperators Topology Asymptotics ComplexConjugate


namespace Patterns
variable {ι β γ : Type} [Fintype β] [DecidableEq β] {q : ℕ} [NeZero q]
    {M : ℝ} {Ω : Finset ι} {w : ι → ZMod q → ℝ} {δ : ℝ}

omit [Fintype β] [NeZero q] in
theorem prod_image_le (f : β → ZMod q) (a : ZMod q → ℝ)
    (ha : ∀ z, 0 ≤ a z ∧ a z ≤ M) (t : Finset β) :
    ∏ j ∈ t, a (f j) ≤ M ^ (t.card - (t.image f).card) * ∏ z ∈ t.image f, a z := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj, image_insert]
    have hM := (ha (f j)).1.trans (ha (f j)).2
    have hc : (t.image f).card ≤ t.card := card_image_le
    by_cases hz : f j ∈ t.image f
    · rw [insert_eq_of_mem hz, show t.card+1 - (t.image f).card =
          t.card - (t.image f).card + 1 by omega, pow_succ', mul_assoc]
      exact mul_le_mul (ha _).2 ih (prod_nonneg fun _ _ => (ha _).1) hM
    · rw [prod_insert hz, card_insert_of_notMem hz, Nat.add_sub_add_right, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ih (ha _).1

omit [NeZero q] in
theorem repeats_le (f : β → ZMod q) (t : Finset β) :
    t.card - (t.image f).card ≤ Fintype.card β - (univ.image f).card := by
  have he : univ.image f = t.image f ∪ (univ \ t).image f := by
    rw [← image_union,union_sdiff_of_subset (subset_univ _)]
  have hc := card_union_le (t.image f) ((univ \ t).image f)
  have ht : ((univ \ t).image f).card ≤ (univ \ t).card := card_image_le
  rw [card_sdiff_of_subset (subset_univ t),card_univ] at ht
  rw [he]
  have hcard := card_le_univ t
  omega

omit [NeZero q] in
theorem product_upper (hM : 1 ≤ M) (hw : ∀ i ∈ Ω, ∀ z, 0 ≤ w i z ∧ w i z ≤ M)
    (hm : ∀ s : Finset (ZMod q), s.card ≤ 12 → |(𝔼 i ∈ Ω, ∏ z ∈ s, w i z) - 1| ≤ δ)
    (hδ : δ ≤ 1) (hβ : Fintype.card β ≤ 12) (g : γ → β → ZMod q) (x : γ) (t : Finset β) :
    (𝔼 i ∈ Ω, ∏ j ∈ t, w i (g x j)) ≤ M^(loss g x) * 2 := by
  have hp : 0 ≤ M := by linarith
  have hc := (card_image_le (f:=g x) (s:=t)).trans ((card_le_univ _).trans hβ)
  calc
    _ ≤ 𝔼 i ∈ Ω, M^(loss g x) * ∏ z ∈ t.image (g x), w i z := by
      refine expect_le_expect fun i hi => (prod_image_le _ _ (hw i hi) t).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (repeats_le (g x) t))
        (prod_nonneg fun _ _ => (hw i hi _).1)
    _ ≤ _ := by
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hm _ hc)).2]) (by positivity)

end Patterns

end ShortAP
