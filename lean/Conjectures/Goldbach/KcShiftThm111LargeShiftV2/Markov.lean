import Mathlib

namespace KcT111

theorem markov {S : Finset ℕ} {x M : ℝ} (hx : 0 ≤ x) (err : ℕ → ℝ → ℝ → ℝ) (τ : ℕ → ℝ)
    (herr : ∀ a u v, 0 ≤ err a u v)
    (hsum : ∀ u v : ℕ → ℝ, (∀ a ∈ S, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
      ∑ a ∈ S, err a (u a) (v a) ≤ M) :
    ∃ E : Finset ℕ, E ⊆ S ∧ ∑ a ∈ E, τ a ≤ M ∧
      ∀ a ∈ S, a ∉ E → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x → err a u v ≤ τ a := by
  classical
  let P : ℕ → Prop := fun a => ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ x ∧ τ a < err a u v
  let W : ℕ → ℝ × ℝ := fun a => if h : P a then
    (Classical.choose h, Classical.choose (Classical.choose_spec h)) else (0, 0)
  have hW : ∀ a, P a →
      0 ≤ (W a).1 ∧ (W a).1 ≤ (W a).2 ∧ (W a).2 ≤ x ∧ τ a < err a (W a).1 (W a).2 := by
    intro a h
    have e : W a = (Classical.choose h, Classical.choose (Classical.choose_spec h)) := dif_pos h
    rw [e]
    exact Classical.choose_spec (Classical.choose_spec h)
  have hW0 : ∀ a, ¬ P a → W a = (0, 0) := fun a h => dif_neg h
  have hadm : ∀ a ∈ S, 0 ≤ (W a).1 ∧ (W a).1 ≤ (W a).2 ∧ (W a).2 ≤ x := by
    intro a _
    by_cases h : P a
    · exact ⟨(hW a h).1, (hW a h).2.1, (hW a h).2.2.1⟩
    · rw [hW0 a h]
      exact ⟨le_refl _, le_refl _, hx⟩
  have hs := hsum (fun a => (W a).1) (fun a => (W a).2) hadm
  refine ⟨S.filter P, Finset.filter_subset _ _, ?_, ?_⟩
  · calc ∑ a ∈ S.filter P, τ a ≤ ∑ a ∈ S.filter P, err a (W a).1 (W a).2 := by
          apply Finset.sum_le_sum
          intro a ha
          exact (hW a (Finset.mem_filter.mp ha).2).2.2.2.le
      _ ≤ ∑ a ∈ S, err a (W a).1 (W a).2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun a _ _ => herr _ _ _)
      _ ≤ M := hs
  · intro a ha haE u v hu huv hv
    by_contra hlt
    exact haE (Finset.mem_filter.mpr ⟨ha, u, v, hu, huv, hv, lt_of_not_ge hlt⟩)

end KcT111
