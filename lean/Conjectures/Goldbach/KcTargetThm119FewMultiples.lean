import Conjectures.Goldbach.KcTargetThm119FewMultiples.Counting

theorem Conjectures.Goldbach.KcTargetThm119FewMultiples : (∀ W : ℝ, 1 ≤ W → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
  ∃ E : Finset ℕ,
    (E.card : ℝ) ≤ (Real.log X) ^ (85000000 : ℝ) ∧
    (∀ e ∈ E, (Real.log X) ^ W < (e : ℝ)) ∧
    ∀ N : ℕ, (X : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X → Even N → (∀ e ∈ E, ¬ (e ∣ N)) →
      ∃ (p q : ℕ) (r : Fin 7 → ℕ),
        Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
        (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
        N = p + (∏ i : Fin 7, r i) * q) := by
  intro W _hW
  obtain ⟨T, hT⟩ := GoldbachFewMultiples.Counting.seven_repr
  refine ⟨max (T : ℝ) 1, ?_⟩
  intro X hX
  have hx : 1 ≤ X := (le_max_right _ _).trans hX
  refine ⟨∅, ?_, by simp, ?_⟩
  · simpa only [Finset.card_empty, Nat.cast_zero] using
      Real.rpow_nonneg (Real.log_nonneg hx) (85000000 : ℝ)
  · intro N hXN _hNX heven _hE
    have hTN : (T : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans (hX.trans hXN)
    exact hT N (by exact_mod_cast hTN) heven
