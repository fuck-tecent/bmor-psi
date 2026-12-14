import Mathlib

theorem Conjectures.Goldbach.SynthB53HardyLittlewoodSingularSeriesFactorAmplification : (letI := Classical.propDecidable;
∀ (S : Finset ℕ), (∀ p ∈ S, 3 ≤ p) →
  let A : ℝ := S.prod (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))
  (1 ≤ A) ∧
  (S.Nonempty → 1 < A) ∧
  (1 + S.sum (fun p => 1 / ((p : ℝ) - 2)) ≤ A) ∧
  (A ≤ (2 : ℝ) ^ S.card)) := by
  intro S hS A
  dsimp only [A]
  clear A
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hp3 : 3 ≤ p := hS p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, 3 ≤ q := fun q hq =>
      hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨h₁, _, hsum, hpow⟩ := ih hT
    have hr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hd : 0 < (p : ℝ) - 2 := by linarith
    have he : 0 < 1 / ((p : ℝ) - 2) := one_div_pos.mpr hd
    have hf : ((p : ℝ) - 1) / ((p : ℝ) - 2) =
        1 + 1 / ((p : ℝ) - 2) := by
      field_simp <;> ring
    have hu : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
      apply (div_le_iff₀ hd).2
      linarith
    simp only [Finset.prod_insert hp, Finset.sum_insert hp, Finset.card_insert_of_notMem hp,
      pow_succ]
    have hs : 1 < ((p : ℝ) - 1) / ((p : ℝ) - 2) *
        T.prod (fun q => ((q : ℝ) - 1) / ((q : ℝ) - 2)) := by
      rw [hf, add_mul, one_mul]
      linarith [mul_pos he (lt_of_lt_of_le zero_lt_one h₁)]
    refine ⟨hs.le, fun _ => hs, ?_, ?_⟩
    · rw [hf, add_mul, one_mul]
      linarith [mul_le_mul_of_nonneg_left h₁ he.le]
    · rw [mul_comm ((2 : ℝ) ^ T.card)]
      exact mul_le_mul hu hpow (le_trans zero_le_one h₁) (by norm_num)
