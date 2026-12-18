import Conjectures.Cuts.Refute20a9f61063251284452456cd.Scale

noncomputable section
namespace Shift20.Dir
open MeasureTheory Finset

theorem sum_shells {m : ℕ} {u C : ℝ} (hm : 0 < m) (hu : 1 ≤ u) (hc : 0 ≤ C)
    (f : ℝ → ℝ) (hf : Continuous f) (_hn : ∀ s, 0 ≤ f s)
    (hb : ∀ (s : ℝ), |s| ≤ 14 → ∀ (j : ℕ), shell m u j s → f s ≤ C * level m u j) :
    (∫ s in Set.Icc (-14:ℝ) 14, f s) ≤ 28 * m * C := by
  let A (j : ℕ) := Set.Icc (-14 / level m u j) (14 / level m u j)
  let g (j : ℕ) := (A j).indicator (fun _ => C * level m u j)
  have hl (j : ℕ) : 0 < level m u j := lt_of_lt_of_le zero_lt_one (level_ge hu m j)
  have hg (j : ℕ) (_ : j ∈ range m) : Integrable (g j) volume :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hn' (j : ℕ) (s : ℝ) : 0 ≤ g j s :=
    Set.indicator_nonneg (fun _ _ => mul_nonneg hc (hl _).le) _
  rw [← integral_indicator measurableSet_Icc]
  calc
    _ ≤ ∫ s, ∑ j ∈ range m, g j s := by
      refine integral_mono ((hf.integrableOn_Icc).integrable_indicator measurableSet_Icc)
        (integrable_finsetSum _ hg) (fun s => ?_)
      by_cases h : s ∈ Set.Icc (-14:ℝ) 14
      · rw [Set.indicator_of_mem h]
        have h' := abs_le.mpr h
        obtain ⟨j,hj⟩ := shell_exists hm u s
        refine le_trans ?_ (single_le_sum (f := fun i => g i s)
          (fun i _ => hn' i s) (mem_range.mpr hj.1))
        rw [show g j s = C * level m u j from Set.indicator_of_mem (shell_mem hu hj h') _]
        exact hb _ h' _ hj
      · rw [Set.indicator_of_notMem h]
        exact sum_nonneg fun j _ => hn' j s
    _ = ∑ _j ∈ range m, 28 * C := by
      rw [integral_finsetSum _ hg]
      refine sum_congr rfl fun j _ => ?_
      have h := hl j
      unfold g A
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
        smul_eq_mul, neg_div, max_eq_left (by linarith [show 0 < 14 / level m u j by positivity])]
      field_simp
      ring
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

end Shift20.Dir
