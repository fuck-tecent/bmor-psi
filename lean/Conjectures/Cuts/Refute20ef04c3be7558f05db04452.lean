import Mathlib

theorem Conjectures.Cuts.Refute20ef04c3be7558f05db04452 : ¬ (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ ⊤ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    ∃ W, Small W ∧ 0 < ‖D W 1‖) := by
  rintro ⟨W, ⟨hw, _⟩, h⟩
  have hz : W = fun _ => (0 : ℂ) := by
    apply (hw.1.analyticOnNhd (s := Set.univ)).eq_of_eventuallyEq
      analyticOnNhd_const (z₀ := -1)
    filter_upwards [gt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with x hx
    exact image_eq_zero_of_notMem_tsupport fun h => (not_lt_of_ge hx.le) (hw.2.2 h)
  subst W
  simp at h
