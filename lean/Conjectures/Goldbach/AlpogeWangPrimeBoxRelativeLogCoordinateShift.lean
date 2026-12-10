import Mathlib

private lemma div_le_div_of_nonneg_right' {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    a / c ≤ b / c :=
  div_le_div_of_nonneg_right hab hc

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxRelativeLogCoordinateShift : (by
  classical
  exact
    ∀ (X n p : ℝ), 4 < X → X/4 ≤ n → n ≤ X → 1 ≤ p → p ≤ n →
      |Real.log p/Real.log n - Real.log p/Real.log X| ≤
        Real.log 4/Real.log X) := by
  classical
  intro X n p hX hnX hnleX hp1 hpn
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hXpos : 0 < X := lt_trans h4pos hX
  have hX1 : (1 : ℝ) < X := lt_trans (by norm_num : (1 : ℝ) < 4) hX
  have hlogXpos : 0 < Real.log X := Real.log_pos hX1
  have hX4 : (1 : ℝ) < X / 4 := (one_lt_div₀ h4pos).2 hX
  have hn1 : (1 : ℝ) < n := lt_of_lt_of_le hX4 hnX
  have hnpos : 0 < n := lt_trans zero_lt_one hn1
  have hlognpos : 0 < Real.log n := Real.log_pos hn1
  have hppos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hlogp_nonneg : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hlogp_le : Real.log p ≤ Real.log n := Real.log_le_log hppos hpn
  have hlogn_le : Real.log n ≤ Real.log X := Real.log_le_log hnpos hnleX
  have hnum_nonneg : 0 ≤ Real.log X - Real.log n := sub_nonneg.mpr hlogn_le
  have hden_pos : 0 < Real.log n * Real.log X := mul_pos hlognpos hlogXpos
  have hX4pos : 0 < X / 4 := div_pos hXpos h4pos
  have hlog_ge : Real.log (X / 4) ≤ Real.log n := Real.log_le_log hX4pos hnX
  have hlog_div : Real.log (X / 4) = Real.log X - Real.log 4 :=
    Real.log_div (ne_of_gt hXpos) (by norm_num)
  have hdiff :
      Real.log p / Real.log n - Real.log p / Real.log X =
        Real.log p * (Real.log X - Real.log n) / (Real.log n * Real.log X) := by
    rw [div_sub_div (Real.log p) (Real.log p) (ne_of_gt hlognpos) (ne_of_gt hlogXpos)]
    congr 1
    ring
  have hdiff_nonneg :
      0 ≤ Real.log p / Real.log n - Real.log p / Real.log X := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg hlogp_nonneg hnum_nonneg) (le_of_lt hden_pos)
  have hstep1 :
      Real.log p * (Real.log X - Real.log n) / (Real.log n * Real.log X) ≤
        Real.log n * (Real.log X - Real.log n) / (Real.log n * Real.log X) :=
    div_le_div_of_nonneg_right'
      (mul_le_mul_of_nonneg_right hlogp_le hnum_nonneg) (le_of_lt hden_pos)
  have hcancel :
      Real.log n * (Real.log X - Real.log n) / (Real.log n * Real.log X) =
        (Real.log X - Real.log n) / Real.log X := by
    field_simp [ne_of_gt hlognpos, ne_of_gt hlogXpos]
  have hstep2 :
      (Real.log X - Real.log n) / Real.log X ≤ Real.log 4 / Real.log X := by
    refine div_le_div_of_nonneg_right' ?_ (le_of_lt hlogXpos)
    have hge' : Real.log X - Real.log 4 ≤ Real.log n := by
      rw [← hlog_div]
      exact hlog_ge
    linarith
  rw [abs_of_nonneg hdiff_nonneg, hdiff]
  exact le_trans hstep1 (by rw [hcancel]; exact hstep2)
