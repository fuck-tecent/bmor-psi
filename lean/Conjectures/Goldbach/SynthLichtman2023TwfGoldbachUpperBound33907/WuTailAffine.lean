import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackBasic

/- SPDX-License-Identifier: Apache-2.0
   A rational certificate for the upper bound after reducing the level.
   All three branches share the same intercept and slope. -/

noncomputable section
namespace WuChen.Tail

def Certified (A B g h : ℝ) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧ d ^ 2 ≤ B * h ∧ (max 0 (1 - d)) ^ 2 ≤ A * (g + 1)

def shiftSlope (x : ℝ) : ℝ := 3 * (2 * x - 3) / (4 * (x - 1))

def finalSlope (x : ℝ) : ℝ := 6 * (x - 2) / (x - 1)

structure Price (x g h : ℝ) : Prop where
  left : 2 < x
  intercept : 0 ≤ g
  slope : 0 ≤ h
  cap : Certified (9473 / 10000) (33 / 100000) g h
  shift : Certified (shiftSlope x) (54 / 100000) g h
  last : Certified (finalSlope x) (215 / 100000) g h

variable {A B R g h x t : ℝ}

theorem Certified.bound (q : Certified A B g h) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 ≤ R) : R ≤ (A * R + B) * (g + 1 + h * R) := by
  obtain ⟨d, _, hd, he⟩ := q
  let w := max 0 (1 - d)
  have hw : 1 ≤ w + d := by
    dsimp [w]
    linarith [le_max_right (0 : ℝ) (1 - d)]
  have hw' : 0 ≤ (w + d) ^ 2 - 1 := by nlinarith
  have ha : 0 ≤ A * (g + 1) - w ^ 2 := sub_nonneg.mpr he
  have hb : 0 ≤ B * h - d ^ 2 := sub_nonneg.mpr hd
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < A * B by positivity)
  calc
    0 ≤ ((A * (g + 1) - w ^ 2) * B + (B * h - d ^ 2) * A * R) * (A * R + B)
          + (w * B - d * A * R) ^ 2 + A * B * R * ((w + d) ^ 2 - 1) := by positivity
    _ = _ := by ring

theorem Price.level_bound (q : Price x g h) (ht : 0 < t) (hx : (x - 1) * t ≤ R) :
    R / (g + 1 + h * R) ≤ Pack.lowLevel R t := by
  have hg := q.intercept
  have hh := q.slope
  have hu := q.left
  have hu' : 0 < x - 1 := by linarith
  have hr : 0 < R := lt_of_lt_of_le (mul_pos hu' ht) hx
  have hc : 0 < g + 1 + h * R := by positivity
  have hs : 0 < shiftSlope x := div_pos (by linarith) (by linarith)
  have hf : 0 < finalSlope x := div_pos (by linarith) hu'
  have hs' : shiftSlope x * R ≤ 3 / 2 * R - 3 / 4 * t := by
    unfold shiftSlope
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 4 * (x - 1))]
    nlinarith
  have hf' : finalSlope x * R ≤ 6 * (R - t) := by
    unfold finalSlope
    rw [div_mul_eq_mul_div, div_le_iff₀ hu']
    nlinarith
  unfold Pack.lowLevel Pack.baseLevel
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact (div_le_iff₀ hc).mpr
      (le_mul_of_one_le_right hr.le (by linarith [mul_nonneg hh hr.le]))
  · exact (div_le_iff₀ hc).mpr (q.cap.bound (by norm_num) (by norm_num) hr.le)
  · refine (div_le_iff₀ hc).mpr ((q.shift.bound hs (by norm_num) hr.le).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hc.le
  · refine (div_le_iff₀ hc).mpr ((q.last.bound hf (by norm_num) hr.le).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hc.le

theorem Price.ratio (q : Price x g h) (ht : 0 < t) (hx : (x - 1) * t ≤ R) :
    R / Pack.lowLevel R t - 1 ≤ g + h * R := by
  have hg := q.intercept
  have hh := q.slope
  have hu := q.left
  have hr : 0 < R := lt_of_lt_of_le (mul_pos (show 0 < x - 1 by linarith) ht) hx
  have hc : 0 < g + 1 + h * R := by positivity
  have hq := (div_le_iff₀ hc).mp (q.level_bound ht hx)
  have hl : 0 < Pack.lowLevel R t := lt_of_lt_of_le (by positivity) (q.level_bound ht hx)
  apply sub_le_iff_le_add.mpr
  rw [div_le_iff₀ hl]
  exact hq.trans_eq (by ring)

theorem Price.cost (q : Price x g h) (ht : 0 < t) (hx : (x - 1) * t ≤ R) (ε : ℝ) :
    4 / Pack.lowLevel R t - (4 - 4 * ε) / R ≤ 4 * (g + ε) / R + 4 * h := by
  have hu := q.left
  have hr : 0 < R := lt_of_lt_of_le (mul_pos (show 0 < x - 1 by linarith) ht) hx
  have hh := q.ratio ht hx
  apply le_of_mul_le_mul_right _ hr
  rw [sub_mul, add_mul, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne']
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

end WuChen.Tail
