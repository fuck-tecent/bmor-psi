import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDefs

/-!
A periodic trapezoid of mean 8/M, centered by subtracting that mean.
The bound on its second moment uses only the support of the trapezoid.
-/

noncomputable section

open MeasureTheory
namespace Dwork.Tau.Mean.Geom

variable {M : ℝ}

theorem f_periodic (M : ℝ) : Function.Periodic (f M) 1 := by
  intro x
  simp [f, round_add_one, add_sub_add_right_eq_sub]

private theorem near_neg (x : ℝ) :
    |-x - (round (-x) : ℝ)| = |x - (round x : ℝ)| := by
  apply le_antisymm
  · have h := round_le (-x) (-round x)
    rw [Int.cast_neg, ← neg_sub', abs_neg] at h
    exact h
  · have h := round_le x (-round (-x))
    rw [Int.cast_neg, sub_neg_eq_add] at h
    rwa [← neg_add', abs_neg]

theorem f_even (M x : ℝ) : f M (-x) = f M x := by
  rw [f, f, near_neg]

theorem g_nonneg (M x : ℝ) : 0 ≤ g M x := by
  rw [g, f, sub_add_cancel]
  apply div_nonneg _ (by norm_num)
  exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)

theorem g_le_one (M x : ℝ) : g M x ≤ 1 := by
  rw [g, f, sub_add_cancel]
  generalize M * |x - (round x : ℝ)| = y
  grind

theorem g_one (hM : 16 ≤ M) {x : ℝ} (hx : |x| ≤ 3 / M) : g M x = 1 := by
  have hmp : 0 < M := by linarith
  have hr := (le_div_iff₀ hmp).mp ((round_le x 0).trans (by simpa using hx))
  rw [g, f, sub_add_cancel, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem g_support (hM : 16 ≤ M) {x : ℝ} (hx : g M x ≠ 0) :
    |x - (round x : ℝ)| ≤ 5 / M := by
  rw [le_div_iff₀ (by linarith : 0 < M)]
  by_contra! h
  apply hx
  rw [g, f, sub_add_cancel, max_eq_right (by linarith), max_eq_right (by linarith)]
  norm_num

theorem f_bound (hM : 16 ≤ M) (x : ℝ) : |f M x| ≤ 2 := by
  have hp : 0 < M := by linarith
  have hm : 8 / M ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have h := g_nonneg M x
  have hh := g_le_one M x
  unfold g at h hh
  rw [abs_le]
  constructor <;> linarith [show 0 < 8 / M by positivity]

private lemma near_le (x y : ℝ) :
    |x - (round x : ℝ)| ≤ |x-y| + |y - (round y : ℝ)| :=
  (round_le x (round y)).trans (abs_sub_le _ _ _)

private lemma max_diff (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  grind

private theorem bump_lip (M x y : ℝ) :
    |f M x - f M y| ≤ |M| * |x-y| := by
  have hl (b : ℝ) :
      |max (b-M*|x-(round x:ℝ)|) 0 - max (b-M*|y-(round y:ℝ)|) 0| ≤ |M| * |x-y| := by
    refine (max_diff _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr (by
      have h := near_le y x
      rw [abs_sub_comm y x] at h
      constructor <;> linarith [near_le x y])) (abs_nonneg _)
  unfold f
  rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [sub_sub_sub_comm]
  have ht := abs_sub _ _ |>.trans (add_le_add (hl 5) (hl 3))
  linarith

theorem f_lipschitz (hM : 16 ≤ M) (x y : ℝ) :
    |f M x - f M y| ≤ M * |x-y| := by
  simpa only [abs_of_nonneg (by linarith : 0 ≤ M)] using bump_lip M x y

theorem f_continuous (M : ℝ) : Continuous (f M) := by
  have hl : LipschitzWith ⟨|M|, abs_nonneg M⟩ (f M) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      exact bump_lip M x y
  exact hl.continuous

theorem f_measurable (M : ℝ) : Measurable (f M) := (f_continuous M).measurable

private lemma bump_middle (hM : 32 ≤ M) {x : ℝ} (hlo : 5 / M ≤ x)
    (hhi : x ≤ 1 - 5 / M) : |f M x| ^ 2 ≤ 8 / M := by
  have hp : 0 < M := by linarith
  have h5 : 0 < 5 / M := by positivity
  have hd : 5 / M ≤ |x - (round x : ℝ)| := by
    rw [abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact le_min hlo (by linarith)
  have hm := (div_le_iff₀ hp).mp hd
  have h8 : 8 / M ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  rw [f, max_eq_right (by linarith), max_eq_right (by linarith), sub_zero, zero_div,
    zero_sub, abs_neg, abs_of_pos (by positivity : 0 < 8 / M), sq]
  exact mul_le_of_le_one_right (by positivity) h8

theorem f_sq_integral (hM : 32 ≤ M) :
    (∫ x in Set.Ico (0:ℝ) 1, |f M x| ^ 2) ≤ 200 / M := by
  have hp : 0 < M := by linarith
  let b := 5 / M
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 / 2 := by unfold b; rw [div_le_iff₀ hp]; linarith
  let F (x : ℝ) := |f M x| ^ 2
  have hf : Continuous F := (f_continuous M).abs.pow 2
  have bound (x y z : ℝ) (h : x ≤ y) (hz : ∀ t ∈ Set.Icc x y, F t ≤ z) :
      (∫ t in x..y, F t) ≤ (y - x) * z := by
    have hv := intervalIntegral.integral_mono_on (μ := volume) h (hf.intervalIntegrable _ _)
      (intervalIntegrable_const (c := z)) hz
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hv
  have hh (x : ℝ) : F x ≤ 4 := by
    calc
      F x ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (f_bound (by linarith) x) 2
      _ = _ := by norm_num
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change (∫ t in (0:ℝ)..1, F t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 b)
    (hf.intervalIntegrable b 1), ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable b (1-b)) (hf.intervalIntegrable (1-b) 1)]
  refine le_trans (add_le_add (bound 0 b 4 hb.le fun t _ => hh t)
    (add_le_add (bound b (1-b) (8/M) (by linarith) fun _ ht => bump_middle hM ht.1 ht.2)
      (bound (1-b) 1 4 (by linarith) fun t _ => hh t))) ?_
  unfold b
  field_simp
  linarith

end Dwork.Tau.Mean.Geom
