import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set

theorem Conjectures.TriangleLogSaving.T022 : (∀ (H : ℝ), 1 < H →
  let K : ℝ → ℝ := fun d => ∫ h in Set.Icc (1 : ℝ) H, max 0 (h - d) / (h ^ 2)
  (∀ d : ℝ, 0 ≤ d → d ≤ 1 → K d = Real.log H - d * (1 - 1 / H)) ∧
  (∀ d : ℝ, 1 < d → d < H → K d = Real.log (H / d) - 1 + d / H) ∧
  (∀ d : ℝ, H ≤ d → K d = 0) ∧
  ContinuousOn K (Set.Ici 0) ∧
  (∀ d : ℝ, 0 ≤ d → 0 ≤ K d) ∧
  AntitoneOn K (Set.Ici 0)) := by
  intro H hH K
  have hpos : 0 < H := zero_lt_one.trans hH
  let g (d h : ℝ) := max 0 (h - d) / h ^ 2
  -- Clamp the breakpoint to the integration interval.  This also handles
  -- the cases in which either of the two pieces is empty.
  let a (d : ℝ) := min H (max 1 d)
  have h1 (d : ℝ) : 1 ≤ a d := le_min hH.le (le_max_left _ _)
  have ha (d : ℝ) : a d ≤ H := min_le_left _ _
  have hn (d : ℝ) : a d ≠ 0 := (zero_lt_one.trans_le (h1 d)).ne'
  have hc (d u v : ℝ) (hu : 1 ≤ u) : ContinuousOn (g d) (Icc u v) := by
    have num : Continuous (fun x : ℝ => max 0 (x - d)) :=
      continuous_const.max (continuous_id.sub continuous_const)
    have den : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
    have hne : ∀ x ∈ Icc u v, x ^ 2 ≠ 0 :=
      fun x hx => pow_ne_zero _ (zero_lt_one.trans_le (hu.trans hx.1)).ne'
    exact num.continuousOn.div den.continuousOn hne
  have formula (d : ℝ) :
      K d = (Real.log H + d / H) - (Real.log (a d) + d / a d) := by
    have left : IntervalIntegrable (g d) volume 1 (a d) :=
      (hc d 1 (a d) le_rfl).intervalIntegrable_of_Icc (h1 d)
    have right : IntervalIntegrable (g d) volume (a d) H :=
      (hc d (a d) H (h1 d)).intervalIntegrable_of_Icc (ha d)
    have hz : (∫ x in (1 : ℝ)..a d, g d x) = 0 := by
      have hd : ∀ x ∈ Ioo 1 (a d), HasDerivAt (fun _ : ℝ => (0 : ℝ)) (g d x) x := by
        intro x hx
        have hxd : x < d :=
          (lt_max_iff.mp (hx.2.trans_le (min_le_right _ _))).resolve_left hx.1.not_gt
        simpa only [g, max_eq_left (sub_nonpos.mpr hxd.le), zero_div] using
          (hasDerivAt_const x (0 : ℝ))
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (h1 d) continuousOn_const hd left
    change (∫ x in Icc 1 H, g d x) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hH.le,
      ← intervalIntegral.integral_add_adjacent_intervals left right, hz, zero_add]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x => Real.log x + d / x) (ha d) ?_ ?_ right
    · have hp : ∀ x ∈ Icc (a d) H, x ≠ 0 :=
        fun _ hx => (zero_lt_one.trans_le ((h1 d).trans hx.1)).ne'
      exact (continuousOn_id.log hp).add (continuousOn_const.div continuousOn_id hp)
    · intro x hx
      have hx0 : x ≠ 0 := (zero_lt_one.trans_le ((h1 d).trans hx.1.le)).ne'
      have hdx : d ≤ x := (le_max_right 1 d).trans
        ((min_lt_iff.mp hx.1).resolve_left hx.2.not_gt).le
      have e : g d x = x⁻¹ + (0 * x - d * 1) / x ^ 2 := by
        dsimp only [g]
        rw [max_eq_right (sub_nonneg.mpr hdx)]
        field_simp
        ring
      rw [e]
      exact (Real.hasDerivAt_log hx0).add
        ((hasDerivAt_const x d).div (hasDerivAt_id' x) hx0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d _ hd
    rw [formula, show a d = 1 by simp [a, max_eq_left hd, min_eq_right hH.le],
      Real.log_one, div_one]
    ring
  · intro d hd hdH
    rw [formula, show a d = d by simp [a, max_eq_right hd.le, min_eq_right hdH.le],
      div_self (zero_lt_one.trans hd).ne', Real.log_div hpos.ne' (zero_lt_one.trans hd).ne']
    ring
  · intro d hd
    rw [formula, show a d = H from min_eq_left (hd.trans (le_max_right _ _)), sub_self]
  · have ca : Continuous a := continuous_const.min (continuous_const.max continuous_id)
    rw [show K = (fun d => (Real.log H + d / H) - (Real.log (a d) + d / a d)) from
      funext formula]
    exact ((continuous_const.add (continuous_id.div_const H)).sub
      ((ca.log hn).add (continuous_id.div ca hn))).continuousOn
  · intro d _
    exact setIntegral_nonneg measurableSet_Icc fun x _ =>
      div_nonneg (le_max_left _ _) (sq_nonneg x)
  · intro d _ e _ hde
    exact setIntegral_mono_on (hc e 1 H le_rfl).integrableOn_Icc
      (hc d 1 H le_rfl).integrableOn_Icc measurableSet_Icc fun x _ =>
        div_le_div_of_nonneg_right (max_le_max_left 0 (sub_le_sub_left hde x)) (sq_nonneg x)
