import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Weighted
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Primitives

noncomputable section

open Set MeasureTheory Finset
open scoped ENNReal

namespace AquilaSpline

def layer : ℕ → ℝ → ℝ
  | 0, x => if 1 ≤ x then 1/x else 0
  | k+1, x => if 1 ≤ x then (∫ t in (0:ℝ)..x-1, layer k t)/x else 0

theorem layer_nonneg (k : ℕ) (x : ℝ) : 0 ≤ layer k x := by
  induction k generalizing x with
  | zero =>
    by_cases hx : 1 ≤ x
    · simp only [layer, ite_eq_left hx]
      exact div_nonneg zero_le_one (by linarith)
    · simp [layer,hx]
  | succ k ih =>
    by_cases hx : 1 ≤ x
    · simp only [layer, ite_eq_left hx]
      exact div_nonneg
        (intervalIntegral.integral_nonneg_of_forall (sub_nonneg.mpr hx) ih) (by linarith)
    · simp [layer,hx]

theorem layer_regular (k : ℕ) : Measurable (layer k) ∧ ∀ x, layer k x ≤ 1 := by
  induction k with
  | zero =>
    refine ⟨Measurable.ite measurableSet_Ici (measurable_const.div measurable_id) measurable_const, fun x ↦ ?_⟩
    by_cases hx : 1 ≤ x
    · simp only [layer, ite_eq_left hx]
      exact (div_le_one (by linarith)).mpr hx
    · simp [layer, hx]
  | succ k ih =>
    have hb : boundedField (layer k) := ⟨ih.1,1,fun x ↦ by simpa [abs_of_nonneg (layer_nonneg k x)] using ih.2 x⟩
    have hp := intervalIntegral.continuous_primitive hb.interval (0 : ℝ)
    refine ⟨Measurable.ite measurableSet_Ici
      ((hp.measurable.comp (measurable_id.sub measurable_const)).div measurable_id) measurable_const,
      fun x ↦ ?_⟩
    by_cases hx : 1 ≤ x
    · simp only [layer, ite_eq_left hx]
      apply (div_le_one (by linarith)).mpr
      have hi := intervalIntegral.integral_mono_on (a := (0:ℝ)) (b := x-1)
        (g := fun _ ↦ (1:ℝ)) (by linarith) (hb.interval 0 (x-1))
        intervalIntegrable_const (fun x _ ↦ ih.2 x)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using
        hi.trans (show (∫ _ : ℝ in 0..x-1, (1:ℝ)) ≤ x by simp)
    · simp [layer,hx]

theorem layer_bounded (k : ℕ) : boundedField (layer k) :=
  ⟨(layer_regular k).1,1, fun x ↦ by rw [abs_of_nonneg (layer_nonneg k x)]; exact (layer_regular k).2 x⟩

theorem layer_vanish (k : ℕ) {x : ℝ} (hx : x < (k+1 : ℕ)) : layer k x = 0 := by
  induction k generalizing x with
  | zero =>
    have h : x < 1 := by simpa using hx
    simp [layer, not_le_of_gt h]
  | succ k ih =>
    by_cases hh : 1 ≤ x
    · have he : ∀ t ∈ uIcc (0 : ℝ) (x-1), layer k t = 0 := by
        rw [uIcc_of_le (sub_nonneg.mpr hh)]
        intro t ht
        apply ih
        push_cast at hx ⊢
        linarith [ht.2]
      simp only [layer, ite_eq_left hh]
      rw [intervalIntegral.integral_congr he]
      simp
    · simp [layer,hh]

def accum (k : ℕ) (x : ℝ) := ∫ t in (0 : ℝ)..x, layer k t

theorem accum_continuous (k : ℕ) : Continuous (accum k) :=
  intervalIntegral.continuous_primitive (layer_bounded k).interval 0

theorem accum_vanish (k : ℕ) {x : ℝ} (hx : x < (k+1 : ℕ)) : accum k x = 0 := by
  apply Eq.trans (intervalIntegral.integral_congr (g := fun _ ↦ 0) ?_) (by simp)
  intro t ht
  apply layer_vanish
  exact ht.2.trans_lt (max_lt (by positivity) hx)

theorem accum_nonneg (k : ℕ) (x : ℝ) : 0 ≤ accum k x := by
  rcases le_or_gt 0 x with h | h
  · exact intervalIntegral.integral_nonneg_of_forall h (layer_nonneg k)
  · rw [accum_vanish k (lt_trans h (by positivity))]

theorem layer_continuousAt (k : ℕ) {x : ℝ} (hx : 1 < x) : ContinuousAt (layer k) x := by
  induction k with
  | zero =>
    have hc : ContinuousAt (fun y : ℝ ↦ 1/y) x := continuousAt_const.div continuousAt_id (by change x ≠ 0; linarith)
    exact hc.congr_of_eventuallyEq
      ((lt_mem_nhds hx).mono (fun y hy ↦ by simp [layer, hy.le]))
  | succ k ih =>
    have hc : ContinuousAt (fun y : ℝ ↦ accum k (y-1)/y) x :=
      (((accum_continuous k).comp (continuous_id.sub continuous_const)).continuousAt).div
        continuousAt_id (by linarith)
    exact hc.congr_of_eventuallyEq ((lt_mem_nhds hx).mono (fun y hy ↦ by simp [layer, accum, hy.le]))

theorem accum_hasDerivAt (k : ℕ) {x : ℝ} (hx : 1 < x) : HasDerivAt (accum k) (layer k x) x :=
  intervalIntegral.integral_hasDerivAt_right ((layer_bounded k).interval 0 x)
    (layer_regular k).1.stronglyMeasurable.stronglyMeasurableAtFilter (layer_continuousAt k hx)

end AquilaSpline
