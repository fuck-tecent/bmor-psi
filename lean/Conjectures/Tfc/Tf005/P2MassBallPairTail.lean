import Conjectures.Tfc.Tf005.P2MassBallPairRadius

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual finite exterior-cap representation

Finite product Fubini in the reverse order identifies the total near
volume: every unit ball around a point of B(0,r) lies in B(0,r+1).
The actual polar normalization then pays the total radial cap integral.
Splitting this genuinely integrable interval gives DYY (4.36) for the
literal normalized ball-pair I, without an assumed convolution mass,
tail representation, derivative, or Hessian.
-/

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def exteriorCapPrimitive (N : ℕ) (r R : ℝ) : ℝ :=
  ∫ s in R..(r + 1), s ^ N * ballCapVolume N r 1 s

theorem ballPairNear_total_row {N : ℕ} {r : ℝ} (hr : 0 < r) (y : Space N) :
    (∫ x, (ballPairNearSet N (r + 1) r).indicator (fun _ => (1 : ℝ)) (x, y)
      ∂lebesgue N) =
        (Metric.ball (0 : Space N) r).indicator (fun _ => unitBallMass N) y := by
  classical
  by_cases hy : y ∈ Metric.ball (0 : Space N) r
  · rw [indicator_of_mem hy]
    have hynorm : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    have heq : (fun x => (ballPairNearSet N (r + 1) r).indicator
        (fun _ => (1 : ℝ)) (x, y)) = (Metric.ball y 1).indicator (fun _ => (1 : ℝ)) := by
      funext x
      have hmem : (x, y) ∈ ballPairNearSet N (r + 1) r ↔ x ∈ Metric.ball y 1 := by
        constructor
        · intro h
          have hxy := h.2
          change ‖x - y‖ < 1 at hxy
          simpa only [Metric.mem_ball, dist_eq_norm] using hxy
        · intro h
          have hxy : ‖x - y‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using h
          have hxn : ‖x‖ < r + 1 := by
            have hnorm : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
              simpa only [sub_add_cancel] using norm_add_le (x - y) y
            linarith
          have hx : x ∈ Metric.ball (0 : Space N) (r + 1) := by
            simpa only [Metric.mem_ball, dist_zero_right] using hxn
          exact ⟨⟨hx, hy⟩, hxy⟩
      by_cases hx : x ∈ Metric.ball y 1
      · simp only [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
      · have hout : (x, y) ∉ ballPairNearSet N (r + 1) r := fun h => hx (hmem.mp h)
        simp only [indicator_of_notMem hx, indicator_of_notMem hout]
    rw [heq]
    have hm := Measure.addHaar_ball_of_pos (lebesgue N) y (zero_lt_one : (0 : ℝ) < 1)
    have hreal : (lebesgue N).real (Metric.ball y 1) = unitBallMass N := by
      simpa [measureReal_def, unitBallMass] using congrArg ENNReal.toReal hm
    exact (integral_indicator_one measurableSet_ball).trans hreal
  · rw [indicator_of_notMem hy]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    have hmem : (x, y) ∉ ballPairNearSet N (r + 1) r := by
      intro h
      have h3 : y ∈ Metric.ball (0 : Space N) r := by
        have h4 : x ∈ Metric.ball (0 : Space N) (r + 1) ∧
            y ∈ Metric.ball (0 : Space N) r := by
          simpa only [ballPairNearSet, ballPairDomain, mem_inter_iff, Set.mem_prod,
            mem_setOf_eq] using h.1
        exact h4.2
      exact hy h3
    simpa only [Pi.zero_apply] using
      (indicator_of_notMem (s := ballPairNearSet N (r + 1) r) (f := fun _ => (1 : ℝ)) hmem)

theorem ballPairNear_total {N : ℕ} {r : ℝ} (hr : 0 < r) :
    ((lebesgue N).prod (lebesgue N)).real (ballPairNearSet N (r + 1) r) =
      unitBallMass N ^ 2 * r ^ N := by
  have hi := ballPairNear_indicator_integrable N (r + 1) r
  calc
    _ = ∫ z, (ballPairNearSet N (r + 1) r).indicator (fun _ => (1 : ℝ)) z
        ∂((lebesgue N).prod (lebesgue N)) :=
      (integral_indicator_one (ballPairNearSet_measurable N (r + 1) r)).symm
    _ = ∫ y, ∫ x, (ballPairNearSet N (r + 1) r).indicator (fun _ => (1 : ℝ)) (x, y)
        ∂lebesgue N ∂lebesgue N := integral_prod_symm _ hi
    _ = ∫ y, (Metric.ball (0 : Space N) r).indicator (fun _ => unitBallMass N) y
        ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall (ballPairNear_total_row hr)
    _ = unitBallMass N ^ 2 * r ^ N := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        ball_real_mass hr]
      ring

theorem radialCapPrimitive_total (N : ℕ) {r : ℝ} (hr : 0 < r) :
    radialCapPrimitive N r (r + 1) =
      unitBallMass (N + 1) * r ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := by
  have h := ballPairNear_eq_radial_cap N (r + 1) r
  rw [ballPairNear_total hr] at h
  have hR : 0 < r + 1 := add_pos hr zero_lt_one
  have hj : (∫ s in Ioo (0 : ℝ) (r + 1), s ^ N * ballCapVolume N r 1 s) =
      radialCapPrimitive N r (r + 1) := by
    unfold radialCapPrimitive
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  rw [hj] at h
  have hn : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  apply (eq_div_iff hn.ne').mpr
  apply mul_left_cancel₀ (unitBallMass_pos (N + 1)).ne'
  calc
    _ = ((N + 1 : ℕ) : ℝ) * unitBallMass (N + 1) * radialCapPrimitive N r (r + 1) := by ring
    _ = unitBallMass (N + 1) ^ 2 * r ^ (N + 1) := h.symm
    _ = _ := by ring

theorem radialCapPrimitive_add_exterior {N : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    radialCapPrimitive N r R + exteriorCapPrimitive N r R =
      radialCapPrimitive N r (r + 1) := by
  have hI := radialCap_intervalIntegrable_pos N (add_pos hr zero_lt_one) r
  have hleft := radialCap_intervalIntegrable_pos N hR r
  have hright := hI.mono_set (by
    rw [uIcc_of_le hupp.le, uIcc_of_le (add_pos hr zero_lt_one).le]
    exact fun s hs => ⟨hR.le.trans hs.1, hs.2⟩)
  exact intervalIntegral.integral_add_adjacent_intervals hleft hright

/-- DYY (4.36), with its normalization derived from the actual product
measure. No assumption about an abstract I or tail integral is used. -/
theorem ballPairInteraction_eq_exteriorCap {N : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    ballPairInteraction (N + 1) R r = 1 - (R ^ (N + 1))⁻¹ +
      ((N + 1 : ℕ) : ℝ) /
        (unitBallMass (N + 1) * R ^ (N + 1) * r ^ (N + 1)) * exteriorCapPrimitive N r R := by
  have hsum := radialCapPrimitive_add_exterior (N := N) hR hr hupp
  rw [radialCapPrimitive_total N hr] at hsum
  have hJ : radialCapPrimitive N r R = unitBallMass (N + 1) * r ^ (N + 1) /
      ((N + 1 : ℕ) : ℝ) - exteriorCapPrimitive N r R := by linarith only [hsum]
  rw [ballPairInteraction_eq_radialCap hR hr, hJ]
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [(unitBallMass_pos (N + 1)).ne', hR.ne', hr.ne', hn]
  ring

end TfcTf000.P2Mass
