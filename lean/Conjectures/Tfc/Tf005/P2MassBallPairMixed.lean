import Conjectures.Tfc.Tf005.P2MassCapTailDifferentiation
import Conjectures.Tfc.Tf005.P2MassBallPairWeighted

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual mixed ball-pair derivative in DYY Lemma 4.6

Finite physical tail differentiation and cap cancellation determine
the smaller-radius derivative of the literal first-radius derivative
of the normalized product-measure interaction. Both derivatives refer
to that function, and its weighted mixed coefficient is then reduced
to Heron's polynomial. The coefficient is derived with the actual
Euclidean normalization; no mixed derivative, Hessian or convexity
identity is an input. Ambient dimension one remains a separate branch.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def ballPairMixedGradient (N : ℕ) (R r : ℝ) : ℝ :=
  R ^ (N + 2) * r ^ (N + 2) *
    deriv (fun t => deriv (fun u => ballPairInteraction (N + 1) u t) R) r

private theorem physical_exterior_intervalIntegrable (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    IntervalIntegrable (fun s => s ^ N * ballCapVolume N r 1 s) volume R (r + 1) := by
  apply (radialCap_intervalIntegrable_pos N (add_pos hr zero_lt_one) r).mono_set
  rw [uIcc_of_le hupp.le, uIcc_of_le (add_pos hr zero_lt_one).le]
  exact fun s hs => ⟨hR.le.trans hs.1, hs.2⟩

theorem physical_cap_cancellation_linear {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    ((N + 1 : ℕ) : ℝ) * exteriorCapPrimitive N r R -
      r * (∫ s in R..(r + 1), s ^ N * deriv (fun t => ballCapVolume N t 1 s) r) =
        -unitBallMass N * R ^ (N + 1) * capPrimitive N (R - capPlane r R) := by
  have hAI := physical_exterior_intervalIntegrable N hR hr hupp
  have hDI := (exteriorCapPrimitive_hasDerivAt_radius hN hR hr hlow hupp).1
  calc
    _ = ∫ s in R..(r + 1), ((N + 1 : ℕ) : ℝ) * (s ^ N * ballCapVolume N r 1 s) -
        r * (s ^ N * deriv (fun t => ballCapVolume N t 1 s) r) := by
      rw [intervalIntegral.integral_sub (hAI.const_mul _) (hDI.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl
    _ = ∫ s in R..(r + 1), s ^ N * (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
        r * deriv (fun t => ballCapVolume N t 1 s) r) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    _ = _ := (physical_cap_cancellation hN hR hr hlow hupp).2

theorem radialCapPrimitive_hasDerivAt_smaller_radius {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (fun t => radialCapPrimitive N t R)
      (unitBallMass (N + 1) * r ^ N -
        (∫ s in R..(r + 1), s ^ N * deriv (fun t => ballCapVolume N t 1 s) r)) r := by
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hT := (exteriorCapPrimitive_hasDerivAt_radius hN hR hr hlow hupp).2
  have hpoly := (((hasDerivAt_id r).pow (N + 1)).const_mul (unitBallMass (N + 1))).div_const
    ((N + 1 : ℕ) : ℝ)
  have heq : (fun t => radialCapPrimitive N t R) =ᶠ[𝓝 r]
      (fun t => unitBallMass (N + 1) * t ^ (N + 1) / ((N + 1 : ℕ) : ℝ) -
        exteriorCapPrimitive N t R) := by
    have hc : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
    filter_upwards [eventually_gt_nhds hr,
      hc.tendsto.eventually (eventually_gt_nhds hupp)] with t ht htu
    have hsum := radialCapPrimitive_add_exterior (N := N) hR ht htu
    rw [radialCapPrimitive_total N ht] at hsum
    linarith only [hsum]
  apply ((hpoly.sub hT).congr_of_eventuallyEq heq).congr_deriv
  simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel, mul_one]
  field_simp [hn] <;> ring

private theorem physical_cap_point_cancellation {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    ((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 R -
      r * deriv (fun t => ballCapVolume N t 1 R) r =
        unitBallMass N * (((N + 1 : ℕ) : ℝ) * capPrimitive N (R - capPlane r R) -
          capPlane r R * capCrossSection N r R) := by
  rw [(ballCapVolume_hasDerivAt_radius hN hr hR hlow hupp).deriv,
    ballCapVolume_eq_capPrimitive hN hr hR hlow hupp]
  rw [pow_succ]
  field_simp [hr.ne'] <;> ring

/-- Genuine smaller-radius derivative of the actual first-radius derivative. -/
theorem ballPairInteraction_radius_deriv_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (fun t => deriv (fun u => ballPairInteraction (N + 1) u t) R)
      (-((N + 1 : ℕ) : ℝ) * unitBallMass N * R ^ (N + 1) *
        capPlane r R * capCrossSection N r R /
          (unitBallMass (N + 1) * R ^ (N + 2) * r ^ (N + 2))) r := by
  let n : ℝ := ((N + 1 : ℕ) : ℝ)
  let c : ℝ := unitBallMass (N + 1)
  let J : ℝ := radialCapPrimitive N r R
  let T : ℝ := exteriorCapPrimitive N r R
  let D : ℝ := ∫ s in R..(r + 1), s ^ N * deriv (fun t => ballCapVolume N t 1 s) r
  let A : ℝ := ballCapVolume N r 1 R
  let B : ℝ := deriv (fun t => ballCapVolume N t 1 R) r
  have hn : n ≠ 0 := by dsimp only [n]; positivity
  have hc : c ≠ 0 := (unitBallMass_pos (N + 1)).ne'
  have hJ := radialCapPrimitive_hasDerivAt_smaller_radius hN hR hr hlow hupp
  have hA := ballCapVolume_hasDerivAt_radius hN hr hR hlow hupp
  have hA' := hA.congr_deriv hA.deriv.symm
  have hnum := ((hJ.const_mul n).sub (hA'.const_mul (R ^ (N + 1)))).const_mul n
  have hden := ((hasDerivAt_id r).pow (N + 1)).const_mul (c * R ^ (N + 2))
  have hmodel := hnum.div hden
    (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hR.ne')) (pow_ne_zero _ hr.ne'))
  have heq : (fun t => deriv (fun u => ballPairInteraction (N + 1) u t) R) =ᶠ[𝓝 r]
      (fun t => n * (n * radialCapPrimitive N t R - R ^ (N + 1) * ballCapVolume N t 1 R) /
        ((c * R ^ (N + 2)) * t ^ (N + 1))) := by
    have hlcont : ContinuousAt (fun t : ℝ => |t - 1|) r := by fun_prop
    have hucont : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
    filter_upwards [eventually_gt_nhds hr,
      hlcont.tendsto.eventually (eventually_lt_nhds hlow),
      hucont.tendsto.eventually (eventually_gt_nhds hupp)] with t ht htl htu
    rw [(ballPairInteraction_hasDerivAt_radius hN hR ht htl htu).deriv]
    dsimp only [n, c]
    field_simp [(unitBallMass_pos (N + 1)).ne', hR.ne', ht.ne'] <;> ring
  have hsum := radialCapPrimitive_add_exterior (N := N) hR hr hupp
  rw [radialCapPrimitive_total N hr] at hsum
  have hJvalue : J = c * r ^ (N + 1) / n - T := by
    change J + T = c * r ^ (N + 1) / n at hsum
    linarith only [hsum]
  have hweightedJ : n * J = c * r ^ (N + 1) - n * T := by
    rw [hJvalue]
    field_simp [hn] <;> ring
  have hcancel := physical_cap_cancellation_linear hN hR hr hlow hupp
  have hpoint := physical_cap_point_cancellation hN hR hr hlow hupp
  change n * T - r * D = -unitBallMass N * R ^ (N + 1) *
    capPrimitive N (R - capPlane r R) at hcancel
  change n * A - r * B = unitBallMass N *
    (n * capPrimitive N (R - capPlane r R) - capPlane r R * capCrossSection N r R) at hpoint
  have hcancel' := congrArg (fun z : ℝ => n * z) hcancel
  have hpoint' := congrArg (fun z : ℝ => R ^ (N + 1) * z) hpoint
  have hcore : r * (n * (c * r ^ N - D) - R ^ (N + 1) * B) -
      n * (n * J - R ^ (N + 1) * A) =
        -unitBallMass N * R ^ (N + 1) * capPlane r R * capCrossSection N r R := by
    rw [hweightedJ, show r ^ (N + 1) = r ^ N * r by rw [pow_succ]]
    nlinarith only [hcancel', hpoint']
  apply (hmodel.congr_of_eventuallyEq heq).congr_deriv
  simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel, mul_one]
  change
    ((n * (n * (c * r ^ N - D) - R ^ (N + 1) * B)) *
        ((c * R ^ (N + 2)) * r ^ (N + 1)) -
      (n * (n * J - R ^ (N + 1) * A)) *
        ((c * R ^ (N + 2)) * (n * r ^ N))) /
        (((c * R ^ (N + 2)) * r ^ (N + 1)) ^ 2) = _
  calc
    _ = n / (c * R ^ (N + 2) * r ^ (N + 2)) *
        (r * (n * (c * r ^ N - D) - R ^ (N + 1) * B) -
          n * (n * J - R ^ (N + 1) * A)) := by
      simp only [pow_succ]
      field_simp [hc, hR.ne', hr.ne'] <;> ring
    _ = _ := by
      rw [hcore]
      dsimp only [n, c]
      ring

/-- Literal V, with the unscaled coefficient derived from physical volume. -/
theorem ballPairMixedGradient_eq_Heron {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    ballPairMixedGradient N R r =
      -((N + 1 : ℕ) : ℝ) * unitBallMass N /
        ((2 : ℝ) ^ (N + 1) * unitBallMass (N + 1)) *
          (R ^ 2 + r ^ 2 - 1) * ballPairHeron R r ^ ((N : ℝ) / 2) := by
  rw [ballPairMixedGradient, (ballPairInteraction_radius_deriv_hasDerivAt hN hR hr hlow hupp).deriv,
    capCrossSection_eq_Heron hR hr hlow hupp]
  unfold capPlane
  simp only [pow_succ]
  field_simp [(unitBallMass_pos (N + 1)).ne', hR.ne', hr.ne',
    show (2 : ℝ) ^ N ≠ 0 by positivity] <;> ring

end TfcTf000.P2Mass
