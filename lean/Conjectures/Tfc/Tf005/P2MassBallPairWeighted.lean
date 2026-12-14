import Conjectures.Tfc.Tf005.P2MassBallPairRadius

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The genuine weighted radius derivative and corrected physical U

The function differentiated here contains the literal derivative of the
normalized product-measure ball-pair interaction. The earlier physical
first derivative is used on an actual open lens neighborhood. FTC and
the physical cap derivative then determine U, including its normalized
coefficient. The unscaled U coefficient is n*c_(n-1)/(2^(n-1)*c_n).
The separate inverse-volume time chain divides it by n^2. The source's
two printed coefficients are not equated. No mixed derivative V, Hessian
positivity, strict interaction convexity or original uniqueness is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def ballPairHeron (R r : ℝ) : ℝ :=
  (R + r + 1) * (-R + r + 1) * (R - r + 1) * (R + r - 1)

def ballPairWeightedRadiusGradient (N : ℕ) (r R : ℝ) : ℝ :=
  R ^ (N + 2) * r ^ (N + 2) *
    deriv (fun t => ballPairInteraction (N + 1) t r) R

theorem ballPairHeron_pos {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) : 0 < ballPairHeron R r := by
  have ha := abs_lt.mp hlow
  have h1 : 0 < R + r + 1 := by linarith
  have h2 : 0 < -R + r + 1 := by linarith
  have h3 : 0 < R - r + 1 := by linarith [ha.2]
  have h4 : 0 < R + r - 1 := by linarith [ha.1]
  exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4

theorem capCrossSection_eq_Heron {N : ℕ} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    capCrossSection N r R =
      ballPairHeron R r ^ ((N : ℝ) / 2) / ((2 : ℝ) ^ N * R ^ N) := by
  have hS := ballPairHeron_pos hR hr hlow hupp
  have hpoly : r ^ 2 - capPlane r R ^ 2 = ballPairHeron R r / (4 * R ^ 2) := by
    unfold capPlane ballPairHeron
    field_simp [hR.ne']
    ring
  have hden : (4 * R ^ 2) ^ ((N : ℝ) / 2) = (2 : ℝ) ^ N * R ^ N := by
    rw [show (4 : ℝ) * R ^ 2 = (2 * R) ^ 2 by ring,
      ← Real.rpow_two, ← Real.rpow_mul (by positivity : 0 ≤ 2 * R)]
    have he : (2 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by ring
    rw [he, Real.rpow_natCast, mul_pow]
  unfold capCrossSection
  rw [hpoly, Real.div_rpow hS.le (by positivity), hden]

/-- This is U=(R^(n+1) r^(n+1) I_R)_R for the actual I. -/
theorem ballPairWeightedRadiusGradient_hasDerivAt {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (ballPairWeightedRadiusGradient N r)
      (((N + 1 : ℕ) : ℝ) / unitBallMass (N + 1) * r * R ^ (N + 1) *
        unitBallMass N * capCrossSection N r R) R := by
  have hJ := radialCapPrimitive_hasDerivAt hN hR hr hlow hupp
  have hA := ballCapVolume_hasDerivAt_distance hN hr hR hlow hupp
  have hpow := (hasDerivAt_id R).pow (N + 1)
  have hmodel := ((hJ.const_mul ((N + 1 : ℕ) : ℝ)).sub (hpow.mul hA)).const_mul
    (((N + 1 : ℕ) : ℝ) / unitBallMass (N + 1) * r)
  have heq : ballPairWeightedRadiusGradient N r =ᶠ[𝓝 R]
      (fun t => ((N + 1 : ℕ) : ℝ) / unitBallMass (N + 1) * r *
        (((N + 1 : ℕ) : ℝ) * radialCapPrimitive N r t -
          t ^ (N + 1) * ballCapVolume N r 1 t)) := by
    filter_upwards [eventually_gt_nhds hlow, eventually_lt_nhds hupp] with t htl htu
    have ht0 : 0 < t := (abs_nonneg _).trans_lt htl
    unfold ballPairWeightedRadiusGradient
    rw [(ballPairInteraction_hasDerivAt_radius hN ht0 hr htl htu).deriv]
    field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', ht0.ne']
    ring
  apply (hmodel.congr_of_eventuallyEq heq).congr_deriv
  simp only [Nat.add_sub_cancel, mul_one, id_eq, Pi.pow_apply]
  ring

/-- The literal physical coefficient follows from normalized Euclidean
volume and Heron's polynomial; no printed normalization is a premise. -/
theorem ballPairWeightedRadiusGradient_hasDerivAt_Heron {N : ℕ} (hN : 1 ≤ N)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (ballPairWeightedRadiusGradient N r)
      (((N + 1 : ℕ) : ℝ) * unitBallMass N /
        ((2 : ℝ) ^ N * unitBallMass (N + 1)) * R * r *
          ballPairHeron R r ^ ((N : ℝ) / 2)) R := by
  have h := ballPairWeightedRadiusGradient_hasDerivAt hN hR hr hlow hupp
  rw [capCrossSection_eq_Heron hR hr hlow hupp] at h
  apply h.congr_deriv
  rw [pow_succ]
  field_simp [(unitBallMass_pos (N + 1)).ne', hR.ne']

end TfcTf000.P2Mass
