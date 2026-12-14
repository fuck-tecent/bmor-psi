import Conjectures.Tfc.Tf039.P2MassBallCaps
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Genuine derivatives of the physical lens cap

FTC differentiates the actual cap primitive. The proved cap formula is
valid on a genuine neighborhood of every lens point, so its derivatives
are derivatives of the Euclidean intersection volume itself. These are
the two cap derivatives in DYY (4.34) and Step 2 of Lemma 4.6; they are
not hypotheses about an abstract interaction function.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def capFormula (N : ℕ) (r d : ℝ) : ℝ :=
  unitBallMass N * (capPrimitive N (d - capPlane r d) +
    r ^ (N + 1) * capPrimitive N (capPlane r d / r))

def capCrossSection (N : ℕ) (r d : ℝ) : ℝ :=
  (r ^ 2 - capPlane r d ^ 2) ^ ((N : ℝ) / 2)

theorem capPrimitive_hasDerivAt (N : ℕ) (a : ℝ) :
    HasDerivAt (capPrimitive N) (-((1 - a ^ 2) ^ ((N : ℝ) / 2))) a := by
  have hc : Continuous (fun y : ℝ => (1 - y ^ 2) ^ ((N : ℝ) / 2)) :=
    (Real.continuous_rpow_const (by positivity)).comp (continuous_const.sub (continuous_id.pow 2))
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem capPlane_hasDerivAt_distance {r d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (capPlane r) (1 - capPlane r d / d) d := by
  have hn := (((hasDerivAt_id d).pow 2).add_const (r ^ 2)).sub_const 1
  have hden := (hasDerivAt_id d).const_mul 2
  have h := hn.div hden (mul_ne_zero (by norm_num) hd)
  apply h.congr_deriv
  dsimp [capPlane]
  field_simp [hd] <;> ring

theorem capPlane_hasDerivAt_radius {r d : ℝ} (hd : d ≠ 0) :
    HasDerivAt (fun t => capPlane t d) (r / d) r := by
  have hn := (((hasDerivAt_id r).pow 2).const_add (d ^ 2)).sub_const 1
  have h := hn.div_const (2 * d)
  apply h.congr_deriv
  simp only [id_eq]
  field_simp [hd] <;> ring

theorem capCrossSection_eq_first {N : ℕ} {r d : ℝ} (hd : d ≠ 0) :
    capCrossSection N r d = (1 - (d - capPlane r d) ^ 2) ^ ((N : ℝ) / 2) := by
  have h := capPlane_difference (r := r) hd (capPlane r d)
  unfold capCrossSection
  congr 1
  nlinarith

theorem capCrossSection_eq_scaled {N : ℕ} {r d : ℝ} (hr : 0 < r)
    (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    capCrossSection N r d =
      r ^ N * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) := by
  have hp := (capPlane_bounds hr hd hlow hupp).1
  have hfactor : r ^ 2 - capPlane r d ^ 2 =
      r ^ 2 * (1 - (capPlane r d / r) ^ 2) := by field_simp
  have hbase : 0 ≤ 1 - (capPlane r d / r) ^ 2 := by
    have hlo : -1 ≤ capPlane r d / r := (le_div_iff₀ hr).mpr (by linarith [hp.1])
    have hhi : capPlane r d / r ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using hp.2.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi)
      (by linarith : 0 ≤ 1 + capPlane r d / r)]
  unfold capCrossSection
  rw [hfactor, Real.mul_rpow (sq_nonneg r) hbase, ← Real.rpow_two,
    ← Real.rpow_mul hr.le]
  have he : (2 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by ring
  rw [he, Real.rpow_natCast]

private theorem physical_cap_eq_distance {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    (fun t => ballCapVolume N r 1 t) =ᶠ[𝓝 d] capFormula N r := by
  filter_upwards [eventually_gt_nhds hd, eventually_gt_nhds hlow,
    eventually_lt_nhds hupp] with t ht0 htl htu
  exact ballCapVolume_eq_capPrimitive hN hr ht0 htl htu

private theorem physical_cap_eq_radius {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    (fun t => ballCapVolume N t 1 d) =ᶠ[𝓝 r] (fun t => capFormula N t d) := by
  have hlcont : ContinuousAt (fun t : ℝ => |t - 1|) r := by fun_prop
  have hucont : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
  filter_upwards [eventually_gt_nhds hr,
    hlcont.tendsto.eventually (eventually_lt_nhds hlow),
    hucont.tendsto.eventually (eventually_gt_nhds hupp)] with t ht0 htl htu
  exact ballCapVolume_eq_capPrimitive hN ht0 hd htl htu

set_option maxHeartbeats 800000 in
/-- Source A_s = -c_(n-1) ell^(n-1), for the actual physical cap. -/
theorem ballCapVolume_hasDerivAt_distance {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    HasDerivAt (fun t => ballCapVolume N r 1 t)
      (-unitBallMass N * capCrossSection N r d) d := by
  have hp := capPlane_hasDerivAt_distance (r := r) hd.ne'
  have hJ0 := (capPrimitive_hasDerivAt N (d - capPlane r d)).comp d
    ((hasDerivAt_id d).sub hp)
  have hJ1 := (capPrimitive_hasDerivAt N (capPlane r d / r)).comp d (hp.div_const r)
  have hmodel := ((hJ0.add (hJ1.const_mul (r ^ (N + 1)))).const_mul (unitBallMass N))
  have hphysical := hmodel.congr_of_eventuallyEq
    (physical_cap_eq_distance hN hr hd hlow hupp)
  have hscale := capCrossSection_eq_scaled (N := N) hr hd hlow hupp
  have hfirst := capCrossSection_eq_first (N := N) (r := r) hd.ne'
  have hscale' : r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) =
      r * capCrossSection N r d := by rw [pow_succ, hscale]; ring
  have hfactor : r ^ (N + 1) *
      (-((1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2)) *
        ((1 - capPlane r d / d) / r)) =
      -(r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2)) *
        ((1 - capPlane r d / d) / r) := by ring
  apply hphysical.congr_deriv
  rw [← hfirst, hfactor, hscale']
  field_simp [hr.ne', hd.ne'] <;> ring

/-- Source A_r, with the same true c_(n-1) normalization. -/
theorem ballCapVolume_hasDerivAt_radius {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    HasDerivAt (fun t => ballCapVolume N t 1 d)
      (unitBallMass N * (capCrossSection N r d * capPlane r d / r +
        ((N + 1 : ℕ) : ℝ) * r ^ N * capPrimitive N (capPlane r d / r))) r := by
  have hp := capPlane_hasDerivAt_radius (r := r) hd.ne'
  have hJ0 := (capPrimitive_hasDerivAt N (d - capPlane r d)).comp r (hp.const_sub d)
  have hratio := hp.div (hasDerivAt_id r) hr.ne'
  have hJ1 := (capPrimitive_hasDerivAt N (capPlane r d / r)).comp
    (h := fun t : ℝ => capPlane t d / t) r hratio
  have hpow := (hasDerivAt_id r).pow (N + 1)
  have hmodel := (hJ0.add (hpow.mul hJ1)).const_mul (unitBallMass N)
  have hphysical := hmodel.congr_of_eventuallyEq
    (physical_cap_eq_radius hN hr hd hlow hupp)
  have hscale := capCrossSection_eq_scaled (N := N) hr hd hlow hupp
  have hfirst := capCrossSection_eq_first (N := N) (r := r) hd.ne'
  have hscale' : r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) =
      r * capCrossSection N r d := by rw [pow_succ, hscale]; ring
  have hfactor : r ^ (N + 1) *
      (-((1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2)) *
        ((r / d * r - capPlane r d) / r ^ 2)) =
      -(r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2)) *
        ((r / d * r - capPlane r d) / r ^ 2) := by ring
  apply hphysical.congr_deriv
  rw [← hfirst]
  simp only [Nat.add_sub_cancel, mul_one, id_eq, Pi.pow_apply, Function.comp_apply]
  rw [hfactor, hscale']
  field_simp [hr.ne', hd.ne'] <;> ring

end TfcTf000.P2Mass
