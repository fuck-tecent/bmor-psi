import Conjectures.Tfc.Tf039.P2MassBallCapDerivatives
import Conjectures.Tfc.Tf039.P2MassBallPair
import Conjectures.Tfc.Tf039.P2MassHeightBalls

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Actual first-radius derivative of the normalized ball-pair probability

The original product measure and the proved cap/polar identity determine
the literal coefficient n/c_n. FTC acts on a genuinely finite radial cap
integral. The radius derivative is thus a derivative of the physical
ball-pair interaction itself. No Hessian or mixed-derivative identity,
physical normalization shortcut, or strict convexity premise is used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def radialCapPrimitive (N : ℕ) (r R : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..R, s ^ N * ballCapVolume N r 1 s

theorem radialCap_intervalIntegrable_pos (N : ℕ) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    IntervalIntegrable (fun s : ℝ => s ^ N * ballCapVolume N r 1 s) volume 0 R := by
  have hi := (integrableOn_fun_norm_addHaar (lebesgue (N + 1))).mp
    (ballPair_cap_radial_integrable N R r)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
  simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel, smul_eq_mul] using hi

theorem ballPairInteraction_eq_radialCap {N : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ballPairInteraction (N + 1) R r =
      1 - ((N + 1 : ℕ) : ℝ) / (unitBallMass (N + 1) * r ^ (N + 1) * R ^ (N + 1)) *
        radialCapPrimitive N r R := by
  rw [ballPairInteraction_eq_one_sub_near hR hr,
    ballPairNear_eq_radial_cap, ball_real_mass hR, ball_real_mass hr]
  unfold radialCapPrimitive
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', hR.ne']

theorem radialCapPrimitive_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (radialCapPrimitive N r) (R ^ N * ballCapVolume N r 1 R) R := by
  let U : Set ℝ := Ioo |r - 1| (r + 1)
  have hlocal : ∀ s ∈ U, ContinuousAt (fun s : ℝ => s ^ N * ballCapVolume N r 1 s) s := by
    intro s hs
    have hs0 : 0 < s := (abs_nonneg _).trans_lt hs.1
    exact (continuousAt_id.pow N).mul
      (ballCapVolume_hasDerivAt_distance hN hr hs0 hs.1 hs.2).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (radialCap_intervalIntegrable_pos N hR r)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hlocal R ⟨hlow, hupp⟩)
    (hlocal R ⟨hlow, hupp⟩)

theorem ballPairInteraction_hasDerivAt_radius {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    HasDerivAt (fun t => ballPairInteraction (N + 1) t r)
      (((N + 1 : ℕ) : ℝ) /
        (unitBallMass (N + 1) * r ^ (N + 1) * R ^ (N + 2)) *
        (((N + 1 : ℕ) : ℝ) * radialCapPrimitive N r R -
          R ^ (N + 1) * ballCapVolume N r 1 R)) R := by
  let A : ℝ := ((N + 1 : ℕ) : ℝ) / (unitBallMass (N + 1) * r ^ (N + 1))
  have hJ := radialCapPrimitive_hasDerivAt hN hR hr hlow hupp
  have hmodel := ((hJ.const_mul A).div ((hasDerivAt_id R).pow (N + 1))
    (pow_ne_zero _ hR.ne')).const_sub 1
  have heq : (fun t => ballPairInteraction (N + 1) t r) =ᶠ[𝓝 R]
      (fun t => 1 - A * radialCapPrimitive N r t / t ^ (N + 1)) := by
    filter_upwards [eventually_gt_nhds hR] with t ht
    rw [ballPairInteraction_eq_radialCap ht hr]
    dsimp [A]
    field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', ht.ne']
  have hphysical := hmodel.congr_of_eventuallyEq heq
  apply hphysical.congr_deriv
  dsimp [A]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  field_simp [(unitBallMass_pos (N + 1)).ne', hr.ne', hR.ne']
  ring

end TfcTf000.P2Mass
