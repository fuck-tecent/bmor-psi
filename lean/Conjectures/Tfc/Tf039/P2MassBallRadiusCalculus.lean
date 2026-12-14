import Conjectures.Tfc.Tf039.P2MassBallLayers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Actual inverse-volume radius derivatives

These derivatives concern the ballRadius already used by the genuine height
curve. The real-power exponent is preserved and its base is proved positive.
The first derivative has the physical c_N/N factor. The second derivative is
the literal derivative of the first derivative of the affine-input radius.
Both include N=1; no radius derivative or scaling identity is an assumption.
This auxiliary does not establish the interaction Hessian or convexity.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem ballRadius_pow_succ {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    ballRadius N a ^ (N + 1) =
      (unitBallMass N * a) ^ (-(N : ℝ)⁻¹ - 1) := by
  have hn : (N : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)).ne'
  have hb : 0 < unitBallMass N * a := mul_pos (unitBallMass_pos N) ha
  rw [ballRadius, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  congr 1
  push_cast
  field_simp [hn] <;> ring

theorem ballRadius_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (ballRadius N)
      (-(unitBallMass N / (N : ℝ)) * ballRadius N a ^ (N + 1)) a := by
  have hb : 0 < unitBallMass N * a := mul_pos (unitBallMass_pos N) ha
  have h := ((hasDerivAt_id a).const_mul (unitBallMass N)).rpow_const
    (p := -(N : ℝ)⁻¹) (Or.inl hb.ne')
  apply h.congr_deriv
  simp only [id_eq, mul_one]
  rw [← ballRadius_pow_succ hN ha]
  ring

theorem ballRadius_affine_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {a0 a1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) :
    HasDerivAt (fun s => ballRadius N ((1 - s) * a0 + s * a1))
      (-(unitBallMass N * (a1 - a0) / (N : ℝ)) *
        ballRadius N ((1 - t) * a0 + t * a1) ^ (N + 1)) t := by
  have hA := ((hasDerivAt_id t).const_sub 1).mul_const a0
    |>.add ((hasDerivAt_id t).mul_const a1)
  have h := (ballRadius_hasDerivAt hN ha).comp t hA
  apply h.congr_deriv
  simp only [id_eq, one_mul]
  ring

theorem ballRadius_affine_deriv_hasDerivAt {N : ℕ} (hN : 1 ≤ N) {a0 a1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) :
    HasDerivAt (fun s => deriv
      (fun x => ballRadius N ((1 - x) * a0 + x * a1)) s)
      (((N + 1 : ℕ) : ℝ) * (unitBallMass N * (a1 - a0) / (N : ℝ)) ^ 2 *
        ballRadius N ((1 - t) * a0 + t * a1) ^ (2 * N + 1)) t := by
  let K : ℝ := -(unitBallMass N * (a1 - a0) / (N : ℝ))
  have hR := ballRadius_affine_hasDerivAt hN ha
  have h := (hR.pow (N + 1)).const_mul K
  have hc : ContinuousAt (fun s : ℝ => (1 - s) * a0 + s * a1) t := by fun_prop
  have heq : (fun s => deriv (fun x => ballRadius N ((1 - x) * a0 + x * a1)) s)
      =ᶠ[𝓝 t] (fun s => K * ballRadius N ((1 - s) * a0 + s * a1) ^ (N + 1)) := by
    filter_upwards [hc.tendsto.eventually (eventually_gt_nhds ha)] with s hs
    exact (ballRadius_affine_hasDerivAt hN hs).deriv
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  simp only [Nat.add_sub_cancel, Pi.pow_apply]
  rw [show 2 * N + 1 = N + (N + 1) by omega, pow_add]
  dsimp only [K]
  ring

theorem ballRadius_affine_pos {N : ℕ} {a0 a1 t : ℝ}
    (h0 : 0 < a0) (h1 : 0 < a1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < ballRadius N ((1 - t) * a0 + t * a1) := by
  have hmin : 0 < min a0 a1 := lt_min h0 h1
  have he0 := mul_le_mul_of_nonneg_left (min_le_left a0 a1) (sub_nonneg.mpr ht.2)
  have he1 := mul_le_mul_of_nonneg_left (min_le_right a0 a1) ht.1
  apply ballRadius_pos
  nlinarith only [hmin, he0, he1]

end TfcTf000.P2Mass
