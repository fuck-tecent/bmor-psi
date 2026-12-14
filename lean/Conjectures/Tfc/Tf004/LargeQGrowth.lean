import Conjectures.Tfc.Tf004.EndpointEquation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# K3: exact large-q logarithmic growth on the original jump branch

The threshold includes equality. The derivative belongs to the literal
original two-power nonlinearity, and the lower endpoint is the proved
J-STRICT jump. No profile bound, uniqueness or contraction is assumed.
-/

noncomputable section
open Set
open scoped Topology

namespace TfcTf000.LargeQ
open BoundaryScalar Endpoint

def threshold (p : ℝ) : ℝ := 2 * p * (p - 1) / (p - 2)

def logGrowthFloor (p q : ℝ) : ℝ := (p - 2) * (q - p) / p

theorem threshold_gt_two_mul {p : ℝ} (hp : 2 < p) : 2 * p < threshold p := by
  unfold threshold
  apply (lt_div_iff₀ (sub_pos.mpr hp)).2
  nlinarith

theorem q_gt_two_mul {p q : ℝ} (hp : 2 < p) (hq : threshold p ≤ q) : 2 * p < q :=
  (threshold_gt_two_mul hp).trans_le hq

theorem q_gt_p {p q : ℝ} (hp : 2 < p) (hq : threshold p ≤ q) : p < q := by
  have h := q_gt_two_mul hp hq
  linarith

theorem logGrowthFloor_ge_p {p q : ℝ} (hp : 2 < p) (hq : threshold p ≤ q) :
    p ≤ logGrowthFloor p q := by
  have hp0 : 0 < p := by linarith
  have hq' : 2 * p * (p - 1) ≤ q * (p - 2) :=
    (div_le_iff₀ (sub_pos.mpr hp)).mp hq
  unfold logGrowthFloor
  apply (le_div_iff₀ hp0).2
  nlinarith

private theorem boundary_factor {p q s : ℝ} (hs : 0 < s) :
    boundaryNonlinearity p q s = s ^ (2 - p) * (1 + s ^ (q - 2)) := by
  have he : q - p = (2 - p) + (q - 2) := by ring
  unfold boundaryNonlinearity
  rw [he, Real.rpow_add hs]
  ring

private theorem boundary_scaled_deriv {p q s : ℝ} (hs : 0 < s) :
    s * deriv (boundaryNonlinearity p q) s =
      s ^ (2 - p) * (-(p - 2) + (q - p) * s ^ (q - 2)) := by
  have he : s * s ^ (1 - p) = s ^ (2 - p) := by
    calc
      s * s ^ (1 - p) = s ^ (1 : ℝ) * s ^ (1 - p) := by rw [Real.rpow_one]
      _ = s ^ ((1 : ℝ) + (1 - p)) := (Real.rpow_add hs _ _).symm
      _ = s ^ (2 - p) := congrArg (fun a : ℝ => s ^ a) (by ring)
  rw [(hasDerivAt_boundaryNonlinearity hs).deriv, ← mul_assoc, he]

private theorem floor_coefficient_pos {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    0 < q - p - logGrowthFloor p q := by
  have hp0 : 0 < p := by linarith
  have he : q - p - logGrowthFloor p q = 2 * (q - p) / p := by
    unfold logGrowthFloor
    field_simp [hp0.ne']
    ring
  rw [he]
  exact div_pos (mul_pos two_pos (sub_pos.mpr hpq)) hp0

private theorem floor_at_jump {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    (q - p - logGrowthFloor p q) * (jumpValue p q) ^ (q - 2) =
      p - 2 + logGrowthFloor p q := by
  rw [jumpValue_power hp hpq]
  unfold logGrowthFloor
  field_simp [(show p ≠ 0 by linarith), (sub_pos.mpr hpq).ne']
  ring

/-- K3.1 before the sector specialization: the exact boundary logarithmic
derivative, with the original fixed jump value. -/
theorem jump_log_derivative {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    jumpValue p q * deriv (boundaryNonlinearity p q) (jumpValue p q) /
      boundaryNonlinearity p q (jumpValue p q) = logGrowthFloor p q := by
  have hL := jumpValue_pos hp hpq
  have hF := boundaryNonlinearity_pos (p := p) (q := q) hL
  have hbracket : -(p - 2) + (q - p) * (jumpValue p q) ^ (q - 2) =
      logGrowthFloor p q * (1 + (jumpValue p q) ^ (q - 2)) := by
    nlinarith [floor_at_jump hp hpq]
  apply (div_eq_iff hF.ne').2
  rw [boundary_scaled_deriv hL, hbracket, boundary_factor hL]
  ring

/-- Actual derivative floor on the whole captured branch; no finite upper
profile bound is needed. -/
theorem boundary_scaled_deriv_floor {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : jumpValue p q ≤ s) :
    logGrowthFloor p q * boundaryNonlinearity p q s ≤ s * deriv (boundaryNonlinearity p q) s := by
  have hL := jumpValue_pos hp hpq
  have hs0 := hL.trans_le hs
  have hpow := Real.rpow_le_rpow hL.le hs (by linarith : 0 ≤ q - 2)
  have hdiff := mul_nonneg (floor_coefficient_pos hp hpq).le (sub_nonneg.mpr hpow)
  have hbracket : logGrowthFloor p q * (1 + s ^ (q - 2)) ≤
      -(p - 2) + (q - p) * s ^ (q - 2) := by
    nlinarith [floor_at_jump hp hpq]
  rw [boundary_factor hs0, boundary_scaled_deriv hs0]
  calc
    logGrowthFloor p q * (s ^ (2 - p) * (1 + s ^ (q - 2))) =
        s ^ (2 - p) * (logGrowthFloor p q * (1 + s ^ (q - 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbracket (Real.rpow_nonneg hs0.le _)

theorem log_derivative_lower_bound {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : jumpValue p q ≤ s) :
    logGrowthFloor p q ≤ s * deriv (boundaryNonlinearity p q) s / boundaryNonlinearity p q s := by
  exact (le_div_iff₀ (boundaryNonlinearity_pos (p := p) (q := q) ((jumpValue_pos hp hpq).trans_le hs))).2
    (boundary_scaled_deriv_floor hp hpq hs)

def excessLog (p q : ℝ) (s : ℝ) : ℝ :=
  Real.log (boundaryNonlinearity p q s) - logGrowthFloor p q * Real.log s

private theorem excessLog_hasDerivAt {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : jumpValue p q ≤ s) :
    HasDerivAt (excessLog p q)
      (deriv (boundaryNonlinearity p q) s / boundaryNonlinearity p q s - logGrowthFloor p q / s) s := by
  have hs0 := (jumpValue_pos hp hpq).trans_le hs
  have hF := boundaryNonlinearity_pos (p := p) (q := q) hs0
  have hFder : HasDerivAt (fun y : ℝ => Real.log (boundaryNonlinearity p q y))
      (deriv (boundaryNonlinearity p q) s / boundaryNonlinearity p q s) s :=
    (hasDerivAt_boundaryNonlinearity (p := p) (q := q) hs0).differentiableAt.hasDerivAt.log hF.ne'
  have hlogder : HasDerivAt (fun y : ℝ => logGrowthFloor p q * Real.log y)
      (logGrowthFloor p q / s) s := by
    simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log hs0.ne').const_mul (logGrowthFloor p q)
  change HasDerivAt (fun y : ℝ => Real.log (boundaryNonlinearity p q y) -
    logGrowthFloor p q * Real.log y) _ s
  simpa only [Pi.sub_def] using hFder.sub hlogder

/-- The source's integration of the logarithmic derivative is the equivalent
real monotonicity statement for log f(s) minus d_L log s. -/
theorem excessLog_monotoneOn {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    MonotoneOn (excessLog p q) (Ici (jumpValue p q)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro s hs
    exact (excessLog_hasDerivAt hp hpq hs).continuousAt.continuousWithinAt
  · intro s hs
    exact (excessLog_hasDerivAt hp hpq (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' : jumpValue p q ≤ s := interior_subset hs
    have hs0 := (jumpValue_pos hp hpq).trans_le hs'
    have hF := boundaryNonlinearity_pos (p := p) (q := q) hs0
    rw [(excessLog_hasDerivAt hp hpq hs').deriv]
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ hs0 hF).2
    simpa only [mul_comm] using boundary_scaled_deriv_floor hp hpq hs'

theorem branch_log_growth {p q s t : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : jumpValue p q ≤ s) (ht : jumpValue p q ≤ t) (hst : s ≤ t) :
    logGrowthFloor p q * (Real.log t - Real.log s) ≤
      Real.log (boundaryNonlinearity p q t) - Real.log (boundaryNonlinearity p q s) := by
  have h := excessLog_monotoneOn hp hpq hs ht hst
  unfold excessLog at h
  nlinarith

/-- The advertised equality threshold is included: this bound is nonstrict,
and the kernel averaging proof supplies the strict opposite bound. -/
theorem branch_log_growth_p {p q s t : ℝ} (hp : 2 < p) (hq : threshold p ≤ q)
    (hs : jumpValue p q ≤ s) (ht : jumpValue p q ≤ t) (hst : s ≤ t) :
    p * (Real.log t - Real.log s) ≤
      Real.log (boundaryNonlinearity p q t) - Real.log (boundaryNonlinearity p q s) := by
  have hpq := q_gt_p hp hq
  have hs0 := (jumpValue_pos hp hpq).trans_le hs
  have hlog : 0 ≤ Real.log t - Real.log s := sub_nonneg.mpr (Real.log_le_log hs0 hst)
  exact (mul_le_mul_of_nonneg_right (logGrowthFloor_ge_p hp hq) hlog).trans
    (branch_log_growth hp hpq hs ht hst)

end TfcTf000.LargeQ
