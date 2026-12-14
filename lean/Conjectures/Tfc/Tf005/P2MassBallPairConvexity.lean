import Conjectures.Tfc.Tf005.P2MassBallPairBoundaryGradient
import Conjectures.Tfc.Tf005.P2MassFiniteLevelGluing
import Conjectures.Tfc.Tf005.P2MassBallPairOneCurvature

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Global convexity of the actual affine-volume ball interaction

The literal first derivative is globally continuous at positive affine inputs.
Outside the strict lens it takes only three paid constants. In the lens its
actual second derivative is positive whenever an affine slope changes, using
the true one-dimensional geometry separately from the higher-dimensional
physical Hessian. Elementary finite-level gluing gives global monotonicity
of the literal first derivative and hence convexity on the closed time interval.
Strict convexity is also proved on actual trajectories staying in the lens;
constructing a positive-measure strict mixture remains downstream work.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem positive_affine_input {a0 a1 t : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) * a0 + t * a1 := by
  by_cases hzero : t = 0
  · simp only [hzero, sub_zero, one_mul, zero_mul, add_zero]
    exact ha0
  have hleft : 0 ≤ (1 - t) * a0 := mul_nonneg (sub_nonneg.mpr ht.2) ha0.le
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
  have hright : 0 < t * a1 := mul_pos htpos ha1
  linarith

theorem affineBallPair_second_deriv_pos_of_lens (N : ℕ) {a0 a1 b0 b1 t : ℝ}
    (ha : 0 < (1 - t) * a0 + t * a1) (hb : 0 < (1 - t) * b0 + t * b1)
    (hlens : (affineBallRadius (N + 1) a0 a1 t, affineBallRadius (N + 1) b0 b1 t) ∈
      ballPairLensDomain) (hchange : a1 ≠ a0 ∨ b1 ≠ b0) :
    0 < deriv (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) t := by
  cases N with
  | zero =>
      exact oneAffineBallPair_second_deriv_pos ha hb hlens.2.2.1 hlens.2.2.2 hchange
  | succ N =>
      exact affineBallPair_second_deriv_pos (by omega) ha hb hlens.2.2.1 hlens.2.2.2 hchange

theorem affineBallPair_deriv_monotoneOn_Icc (N : ℕ) {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1) :
    MonotoneOn (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) (Icc (0 : ℝ) 1) := by
  by_cases hchange : a1 ≠ a0 ∨ b1 ≠ b0
  · let S : Set ℝ := {0, -unitBallMass (N + 1) * (a1 - a0),
      -unitBallMass (N + 1) * (b1 - b0)}
    have hgood : ∀ t ∈ interior (Icc (0 : ℝ) 1),
        deriv (affineBallPair (N + 1) a0 a1 b0 b1) t ∉ S →
        0 < deriv (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) t := by
      intro t ht hnS
      have htcc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have ha := positive_affine_input ha0 ha1 htcc
      have hb := positive_affine_input hb0 hb1 htcc
      have hlens : (affineBallRadius (N + 1) a0 a1 t,
          affineBallRadius (N + 1) b0 b1 t) ∈ ballPairLensDomain := by
        by_contra hn
        exact hnS (affineBallPair_deriv_mem_nonlens_levels N ha hb hn)
      exact affineBallPair_second_deriv_pos_of_lens N ha hb hlens hchange
    apply monotoneOn_of_nonnegative_deriv_off_finite_levels (convex_Icc (0 : ℝ) 1)
      (fun t ht => (affineBallPair_deriv_continuousAt N
        (positive_affine_input ha0 ha1 ht) (positive_affine_input hb0 hb1 ht)).continuousWithinAt)
      (show S.Finite by simp [S])
    · intro t ht hnS
      exact differentiableAt_of_deriv_ne_zero (hgood t ht hnS).ne'
    · intro t ht hnS
      exact (hgood t ht hnS).le
  · push_neg at hchange
    rcases hchange with ⟨haeq, hbeq⟩
    rw [haeq, hbeq]
    have hA : ∀ s : ℝ, (1 - s) * a0 + s * a0 = a0 := fun _ => by ring
    have hB : ∀ s : ℝ, (1 - s) * b0 + s * b0 = b0 := fun _ => by ring
    have he : affineBallPair (N + 1) a0 a0 b0 b0 =
        (fun _ : ℝ => ballPairInteraction (N + 1) (ballRadius (N + 1) a0)
          (ballRadius (N + 1) b0)) := by
      funext s
      simp only [affineBallPair, affineBallRadius, hA, hB]
    rw [he]
    intro x hx y hy hxy
    simp only [deriv_const, le_refl]

theorem affineBallPair_convexOn_Icc (N : ℕ) {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (affineBallPair (N + 1) a0 a1 b0 b1) := by
  have hc : ContinuousOn (affineBallPair (N + 1) a0 a1 b0 b1) (Icc (0 : ℝ) 1) :=
    fun t ht => (affineBallPair_hasDerivAt_positive N
      (positive_affine_input ha0 ha1 ht) (positive_affine_input hb0 hb1 ht)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (affineBallPair (N + 1) a0 a1 b0 b1)
      (interior (Icc (0 : ℝ) 1)) := fun t ht =>
    (affineBallPair_hasDerivAt_positive N
      (positive_affine_input ha0 ha1 (interior_subset ht))
      (positive_affine_input hb0 hb1 (interior_subset ht))).differentiableAt.differentiableWithinAt
  exact ((affineBallPair_deriv_monotoneOn_Icc N ha0 ha1 hb0 hb1).mono
    interior_subset).convexOn_of_deriv (convex_Icc (0 : ℝ) 1) hc hd

theorem affineBallPair_strictConvexOn_Icc_of_lens (N : ℕ) {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (hchange : a1 ≠ a0 ∨ b1 ≠ b0)
    (hlens : ∀ t ∈ Ioo (0 : ℝ) 1,
      (affineBallRadius (N + 1) a0 a1 t, affineBallRadius (N + 1) b0 b1 t) ∈
        ballPairLensDomain) :
    StrictConvexOn ℝ (Icc (0 : ℝ) 1) (affineBallPair (N + 1) a0 a1 b0 b1) := by
  apply strictConvexOn_of_deriv2_pos (convex_Icc (0 : ℝ) 1)
    (fun t ht => (affineBallPair_hasDerivAt_positive N
      (positive_affine_input ha0 ha1 ht) (positive_affine_input hb0 hb1 ht)).continuousAt.continuousWithinAt)
  intro t ht
  have hti : t ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
  change 0 < deriv (deriv (affineBallPair (N + 1) a0 a1 b0 b1)) t
  exact affineBallPair_second_deriv_pos_of_lens N
    (positive_affine_input ha0 ha1 (interior_subset ht))
    (positive_affine_input hb0 hb1 (interior_subset ht)) (hlens t hti) hchange

end TfcTf000.P2Mass
