import Conjectures.Tfc.Tf039.P2MassBallPairBoundaryGradient
import Conjectures.Tfc.Tf039.P2MassBallPairOneCurvature
import Mathlib

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Elementary gluing across finitely many exceptional derivative levels

If a continuous real function has nonnegative derivative wherever its value
avoids a finite set, it is monotone. A decreasing crossing would cross a
closed level gap avoiding that set. Integrating a continuous nonnegative
tent on the gap gives a ramp whose composition has a nonnegative genuine
derivative everywhere: it is locally constant near exceptional levels.
MVT then excludes the crossing. No finite-crossing or second derivative
assumption is used. The actual ball-pair first derivative is the consumer.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

private def levelTent (c d u : ℝ) : ℝ := max 0 (min (u - c) (d - u))

private def levelRamp (c d s : ℝ) : ℝ := ∫ u in c..s, levelTent c d u

private theorem levelTent_continuous (c d : ℝ) : Continuous (levelTent c d) :=
  continuous_const.max
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))

private theorem levelTent_nonneg (c d u : ℝ) : 0 ≤ levelTent c d u := le_max_left _ _

private theorem levelTent_pos {c d u : ℝ} (hc : c < u) (hd : u < d) :
    0 < levelTent c d u :=
  (lt_min (sub_pos.mpr hc) (sub_pos.mpr hd)).trans_le (le_max_right _ _)

private theorem levelTent_eq_zero_of_le {c d u : ℝ} (hu : u ≤ c) :
    levelTent c d u = 0 :=
  max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr hu))

private theorem levelTent_eq_zero_of_ge {c d u : ℝ} (hu : d ≤ u) :
    levelTent c d u = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hu))

private theorem levelRamp_hasDerivAt (c d s : ℝ) :
    HasDerivAt (levelRamp c d) (levelTent c d s) s :=
  ((levelTent_continuous c d).integral_hasStrictDerivAt c s).hasDerivAt

private theorem levelRamp_continuous (c d : ℝ) : Continuous (levelRamp c d) :=
  continuous_iff_continuousAt.mpr (fun s => (levelRamp_hasDerivAt c d s).continuousAt)

private theorem levelRamp_eq_zero_of_le {c d s : ℝ} (hs : s ≤ c) :
    levelRamp c d s = 0 := by
  have he : EqOn (levelTent c d) (fun _ : ℝ => 0) (uIcc c s) := by
    rw [uIcc_of_ge hs]
    intro u hu
    exact levelTent_eq_zero_of_le hu.2
  calc
    levelRamp c d s = ∫ u in c..s, (0 : ℝ) := intervalIntegral.integral_congr he
    _ = 0 := by simp

private theorem levelRamp_eq_right_of_ge {c d s : ℝ} (hs : d ≤ s) :
    levelRamp c d s = levelRamp c d d := by
  have he : EqOn (levelTent c d) (fun _ : ℝ => 0) (uIcc d s) := by
    rw [uIcc_of_le hs]
    intro u hu
    exact levelTent_eq_zero_of_ge hu.1
  have hz : (∫ u in d..s, levelTent c d u) = 0 := by
    calc
      (∫ u in d..s, levelTent c d u) = ∫ u in d..s, (0 : ℝ) :=
        intervalIntegral.integral_congr he
      _ = 0 := by simp
  have ha : levelRamp c d d + (∫ u in d..s, levelTent c d u) = levelRamp c d s :=
    intervalIntegral.integral_add_adjacent_intervals
      ((levelTent_continuous c d).intervalIntegrable c d)
      ((levelTent_continuous c d).intervalIntegrable d s)
  rw [hz, add_zero] at ha
  exact ha.symm

private theorem levelRamp_right_pos {c d : ℝ} (hcd : c < d) :
    0 < levelRamp c d d := by
  apply intervalIntegral.integral_pos hcd (levelTent_continuous c d).continuousOn
    (fun u _ => levelTent_nonneg c d u)
  refine ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  exact levelTent_pos (by linarith) (by linarith)

private theorem finite_levels_have_gap {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (hab : a < b) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧ ∀ u ∈ Icc c d, u ∉ S := by
  obtain ⟨v, hv⟩ := ((Ioo_infinite hab).sdiff hS).nonempty
  have hopen : IsOpen (Ioo a b ∩ Sᶜ) := isOpen_Ioo.inter hS.isClosed.isOpen_compl
  obtain ⟨l, u, hlv, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds ⟨hv.1, hv.2⟩)
  let c := (l + v) / 2
  let d := (v + u) / 2
  have hcd : c < d := by dsimp [c, d]; linarith [hlv.1, hlv.2]
  have hsmall : Icc c d ⊆ Ioo a b ∩ Sᶜ := by
    intro z hz
    apply hsub
    dsimp [c, d] at hz
    exact ⟨by linarith [hlv.1, hz.1], by linarith [hlv.2, hz.2]⟩
  exact ⟨c, d, (hsmall ⟨le_rfl, hcd.le⟩).1.1, hcd,
    (hsmall ⟨hcd.le, le_rfl⟩).1.2, fun z hz => (hsmall hz).2⟩

theorem monotoneOn_of_nonnegative_deriv_off_finite_levels {D S : Set ℝ} {g : ℝ → ℝ}
    (hD : Convex ℝ D) (hg : ContinuousOn g D) (hS : S.Finite)
    (hgd : ∀ x ∈ interior D, g x ∉ S → DifferentiableAt ℝ g x)
    (hgpos : ∀ x ∈ interior D, g x ∉ S → 0 ≤ deriv g x) :
    MonotoneOn g D := by
  intro x hx y hy hxy
  by_contra hnot
  have hfall : g y < g x := lt_of_not_ge hnot
  obtain ⟨c, d, hcy, hcd, hdx, hgap⟩ := finite_levels_have_gap hS hfall
  have hc : ContinuousOn (fun t => levelRamp c d (g t)) D :=
    (levelRamp_continuous c d).comp_continuousOn hg
  have hderiv : ∀ t ∈ interior D, ∃ z : ℝ,
      HasDerivAt (fun s => levelRamp c d (g s)) z t ∧ 0 ≤ z := by
    intro t ht
    by_cases hbad : g t ∈ S
    · have hout : g t ∉ Icc c d := fun hm => hgap (g t) hm hbad
      have hcont : ContinuousAt g t := hg.continuousAt (mem_interior_iff_mem_nhds.mp ht)
      by_cases hl : g t < c
      · refine ⟨0, ?_, le_rfl⟩
        apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [hcont.tendsto.eventually (eventually_lt_nhds hl)] with s hs
        exact levelRamp_eq_zero_of_le hs.le
      · have hr : d < g t := by
          by_contra hn
          exact hout ⟨le_of_not_gt hl, le_of_not_gt hn⟩
        refine ⟨0, ?_, le_rfl⟩
        apply (hasDerivAt_const t (levelRamp c d d)).congr_of_eventuallyEq
        filter_upwards [hcont.tendsto.eventually (eventually_gt_nhds hr)] with s hs
        exact levelRamp_eq_right_of_ge hs.le
    · refine ⟨levelTent c d (g t) * deriv g t, ?_,
        mul_nonneg (levelTent_nonneg c d (g t)) (hgpos t ht hbad)⟩
      exact (levelRamp_hasDerivAt c d (g t)).comp t (hgd t ht hbad).hasDerivAt
  have hm : MonotoneOn (fun t => levelRamp c d (g t)) D :=
    monotoneOn_of_deriv_nonneg hD hc
      (fun t ht => (hderiv t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t ht).choose_spec.1.deriv]
        exact (hderiv t ht).choose_spec.2)
  have hle := hm hx hy hxy
  change levelRamp c d (g x) ≤ levelRamp c d (g y) at hle
  rw [levelRamp_eq_right_of_ge (c := c) (d := d) hdx.le,
    levelRamp_eq_zero_of_le (c := c) (d := d) hcy.le] at hle
  exact (not_le_of_gt (levelRamp_right_pos hcd)) hle

end TfcTf000.P2Mass
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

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
end
end
