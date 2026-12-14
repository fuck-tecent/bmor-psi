import Conjectures.Tfc.Tf039.P2MassBallPairConvexity
import Conjectures.Tfc.Tf039.P2MassGroundCurve
import Conjectures.Tfc.Tf039.P2MassHeightNearFubini

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Actual finite Riesz interaction concavity along the original height curve

Physical closed-time ball-pair convexity first gives near-distance concavity
through the genuine finite height average. The literal positive Gamma weight
then preserves this inequality in the already finite distance integral.
Every endpoint and intermediate density domain is derived, and the final
consumer pays those inputs from actual original p=2 grounds.

Only the non-strict interaction chord is claimed. Positive-measure strict
mixtures and the original energy minimizer contradiction remain downstream.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

open RadialBoundary OriginalPositiveInverse

theorem scaled_ball_pair_time_convex {N : ℕ} (hN : 1 ≤ N)
    {a0 a1 b0 b1 t d : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hb0 : 0 < b0) (hb1 : 0 < b1) (ht : t ∈ Icc (0 : ℝ) 1) (hd : 0 < d) :
    ballPairInteraction N
      (ballRadius N ((1 - t) * a0 + t * a1) / d)
      (ballRadius N ((1 - t) * b0 + t * b1) / d) ≤
      (1 - t) * ballPairInteraction N (ballRadius N a0 / d) (ballRadius N b0 / d) +
        t * ballPairInteraction N (ballRadius N a1 / d) (ballRadius N b1 / d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hdp : 0 < d ^ (n + 1) := pow_pos hd _
  have hc := affineBallPair_convexOn_Icc n
    (mul_pos hdp ha0) (mul_pos hdp ha1) (mul_pos hdp hb0) (mul_pos hdp hb1)
  have hm : affineBallPair (n + 1) (d ^ (n + 1) * a0) (d ^ (n + 1) * a1)
      (d ^ (n + 1) * b0) (d ^ (n + 1) * b1) t ≤
      (1 - t) * affineBallPair (n + 1) (d ^ (n + 1) * a0) (d ^ (n + 1) * a1)
        (d ^ (n + 1) * b0) (d ^ (n + 1) * b1) 0 +
      t * affineBallPair (n + 1) (d ^ (n + 1) * a0) (d ^ (n + 1) * a1)
        (d ^ (n + 1) * b0) (d ^ (n + 1) * b1) 1 := by
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using
      hc.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
        (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
        (sub_nonneg.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
  unfold affineBallPair affineBallRadius at hm
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hm
  have hA : (1 - t) * (d ^ (n + 1) * a0) + t * (d ^ (n + 1) * a1) =
      d ^ (n + 1) * ((1 - t) * a0 + t * a1) := by ring
  have hB : (1 - t) * (d ^ (n + 1) * b0) + t * (d ^ (n + 1) * b1) =
      d ^ (n + 1) * ((1 - t) * b0 + t * b1) := by ring
  rw [hA, hB,
    ballRadius_scaled_input hN (positive_affine_input ha0 ha1 ht) hd,
    ballRadius_scaled_input hN (positive_affine_input hb0 hb1 ht) hd,
    ballRadius_scaled_input hN ha0 hd, ballRadius_scaled_input hN hb0 hd,
    ballRadius_scaled_input hN ha1 hd, ballRadius_scaled_input hN hb1 hd] at hm
  exact hm

theorem densityNearDistance_layerCurve_affine_ge {params : Parameters}
    (hN : 1 ≤ params.N) {k0 k1 : ℝ → ℝ} (hk0 : Measurable k0) (hk1 : Measurable k1)
    (hpos0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k0 s)
    (hpos1 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k1 s)
    {t d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : 0 < d) :
    (1 - t) * densityNearDistance params (layerCurve params.N k0) d +
      t * densityNearDistance params (layerCurve params.N k1) d ≤
      densityNearDistance params (layerCurve params.N (affineHeight k0 k1 t)) d := by
  let tau : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hkt : Measurable (affineHeight k0 k1 t) :=
    (measurable_const.mul hk0).add (measurable_const.mul hk1)
  have hpost : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < affineHeight k0 k1 t s :=
    fun s hs => positive_affine_input (hpos0 s hs) (hpos1 s hs) ht
  have hi0 := height_scaled_near_integrable hN hk0 hk0 hpos0 hpos0 hd
  have hi1 := height_scaled_near_integrable hN hk1 hk1 hpos1 hpos1 hd
  have hit := height_scaled_near_integrable hN hkt hkt hpost hpost hd
  have hmem : ∀ᵐ s ∂tau, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := tau) (ν := tau)).ae hmem
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := tau) (ν := tau)).ae hmem
  rw [densityNearDistance_layerCurve_eq_height_average hN hk0 hpos0 hd,
    densityNearDistance_layerCurve_eq_height_average hN hk1 hpos1 hd,
    densityNearDistance_layerCurve_eq_height_average hN hkt hpost hd]
  calc
    _ = ∫ a : ℝ × ℝ,
        (1 - t) * (1 - ballPairInteraction params.N
          (ballRadius params.N (k0 a.1) / d) (ballRadius params.N (k0 a.2) / d)) +
        t * (1 - ballPairInteraction params.N
          (ballRadius params.N (k1 a.1) / d) (ballRadius params.N (k1 a.2) / d))
        ∂(tau.prod tau) := by
      rw [integral_add (hi0.const_mul (1 - t)) (hi1.const_mul t),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      apply integral_mono_ae ((hi0.const_mul (1 - t)).add (hi1.const_mul t)) hit
      filter_upwards [hfst, hsnd] with a ha₁ ha₂
      have hc := scaled_ball_pair_time_convex hN
        (hpos0 a.1 ha₁) (hpos1 a.1 ha₁) (hpos0 a.2 ha₂) (hpos1 a.2 ha₂) ht hd
      change (1 - t) * (1 - ballPairInteraction params.N
          (ballRadius params.N (k0 a.1) / d) (ballRadius params.N (k0 a.2) / d)) +
        t * (1 - ballPairInteraction params.N
          (ballRadius params.N (k1 a.1) / d) (ballRadius params.N (k1 a.2) / d)) ≤
        1 - ballPairInteraction params.N
          (ballRadius params.N ((1 - t) * k0 a.1 + t * k1 a.1) / d)
          (ballRadius params.N ((1 - t) * k0 a.2 + t * k1 a.2) / d)
      linarith only [hc]

theorem densityInteraction_layerCurve_affine_ge {params : Parameters}
    (hparams : params.IsAdmissible) (hp2 : params.p = 2)
    {k0 k1 : ℝ → ℝ} (hk0 : Measurable k0) (hk1 : Measurable k1)
    (hi0 : IntegrableOn k0 (Ioo (0 : ℝ) 1)) (hi1 : IntegrableOn k1 (Ioo (0 : ℝ) 1))
    {L0 L1 : ℝ} (hL0 : 0 < L0) (hL1 : 0 < L1)
    (hlower0 : ∀ s ∈ Ioo (0 : ℝ) 1, L0 ≤ k0 s)
    (hlower1 : ∀ s ∈ Ioo (0 : ℝ) 1, L1 ≤ k1 s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * densityInteraction params (layerCurve params.N k0) +
      t * densityInteraction params (layerCurve params.N k1) ≤
      densityInteraction params (layerCurve params.N (affineHeight k0 k1 t)) := by
  have hpos0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k0 s :=
    fun s hs => lt_of_lt_of_le hL0 (hlower0 s hs)
  have hpos1 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k1 s :=
    fun s hs => lt_of_lt_of_le hL1 (hlower1 s hs)
  have hkt : Measurable (affineHeight k0 k1 t) :=
    (measurable_const.mul hk0).add (measurable_const.mul hk1)
  have hit : IntegrableOn (affineHeight k0 k1 t) (Ioo (0 : ℝ) 1) :=
    (hi0.const_mul (1 - t)).add (hi1.const_mul t)
  have hL : 0 < min L0 L1 := lt_min hL0 hL1
  have hlower : ∀ s ∈ Ioo (0 : ℝ) 1, min L0 L1 ≤ affineHeight k0 k1 t s := by
    intro s hs
    calc
      min L0 L1 = (1 - t) * min L0 L1 + t * min L0 L1 := by ring
      _ ≤ (1 - t) * k0 s + t * k1 s := by
        exact add_le_add (mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) (hlower0 s hs))
          (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (hlower1 s hs)) ht.1)
  have hd0 : DensityDomain params (layerCurve params.N k0) :=
    layerCurve_densityDomain hparams.1 hk0 hi0 hL0 hlower0
  have hd1 : DensityDomain params (layerCurve params.N k1) :=
    layerCurve_densityDomain hparams.1 hk1 hi1 hL1 hlower1
  have hdt : DensityDomain params (layerCurve params.N (affineHeight k0 k1 t)) :=
    layerCurve_densityDomain hparams.1 hkt hit hL hlower
  have hD0 := densityDistanceLayer_outer_integrable hparams hp2 hd0
  have hD1 := densityDistanceLayer_outer_integrable hparams hp2 hd1
  have hDt := densityDistanceLayer_outer_integrable hparams hp2 hdt
  rw [densityInteraction_eq_distance_layers hparams hp2 hd0,
    densityInteraction_eq_distance_layers hparams hp2 hd1,
    densityInteraction_eq_distance_layers hparams hp2 hdt]
  calc
    _ = ∫ d in Ioi (0 : ℝ),
        (1 - t) * (rieszDistanceWeight params.N params.alpha d *
          densityNearDistance params (layerCurve params.N k0) d) +
        t * (rieszDistanceWeight params.N params.alpha d *
          densityNearDistance params (layerCurve params.N k1) d) := by
      rw [integral_add (hD0.const_mul (1 - t)) (hD1.const_mul t),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      apply integral_mono_ae ((hD0.const_mul (1 - t)).add (hD1.const_mul t)) hDt
      filter_upwards [(ae_restrict_mem measurableSet_Ioi :
        ∀ᵐ d : ℝ ∂volume.restrict (Ioi (0 : ℝ)), d ∈ Ioi (0 : ℝ))] with d hd
      have hnear := densityNearDistance_layerCurve_affine_ge hparams.1 hk0 hk1 hpos0 hpos1 ht hd
      have hw := (rieszDistanceWeight_pos hparams.alpha_pos hparams.alpha_lt_N hd).le
      calc
        _ = rieszDistanceWeight params.N params.alpha d *
            ((1 - t) * densityNearDistance params (layerCurve params.N k0) d +
              t * densityNearDistance params (layerCurve params.N k1) d) := by
          simp only [Pi.add_apply]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hnear hw

/-- Every original p=2 ground supplies the actual legal canonical density
curve and every slope/domain input of the finite interaction comparison. -/
theorem densityCurve_original_interaction_concave {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * densityInteraction params (canonicalDensity (params := params) wu) +
      t * densityInteraction params (canonicalDensity (params := params) wv) ≤
      densityInteraction params (densityCurve params.N
        (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) := by
  obtain ⟨hk0, hi0, _, _, L0, hL0, hlower0⟩ := canonicalDensity_slope_data hu hp2 wu
  obtain ⟨hk1, hi1, _, _, L1, hL1, hlower1⟩ := canonicalDensity_slope_data hv hp2 wv
  have h := densityInteraction_layerCurve_affine_ge hu.isAdmissible hp2
    hk0 hk1 hi0 hi1 hL0 hL1 hlower0 hlower1 ht
  rw [canonicalDensity_layerCurve hu hp2 wu, canonicalDensity_layerCurve hv hp2 wv] at h
  exact h

end TfcTf000.P2Mass
