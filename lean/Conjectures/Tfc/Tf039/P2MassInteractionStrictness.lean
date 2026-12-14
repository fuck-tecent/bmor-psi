import Conjectures.Tfc.Tf039.P2MassInteractionConcavity
import Conjectures.Tfc.Tf039.P2MassStrictLensRectangle

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# Strict finite Riesz interaction along the original ground height curve

A genuine all-time lens gives a strict physical scaled ball-pair chord.
The derived open height square has positive product measure, so the finite
height average is strictly larger for near distances on a positive interval.
The literal positive Gamma-normalized weight then gives a strict comparison
in the already finite original Riesz distance integral.

The actual original consumer pays every geometric and integrability input.
No strictness conclusion, fixed mass, H1, or profile bound is assumed. This
is the interaction comparison, not the final minimizer contradiction.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

open RadialBoundary OriginalPositiveInverse

private theorem integral_lt_integral_on_positive_set {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {f g : X → ℝ} {C : Set X}
    (hf : Integrable f mu) (hg : Integrable g mu)
    (hle : ∀ᵐ x ∂mu, f x ≤ g x) (hC : 0 < mu C)
    (hstrict : ∀ x ∈ C, f x < g x) :
    (∫ x, f x ∂mu) < ∫ x, g x ∂mu := by
  have hnn : ∀ᵐ x ∂mu, 0 ≤ g x - f x := by
    filter_upwards [hle] with x hx
    exact sub_nonneg.mpr hx
  have hsub : C ⊆ Function.support (fun x => g x - f x) := by
    intro x hx
    change g x - f x ≠ 0
    exact sub_ne_zero.mpr (hstrict x hx).ne'
  have hp : 0 < ∫ x, g x - f x ∂mu :=
    (integral_pos_iff_support_of_nonneg_ae hnn (hg.sub hf)).mpr
      (hC.trans_le (measure_mono hsub))
  rw [integral_sub hg hf] at hp
  linarith

theorem scaled_ball_pair_time_strict {N : ℕ} (hN : 1 ≤ N)
    {a0 a1 b0 b1 t d : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hb0 : 0 < b0) (hb1 : 0 < b1) (hchange : a1 ≠ a0 ∨ b1 ≠ b0)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hd : 0 < d)
    (hlens : ∀ x ∈ Ioo (0 : ℝ) 1,
      (ballRadius N ((1 - x) * a0 + x * a1) / d,
        ballRadius N ((1 - x) * b0 + x * b1) / d) ∈ ballPairLensDomain) :
    ballPairInteraction N
      (ballRadius N ((1 - t) * a0 + t * a1) / d)
      (ballRadius N ((1 - t) * b0 + t * b1) / d) <
      (1 - t) * ballPairInteraction N (ballRadius N a0 / d) (ballRadius N b0 / d) +
        t * ballPairInteraction N (ballRadius N a1 / d) (ballRadius N b1 / d) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hdp : 0 < d ^ (n + 1) := pow_pos hd _
  have hscaled : d ^ (n + 1) * a1 ≠ d ^ (n + 1) * a0 ∨
      d ^ (n + 1) * b1 ≠ d ^ (n + 1) * b0 := by
    rcases hchange with ha | hb
    · exact Or.inl (fun he => ha (mul_left_cancel₀ hdp.ne' he))
    · exact Or.inr (fun he => hb (mul_left_cancel₀ hdp.ne' he))
  have hscaledLens : ∀ x ∈ Ioo (0 : ℝ) 1,
      (affineBallRadius (n + 1) (d ^ (n + 1) * a0) (d ^ (n + 1) * a1) x,
        affineBallRadius (n + 1) (d ^ (n + 1) * b0) (d ^ (n + 1) * b1) x) ∈
        ballPairLensDomain := by
    intro x hx
    unfold affineBallRadius
    rw [show (1 - x) * (d ^ (n + 1) * a0) + x * (d ^ (n + 1) * a1) =
        d ^ (n + 1) * ((1 - x) * a0 + x * a1) by ring,
      show (1 - x) * (d ^ (n + 1) * b0) + x * (d ^ (n + 1) * b1) =
        d ^ (n + 1) * ((1 - x) * b0 + x * b1) by ring,
      ballRadius_scaled_input hN (positive_affine_input ha0 ha1 ⟨hx.1.le, hx.2.le⟩) hd,
      ballRadius_scaled_input hN (positive_affine_input hb0 hb1 ⟨hx.1.le, hx.2.le⟩) hd]
    exact hlens x hx
  have hc := affineBallPair_strictConvexOn_Icc_of_lens n
    (mul_pos hdp ha0) (mul_pos hdp ha1) (mul_pos hdp hb0) (mul_pos hdp hb1)
    hscaled hscaledLens
  have hm : affineBallPair (n + 1) (d ^ (n + 1) * a0) (d ^ (n + 1) * a1)
      (d ^ (n + 1) * b0) (d ^ (n + 1) * b1) t <
      (1 - t) * affineBallPair (n + 1) (d ^ (n + 1) * a0) (d ^ (n + 1) * a1)
        (d ^ (n + 1) * b0) (d ^ (n + 1) * b1) 0 +
      t * affineBallPair (n + 1) (d ^ (n + 1) * a0) (d ^ (n + 1) * a1)
        (d ^ (n + 1) * b0) (d ^ (n + 1) * b1) 1 := by
    simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using
      hc.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
        (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num : (0 : ℝ) ≠ 1)
        (sub_pos.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
  unfold affineBallPair affineBallRadius at hm
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hm
  rw [show (1 - t) * (d ^ (n + 1) * a0) + t * (d ^ (n + 1) * a1) =
      d ^ (n + 1) * ((1 - t) * a0 + t * a1) by ring,
    show (1 - t) * (d ^ (n + 1) * b0) + t * (d ^ (n + 1) * b1) =
      d ^ (n + 1) * ((1 - t) * b0 + t * b1) by ring,
    ballRadius_scaled_input hN (positive_affine_input ha0 ha1 ⟨ht.1.le, ht.2.le⟩) hd,
    ballRadius_scaled_input hN (positive_affine_input hb0 hb1 ⟨ht.1.le, ht.2.le⟩) hd,
    ballRadius_scaled_input hN ha0 hd, ballRadius_scaled_input hN hb0 hd,
    ballRadius_scaled_input hN ha1 hd, ballRadius_scaled_input hN hb1 hd] at hm
  exact hm

theorem densityNearDistance_layerCurve_affine_gt_of_rectangle {params : Parameters}
    (hN : 1 ≤ params.N) {k0 k1 : ℝ → ℝ} (hk0 : Measurable k0) (hk1 : Measurable k1)
    (hpos0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k0 s)
    (hpos1 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k1 s)
    {a b t d : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1)
    (hchange : ∀ s ∈ Ioo a b, k1 s ≠ k0 s)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hd : 0 < d)
    (hlens : ∀ s ∈ Ioo a b, ∀ r ∈ Ioo a b, ∀ x ∈ Ioo (0 : ℝ) 1,
      (ballRadius params.N ((1 - x) * k0 s + x * k1 s) / d,
        ballRadius params.N ((1 - x) * k0 r + x * k1 r) / d) ∈ ballPairLensDomain) :
    (1 - t) * densityNearDistance params (layerCurve params.N k0) d +
      t * densityNearDistance params (layerCurve params.N k1) d <
      densityNearDistance params (layerCurve params.N (affineHeight k0 k1 t)) d := by
  let tau : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  letI : IsFiniteMeasure tau := by dsimp only [tau]; infer_instance
  let F0 : ℝ × ℝ → ℝ := fun z => 1 - ballPairInteraction params.N
    (ballRadius params.N (k0 z.1) / d) (ballRadius params.N (k0 z.2) / d)
  let F1 : ℝ × ℝ → ℝ := fun z => 1 - ballPairInteraction params.N
    (ballRadius params.N (k1 z.1) / d) (ballRadius params.N (k1 z.2) / d)
  let Ft : ℝ × ℝ → ℝ := fun z => 1 - ballPairInteraction params.N
    (ballRadius params.N (affineHeight k0 k1 t z.1) / d)
    (ballRadius params.N (affineHeight k0 k1 t z.2) / d)
  let F : ℝ × ℝ → ℝ := fun z => (1 - t) * F0 z + t * F1 z
  have htcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hkt : Measurable (affineHeight k0 k1 t) :=
    (measurable_const.mul hk0).add (measurable_const.mul hk1)
  have hpost : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < affineHeight k0 k1 t s :=
    fun s hs => positive_affine_input (hpos0 s hs) (hpos1 s hs) htcc
  have hi0 : Integrable F0 (tau.prod tau) :=
    height_scaled_near_integrable hN hk0 hk0 hpos0 hpos0 hd
  have hi1 : Integrable F1 (tau.prod tau) :=
    height_scaled_near_integrable hN hk1 hk1 hpos1 hpos1 hd
  have hit : Integrable Ft (tau.prod tau) :=
    height_scaled_near_integrable hN hkt hkt hpost hpost hd
  have hi : Integrable F (tau.prod tau) :=
    (hi0.const_mul (1 - t)).add (hi1.const_mul t)
  have hmem : ∀ᵐ s ∂tau, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := tau) (ν := tau)).ae hmem
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := tau) (ν := tau)).ae hmem
  have hle : ∀ᵐ z ∂(tau.prod tau), F z ≤ Ft z := by
    filter_upwards [hfst, hsnd] with z hz₁ hz₂
    have hc := scaled_ball_pair_time_convex hN
      (hpos0 z.1 hz₁) (hpos1 z.1 hz₁) (hpos0 z.2 hz₂) (hpos1 z.2 hz₂) htcc hd
    change (1 - t) * (1 - ballPairInteraction params.N
        (ballRadius params.N (k0 z.1) / d) (ballRadius params.N (k0 z.2) / d)) +
      t * (1 - ballPairInteraction params.N
        (ballRadius params.N (k1 z.1) / d) (ballRadius params.N (k1 z.2) / d)) ≤
      1 - ballPairInteraction params.N
        (ballRadius params.N ((1 - t) * k0 z.1 + t * k1 z.1) / d)
        (ballRadius params.N ((1 - t) * k0 z.2 + t * k1 z.2) / d)
    linarith only [hc]
  have hvol : 0 < (volume : Measure ℝ) (Ioo a b) :=
    isOpen_Ioo.measure_pos (volume : Measure ℝ) ⟨(a + b) / 2, by constructor <;> linarith⟩
  have hmass : tau (Ioo a b) = volume (Ioo a b) := by
    dsimp only [tau]
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub]
  have hrect : 0 < (tau.prod tau) ((Ioo a b) ×ˢ (Ioo a b)) := by
    rw [Measure.prod_prod, hmass]
    exact ENNReal.mul_pos_iff.mpr ⟨hvol, hvol⟩
  have hstrict : ∀ z ∈ (Ioo a b) ×ˢ (Ioo a b), F z < Ft z := by
    intro z hz
    have hsz := hsub hz.1
    have hrz := hsub hz.2
    have hc := scaled_ball_pair_time_strict hN
      (hpos0 z.1 hsz) (hpos1 z.1 hsz) (hpos0 z.2 hrz) (hpos1 z.2 hrz)
      (Or.inl (hchange z.1 hz.1)) ht hd (hlens z.1 hz.1 z.2 hz.2)
    change (1 - t) * (1 - ballPairInteraction params.N
        (ballRadius params.N (k0 z.1) / d) (ballRadius params.N (k0 z.2) / d)) +
      t * (1 - ballPairInteraction params.N
        (ballRadius params.N (k1 z.1) / d) (ballRadius params.N (k1 z.2) / d)) <
      1 - ballPairInteraction params.N
        (ballRadius params.N ((1 - t) * k0 z.1 + t * k1 z.1) / d)
        (ballRadius params.N ((1 - t) * k0 z.2 + t * k1 z.2) / d)
    linarith only [hc]
  have hInt := integral_lt_integral_on_positive_set hi hit hle hrect hstrict
  rw [densityNearDistance_layerCurve_eq_height_average hN hk0 hpos0 hd,
    densityNearDistance_layerCurve_eq_height_average hN hk1 hpos1 hd,
    densityNearDistance_layerCurve_eq_height_average hN hkt hpost hd]
  calc
    _ = ∫ z, F z ∂(tau.prod tau) := by
      change (1 - t) * (∫ z, F0 z ∂(tau.prod tau)) +
        t * (∫ z, F1 z ∂(tau.prod tau)) =
        ∫ z, (1 - t) * F0 z + t * F1 z ∂(tau.prod tau)
      rw [integral_add (hi0.const_mul (1 - t)) (hi1.const_mul t),
        integral_const_mul, integral_const_mul]
    _ < _ := hInt

theorem densityCurve_original_near_strict_on_interval {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    (hne : canonicalDensity (params := params) wu ≠ canonicalDensity (params := params) wv)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ d0 d1 : ℝ, 0 < d0 ∧ d0 < d1 ∧ ∀ d ∈ Ioo d0 d1,
      (1 - t) * densityNearDistance params (canonicalDensity (params := params) wu) d +
        t * densityNearDistance params (canonicalDensity (params := params) wv) d <
        densityNearDistance params (densityCurve params.N
          (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) d := by
  obtain ⟨a, b, d0, d1, hab, hd0, hdd, hsub, hchange, hlens⟩ :=
    original_ground_strict_lens_rectangle hu hv hp2 wu wv hne
  obtain ⟨hk0, _, _, _, L0, hL0, hlower0⟩ := canonicalDensity_slope_data hu hp2 wu
  obtain ⟨hk1, _, _, _, L1, hL1, hlower1⟩ := canonicalDensity_slope_data hv hp2 wv
  have hpos0 : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 < unitSlope (canonicalDensity (params := params) wu) s :=
    fun s hs => hL0.trans_le (hlower0 s hs)
  have hpos1 : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 < unitSlope (canonicalDensity (params := params) wv) s :=
    fun s hs => hL1.trans_le (hlower1 s hs)
  refine ⟨d0, d1, hd0, hdd, ?_⟩
  intro d hd
  have h := densityNearDistance_layerCurve_affine_gt_of_rectangle hu.isAdmissible.1
    hk0 hk1 hpos0 hpos1 hab hsub hchange ht (hd0.trans hd.1)
    (fun s hs r hr x hx => hlens s hs r hr d hd x ⟨hx.1.le, hx.2.le⟩)
  rw [canonicalDensity_layerCurve hu hp2 wu, canonicalDensity_layerCurve hv hp2 wv] at h
  exact h

theorem densityCurve_original_interaction_strict {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    (hne : canonicalDensity (params := params) wu ≠ canonicalDensity (params := params) wv)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) * densityInteraction params (canonicalDensity (params := params) wu) +
      t * densityInteraction params (canonicalDensity (params := params) wv) <
      densityInteraction params (densityCurve params.N
        (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) := by
  let mu : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let sigma0 := canonicalDensity (params := params) wu
  let sigma1 := canonicalDensity (params := params) wv
  let sigmat := densityCurve params.N sigma0 sigma1 t
  let F : ℝ → ℝ := fun d =>
    (1 - t) * (rieszDistanceWeight params.N params.alpha d * densityNearDistance params sigma0 d) +
      t * (rieszDistanceWeight params.N params.alpha d * densityNearDistance params sigma1 d)
  let G : ℝ → ℝ := fun d =>
    rieszDistanceWeight params.N params.alpha d * densityNearDistance params sigmat d
  have htcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hd0 : DensityDomain params sigma0 := canonicalDensity_domain hu hp2 wu
  have hd1 : DensityDomain params sigma1 := canonicalDensity_domain hv hp2 wv
  have hdt : DensityDomain params sigmat := densityCurve_original_domain hu hv hp2 wu wv htcc
  have hi0 := densityDistanceLayer_outer_integrable hu.isAdmissible hp2 hd0
  have hi1 := densityDistanceLayer_outer_integrable hu.isAdmissible hp2 hd1
  have hit : Integrable G mu := densityDistanceLayer_outer_integrable hu.isAdmissible hp2 hdt
  have hi : Integrable F mu := (hi0.const_mul (1 - t)).add (hi1.const_mul t)
  obtain ⟨hk0, _, _, _, L0, hL0, hlower0⟩ := canonicalDensity_slope_data hu hp2 wu
  obtain ⟨hk1, _, _, _, L1, hL1, hlower1⟩ := canonicalDensity_slope_data hv hp2 wv
  have hpos0 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < unitSlope sigma0 s :=
    fun s hs => hL0.trans_le (hlower0 s hs)
  have hpos1 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < unitSlope sigma1 s :=
    fun s hs => hL1.trans_le (hlower1 s hs)
  have hleNear (d : ℝ) (hd : 0 < d) :
      (1 - t) * densityNearDistance params sigma0 d +
        t * densityNearDistance params sigma1 d ≤ densityNearDistance params sigmat d := by
    have h := densityNearDistance_layerCurve_affine_ge hu.isAdmissible.1
      hk0 hk1 hpos0 hpos1 htcc hd
    rw [canonicalDensity_layerCurve hu hp2 wu, canonicalDensity_layerCurve hv hp2 wv] at h
    exact h
  have hle : ∀ᵐ d ∂mu, F d ≤ G d := by
    filter_upwards [(ae_restrict_mem measurableSet_Ioi :
      ∀ᵐ d : ℝ ∂mu, d ∈ Ioi (0 : ℝ))] with d hd
    have hw := (rieszDistanceWeight_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N hd).le
    calc
      _ = rieszDistanceWeight params.N params.alpha d *
          ((1 - t) * densityNearDistance params sigma0 d +
            t * densityNearDistance params sigma1 d) := by dsimp only [F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hleNear d hd) hw
  obtain ⟨d0, d1, h0, h01, hstrictNear⟩ :=
    densityCurve_original_near_strict_on_interval hu hv hp2 wu wv hne ht
  have hsub : Ioo d0 d1 ⊆ Ioi (0 : ℝ) := fun d hd => h0.trans hd.1
  have hC : 0 < mu (Ioo d0 d1) := by
    dsimp only [mu]
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub]
    exact isOpen_Ioo.measure_pos (volume : Measure ℝ) ⟨(d0 + d1) / 2, by constructor <;> linarith⟩
  have hstrict : ∀ d ∈ Ioo d0 d1, F d < G d := by
    intro d hd
    have hw := rieszDistanceWeight_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N
      (h0.trans hd.1)
    calc
      _ = rieszDistanceWeight params.N params.alpha d *
          ((1 - t) * densityNearDistance params sigma0 d +
            t * densityNearDistance params sigma1 d) := by dsimp only [F]; ring
      _ < _ := mul_lt_mul_of_pos_left (hstrictNear d hd) hw
  have hInt := integral_lt_integral_on_positive_set hi hit hle hC hstrict
  rw [densityInteraction_eq_distance_layers hu.isAdmissible hp2 hd0,
    densityInteraction_eq_distance_layers hu.isAdmissible hp2 hd1,
    densityInteraction_eq_distance_layers hu.isAdmissible hp2 hdt]
  calc
    _ = ∫ d, F d ∂mu := by
      change (1 - t) * (∫ d in Ioi (0 : ℝ),
          rieszDistanceWeight params.N params.alpha d * densityNearDistance params sigma0 d) +
        t * (∫ d in Ioi (0 : ℝ),
          rieszDistanceWeight params.N params.alpha d * densityNearDistance params sigma1 d) =
        ∫ d in Ioi (0 : ℝ),
          (1 - t) * (rieszDistanceWeight params.N params.alpha d * densityNearDistance params sigma0 d) +
            t * (rieszDistanceWeight params.N params.alpha d * densityNearDistance params sigma1 d)
      rw [integral_add (hi0.const_mul (1 - t)) (hi1.const_mul t),
        integral_const_mul, integral_const_mul]
    _ < _ := hInt

end TfcTf000.P2Mass
