import Conjectures.Tfc.Tf039.P2MassBallPairContinuity
import Conjectures.Tfc.Tf039.P2MassGroundCurve

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

/-!
# A derived positive-height and positive-distance strict lens rectangle

The actual inverse-volume ball radius is uniformly continuous on a derived
positive compact interval of inputs. Two continuous endpoint slopes that
disagree at one interior height therefore give an open height square and a
positive distance interval whose scaled physical radii remain in the lens
for every closed interpolation time. The original ground consumer supplies
the disagreement point from literal endpoint reconstruction.

This is the geometric strict-mixture input, not a strict integral or a final
uniqueness theorem. No convexity, profile bound, stationary derivative, or
finite interaction conclusion is an assumption of this construction.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

open RadialBoundary OriginalPositiveInverse

private theorem affine_input_dist_lt {a0 a1 b0 b1 t delta : ℝ}
    (h0 : dist a0 b0 < delta) (h1 : dist a1 b1 < delta)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist ((1 - t) * a0 + t * a1) ((1 - t) * b0 + t * b1) < delta := by
  have hm : (1 - t) * (a0 - b0) + t * (a1 - b1) ∈ Ioo (-delta) delta := by
    simpa only [smul_eq_mul] using
      (convex_Ioo (𝕜 := ℝ) (-delta) delta)
        (abs_lt.mp (by simpa only [Real.dist_eq] using h0))
        (abs_lt.mp (by simpa only [Real.dist_eq] using h1))
        (sub_nonneg.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
  rw [Real.dist_eq,
    show (1 - t) * a0 + t * a1 - ((1 - t) * b0 + t * b1) =
      (1 - t) * (a0 - b0) + t * (a1 - b1) by ring]
  exact abs_lt.mpr hm

theorem exists_strict_lens_rectangle {N : ℕ} {k0 k1 : ℝ → ℝ} {s0 : ℝ}
    (hs0 : s0 ∈ Ioo (0 : ℝ) 1) (hc0 : ContinuousAt k0 s0)
    (hc1 : ContinuousAt k1 s0) (hpos0 : 0 < k0 s0) (hpos1 : 0 < k1 s0)
    (hchange : k1 s0 ≠ k0 s0) :
    ∃ a b d0 d1 : ℝ, a < b ∧ 0 < d0 ∧ d0 < d1 ∧
      Ioo a b ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ s ∈ Ioo a b, k1 s ≠ k0 s) ∧
      ∀ s ∈ Ioo a b, ∀ r ∈ Ioo a b, ∀ d ∈ Ioo d0 d1,
        ∀ t ∈ Icc (0 : ℝ) 1,
          (ballRadius N ((1 - t) * k0 s + t * k1 s) / d,
            ballRadius N ((1 - t) * k0 r + t * k1 r) / d) ∈
            ballPairLensDomain := by
  let A : ℝ := k0 s0
  let B : ℝ := k1 s0
  let L : ℝ := min A B / 2
  let H : ℝ := max A B + 1
  let m : ℝ := ballRadius N H
  have hmin : 0 < min A B := lt_min hpos0 hpos1
  have hL : 0 < L := by dsimp [L]; positivity
  have hLA : L < A := by
    dsimp [L]
    linarith [min_le_left A B]
  have hLB : L < B := by
    dsimp [L]
    linarith [min_le_right A B]
  have hAH : A < H := by
    dsimp [H]
    linarith [le_max_left A B]
  have hBH : B < H := by
    dsimp [H]
    linarith [le_max_right A B]
  have hH : 0 < H := hpos0.trans hAH
  have hm : 0 < m := ballRadius_pos hH
  have hcontR : ContinuousOn (ballRadius N) (Icc L H) := by
    intro a ha
    exact (ballRadius_continuousAt (N := N) continuousAt_id
      (hL.trans_le ha.1)).continuousWithinAt
  have huc : UniformContinuousOn (ballRadius N) (Icc L H) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcontR
  obtain ⟨delta, hdelta, hcloseR⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (m / 4) (by positivity)
  have hmem0 : ∀ᶠ s in 𝓝 s0, k0 s ∈ Icc L H := by
    have h : ∀ᶠ s in 𝓝 s0, k0 s ∈ Ioo L H :=
      hc0.preimage_mem_nhds (Ioo_mem_nhds hLA hAH)
    exact h.mono (fun _ hs => ⟨hs.1.le, hs.2.le⟩)
  have hmem1 : ∀ᶠ s in 𝓝 s0, k1 s ∈ Icc L H := by
    have h : ∀ᶠ s in 𝓝 s0, k1 s ∈ Ioo L H :=
      hc1.preimage_mem_nhds (Ioo_mem_nhds hLB hBH)
    exact h.mono (fun _ hs => ⟨hs.1.le, hs.2.le⟩)
  have hclose0 : ∀ᶠ s in 𝓝 s0, dist (k0 s) A < delta :=
    hc0.tendsto.eventually (Metric.ball_mem_nhds A hdelta)
  have hclose1 : ∀ᶠ s in 𝓝 s0, dist (k1 s) B < delta :=
    hc1.tendsto.eventually (Metric.ball_mem_nhds B hdelta)
  have hev : ∀ᶠ s in 𝓝 s0,
      s ∈ Ioo (0 : ℝ) 1 ∧ k0 s ∈ Icc L H ∧ k1 s ∈ Icc L H ∧
        dist (k0 s) A < delta ∧ dist (k1 s) B < delta ∧ k1 s ≠ k0 s := by
    filter_upwards [Ioo_mem_nhds hs0.1 hs0.2, hmem0, hmem1, hclose0, hclose1,
      (hc1.ne_iff_eventually_ne hc0).mp hchange] with s hs h0 h1 he0 he1 hn
    exact ⟨hs, h0, h1, he0, he1, hn⟩
  obtain ⟨a, b, hsab, hsub⟩ := hev.exists_Ioo_subset
  have hab : a < b := hsab.1.trans hsab.2
  have hinput (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - t) * k0 s + t * k1 s ∈ Icc L H := by
    simpa only [smul_eq_mul] using
      (convex_Icc (𝕜 := ℝ) L H) (hsub hs).2.1 (hsub hs).2.2.1
        (sub_nonneg.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
  have hanchor (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - t) * A + t * B ∈ Icc L H := by
    simpa only [smul_eq_mul] using
      (convex_Icc (𝕜 := ℝ) L H) (show A ∈ Icc L H from ⟨hLA.le, hAH.le⟩)
        (show B ∈ Icc L H from ⟨hLB.le, hBH.le⟩)
        (sub_nonneg.mpr ht.2) ht.1 (by ring : (1 - t) + t = 1)
  have hradclose (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (ballRadius N ((1 - t) * k0 s + t * k1 s))
        (ballRadius N ((1 - t) * A + t * B)) < m / 4 :=
    hcloseR _ (hinput s hs t ht) _ (hanchor t ht)
      (affine_input_dist_lt (hsub hs).2.2.2.1 (hsub hs).2.2.2.2.1 ht)
  refine ⟨a, b, m, 3 * m / 2, hab, hm, by linarith,
    (fun s hs => (hsub hs).1), (fun s hs => (hsub hs).2.2.2.2.2), ?_⟩
  intro s hs r hr d hd t ht
  let R : ℝ := ballRadius N ((1 - t) * k0 s + t * k1 s)
  let rR : ℝ := ballRadius N ((1 - t) * k0 r + t * k1 r)
  let anchorR : ℝ := ballRadius N ((1 - t) * A + t * B)
  have hps : 0 < (1 - t) * k0 s + t * k1 s := hL.trans_le (hinput s hs t ht).1
  have hpr : 0 < (1 - t) * k0 r + t * k1 r := hL.trans_le (hinput r hr t ht).1
  have hR : 0 < R := ballRadius_pos hps
  have hrR : 0 < rR := ballRadius_pos hpr
  have hmR : m ≤ R := ballRadius_antitone hps (hinput s hs t ht).2
  have hmrR : m ≤ rR := ballRadius_antitone hpr (hinput r hr t ht).2
  have hdist : dist R rR < m / 2 := by
    calc
      _ ≤ dist R anchorR + dist anchorR rR := dist_triangle _ _ _
      _ = dist R anchorR + dist rR anchorR := by rw [dist_comm anchorR rR]
      _ < m / 4 + m / 4 := add_lt_add (hradclose s hs t ht) (hradclose r hr t ht)
      _ = m / 2 := by ring
  have hdiff : -(m / 2) < R - rR ∧ R - rR < m / 2 :=
    abs_lt.mp (by simpa only [Real.dist_eq] using hdist)
  have hdpos : 0 < d := hm.trans hd.1
  change 0 < R / d ∧ 0 < rR / d ∧ |rR / d - 1| < R / d ∧ R / d < rR / d + 1
  refine ⟨div_pos hR hdpos, div_pos hrR hdpos, ?_, ?_⟩
  · rw [show rR / d - 1 = (rR - d) / d by rw [sub_div, div_self hdpos.ne'],
      abs_div, abs_of_pos hdpos]
    apply (div_lt_div_iff_of_pos_right hdpos).mpr
    apply abs_lt.mpr
    constructor <;> linarith [hd.1, hd.2, hdiff.1, hdiff.2]
  · rw [show rR / d + 1 = (rR + d) / d by rw [add_div, div_self hdpos.ne']]
    apply (div_lt_div_iff_of_pos_right hdpos).mpr
    linarith [hd.1, hdiff.2]

theorem canonicalDensity_ne_exists_unitSlope_ne {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    (hne : canonicalDensity (params := params) wu ≠ canonicalDensity (params := params) wv) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      unitSlope (canonicalDensity (params := params) wv) s ≠
        unitSlope (canonicalDensity (params := params) wu) s := by
  by_contra hnot
  have he : ∀ s ∈ Ioo (0 : ℝ) 1,
      unitSlope (canonicalDensity (params := params) wv) s =
        unitSlope (canonicalDensity (params := params) wu) s := by
    intro s hs
    by_contra hn
    exact hnot ⟨s, hs, hn⟩
  have hlayers :
      layerCurve params.N (unitSlope (canonicalDensity (params := params) wu)) =
        layerCurve params.N (unitSlope (canonicalDensity (params := params) wv)) := by
    funext x
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    simp only [ballLayer, he s hs]
  exact hne ((canonicalDensity_layerCurve hu hp2 wu).symm.trans
    (hlayers.trans (canonicalDensity_layerCurve hv hp2 wv)))

theorem original_ground_strict_lens_rectangle {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    (hne : canonicalDensity (params := params) wu ≠ canonicalDensity (params := params) wv) :
    ∃ a b d0 d1 : ℝ, a < b ∧ 0 < d0 ∧ d0 < d1 ∧
      Ioo a b ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ s ∈ Ioo a b, unitSlope (canonicalDensity (params := params) wv) s ≠
        unitSlope (canonicalDensity (params := params) wu) s) ∧
      ∀ s ∈ Ioo a b, ∀ r ∈ Ioo a b, ∀ d ∈ Ioo d0 d1,
        ∀ t ∈ Icc (0 : ℝ) 1,
          (ballRadius params.N ((1 - t) * unitSlope (canonicalDensity (params := params) wu) s +
              t * unitSlope (canonicalDensity (params := params) wv) s) / d,
            ballRadius params.N ((1 - t) * unitSlope (canonicalDensity (params := params) wu) r +
              t * unitSlope (canonicalDensity (params := params) wv) r) / d) ∈
            ballPairLensDomain := by
  obtain ⟨s0, hs0, hchange⟩ := canonicalDensity_ne_exists_unitSlope_ne hu hv hp2 wu wv hne
  obtain ⟨_, _, _, hc0, L0, hL0, hlower0⟩ := canonicalDensity_slope_data hu hp2 wu
  obtain ⟨_, _, _, hc1, L1, hL1, hlower1⟩ := canonicalDensity_slope_data hv hp2 wv
  exact exists_strict_lens_rectangle hs0
    (hc0.continuousAt (Ioo_mem_nhds hs0.1 hs0.2))
    (hc1.continuousAt (Ioo_mem_nhds hs0.1 hs0.2))
    (hL0.trans_le (hlower0 s0 hs0)) (hL1.trans_le (hlower1 s0 hs0)) hchange

end TfcTf000.P2Mass
