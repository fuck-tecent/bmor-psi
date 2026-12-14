import Mathlib
import Conjectures.Tfc.UniversalUniqueness.NightMass1
import Conjectures.Tfc.UniversalUniqueness.NightMass2
import Conjectures.Tfc.UniversalUniqueness.NightMass3
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf001.FinalRadialJump

-- TF005 quadratic mass comparison, sharing the TF027 scaling definitions.
-- Adapted from goldbach-proofs at 2af586ccdbc3ec220e91ebb2d52a1f83cb6bbe0f under Apache-2.0.
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

local instance (N : ℕ) : SFinite (lebesgue N) := by
  unfold lebesgue
  infer_instance

def ballLayerNearIntegrand (N : ℕ) (k l : ℝ → ℝ) (d : ℝ)
    (az : (ℝ × ℝ) × (Space N × Space N)) : ℝ :=
  ballLayer N k az.1.1 az.2.1 * ballLayer N l az.1.2 az.2.2 *
    (if ‖az.2.1 - az.2.2‖ < d then 1 else 0)

private theorem ballLayer_nonnegative_of_pos {N : ℕ} (k : ℝ → ℝ)
    {s : ℝ} (hs : 0 < k s) (x : Space N) : 0 ≤ ballLayer N k s x := by
  unfold ballLayer
  split_ifs
  · exact hs.le
  · exact le_rfl

private theorem ballLayerNearIntegrand_norm_row_le {N : ℕ} (hN : 1 ≤ N)
    (k l : ℝ → ℝ) {s t : ℝ} (hs : 0 < k s) (ht : 0 < l t) (d : ℝ) :
    (∫ z : Space N × Space N, ‖ballLayerNearIntegrand N k l d ((s, t), z)‖
      ∂((lebesgue N).prod (lebesgue N))) ≤ 1 := by
  have hc (z : Space N × Space N) :
      0 ≤ ballLayer N k s z.1 * ballLayer N l t z.2 :=
    mul_nonneg (ballLayer_nonnegative_of_pos k hs z.1)
      (ballLayer_nonnegative_of_pos l ht z.2)
  have hn (z : Space N × Space N) :
      0 ≤ ballLayerNearIntegrand N k l d ((s, t), z) := by
    unfold ballLayerNearIntegrand
    split_ifs
    · simpa only [mul_one] using hc z
    · simp only [mul_zero, le_refl]
  have hi := ballLayer_pair_near_integrable N k l s t d
  have hj := ballLayer_pair_tail_integrable N k l s t d
  have hcoeff : Integrable (fun z : Space N × Space N =>
      ballLayer N k s z.1 * ballLayer N l t z.2)
      ((lebesgue N).prod (lebesgue N)) := by
    apply (hi.add hj).congr
    exact Filter.Eventually.of_forall (fun z => by
      change (ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)) +
        (ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (0 : ℝ) else 1)) =
        ballLayer N k s z.1 * ballLayer N l t z.2
      by_cases hz : ‖z.1 - z.2‖ < d <;> simp [hz])
  calc
    _ = ∫ z : Space N × Space N, ballLayerNearIntegrand N k l d ((s, t), z)
        ∂((lebesgue N).prod (lebesgue N)) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun z => Real.norm_of_nonneg (hn z)))
    _ ≤ ∫ z : Space N × Space N, ballLayer N k s z.1 * ballLayer N l t z.2
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_mono_ae hi hcoeff
      exact Filter.Eventually.of_forall (fun z => by
        change (ballLayer N k s z.1 * ballLayer N l t z.2 *
          (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)) ≤
          ballLayer N k s z.1 * ballLayer N l t z.2
        by_cases hz : ‖z.1 - z.2‖ < d
        · simp only [if_pos hz, mul_one, le_refl]
        · simpa only [if_neg hz, mul_zero] using hc z)
    _ = (∫ x, ballLayer N k s x ∂lebesgue N) *
        ∫ y, ballLayer N l t y ∂lebesgue N := integral_prod_mul _ _
    _ = 1 := by rw [ballLayer_row_mass hN k hs, ballLayer_row_mass hN l ht, one_mul]

theorem ballLayerNearIntegrand_measurable {N : ℕ} {k l : ℝ → ℝ}
    (hk : Measurable k) (hl : Measurable l) (d : ℝ) :
    Measurable (ballLayerNearIntegrand N k l d) := by
  have hgeneric {X : Type} [MeasurableSpace X]
      (f g : ℝ × X → ℝ) (h : X × X → ℝ)
      (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
      Measurable (fun az : (ℝ × ℝ) × (X × X) =>
        f (az.1.1, az.2.1) * g (az.1.2, az.2.2) * h az.2) := by
    have hp : Measurable (fun az : (ℝ × ℝ) × (X × X) =>
        (az.1.1, az.2.1)) := measurable_fst.fst.prodMk measurable_snd.fst
    have hq : Measurable (fun az : (ℝ × ℝ) × (X × X) =>
        (az.1.2, az.2.2)) := measurable_fst.snd.prodMk measurable_snd.snd
    have hr : Measurable (fun az : (ℝ × ℝ) × (X × X) => az.2) := measurable_snd
    exact ((hf.comp hp).mul (hg.comp hq)).mul (hh.comp hr)
  have hbase₁ : Measurable (fun sx : ℝ × Space N => ballLayer N k sx.1 sx.2) :=
    ballLayer_measurable (N := N) hk
  have hbase₂ : Measurable (fun sx : ℝ × Space N => ballLayer N l sx.1 sx.2) :=
    ballLayer_measurable (N := N) hl
  have hnorm : Continuous (fun z : Space N × Space N => ‖z.1 - z.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  have hset : MeasurableSet {z : Space N × Space N | ‖z.1 - z.2‖ < d} :=
    (isOpen_lt hnorm continuous_const).measurableSet
  have hnear : Measurable (fun z : Space N × Space N =>
      if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0) :=
    Measurable.ite hset measurable_const measurable_const
  exact hgeneric (X := Space N) (fun sx => ballLayer N k sx.1 sx.2)
    (fun sx => ballLayer N l sx.1 sx.2)
    (fun z => if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0) hbase₁ hbase₂ hnear

theorem ballLayerNearIntegrand_integrable {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) (d : ℝ) :
    Integrable (ballLayerNearIntegrand N k l d)
      (((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (0 : ℝ) 1))).prod
        ((lebesgue N).prod (lebesgue N))) := by
  let tau : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  letI : IsFiniteMeasure tau := by dsimp only [tau]; infer_instance
  have hm : AEStronglyMeasurable (ballLayerNearIntegrand N k l d)
      ((tau.prod tau).prod ((lebesgue N).prod (lebesgue N))) :=
    (ballLayerNearIntegrand_measurable hk hl d).aestronglyMeasurable
  have hmem : ∀ᵐ s ∂tau, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := tau) (ν := tau)).ae hmem
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := tau) (ν := tau)).ae hmem
  apply (integrable_prod_iff hm).mpr
  refine ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun a =>
      ballLayer_pair_near_integrable N k l a.1 a.2 d)
  · have hconst : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (tau.prod tau) :=
      integrable_const _
    apply hconst.mono' hm.norm.integral_prod_right'
    filter_upwards [hfst, hsnd] with a ha₁ ha₂
    have hn : 0 ≤ ∫ z : Space N × Space N, ‖ballLayerNearIntegrand N k l d (a, z)‖
        ∂((lebesgue N).prod (lebesgue N)) := integral_nonneg (fun z => norm_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact ballLayerNearIntegrand_norm_row_le hN k l (hposk a.1 ha₁) (hposl a.2 ha₂) d

theorem ballLayerNearIntegrand_height_integral (N : ℕ) (k l : ℝ → ℝ) (d : ℝ)
    (z : Space N × Space N) :
    (∫ a : ℝ × ℝ, ballLayerNearIntegrand N k l d (a, z)
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))) =
      layerCurve N k z.1 * layerCurve N l z.2 *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0) := by
  change (∫ a : ℝ × ℝ, (ballLayer N k a.1 z.1 * ballLayer N l a.2 z.2) *
      (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))) =
    (∫ s in Ioo (0 : ℝ) 1, ballLayer N k s z.1) *
      (∫ t in Ioo (0 : ℝ) 1, ballLayer N l t z.2) *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
  rw [integral_mul_const,
    integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := volume.restrict (Ioo (0 : ℝ) 1))
      (fun s : ℝ => ballLayer N k s z.1) (fun t : ℝ => ballLayer N l t z.2)]

theorem layerCurve_pair_near_integrable {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) (d : ℝ) :
    Integrable (fun z : Space N × Space N =>
      layerCurve N k z.1 * layerCurve N l z.2 *
        (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0))
      ((lebesgue N).prod (lebesgue N)) := by
  apply (ballLayerNearIntegrand_integrable hN hk hl hposk hposl d).integral_prod_right.congr
  exact Filter.Eventually.of_forall (fun z => ballLayerNearIntegrand_height_integral N k l d z)

theorem layerCurve_pair_near_eq_height_pair {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) (d : ℝ) :
    (∫ z : Space N × Space N, layerCurve N k z.1 * layerCurve N l z.2 *
      (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
      ∂((lebesgue N).prod (lebesgue N))) =
      ∫ a : ℝ × ℝ, ∫ z : Space N × Space N,
        ballLayerNearIntegrand N k l d (a, z) ∂((lebesgue N).prod (lebesgue N))
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hi := ballLayerNearIntegrand_integrable hN hk hl hposk hposl d
  calc
    _ = ∫ z : Space N × Space N, ∫ a : ℝ × ℝ,
        ballLayerNearIntegrand N k l d (a, z)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
        ∂((lebesgue N).prod (lebesgue N)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z =>
        (ballLayerNearIntegrand_height_integral N k l d z).symm)
    _ = ∫ az, ballLayerNearIntegrand N k l d az
        ∂(((volume.restrict (Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Ioo (0 : ℝ) 1))).prod
          ((lebesgue N).prod (lebesgue N))) := (integral_prod_symm _ hi).symm
    _ = _ := integral_prod _ hi

set_option maxHeartbeats 2000000 in
theorem height_scaled_near_integrable {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) {d : ℝ} (hd : 0 < d) :
    Integrable (fun a : ℝ × ℝ =>
      1 - ballPairInteraction N (ballRadius N (k a.1) / d) (ballRadius N (l a.2) / d))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let tau : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hmem : ∀ᵐ s ∂tau, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := tau) (ν := tau)).ae hmem
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := tau) (ν := tau)).ae hmem
  have hbase := ballLayerNearIntegrand_integrable hN hk hl hposk hposl d
  have hleft : Integrable (fun a : ℝ × ℝ => ∫ z : Space N × Space N,
      ballLayerNearIntegrand N k l d (a, z) ∂((lebesgue N).prod (lebesgue N)))
      (tau.prod tau) :=
    Integrable.integral_prod_left (μ := tau.prod tau)
      (ν := (lebesgue N).prod (lebesgue N))
      (f := ballLayerNearIntegrand N k l d) hbase
  apply hleft.congr
  filter_upwards [hfst, hsnd] with a ha₁ ha₂
  simpa only [ballLayerNearIntegrand] using
    ballLayer_pair_near_eq_one_sub_scaled_interaction hN k l
      (hposk a.1 ha₁) (hposl a.2 ha₂) hd

theorem height_scaled_tail_integrable {N : ℕ} (hN : 1 ≤ N)
    {k l : ℝ → ℝ} (hk : Measurable k) (hl : Measurable l)
    (hposk : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s)
    (hposl : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < l t) {d : ℝ} (hd : 0 < d) :
    Integrable (fun a : ℝ × ℝ =>
      ballPairInteraction N (ballRadius N (k a.1) / d) (ballRadius N (l a.2) / d))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have hc : Integrable (fun _ : ℝ × ℝ => (1 : ℝ))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    integrable_const _
  apply (hc.sub (height_scaled_near_integrable hN hk hl hposk hposl hd)).congr
  exact Filter.Eventually.of_forall (fun a => by
    change (1 : ℝ) - (1 - ballPairInteraction N
      (ballRadius N (k a.1) / d) (ballRadius N (l a.2) / d)) =
      ballPairInteraction N (ballRadius N (k a.1) / d) (ballRadius N (l a.2) / d)
    ring)

set_option maxHeartbeats 2000000 in
theorem densityNearDistance_layerCurve_eq_height_average {params : Parameters}
    (hN : 1 ≤ params.N) {k : ℝ → ℝ} (hk : Measurable k)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s) {d : ℝ} (hd : 0 < d) :
    densityNearDistance params (layerCurve params.N k) d =
      ∫ a : ℝ × ℝ,
        1 - ballPairInteraction params.N
          (ballRadius params.N (k a.1) / d) (ballRadius params.N (k a.2) / d)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let tau : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hmem : ∀ᵐ s ∂tau, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := tau) (ν := tau)).ae hmem
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := tau) (ν := tau)).ae hmem
  calc
    _ = ∫ z : Space params.N × Space params.N,
        layerCurve params.N k z.1 * layerCurve params.N k z.2 *
          (if ‖z.1 - z.2‖ < d then (1 : ℝ) else 0)
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        by_cases hz : ‖z.1 - z.2‖ < d <;> simp [hz])
    _ = ∫ a : ℝ × ℝ, ∫ z : Space params.N × Space params.N,
        ballLayerNearIntegrand params.N k k d (a, z)
        ∂((lebesgue params.N).prod (lebesgue params.N)) ∂(tau.prod tau) :=
      layerCurve_pair_near_eq_height_pair hN hk hk hpos hpos d
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hfst, hsnd] with a ha₁ ha₂
      simpa only [ballLayerNearIntegrand] using
        ballLayer_pair_near_eq_one_sub_scaled_interaction hN k k
          (hpos a.1 ha₁) (hpos a.2 ha₂) hd

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

theorem superlevelMeasure_le_eq_lt {N : ℕ} (sigma : Profile N) {h : ℝ}
    (hlevel : lebesgue N {x | sigma x = h} = 0) :
    (lebesgue N).real {x | h ≤ sigma x} = (lebesgue N).real {x | h < sigma x} := by
  have hneq : ∀ᵐ x ∂lebesgue N, sigma x ≠ h := by
    rw [ae_iff]
    simpa only [not_not] using hlevel
  have hsets : {x | h ≤ sigma x} =ᵐ[lebesgue N] {x | h < sigma x} := by
    filter_upwards [hneq] with x hx
    exact ⟨fun hh => lt_of_le_of_ne hh hx.symm, fun hh => hh.le⟩
  exact congrArg ENNReal.toReal (measure_congr hsets)

theorem integral_density_rpow_eq_height {params : Parameters}
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma)
    (hcont : Continuous sigma) (hnn : ∀ x, 0 ≤ sigma x)
    (hmax : ∀ x, sigma x ≤ sigma 0) (hlevels : NullPositiveLevels sigma)
    {m : ℝ} (hm : 0 < m)
    (hint : Integrable (fun x => sigma x ^ m) (lebesgue params.N)) :
    (∫ x, sigma x ^ m ∂lebesgue params.N) =
      m * ∫ s in Ioo (0 : ℝ) 1, height sigma s ^ (m - 1) := by
  have hzero := hnn 0
  have hH := height_continuousOn hsigma hcont hzero hmax
  have hHpow : ContinuousOn (fun s => height sigma s ^ m) (Icc 0 1) :=
    hH.rpow_const (fun _ _ => Or.inr hm.le)
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => height sigma r ^ m)
        (heightSlope sigma s * m * height sigma s ^ (m - 1)) s := by
    intro s hs
    exact (height_hasDerivAt_slope hsigma hcont hzero hmax hlevels hs).rpow_const
      (Or.inl (height_mem_open hsigma hcont hzero hmax hs).1.ne')
  have hdnn : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ heightSlope sigma s * m * height sigma s ^ (m - 1) := by
    intro s hs
    exact mul_nonneg (mul_nonneg (heightSlope_nonnegative sigma s) hm.le)
      (Real.rpow_nonneg (height_mem_open hsigma hcont hzero hmax hs).1.le _)
  have hchange := integral_Icc_deriv_smul_of_deriv_nonneg
    (g := fun t : ℝ => (lebesgue params.N).real {x | t ≤ sigma x ^ m})
    hHpow hd hdnn (by norm_num : (0 : ℝ) ≤ 1)
  rw [height_at_zero hsigma hcont hzero, height_at_one hsigma hcont hzero hmax,
    Real.zero_rpow hm.ne', integral_Icc_eq_integral_Ioo,
    integral_Icc_eq_integral_Ioo] at hchange
  have hthreshold : ∀ s ∈ Ioo (0 : ℝ) 1,
      (lebesgue params.N).real {x | height sigma s ^ m ≤ sigma x ^ m} =
        (lebesgue params.N).real {x | height sigma s < sigma x} := by
    intro s hs
    have hh := height_mem_open hsigma hcont hzero hmax hs
    have hset : {x | height sigma s ^ m ≤ sigma x ^ m} = {x | height sigma s ≤ sigma x} := by
      ext x
      exact Real.rpow_le_rpow_iff hh.1.le (hnn x) hm
    rw [hset]
    exact superlevelMeasure_le_eq_lt sigma (hlevels _ hh)
  have hintegrand : (∫ s in Ioo (0 : ℝ) 1,
      (heightSlope sigma s * m * height sigma s ^ (m - 1)) •
        (lebesgue params.N).real {x | height sigma s ^ m ≤ sigma x ^ m}) =
      m * ∫ s in Ioo (0 : ℝ) 1, height sigma s ^ (m - 1) := by
    calc
      _ = ∫ s in Ioo (0 : ℝ) 1, m * height sigma s ^ (m - 1) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        dsimp only
        rw [smul_eq_mul, hthreshold s hs]
        have hvolume := superlevelVolume_pos hsigma.2.1 hcont
          (height_mem_open hsigma hcont hzero hmax hs).1
          (height_mem_open hsigma hcont hzero hmax hs).2
        unfold heightSlope
        field_simp [hvolume.ne']
      _ = _ := integral_const_mul _ _
  have hbounded : (fun x => sigma x ^ m) ≤ᵐ[lebesgue params.N]
      (fun _ => sigma 0 ^ m) :=
    Eventually.of_forall fun x => Real.rpow_le_rpow (hnn x) (hmax x) hm.le
  have hlayer := hint.integral_eq_integral_Ioc_meas_le
    (Eventually.of_forall fun x => Real.rpow_nonneg (hnn x) m) hbounded
  rw [integral_Ioc_eq_integral_Ioo] at hlayer
  exact hlayer.trans (hchange.symm.trans hintegrand)

def affineHeight (h0 h1 : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (1 - t) * h0 s + t * h1 s

def heightEntropy (m : ℝ) (h : ℝ → ℝ) : ℝ :=
  m * ∫ s in Ioo (0 : ℝ) 1, h s ^ (m - 1)

theorem heightEntropy_affine_convex {m t : ℝ} (hm : 2 ≤ m) (ht : t ∈ Icc 0 1)
    {h0 h1 : ℝ → ℝ} (hc0 : ContinuousOn h0 (Icc 0 1))
    (hc1 : ContinuousOn h1 (Icc 0 1))
    (hn0 : ∀ s ∈ Icc 0 1, 0 ≤ h0 s) (hn1 : ∀ s ∈ Icc 0 1, 0 ≤ h1 s) :
    heightEntropy m (affineHeight h0 h1 t) ≤
      (1 - t) * heightEntropy m h0 + t * heightEntropy m h1 := by
  have he : 1 ≤ m - 1 := by linarith
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hc : ContinuousOn (affineHeight h0 h1 t) (Icc 0 1) :=
    (continuousOn_const.mul hc0).add (continuousOn_const.mul hc1)
  have hi (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 1)) :
      IntegrableOn (fun s => h s ^ (m - 1)) (Ioo 0 1) :=
    ((hh.rpow_const (fun _ _ => Or.inr (by linarith))).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have him := hi _ hc
  have hi0 := hi _ hc0
  have hi1 := hi _ hc1
  have hiR := (hi0.const_mul (1 - t)).add (hi1.const_mul t)
  have hpoint : ∀ s ∈ Ioo (0 : ℝ) 1,
      affineHeight h0 h1 t s ^ (m - 1) ≤
        (1 - t) * h0 s ^ (m - 1) + t * h1 s ^ (m - 1) := by
    intro s hs
    have h := (convexOn_rpow he).2 (hn0 s ⟨hs.1.le, hs.2.le⟩)
      (hn1 s ⟨hs.1.le, hs.2.le⟩) ht0 ht.1 (by ring : (1 - t) + t = 1)
    simpa only [affineHeight, smul_eq_mul] using h
  have hI := integral_mono_ae him hiR
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpoint))
  change (∫ s in Ioo (0 : ℝ) 1, affineHeight h0 h1 t s ^ (m - 1)) ≤
    ∫ s in Ioo (0 : ℝ) 1, (1 - t) * h0 s ^ (m - 1) + t * h1 s ^ (m - 1) at hI
  rw [integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul,
    integral_const_mul] at hI
  unfold heightEntropy
  have hscaled := mul_le_mul_of_nonneg_left hI (show 0 ≤ m by linarith)
  nlinarith only [hscaled]

theorem heightEntropy_two_affine {h0 h1 : ℝ → ℝ} {t : ℝ}
    (hi0 : IntegrableOn h0 (Ioo (0 : ℝ) 1))
    (hi1 : IntegrableOn h1 (Ioo (0 : ℝ) 1)) :
    heightEntropy 2 (affineHeight h0 h1 t) =
      (1 - t) * heightEntropy 2 h0 + t * heightEntropy 2 h1 := by
  simp only [heightEntropy, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  unfold affineHeight
  rw [integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul,
    integral_const_mul]
  ring

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

local instance (N : ℕ) : SFinite (lebesgue N) := by unfold lebesgue; infer_instance

def curvePrimitive (k : ℝ → ℝ) (s : ℝ) : ℝ := ∫ a in Ioo (0 : ℝ) s, k a

private theorem ballLayer_row_integrable {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) (x : Space N) :
    IntegrableOn (fun a => ballLayer N k a x) (Ioo (0 : ℝ) 1) := by
  have hm : AEStronglyMeasurable (fun a => ballLayer N k a x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((ballLayer_measurable hk).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  apply hi.mono' hm
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
  unfold ballLayer
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (hpos a ha)]
  · simpa only [norm_zero] using (hpos a ha).le

private theorem split_row {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (x : Space N) :
    layerCurve N k x = (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) +
      ∫ a in Ioo s 1, ballLayer N k a x := by
  have hrow := ballLayer_row_integrable hk hi hpos x
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mpr hrow
  have hleft := hint.mono_set (by
    rw [uIcc_of_le hs.1.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨ha.1, ha.2.trans hs.2.le⟩)
  have hright := hint.mono_set (by
    rw [uIcc_of_le hs.2.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨hs.1.le.trans ha.1, ha.2⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
  simpa only [intervalIntegral.integral_of_le hs.1.le,
    intervalIntegral.integral_of_le hs.2.le,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, layerCurve] using hsplit.symm

theorem layerCurve_min_curvePrimitive {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (x : Space N) :
    min (layerCurve N k x) (curvePrimitive k s) =
      ∫ a in Ioo (0 : ℝ) s, ballLayer N k a x := by
  have hsplit := split_row hk hi hpos hs x
  have hsubset : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hrightsubset : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨hs.1.trans ha.1, ha.2⟩
  by_cases hb : ‖x‖ < ballRadius N (k s)
  · have hprefix : (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) = curvePrimitive k s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have hradius := ballRadius_antitone (N := N) (hpos a (hsubset ha))
        (hmono (hsubset ha) hs ha.2.le)
      exact if_pos (hb.trans_le hradius)
    have hrightnn : 0 ≤ ∫ a in Ioo s 1, ballLayer N k a x := by
      apply integral_nonneg_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact (hpos a (hrightsubset ha)).le
      · exact le_rfl
    have hle : curvePrimitive k s ≤ layerCurve N k x := by rw [hsplit, hprefix]; linarith
    rw [min_eq_right hle, hprefix]
  · have htail : (∫ a in Ioo s 1, ballLayer N k a x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      have hradius := ballRadius_antitone (N := N) (hpos s hs)
        (hmono hs (hrightsubset ha) ha.1.le)
      exact if_neg (fun hx => hb (hx.trans_le hradius))
    have hrowleft := (ballLayer_row_integrable hk hi hpos x).mono_set hsubset
    have hkileft := hi.mono_set hsubset
    have hle : (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) ≤ curvePrimitive k s := by
      apply integral_mono_ae hrowleft hkileft
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact le_rfl
      · exact (hpos a (hsubset ha)).le
    rw [hsplit, htail, add_zero, min_eq_left hle]

theorem heightMass_layerCurve_curvePrimitive {params : Parameters} (hN : 1 ≤ params.N)
    {k : ℝ → ℝ} (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ a ∈ Ioo (0 : ℝ) 1, L ≤ k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    heightMass (layerCurve params.N k) (curvePrimitive k s) = s := by
  have hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a := fun a ha => hL.trans_le (hlower a ha)
  have hsubset : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hprod := (ballLayer_integrable_prod (N := params.N) hk hi hL hlower).mono_measure
    (Measure.prod_mono (Measure.restrict_mono_set volume hsubset) le_rfl)
  have hswap := integral_integral_swap
    (f := fun (a : ℝ) (x : Space params.N) => ballLayer params.N k a x) hprod
  unfold heightMass clippedDensity
  calc
    _ = ∫ x : Space params.N, (∫ a in Ioo (0 : ℝ) s,
        ballLayer params.N k a x) ∂lebesgue params.N := by
      apply integral_congr_ae
      exact Eventually.of_forall (layerCurve_min_curvePrimitive hk hi hpos hmono hs)
    _ = ∫ a : ℝ in Ioo (0 : ℝ) s, ∫ x : Space params.N,
        ballLayer params.N k a x ∂lebesgue params.N := hswap.symm
    _ = ∫ a in Ioo (0 : ℝ) s, (1 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      exact ballLayer_row_mass hN k (hpos a (hsubset ha))
    _ = s := by norm_num [setIntegral_const, measureReal_def, hs.1.le]

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem superlevelVolume_continuousAt {N : ℕ} {sigma : Profile N}
    (hsigma : Integrable sigma (lebesgue N)) (hcont : Continuous sigma)
    {h : ℝ} (hh : 0 < h) (hlevel : lebesgue N {x | sigma x = h} = 0) :
    ContinuousAt (fun t : ℝ => (lebesgue N).real {x | t < sigma x}) h := by
  classical
  let S : Set (Space N) := {x | h / 2 < sigma x}
  let B : Profile N := S.indicator (fun _ => (1 : ℝ))
  let F : ℝ → Space N → ℝ := fun t => {x | t < sigma x}.indicator (fun _ => (1 : ℝ))
  have hSm : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  have hBI : Integrable B (lebesgue N) :=
    (integrable_indicator_iff hSm).mpr
      (integrableOn_const (hsigma.measure_gt_lt_top (by linarith : 0 < h / 2)).ne)
  have hFm : ∀ᶠ t in 𝓝 h, AEStronglyMeasurable (F t) (lebesgue N) :=
    Eventually.of_forall fun t =>
      aestronglyMeasurable_const.indicator (isOpen_lt continuous_const hcont).measurableSet
  have hbound : ∀ᶠ t in 𝓝 h, ∀ᵐ x ∂lebesgue N, ‖F t x‖ ≤ B x := by
    filter_upwards [eventually_gt_nhds (by linarith : h / 2 < h)] with t ht
    exact Eventually.of_forall fun x => by
      by_cases hx : t < sigma x
      · have hSx : x ∈ S := ht.trans hx
        have hxmem : x ∈ {x : Space N | t < sigma x} := hx
        simp only [F, B, indicator_of_mem hxmem, indicator_of_mem hSx, norm_one, le_refl]
      · have hxout : x ∉ {x : Space N | t < sigma x} := hx
        rw [show F t x = 0 from indicator_of_notMem hxout _]
        simpa only [norm_zero] using
          (show 0 ≤ B x from indicator_nonneg (fun _ _ => zero_le_one) x)
  have hne : ∀ᵐ x ∂lebesgue N, sigma x ≠ h := by
    rw [ae_iff]
    simpa only [not_not] using hlevel
  have hc : ∀ᵐ x ∂lebesgue N, ContinuousAt (fun t => F t x) h := by
    filter_upwards [hne] with x hx
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ => F h x) h).congr_of_eventuallyEq
    rcases lt_or_gt_of_ne hx with hxh | hhx
    · filter_upwards [eventually_gt_nhds hxh] with t ht
      have htout : x ∉ {x | t < sigma x} := not_lt.mpr ht.le
      have hhout : x ∉ {x | h < sigma x} := not_lt.mpr hxh.le
      simp only [F, indicator_of_notMem htout, indicator_of_notMem hhout]
    · filter_upwards [eventually_lt_nhds hhx] with t ht
      have htmem : x ∈ {x : Space N | t < sigma x} := ht
      have hhmem : x ∈ {x : Space N | h < sigma x} := hhx
      simp only [F, indicator_of_mem htmem, indicator_of_mem hhmem]
  have hdct := continuousAt_of_dominated hFm hbound hBI hc
  have heq : (fun t => ∫ x, F t x ∂lebesgue N) =
      (fun t => (lebesgue N).real {x | t < sigma x}) := by
    funext t
    exact integral_indicator_one (isOpen_lt continuous_const hcont).measurableSet
  rwa [heq] at hdct

theorem heightSlope_continuousAt {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    ContinuousAt (heightSlope sigma) s := by
  have hh := height_mem_open hsigma hcont hzero hmax hs
  have hV := superlevelVolume_continuousAt hsigma.2.1 hcont hh.1 (hlevels _ hh)
  exact (hV.comp (height_continuousAt hsigma hcont hzero hmax hs)).inv₀
    (superlevelVolume_pos hsigma.2.1 hcont hh.1 hh.2).ne'

theorem unitSlope_continuousOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    ContinuousOn (unitSlope sigma) (Ioo (0 : ℝ) 1) := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply (heightSlope_continuousAt hsigma hcont hzero hmax hlevels hs).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with a ha
  exact indicator_of_mem ha _

theorem ballRadius_continuousAt {N : ℕ} {k : ℝ → ℝ} {s : ℝ}
    (hk : ContinuousAt k s) (hpos : 0 < k s) :
    ContinuousAt (fun a => ballRadius N (k a)) s := by
  exact (continuousAt_const.mul hk).rpow_const
    (Or.inl (mul_pos (unitBallMass_pos N) hpos).ne')

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

private theorem curveLayer_row_integrable {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) (x : Space N) :
    IntegrableOn (fun a => ballLayer N k a x) (Ioo (0 : ℝ) 1) := by
  apply hi.mono'
    (((ballLayer_measurable hk).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
  change ‖ballLayer N k a x‖ ≤ k a
  unfold ballLayer
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (hpos a ha)]
  · simpa only [norm_zero] using (hpos a ha).le

private theorem curveLayer_split {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (x : Space N) :
    layerCurve N k x = (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) +
      ∫ a in Ioo s 1, ballLayer N k a x := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mpr (curveLayer_row_integrable hk hi hpos x)
  have hleft := hint.mono_set (by
    rw [uIcc_of_le hs.1.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨ha.1, ha.2.trans hs.2.le⟩)
  have hright := hint.mono_set (by
    rw [uIcc_of_le hs.2.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun a ha => ⟨hs.1.le.trans ha.1, ha.2⟩)
  simpa only [intervalIntegral.integral_of_le hs.1.le,
    intervalIntegral.integral_of_le hs.2.le,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, layerCurve] using
      (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm

theorem layerCurve_gt_curvePrimitive_iff {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hc : ContinuousAt k s) (x : Space N) :
    curvePrimitive k s < layerCurve N k x ↔ ‖x‖ < ballRadius N (k s) := by
  have hleftsub : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans hs.2⟩
  have hrightsub : Ioo s 1 ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨hs.1.trans ha.1, ha.2⟩
  have hsplit := curveLayer_split hk hi hpos hs x
  by_cases hb : ‖x‖ < ballRadius N (k s)
  · have hprefix : (∫ a in Ioo (0 : ℝ) s, ballLayer N k a x) = curvePrimitive k s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have hr := ballRadius_antitone (N := N) (hpos a (hleftsub ha))
        (hmono (hleftsub ha) hs ha.2.le)
      exact if_pos (hb.trans_le hr)
    have hn : ∀ᶠ a in 𝓝 s, ‖x‖ < ballRadius N (k a) ∧ a ∈ Ioo (0 : ℝ) 1 :=
      ((ballRadius_continuousAt hc (hpos s hs)).tendsto.eventually
        (eventually_gt_nhds hb)).and (Ioo_mem_nhds hs.1 hs.2)
    obtain ⟨l, u, hsu, hinterval⟩ := hn.exists_Ioo_subset
    have hsupport : Ioo s u ⊆ Function.support (fun a => ballLayer N k a x) ∩ Ioo s 1 := by
      intro a ha
      have hgood := hinterval ⟨hsu.1.trans ha.1, ha.2⟩
      refine ⟨?_, ha.1, hgood.2.2⟩
      change ballLayer N k a x ≠ 0
      rw [ballLayer, if_pos hgood.1]
      exact (hpos a hgood.2).ne'
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo s 1)] (fun a => ballLayer N k a x) := by
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact (hpos a (hrightsub ha)).le
      · exact le_rfl
    have htail : 0 < ∫ a in Ioo s 1, ballLayer N k a x :=
      (setIntegral_pos_iff_support_of_nonneg_ae hnn
        ((curveLayer_row_integrable hk hi hpos x).mono_set hrightsub)).mpr
          ((show 0 < (volume : Measure ℝ) (Ioo s u) by
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hsu.2)).trans_le (measure_mono hsupport))
    rw [hsplit, hprefix]
    exact ⟨fun _ => hb, fun _ => lt_add_of_pos_right _ htail⟩
  · have htail : (∫ a in Ioo s 1, ballLayer N k a x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      have hr := ballRadius_antitone (N := N) (hpos s hs)
        (hmono hs (hrightsub ha) ha.1.le)
      exact if_neg (fun hx => hb (hx.trans_le hr))
    have hle : layerCurve N k x ≤ curvePrimitive k s := by
      rw [hsplit, htail, add_zero]
      apply integral_mono_ae
        ((curveLayer_row_integrable hk hi hpos x).mono_set hleftsub) (hi.mono_set hleftsub)
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
      unfold ballLayer
      split_ifs
      · exact le_rfl
      · exact (hpos a (hleftsub ha)).le
    exact ⟨fun h => False.elim ((not_lt_of_ge hle) h), fun h => False.elim (hb h)⟩

theorem layerCurve_superlevel_ball {N : ℕ} {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hc : ContinuousAt k s) :
    {x | curvePrimitive k s < layerCurve N k x} =
      Metric.ball (0 : Space N) (ballRadius N (k s)) := by
  ext x
  simpa only [mem_setOf_eq, Metric.mem_ball, dist_zero_right] using
    layerCurve_gt_curvePrimitive_iff hk hi hpos hmono hs hc x

theorem layerCurve_superlevel_volume {N : ℕ} (hN : 1 ≤ N) {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    (hpos : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < k a)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hc : ContinuousAt k s) :
    (lebesgue N).real {x | curvePrimitive k s < layerCurve N k x} = (k s)⁻¹ := by
  rw [layerCurve_superlevel_ball hk hi hpos hmono hs hc]
  exact ballRadius_ball_mass hN (hpos s hs)

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

theorem curvePrimitive_zero (k : ℝ → ℝ) : curvePrimitive k 0 = 0 := by
  simp [curvePrimitive]

theorem curvePrimitive_continuousOn {k : ℝ → ℝ}
    (hi : IntegrableOn k (Ioo (0 : ℝ) 1)) :
    ContinuousOn (curvePrimitive k) (Icc (0 : ℝ) 1) := by
  have hIcc : IntegrableOn k (Icc (0 : ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact hi
  have hc := intervalIntegral.continuousOn_primitive hIcc
  have heq : (fun s : ℝ => ∫ a in Ioc (0 : ℝ) s, k a) = curvePrimitive k := by
    funext s
    exact integral_Ioc_eq_integral_Ioo
  rwa [heq] at hc

theorem curvePrimitive_hasDerivAt {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Ioo 0 1) (hc : ContinuousAt k s) :
    HasDerivAt (curvePrimitive k) (k s) s := by
  have hleft : IntegrableOn k (Ioo (0 : ℝ) s) :=
    hi.mono_set (fun a ha => ⟨ha.1, ha.2.trans hs.2⟩)
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr hleft
  apply (intervalIntegral.integral_hasDerivAt_right hint
    hk.stronglyMeasurable.stronglyMeasurableAtFilter hc).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs.1] with a ha
  rw [curvePrimitive, intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]

theorem curvePrimitive_nonnegative {k : ℝ → ℝ}
    (hnn : ∀ a ∈ Ioo (0 : ℝ) 1, 0 ≤ k a) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 ≤ curvePrimitive k s := by
  apply integral_nonneg_of_ae
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with a ha
  exact hnn a ⟨ha.1, ha.2.trans_le hs.2⟩

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

theorem bounded_strict_layercake {N : ℕ} {f : Profile N} {M : ℝ}
    (hi : Integrable f (lebesgue N)) (hnn : 0 ≤ᵐ[lebesgue N] f)
    (hb : f ≤ᵐ[lebesgue N] (fun _ => M)) :
    (∫ x, f x ∂lebesgue N) =
      ∫ h in Ioo (0 : ℝ) M, (lebesgue N).real {x | h < f x} := by
  rw [hi.integral_eq_integral_meas_lt hnn]
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    nullMeasurableSet_Ioi Ioo_subset_Ioi_self
  apply Eventually.of_forall
  intro h hh
  have hMh : M ≤ h := le_of_not_gt (fun hhM => hh.2 ⟨hh.1, hhM⟩)
  have hz : lebesgue N {x | h < f x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hb] with x hx
    exact not_lt.mpr (hx.trans hMh)
  simp only [measureReal_def, hz, ENNReal.toReal_zero]

theorem layerCurve_entropy_eq {params : Parameters} (hN : 1 ≤ params.N)
    {k : ℝ → ℝ} (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1))
    (hc : ContinuousOn k (Ioo (0 : ℝ) 1)) {m : ℝ} (hm : 1 ≤ m)
    (hentropy : Integrable (fun x => layerCurve params.N k x ^ m) (lebesgue params.N)) :
    (∫ x, layerCurve params.N k x ^ m ∂lebesgue params.N) =
      heightEntropy m (curvePrimitive k) := by
  have hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k s := fun s hs => hL.trans_le (hlower s hs)
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hb := layerCurve_bounds_and_support (N := params.N) hk hi hL hlower
  have hHnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ curvePrimitive k s :=
    fun s hs => curvePrimitive_nonnegative (fun a ha => (hpos a ha).le) hs
  have hH := curvePrimitive_continuousOn hi
  have hHpow := hH.rpow_const (fun s hs => Or.inr hmpos.le)
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun a => curvePrimitive k a ^ m)
        (k s * m * curvePrimitive k s ^ (m - 1)) s := by
    intro s hs
    exact (curvePrimitive_hasDerivAt hk hi hs
      ((hc s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2))).rpow_const (Or.inr hm)
  have hdnn : ∀ s ∈ Ioo (0 : ℝ) 1,
      0 ≤ k s * m * curvePrimitive k s ^ (m - 1) := by
    intro s hs
    exact mul_nonneg (mul_nonneg (hpos s hs).le hmpos.le)
      (Real.rpow_nonneg (hHnn s ⟨hs.1.le, hs.2.le⟩) _)
  have hchange := integral_Icc_deriv_smul_of_deriv_nonneg
    (g := fun h : ℝ => (lebesgue params.N).real {x | h < layerCurve params.N k x ^ m})
    hHpow hd hdnn (by norm_num : (0 : ℝ) ≤ 1)
  rw [curvePrimitive_zero, Real.zero_rpow hmpos.ne',
    integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at hchange
  have hthreshold : ∀ s ∈ Ioo (0 : ℝ) 1,
      (lebesgue params.N).real {x | curvePrimitive k s ^ m < layerCurve params.N k x ^ m} =
        (k s)⁻¹ := by
    intro s hs
    have hset : {x | curvePrimitive k s ^ m < layerCurve params.N k x ^ m} =
        {x | curvePrimitive k s < layerCurve params.N k x} := by
      ext x
      exact Real.rpow_lt_rpow_iff (hHnn s ⟨hs.1.le, hs.2.le⟩) (hb x).1 hmpos
    rw [hset]
    exact layerCurve_superlevel_volume hN hk hi hpos hmono hs
      ((hc s hs).continuousAt (Ioo_mem_nhds hs.1 hs.2))
  have hintegrand : (∫ s in Ioo (0 : ℝ) 1,
      (k s * m * curvePrimitive k s ^ (m - 1)) •
        (lebesgue params.N).real {x | curvePrimitive k s ^ m < layerCurve params.N k x ^ m}) =
      heightEntropy m (curvePrimitive k) := by
    unfold heightEntropy
    calc
      _ = ∫ s in Ioo (0 : ℝ) 1, m * curvePrimitive k s ^ (m - 1) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        dsimp only
        rw [smul_eq_mul, hthreshold s hs]
        field_simp [(hpos s hs).ne']
      _ = _ := integral_const_mul _ _
  have hlayer := bounded_strict_layercake hentropy
    (Eventually.of_forall fun x => Real.rpow_nonneg (hb x).1 m)
    (Eventually.of_forall fun x =>
      Real.rpow_le_rpow (hb x).1 (hb x).2.1 hmpos.le)
  exact hlayer.trans (hchange.symm.trans hintegrand)

theorem layerCurve_original_entropy_eq {params : Parameters} (hp : params.IsAdmissible)
    (hq : 4 ≤ params.q) {k : ℝ → ℝ}
    (hk : Measurable k) (hi : IntegrableOn k (Ioo (0 : ℝ) 1))
    {L : ℝ} (hL : 0 < L) (hlower : ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ k s)
    (hmono : MonotoneOn k (Ioo (0 : ℝ) 1))
    (hc : ContinuousOn k (Ioo (0 : ℝ) 1)) :
    (∫ x, layerCurve params.N k x ^ entropyExponent params ∂lebesgue params.N) =
      heightEntropy (entropyExponent params) (curvePrimitive k) := by
  have hdom := layerCurve_densityDomain hp.1 hk hi hL hlower
  apply layerCurve_entropy_eq hp.1 hk hi hL hlower hmono hc
  · unfold entropyExponent
    linarith
  · exact density_entropy_integrable hp hdom

end TfcTf000.P2Mass
end

noncomputable section
open MeasureTheory Set Filter

namespace TfcTf000.P2Mass

open RadialBoundary OriginalPositiveInverse

def densityCurve (N : ℕ) (sigma0 sigma1 : Profile N) (t : ℝ) : Profile N :=
  layerCurve N (affineHeight (unitSlope sigma0) (unitSlope sigma1) t)

theorem canonicalDensity_slope_data {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hp2 : params.p = 2) (w : WeakRadialWitness u) :
    Measurable (unitSlope (canonicalDensity (params := params) w)) ∧
      IntegrableOn (unitSlope (canonicalDensity (params := params) w)) (Ioo (0 : ℝ) 1) ∧
      MonotoneOn (unitSlope (canonicalDensity (params := params) w)) (Ioo (0 : ℝ) 1) ∧
      ContinuousOn (unitSlope (canonicalDensity (params := params) w)) (Ioo (0 : ℝ) 1) ∧
      ∃ L : ℝ, 0 < L ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, L ≤ unitSlope (canonicalDensity (params := params) w) s := by
  obtain ⟨hdom, hcont, hnn, hmax, hlevels⟩ := original_ground_height_inputs hu hp2 w
  have hR := (ground_support_p_eq_two w hu hp2).1
  have hsupp : ∀ x, x ∉ Metric.ball (0 : Space params.N) w.supportRadius →
      canonicalDensity (params := params) w x = 0 := by
    intro x hx
    simp [canonicalDensity, normalizedDensity, quadraticGroundRepresentative,
      indicator_of_notMem hx]
  have hlower := unitSlope_lower_bound hdom hcont (hnn 0) hmax hR hsupp
  refine ⟨unitSlope_measurable hdom hcont (hnn 0) hmax,
    unitSlope_integrableOn hdom hcont (hnn 0) hmax hlevels, ?_,
    unitSlope_continuousOn hdom hcont (hnn 0) hmax hlevels,
    _, hlower.1, hlower.2⟩
  intro a ha b hb hab
  rw [unitSlope, indicator_of_mem ha, indicator_of_mem hb]
  exact heightSlope_monotoneOn hdom hcont (hnn 0) hmax ha hb hab

theorem curvePrimitive_unitSlope_eq_height {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {s : ℝ} (hs : s ∈ Icc 0 1) :
    curvePrimitive (unitSlope sigma) s = height sigma s := by
  calc
    _ = ∫ a in Ioo (0 : ℝ) s, heightSlope sigma a := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      have haunit : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans_le hs.2⟩
      exact indicator_of_mem haunit _
    _ = ∫ a in (0 : ℝ)..s, heightSlope sigma a := by
      rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
    _ = height sigma s := heightSlope_primitive hsigma hcont hzero hmax hlevels hs

theorem curvePrimitive_affineHeight {k0 k1 : ℝ → ℝ}
    (hi0 : IntegrableOn k0 (Ioo (0 : ℝ) 1))
    (hi1 : IntegrableOn k1 (Ioo (0 : ℝ) 1)) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    curvePrimitive (affineHeight k0 k1 t) s =
      affineHeight (curvePrimitive k0) (curvePrimitive k1) t s := by
  have hsub : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) 1 :=
    fun a ha => ⟨ha.1, ha.2.trans_le hs.2⟩
  unfold curvePrimitive affineHeight
  rw [integral_add ((hi0.mono_set hsub).const_mul _) ((hi1.mono_set hsub).const_mul _),
    integral_const_mul, integral_const_mul]

theorem densityCurve_original_domain {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) (hp2 : params.p = 2)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) {t : ℝ} (ht : t ∈ Icc 0 1) :
    DensityDomain params (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) := by
  obtain ⟨hm0, hi0, _, _, L0, hL0, hl0⟩ := canonicalDensity_slope_data hu hp2 wu
  obtain ⟨hm1, hi1, _, _, L1, hL1, hl1⟩ := canonicalDensity_slope_data hv hp2 wv
  exact affineSlope_densityDomain hu.isAdmissible.1 hm0 hm1 hi0 hi1 hL0 hL1 hl0 hl1 ht

theorem densityCurve_original_entropy_eq {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) (hp2 : params.p = 2)
    (hq : 4 ≤ params.q) (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ x, densityCurve params.N (canonicalDensity (params := params) wu)
        (canonicalDensity (params := params) wv) t x ^ entropyExponent params
      ∂lebesgue params.N) =
      heightEntropy (entropyExponent params)
        (affineHeight (height (canonicalDensity (params := params) wu))
          (height (canonicalDensity (params := params) wv)) t) := by
  obtain ⟨hm0, hi0, hmono0, hc0, L0, hL0, hl0⟩ := canonicalDensity_slope_data hu hp2 wu
  obtain ⟨hm1, hi1, hmono1, hc1, L1, hL1, hl1⟩ := canonicalDensity_slope_data hv hp2 wv
  obtain ⟨hdom0, hcont0, hnn0, hmax0, hlevels0⟩ := original_ground_height_inputs hu hp2 wu
  obtain ⟨hdom1, hcont1, hnn1, hmax1, hlevels1⟩ := original_ground_height_inputs hv hp2 wv
  have hL : 0 < min L0 L1 := lt_min hL0 hL1
  have hl : ∀ s ∈ Ioo (0 : ℝ) 1,
      min L0 L1 ≤ affineHeight (unitSlope (canonicalDensity (params := params) wu))
        (unitSlope (canonicalDensity (params := params) wv)) t s := by
    intro s hs
    have ha := mul_le_mul_of_nonneg_left ((min_le_left L0 L1).trans (hl0 s hs))
      (sub_nonneg.mpr ht.2)
    have hb := mul_le_mul_of_nonneg_left ((min_le_right L0 L1).trans (hl1 s hs)) ht.1
    unfold affineHeight
    nlinarith
  have hmono : MonotoneOn (affineHeight
      (unitSlope (canonicalDensity (params := params) wu))
      (unitSlope (canonicalDensity (params := params) wv)) t) (Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    unfold affineHeight
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hmono0 ha hb hab) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hmono1 ha hb hab) ht.1)
  have hcurve := layerCurve_original_entropy_eq hu.isAdmissible hq
    ((measurable_const.mul hm0).add (measurable_const.mul hm1))
    ((hi0.const_mul (1 - t)).add (hi1.const_mul t)) hL hl hmono
    ((continuousOn_const.mul hc0).add (continuousOn_const.mul hc1))
  refine hcurve.trans ?_
  unfold heightEntropy
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change curvePrimitive (affineHeight
    (unitSlope (canonicalDensity (params := params) wu))
    (unitSlope (canonicalDensity (params := params) wv)) t) s ^ (entropyExponent params - 1) =
      affineHeight (height (canonicalDensity (params := params) wu))
        (height (canonicalDensity (params := params) wv)) t s ^ (entropyExponent params - 1)
  rw [curvePrimitive_affineHeight hi0 hi1 t ⟨hs.1.le, hs.2.le⟩]
  simp only [affineHeight,
    curvePrimitive_unitSlope_eq_height hdom0 hcont0 (hnn0 0) hmax0 hlevels0 ⟨hs.1.le, hs.2.le⟩,
    curvePrimitive_unitSlope_eq_height hdom1 hcont1 (hnn1 0) hmax1 hlevels1 ⟨hs.1.le, hs.2.le⟩]

theorem densityCurve_original_entropy_convex {params : Parameters} {u v : Profile params.N}
    (hu : IsGroundState params u) (hv : IsGroundState params v) (hp2 : params.p = 2)
    (hq : 4 ≤ params.q) (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ x, densityCurve params.N (canonicalDensity (params := params) wu)
        (canonicalDensity (params := params) wv) t x ^ entropyExponent params
      ∂lebesgue params.N) ≤
      (1 - t) * (∫ x, canonicalDensity (params := params) wu x ^ entropyExponent params
        ∂lebesgue params.N) +
      t * (∫ x, canonicalDensity (params := params) wv x ^ entropyExponent params
        ∂lebesgue params.N) := by
  obtain ⟨hdom0, hcont0, hnn0, hmax0, hlevels0⟩ := original_ground_height_inputs hu hp2 wu
  obtain ⟨hdom1, hcont1, hnn1, hmax1, hlevels1⟩ := original_ground_height_inputs hv hp2 wv
  have hm : 2 ≤ entropyExponent params := by unfold entropyExponent; linarith
  have hE0 := integral_density_rpow_eq_height hdom0 hcont0 hnn0 hmax0 hlevels0
    (lt_of_lt_of_le two_pos hm) (density_entropy_integrable hu.isAdmissible hdom0)
  have hE1 := integral_density_rpow_eq_height hdom1 hcont1 hnn1 hmax1 hlevels1
    (lt_of_lt_of_le two_pos hm) (density_entropy_integrable hv.isAdmissible hdom1)
  have hconvex := heightEntropy_affine_convex hm ht
    (height_continuousOn hdom0 hcont0 (hnn0 0) hmax0)
    (height_continuousOn hdom1 hcont1 (hnn1 0) hmax1)
    (fun s hs => (height_mem hdom0 hcont0 (hnn0 0) hmax0 hs).1)
    (fun s hs => (height_mem hdom1 hcont1 (hnn1 0) hmax1 hs).1)
  change (∫ x, canonicalDensity (params := params) wu x ^ entropyExponent params
    ∂lebesgue params.N) = heightEntropy (entropyExponent params)
      (height (canonicalDensity (params := params) wu)) at hE0
  change (∫ x, canonicalDensity (params := params) wv x ^ entropyExponent params
    ∂lebesgue params.N) = heightEntropy (entropyExponent params)
      (height (canonicalDensity (params := params) wv)) at hE1
  rw [densityCurve_original_entropy_eq hu hv hp2 hq wu wv ht, hE0, hE1]
  exact hconvex

end TfcTf000.P2Mass
end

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
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (le_trans (min_le_left _ _) (hlower0 s hs)) (sub_nonneg.mpr ht.2)
        · exact mul_le_mul_of_nonneg_left
            (le_trans (min_le_right _ _) (hlower1 s hs)) ht.1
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
end

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace TfcTf000.P2Mass

open RadialBoundary OriginalPositiveInverse

theorem canonicalDensity_probabilityEnergy_minimizes {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hq : 4 ≤ params.q) (wu : WeakRadialWitness u)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) ≤
      probabilityEnergy params (massL2 u) sigma := by
  have hae := (ground_canonical_p_eq_two wu hu hp2).1
  have hrep := (isGroundState_congr_ae hae).mp hu
  have hmass := massL2_congr_ae hae
  have hmin := ground_probabilityEnergy_minimizes hrep hp2 hq hsigma
  rw [← hmass] at hmin
  exact hmin

theorem original_canonical_probabilityEnergy_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) :
    probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) =
      probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wv) := by
  have hmass : massL2 u = massL2 v := (original_common_moments hu hv).2.2.1
  have hforward := canonicalDensity_probabilityEnergy_minimizes hu hp2 hq wu
    (canonicalDensity_domain hv hp2 wv)
  have hback := canonicalDensity_probabilityEnergy_minimizes hv hp2 hq wv
    (canonicalDensity_domain hu hp2 wu)
  rw [← hmass] at hback
  exact le_antisymm hforward hback

theorem densityCurve_original_probabilityEnergy_chord {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) ≤
      (1 - t) * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) +
        t * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wv) := by
  have hA := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hm := entropyExponent_ge_two hq
  have hden : 0 < entropyExponent params - 1 := by linarith
  have hcoeff : 0 ≤ gamma params (massL2 u) / 2 :=
    (div_pos (gamma_pos hq hA) two_pos).le
  have hentropy := densityCurve_original_entropy_convex hu hv hp2 hq wu wv ht
  have hinteraction := densityCurve_original_interaction_concave hu hv hp2 wu wv ht
  have hgeneric (I0 I1 It D0 D1 Dt : ℝ)
      (hI : It ≤ (1 - t) * I0 + t * I1)
      (hD : (1 - t) * D0 + t * D1 ≤ Dt) :
      It / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * Dt ≤
        (1 - t) * (I0 / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * D0) +
          t * (I1 / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * D1) := by
    calc
      _ ≤ ((1 - t) * I0 + t * I1) / (entropyExponent params - 1) -
          gamma params (massL2 u) / 2 * ((1 - t) * D0 + t * D1) :=
        sub_le_sub (div_le_div_of_nonneg_right hI hden.le)
          (mul_le_mul_of_nonneg_left hD hcoeff)
      _ = _ := by ring
  simp only [probabilityEnergy_eq]
  exact hgeneric _ _ _ _ _ _ hentropy hinteraction

theorem densityCurve_original_probabilityEnergy_constant {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) =
      probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) := by
  have hlower := canonicalDensity_probabilityEnergy_minimizes hu hp2 hq wu
    (densityCurve_original_domain hu hv hp2 wu wv ht)
  have hchord := densityCurve_original_probabilityEnergy_chord hu hv hp2 hq wu wv ht
  have hends := original_canonical_probabilityEnergy_eq hu hv hp2 hq wu wv
  have hupper : probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) ≤
      probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) := by
    calc
      _ ≤ (1 - t) * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) +
          t * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wv) := hchord
      _ = _ := by rw [← hends]; ring
  exact le_antisymm hupper hlower

theorem densityCurve_original_probabilityEnergy_continuousOn {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) :
    ContinuousOn (fun t : ℝ => probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t))
      (Icc (0 : ℝ) 1) := by
  apply (continuousOn_const : ContinuousOn (fun _ : ℝ =>
    probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu))
      (Icc (0 : ℝ) 1)).congr
  intro t ht
  exact densityCurve_original_probabilityEnergy_constant hu hv hp2 hq wu wv ht

end TfcTf000.P2Mass
end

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
end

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
end

noncomputable section
open MeasureTheory Set

namespace TfcTf000.P2Mass

open RadialBoundary OriginalPositiveInverse OriginalSymmetry

theorem densityCurve_original_probabilityEnergy_strict {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    (hne : canonicalDensity (params := params) wu ≠ canonicalDensity (params := params) wv)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) <
      (1 - t) * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) +
        t * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wv) := by
  have hA := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hm := entropyExponent_ge_two hq
  have hden : 0 < entropyExponent params - 1 := by linarith
  have hcoeff : 0 < gamma params (massL2 u) / 2 := div_pos (gamma_pos hq hA) two_pos
  have hentropy := densityCurve_original_entropy_convex hu hv hp2 hq wu wv ⟨ht.1.le, ht.2.le⟩
  have hinteraction := densityCurve_original_interaction_strict hu hv hp2 wu wv hne ht
  have hgeneric (I0 I1 It D0 D1 Dt : ℝ)
      (hI : It ≤ (1 - t) * I0 + t * I1)
      (hD : (1 - t) * D0 + t * D1 < Dt) :
      It / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * Dt <
        (1 - t) * (I0 / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * D0) +
          t * (I1 / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * D1) := by
    have hIdiv := div_le_div_of_nonneg_right hI hden.le
    have hDmul := mul_lt_mul_of_pos_left hD hcoeff
    calc
      _ < ((1 - t) * I0 + t * I1) / (entropyExponent params - 1) -
          gamma params (massL2 u) / 2 * ((1 - t) * D0 + t * D1) := by
        linarith only [hIdiv, hDmul]
      _ = _ := by ring
  simp only [probabilityEnergy_eq]
  exact hgeneric _ _ _ _ _ _ hentropy hinteraction

theorem original_canonicalDensity_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) :
    canonicalDensity (params := params) wu = canonicalDensity (params := params) wv := by
  classical
  by_contra hne
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hstrict := densityCurve_original_probabilityEnergy_strict hu hv hp2 hq wu wv hne ht
  have hconstant := densityCurve_original_probabilityEnergy_constant hu hv hp2 hq wu wv
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2.le⟩)
  have hends := original_canonical_probabilityEnergy_eq hu hv hp2 hq wu wv
  rw [hconstant, ← hends] at hstrict
  linarith

theorem original_centered_p2_ground_ae_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) :
    u =ᵐ[lebesgue params.N] v := by
  have haeu := (ground_canonical_p_eq_two wu hu hp2).1
  have haev := (ground_canonical_p_eq_two wv hv hp2).1
  have hmass : massL2 u = massL2 v := (original_common_moments hu hv).2.2.1
  have hAu := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hAv := hv.isPohozaevCompetitor.1.massL2_pos hv.isPohozaevCompetitor.2.1
  have hRu : 0 < massL2 (quadraticGroundRepresentative (params := params) wu) := by
    rw [← massL2_congr_ae haeu]
    exact hAu
  have hRv : 0 < massL2 (quadraticGroundRepresentative (params := params) wv) := by
    rw [← massL2_congr_ae haev]
    exact hAv
  have hnnu : NonnegativeAE (quadraticGroundRepresentative (params := params) wu) :=
    Filter.Eventually.of_forall (quadraticGroundRepresentative_nonnegative wu)
  have hnnv : NonnegativeAE (quadraticGroundRepresentative (params := params) wv) :=
    Filter.Eventually.of_forall (quadraticGroundRepresentative_nonnegative wv)
  have hlu := liftDensity_normalizedDensity hnnu hRu
  have hlv := liftDensity_normalizedDensity hnnv hRv
  change liftDensity (massL2 (quadraticGroundRepresentative (params := params) wu))
    (canonicalDensity (params := params) wu) =ᵐ[lebesgue params.N]
      quadraticGroundRepresentative (params := params) wu at hlu
  change liftDensity (massL2 (quadraticGroundRepresentative (params := params) wv))
    (canonicalDensity (params := params) wv) =ᵐ[lebesgue params.N]
      quadraticGroundRepresentative (params := params) wv at hlv
  rw [← massL2_congr_ae haeu] at hlu
  rw [← massL2_congr_ae haev, ← hmass] at hlv
  have hcanonical := original_canonicalDensity_eq hu hv hp2 hq wu wv
  rw [← hcanonical] at hlv
  exact haeu.trans (hlu.symm.trans (hlv.trans haev.symm))

theorem original_p2_groundStateUniqueness {params : Parameters}
    (hp2 : params.p = 2) (hq : 4 ≤ params.q) : GroundStateUniqueness params := by
  intro u v hu hv
  obtain ⟨u0, hu0, htu, hwu⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨v0, hv0, htv, hwv⟩ := original_ground_has_translated_weakRadialWitness hv
  obtain ⟨wu⟩ := hwu
  obtain ⟨wv⟩ := hwv
  have heq := original_centered_p2_ground_ae_eq hu0 hv0 hp2 hq wu wv
  have hcenter : TranslationEquivalent u0 v0 := by
    refine ⟨0, ?_⟩
    simpa only [translate_zero] using heq
  exact htu.trans (hcenter.trans htv.symm)

theorem original_radial_p2_groundStateUniqueness {params : Parameters}
    (hp2 : params.p = 2) (hq : 4 ≤ params.q) : RadialGroundStateUniqueness params := by
  intro u v hu hv hru hrv
  obtain ⟨wu⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hru hu.isSolution.2.1
  obtain ⟨wv⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hrv hv.isSolution.2.1
  exact original_centered_p2_ground_ae_eq hu hv hp2 hq wu wv

end TfcTf000.P2Mass
end
