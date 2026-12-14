import Conjectures.Tfc.Tf005.P2MassBallDistanceScaling
import Conjectures.Tfc.Tf005.P2MassRieszDistanceFubini

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual finite height/spatial near-distance superposition

Each positive height row is a genuine uniform probability on its ball. Its
near-distance pair integral is nonnegative and at most one. Joint
measurability and the finite height square pay full product integrability
before Fubini. The physical scaled tail identification is used only after
the actual finite spatial rows have been established.

No finite height/spatial integral, physical tail formula, convexity or
strictness assertion is a premise. The algebraic product factorization is
separate from the genuine full-product L1 theorem.
-/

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

/-- Product factorization is an algebraic identity; the preceding full-product
integrability theorem is what justifies the actual finite Fubini consumer. -/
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
