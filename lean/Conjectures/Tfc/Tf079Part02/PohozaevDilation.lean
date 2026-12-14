import Conjectures.Tfc.Tf079Part02.PohozaevBounds

noncomputable section

open MeasureTheory Filter Topology Set Metric
open TfcTf000 Spectral079.Chart

namespace Tf079Part02

section DilationStep

variable {a : Parameters}

theorem riesz_shift_integrableOn (ha : a.IsAdmissible) (x : Space a.N) {S : Set (Space a.N)}
    {R : ℝ} (hS : S ⊆ ball (0 : Space a.N) R) :
    IntegrableOn (fun w => rieszKernel a.N a.alpha (x - w)) S volume := by
  let e : Space a.N → Space a.N := fun w => x - w
  have hsub : S ⊆ e ⁻¹' ball 0 (‖x‖ + R) := fun w hw => by
    rw [mem_preimage, mem_ball_zero_iff]
    exact (norm_sub_le x w).trans_lt (by linarith [mem_ball_zero_iff.mp (hS hw)])
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' ball 0 (‖x‖ + R)))
      (volume.restrict (ball 0 (‖x‖ + R))) :=
    (Measure.measurePreserving_sub_left volume x).restrict_preimage measurableSet_ball
  have hi : IntegrableOn (fun w => rieszKernel a.N a.alpha (x - w)) (e ⁻¹' ball 0 (‖x‖ + R)) volume :=
    hmp.integrable_comp_of_integrable
      (rieszKernel_integrableOn_ball ha.1 ha.alpha_pos ha.alpha_lt_N (‖x‖ + R))
  exact hi.mono_set hsub

theorem Vcont_ball2 (ha : a.IsAdmissible) (f : E) :
    ContinuousOn (V a f) (closedBall (0 : Space a.N) 2) := by
  let g : Space a.N → ℝ := (ball (0 : Space a.N) (1 / 2)).indicator (fun u => f (coord ((2 : ℝ) • u)))
  have hgm : Measurable g :=
    (f.continuous.comp (coord_cont.comp (continuous_const_smul (2 : ℝ)))).measurable.indicator
      measurableSet_ball
  have hgb : ∀ x ∈ closedBall (0 : Space a.N) 1, |g x| ≤ ‖f‖ + 1 := by
    intro x _
    dsimp only [g]
    by_cases hx : x ∈ ball (0 : Space a.N) (1 / 2)
    · rw [indicator_of_mem hx]
      exact (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
    · rw [indicator_of_notMem hx, abs_zero]
      positivity
  have hV2 := (Conjectures.Tfc.V2K3 a.N a.alpha ha.1 ha.alpha_pos ha.alpha_lt_N
    (fun _ => g) (‖f‖ + 1) (by positivity) (fun _ => ⟨hgm, hgb⟩)).1
  obtain ⟨_, v, _, hv, ht⟩ := hV2
  have hveq : ∀ u ∈ closedBall (0 : Space a.N) 1,
      (∫ w in closedBall (0 : Space a.N) 1, rieszKernel a.N a.alpha (u - w) * g w ∂volume) = v u := by
    intro u hu
    have hlim := ht.tendsto_at hu
    have hconst : (∫ w in closedBall (0 : Space a.N) 1,
          (if u - w = 0 then (0 : ℝ) else
            Real.Gamma (((a.N : ℝ) - a.alpha) / 2) /
              (Real.pi ^ ((a.N : ℝ) / 2) * (2 : ℝ) ^ a.alpha * Real.Gamma (a.alpha / 2)) *
              ‖u - w‖ ^ (a.alpha - (a.N : ℝ))) * g w ∂volume) = v u :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    rw [← hconst]
    apply integral_congr_ae
    filter_upwards with w
    congr 1
  have hscale (x : Space a.N) :
      V a f x = (2 : ℝ) ^ a.alpha *
        ∫ u in closedBall (0 : Space a.N) 1,
          rieszKernel a.N a.alpha ((2 : ℝ)⁻¹ • x - u) * g u ∂volume := by
    have h2 : (0 : ℝ) < 2 := zero_lt_two
    have hk (z : Space a.N) :
        rieszKernel a.N a.alpha ((2 : ℝ) • z) =
          (2 : ℝ) ^ (a.alpha - (a.N : ℝ)) * rieszKernel a.N a.alpha z :=
      Spectral079.riesz_scale h2 a.alpha (rieszConstant a.N a.alpha) z
    unfold V Spectral079.coreMeasure
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_closedBall]
    let φ : Space a.N → ℝ := (ball (0 : Space a.N) 1).indicator
      (fun y => rieszKernel a.N a.alpha (x - y) * f (coord y))
    have hsub : (∫ u, φ ((2 : ℝ) • u) ∂volume) = ((2 : ℝ)⁻¹) ^ (a.N : ℝ) * ∫ y, φ y ∂volume := by
      have h := Spectral079.scale_int (N := a.N) (show (0 : ℝ) < (2 : ℝ)⁻¹ by positivity) φ
      simpa only [inv_inv] using h
    have h1 : (∫ y, φ y ∂volume) = (2 : ℝ) ^ (a.N : ℝ) * ∫ u, φ ((2 : ℝ) • u) ∂volume := by
      have hmul : (2 : ℝ) ^ (a.N : ℝ) * ((2 : ℝ)⁻¹) ^ (a.N : ℝ) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity), mul_inv_cancel₀ two_ne_zero, Real.one_rpow]
      rw [hsub, ← mul_assoc, hmul, one_mul]
    change (∫ y, φ y ∂volume) = _
    rw [h1]
    have hpt : (fun u : Space a.N => φ ((2 : ℝ) • u)) =
        fun u => (2 : ℝ) ^ (a.alpha - (a.N : ℝ)) *
          (closedBall (0 : Space a.N) 1).indicator
            (fun u => rieszKernel a.N a.alpha ((2 : ℝ)⁻¹ • x - u) * g u) u := by
      funext u
      dsimp only [φ]
      have hiff : (2 : ℝ) • u ∈ ball (0 : Space a.N) 1 ↔ u ∈ ball (0 : Space a.N) (1 / 2) := by
        rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        constructor <;> intro h <;> linarith
      by_cases hu : u ∈ ball (0 : Space a.N) (1 / 2)
      · have hu1 : u ∈ closedBall (0 : Space a.N) 1 :=
          mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hu])
        rw [indicator_of_mem (hiff.mpr hu), indicator_of_mem hu1]
        dsimp only [g]
        rw [indicator_of_mem hu]
        have hdiff : x - (2 : ℝ) • u = (2 : ℝ) • ((2 : ℝ)⁻¹ • x - u) := by
          rw [smul_sub, smul_inv_smul₀ two_ne_zero]
        rw [hdiff, hk]
        ring
      · rw [indicator_of_notMem (mt hiff.mp hu)]
        by_cases hu1 : u ∈ closedBall (0 : Space a.N) 1
        · rw [indicator_of_mem hu1]; dsimp only [g]; rw [indicator_of_notMem hu, mul_zero, mul_zero]
        · rw [indicator_of_notMem hu1, mul_zero]
    rw [hpt, integral_const_mul, ← mul_assoc, ← Real.rpow_add h2, add_sub_cancel]
  have hcomp : ContinuousOn (fun x : Space a.N => (2 : ℝ) ^ a.alpha * v ((2 : ℝ)⁻¹ • x))
      (closedBall (0 : Space a.N) 2) := by
    refine continuousOn_const.mul (hv.comp (continuous_const_smul (2 : ℝ)⁻¹).continuousOn ?_)
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  refine hcomp.congr fun x hx => ?_
  rw [hscale x]
  have hx1 : (2 : ℝ)⁻¹ • x ∈ closedBall (0 : Space a.N) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [mem_closedBall_zero_iff.mp hx]
  rw [hveq _ hx1]

def scaledSeg {r : ℝ} (hr : 1 ≤ r) (s : Segment) : Segment :=
  ⟨(s : ℝ) / r, div_nonneg s.property.1 (zero_le_one.trans hr),
    (div_le_one (zero_lt_one.trans_le hr)).mpr (s.property.2.trans hr)⟩

theorem scaledSeg_cont {r : ℝ} (hr : 1 ≤ r) : Continuous (scaledSeg hr) :=
  (continuous_subtype_val.div_const r).subtype_mk _

def dilateE (f : E) {r : ℝ} (hr : 1 ≤ r) : E :=
  ⟨fun s => f (scaledSeg hr s), f.continuous.comp (scaledSeg_cont hr)⟩

theorem coord_inv_smul {r : ℝ} (hr : 1 ≤ r) {y : Space a.N} (hy : y ∈ ball (0 : Space a.N) 1) :
    coord (r⁻¹ • y) = scaledSeg hr (coord y) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  apply Subtype.ext
  change min ‖r⁻¹ • y‖ 1 = (min ‖y‖ 1) / r
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr0).le, min_eq_left hy1.le,
    min_eq_left (by rw [inv_mul_eq_div]; exact (div_le_one hr0).mpr (hy1.le.trans hr)),
    inv_mul_eq_div]

theorem dilateE_tendsto (f : E) :
    Tendsto (fun r : ℝ => if hr : 1 ≤ r then ‖dilateE f hr - f‖ else 0) (𝓝[>] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  have hgt : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 1, r - 1 < δ :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_id.sub continuous_const).continuousAt.eventually
        (Iio_mem_nhds (by linarith : (1 : ℝ) - 1 < δ)))
  filter_upwards [hgt, hlt] with r hr1 hrδ
  simp only [hr1.le, ↓reduceDIte, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hle : ‖dilateE f hr1.le - f‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun s => ?_
    change ‖f (scaledSeg hr1.le s) - f s‖ ≤ ε / 2
    rw [← dist_eq_norm]
    have hds : dist (scaledSeg hr1.le s) s < δ := by
      change |(s : ℝ) / r - (s : ℝ)| < δ
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have hs0 : 0 ≤ (s : ℝ) := s.property.1
      have hs1 : (s : ℝ) ≤ 1 := s.property.2
      have hsub : (s : ℝ) / r - (s : ℝ) = -(s : ℝ) * (r - 1) / r := by field_simp; ring
      rw [hsub, abs_div, abs_of_pos hr0, abs_mul, abs_neg, abs_of_nonneg hs0,
        abs_of_pos (sub_pos.mpr hr1)]
      have h2 : (s : ℝ) * (r - 1) / r ≤ r - 1 := by
        rw [div_le_iff₀ hr0]
        nlinarith
      linarith
    exact (hmod hds).le
  linarith

theorem riesz_dilate_split (ha : a.IsAdmissible) (f : E) {r : ℝ} (hr : 1 < r)
    (x : Space a.N) :
    V a f (r⁻¹ • x) =
      r ^ (-a.alpha) * V a (dilateE f hr.le) x +
      r ^ (-a.alpha) *
        ∫ w in ball (0 : Space a.N) r \ ball (0 : Space a.N) 1,
          rieszKernel a.N a.alpha (x - w) * f (coord (r⁻¹ • w)) ∂volume := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hk (z : Space a.N) :
      rieszKernel a.N a.alpha (r⁻¹ • z) =
        r ^ ((a.N : ℝ) - a.alpha) * rieszKernel a.N a.alpha z := by
    have h := Spectral079.riesz_scale (inv_pos.mpr hr0) a.alpha (rieszConstant a.N a.alpha) z
    refine h.trans ?_
    congr 1
    rw [Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le]
    congr 1
    ring
  have h1 : V a f (r⁻¹ • x) =
      r ^ (-a.alpha) *
        ∫ w in ball (0 : Space a.N) r,
          rieszKernel a.N a.alpha (x - w) * f (coord (r⁻¹ • w)) ∂volume := by
    unfold V Spectral079.coreMeasure
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    let φ1 : Space a.N → ℝ := (ball (0 : Space a.N) 1).indicator
      (fun y => rieszKernel a.N a.alpha (r⁻¹ • x - y) * f (coord y))
    let φ2 : Space a.N → ℝ := (ball (0 : Space a.N) r).indicator
      (fun w => rieszKernel a.N a.alpha (x - w) * f (coord (r⁻¹ • w)))
    have hsc : (∫ w, φ1 (r⁻¹ • w) ∂volume) = r ^ (a.N : ℝ) * ∫ y, φ1 y ∂volume :=
      Spectral079.scale_int hr0 φ1
    have hpt : (fun w : Space a.N => φ1 (r⁻¹ • w)) =
        fun w => r ^ ((a.N : ℝ) - a.alpha) * φ2 w := by
      funext w
      dsimp only [φ1, φ2]
      by_cases hw : w ∈ ball (0 : Space a.N) r
      · rw [indicator_of_mem ((unit_mem hr0 w).mpr hw), indicator_of_mem hw, ← smul_sub, hk]
        ring
      · rw [indicator_of_notMem (mt (unit_mem hr0 w).mp hw), indicator_of_notMem hw, mul_zero]
    rw [hpt, integral_const_mul] at hsc
    have hinv : r ^ (-(a.N : ℝ)) * r ^ ((a.N : ℝ) - a.alpha) = r ^ (-a.alpha) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    have hmul : r ^ (-(a.N : ℝ)) * r ^ (a.N : ℝ) = 1 := by
      rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
    change (∫ y, φ1 y ∂volume) = r ^ (-a.alpha) * ∫ w, φ2 w ∂volume
    calc (∫ y, φ1 y ∂volume)
        = (r ^ (-(a.N : ℝ)) * r ^ (a.N : ℝ)) * ∫ y, φ1 y ∂volume := by rw [hmul, one_mul]
      _ = r ^ (-(a.N : ℝ)) * (r ^ (a.N : ℝ) * ∫ y, φ1 y ∂volume) := by ring
      _ = r ^ (-(a.N : ℝ)) * (r ^ ((a.N : ℝ) - a.alpha) * ∫ w, φ2 w ∂volume) := by rw [← hsc]
      _ = r ^ (-a.alpha) * ∫ w, φ2 w ∂volume := by rw [← mul_assoc, hinv]
  rw [h1, ← mul_add]
  congr 1
  have hsub : ball (0 : Space a.N) 1 ⊆ ball (0 : Space a.N) r := ball_subset_ball hr.le
  have hunion : ball (0 : Space a.N) r = ball (0 : Space a.N) 1 ∪ (ball (0 : Space a.N) r \ ball (0 : Space a.N) 1) :=
    (union_sdiff_cancel hsub).symm
  have hdisj : Disjoint (ball (0 : Space a.N) 1) (ball (0 : Space a.N) r \ ball (0 : Space a.N) 1) :=
    disjoint_sdiff_self_right
  have hint_r : IntegrableOn (fun w => rieszKernel a.N a.alpha (x - w) * f (coord (r⁻¹ • w)))
      (ball (0 : Space a.N) r) volume := by
    have hrow := riesz_shift_integrableOn ha x (Subset.rfl : ball (0 : Space a.N) r ⊆ ball 0 r)
    refine (hrow.mul_const ‖f‖).mono' (hrow.aestronglyMeasurable.mul
      (f.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹))).aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _)
          (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
  conv_lhs => rw [hunion]
  rw [setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
    (hint_r.mono_set hsub) (hint_r.mono_set sdiff_subset)]
  congr 1
  unfold V Spectral079.coreMeasure
  apply setIntegral_congr_fun measurableSet_ball
  intro w hw
  change rieszKernel a.N a.alpha (x - w) * f (coord (r⁻¹ • w)) =
    rieszKernel a.N a.alpha (x - w) * f (scaledSeg hr.le (coord w))
  rw [coord_inv_smul hr.le hw]

theorem dilation_rhs_tendsto {α t : ℝ} {N : ℕ} (ht1 : 1 < t) (A B V1 : ℝ) (hV1 : 0 ≤ V1) :
    Tendsto (fun r : ℝ =>
      (A * (r ^ (-α) - 1) ^ 2 + B * ((r ^ N - 1) * V1) ^ (3 - 2 / t)) / (r - 1))
      (𝓝[>] 1) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => (r ^ (-α) - 1) ^ 2 / (r - 1)) (𝓝[>] 1) (𝓝 0) := by
    have hd : HasDerivAt (fun r : ℝ => r ^ (-α)) (-α * (1 : ℝ) ^ (-α - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have hslope : Tendsto (fun r : ℝ => (r ^ (-α) - 1) / (r - 1)) (𝓝[>] 1)
        (𝓝 (-α * (1 : ℝ) ^ (-α - 1))) := by
      have hsub : Ioi (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ := fun _ hx => ne_of_gt hx
      have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (1 : ℝ) hsub)
      refine h.congr fun r => ?_
      simp [slope_def_field, Real.one_rpow]
    have hzero : Tendsto (fun r : ℝ => r ^ (-α) - 1) (𝓝[>] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ => r ^ (-α) - 1) 1 :=
        (continuousAt_id.rpow_const (Or.inl one_ne_zero)).sub continuousAt_const
      simpa [Real.one_rpow] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hslope.mul hzero
    simp only [mul_zero] at hprod
    refine hprod.congr fun r => ?_
    ring
  have h2 : Tendsto (fun r : ℝ => ((r ^ N - 1) * V1) ^ (3 - 2 / t) / (r - 1)) (𝓝[>] 1) (𝓝 0) := by
    have hexp : 0 < 2 - 2 / t := by
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [sub_pos, div_lt_iff₀ ht0]
      linarith
    have hpow_slope : Tendsto (fun r : ℝ => (r ^ N - 1) / (r - 1)) (𝓝[>] 1) (𝓝 (N : ℝ)) := by
      have hd : HasDerivAt (fun r : ℝ => r ^ N) ((N : ℝ) * (1 : ℝ) ^ (N - 1)) 1 :=
        hasDerivAt_pow N 1
      have hsub : Ioi (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ := fun _ hx => ne_of_gt hx
      have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono (1 : ℝ) hsub)
      have h' : Tendsto (fun r : ℝ => (r ^ N - 1) / (r - 1)) (𝓝[>] 1)
          (𝓝 ((N : ℝ) * (1 : ℝ) ^ (N - 1))) := by
        refine h.congr fun r => ?_
        simp [slope_def_field, one_pow]
      simpa only [one_pow, mul_one] using h'
    have hpow_zero : Tendsto (fun r : ℝ => ((r ^ N - 1) * V1) ^ (2 - 2 / t)) (𝓝[>] 1) (𝓝 0) := by
      have hbase : Tendsto (fun r : ℝ => (r ^ N - 1) * V1) (𝓝[>] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun r : ℝ => (r ^ N - 1) * V1) 1 :=
          (((continuousAt_id.pow N).sub continuousAt_const).mul continuousAt_const)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow hexp.ne'] using hbase.rpow_const (Or.inr hexp.le)
    have hprod := (hpow_slope.mul_const V1).mul hpow_zero
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    have hnonneg : 0 ≤ (r ^ N - 1) * V1 := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hr.le)) hV1
    have hsplit : ((r ^ N - 1) * V1) ^ (3 - 2 / t) =
        ((r ^ N - 1) * V1) * ((r ^ N - 1) * V1) ^ (2 - 2 / t) := by
      conv_rhs => lhs; rw [← Real.rpow_one ((r ^ N - 1) * V1)]
      rw [← Real.rpow_add_of_nonneg hnonneg zero_le_one hexp.le]
      congr 1; ring
    rw [hsplit]
    ring
  have hcomb := (h1.const_mul A).add (h2.const_mul B)
  simp only [mul_zero, add_zero] at hcomb
  refine hcomb.congr fun r => ?_
  ring

theorem dilation_l2_bound_single (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {z : Z} (hsys : system a Top z = (z.1, 0))
    {C KF K1 t : ℝ} (hC : 0 < C) (_hKF : 0 ≤ KF) (ht1 : 1 < t) (ht2 : t < 2)
    (htN : ((a.N : ℝ) - a.alpha) * t < (a.N : ℝ))
    (hriesz : ∀ f : E, (∫ y, (V a f y) ^ 2 ∂Spectral079.coreMeasure a.N 1) ≤
      K1 ^ 2 * ∫ y, (f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1)
    (hcoer : ∀ f : E,
      (∫ y, (f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) ≤
        C * ∫ y, ((sb a / bval a) * ellfun a (Real.exp (a.p * z.2 (coord y))) * f (coord y) -
          ((Real.exp z.1) ^ a.alpha * sb a / bval a) * Top f (coord y)) ^ 2
            ∂Spectral079.coreMeasure a.N 1)
    (htaylor : ∀ s1 s2 : Segment,
      let hE : E := (1 / sb a) • expo a.p z.2
      |Ffun a (hE s2) - Ffun a (hE s1) - (sb a / bval a) * ellfun a (sb a * hE s1) * (hE s2 - hE s1)| ≤
        KF * (hE s2 - hE s1) ^ 2)
    {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    (hhalf : 3 * C * KF ^ 2 * ‖dilateE ((1 / sb a) • expo a.p z.2) hr1.le - ((1 / sb a) • expo a.p z.2)‖ ^ 2 ≤ 1 / 2) :
    let hE : E := (1 / sb a) • expo a.p z.2
    let Λ := (Real.exp z.1) ^ a.alpha * sb a / bval a
    let Ct := ∫ u in ball (0 : Space a.N) 4, (rieszKernel a.N a.alpha u) ^ t ∂volume
    (∫ y, ((dilateE hE hr1.le - hE) (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) ≤
      6 * C * (Λ ^ 2 * (K1 ^ 2 * (‖hE‖ ^ 2 * volume.real (ball (0 : Space a.N) 1)))) * (r ^ (-a.alpha) - 1) ^ 2 +
      6 * C * (Λ ^ 2 * (‖hE‖ ^ 2 * Ct ^ (2 / t))) *
        ((r ^ a.N - 1) * volume.real (ball (0 : Space a.N) 1)) ^ (3 - 2 / t) := by
  intro hE Λ Ct
  have hsb := sb_pos ha hp
  have hb := bval_pos ha hp
  have hΛ : 0 < Λ := by positivity
  let μ := Spectral079.coreMeasure a.N 1
  have : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Spectral079.coreMeasure, Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := volume) (x := (0 : Space a.N)) (r := 1))⟩
  let h_r := dilateE hE hr1.le
  let Δ := h_r - hE
  let S_r := ball (0 : Space a.N) r \ ball (0 : Space a.N) 1
  have hSm : MeasurableSet S_r := measurableSet_ball.diff measurableSet_ball
  have hS2 : S_r ⊆ ball (0 : Space a.N) 2 := sdiff_subset.trans (ball_subset_ball hr2.le)
  have heq_ball : ∀ x ∈ closedBall (0 : Space a.N) 1, Ffun a (hE (coord x)) = Λ * V a hE x := by
    intro x hx
    have hV : V a hE x = Top hE (coord x) := by
      rw [hTop hE (coord x)]
      apply V_round ha hE
      rw [ray_norm he]
      exact (min_eq_left (mem_closedBall_zero_iff.mp hx)).symm
    rw [hV]
    have h0 := DFunLike.congr_fun (sub_eq_zero.mp (congrArg Prod.snd hsys)) (coord x)
    change scalar a z.2 (coord x) = Real.exp (a.alpha * z.1) * Top (expo a.p z.2) (coord x) at h0
    have hhx : hE (coord x) = (Real.exp (z.2 (coord x))) ^ a.p / sb a := by
      change (1 / sb a) * expo a.p z.2 (coord x) = _
      rw [expo_apply, exp_rpow, one_div_mul_eq_div]
    rw [hhx, Ffun_of_pow ha hp (Real.exp_pos _)]
    have hbn : BoundaryScalar.boundaryNonlinearity a.p a.q (Real.exp (z.2 (coord x))) =
        scalar a z.2 (coord x) := by
      change (Real.exp (z.2 (coord x))) ^ (2 - a.p) + (Real.exp (z.2 (coord x))) ^ (a.q - a.p) =
        expo (2 - a.p) z.2 (coord x) + expo (a.q - a.p) z.2 (coord x)
      rw [expo_apply, expo_apply, exp_rpow, exp_rpow]
    rw [hbn, h0]
    have hTop_hE : Top hE = (1 / sb a) • Top (expo a.p z.2) := map_smul Top (1 / sb a) (expo a.p z.2)
    rw [hTop_hE, ContinuousMap.smul_apply, smul_eq_mul]
    dsimp only [Λ]
    rw [exp_rpow]
    have hsb0 : sb a ≠ 0 := hsb.ne'
    field_simp
  let A_r : Space a.N → ℝ := fun x =>
    ∫ w in S_r, rieszKernel a.N a.alpha (x - w) * hE (coord (r⁻¹ • w)) ∂volume
  have hAr_bd (x : Space a.N) : |A_r x| ≤ ‖hE‖ * ∫ w in S_r, rieszKernel a.N a.alpha (x - w) ∂volume := by
    have hrow : IntegrableOn (fun w => rieszKernel a.N a.alpha (x - w)) S_r volume :=
      riesz_shift_integrableOn ha x hS2
    have hint_A : IntegrableOn (fun w => rieszKernel a.N a.alpha (x - w) * hE (coord (r⁻¹ • w))) S_r volume :=
      (hrow.mul_const ‖hE‖).mono' (hrow.aestronglyMeasurable.mul
        (hE.continuous.comp (coord_cont.comp (continuous_const_smul r⁻¹))).aestronglyMeasurable)
        (Eventually.of_forall fun w => by
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)]
          exact mul_le_mul_of_nonneg_left (hE.norm_coe_le_norm _)
            (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _))
    calc |A_r x| = ‖A_r x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ w in S_r, ‖rieszKernel a.N a.alpha (x - w) * hE (coord (r⁻¹ • w))‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w in S_r, ‖hE‖ * rieszKernel a.N a.alpha (x - w) ∂volume := by
          refine integral_mono hint_A.norm (hrow.const_mul ‖hE‖) fun w => ?_
          rw [norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _), mul_comm ‖hE‖]
          exact mul_le_mul_of_nonneg_left (hE.norm_coe_le_norm _)
            (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
      _ = ‖hE‖ * ∫ w in S_r, rieszKernel a.N a.alpha (x - w) ∂volume := integral_const_mul _ _
  have hpt_op : ∀ x ∈ ball (0 : Space a.N) 1,
      ((sb a / bval a) * ellfun a (Real.exp (a.p * z.2 (coord x))) * Δ (coord x) - Λ * Top Δ (coord x)) ^ 2 ≤
        3 * (KF ^ 2 * ‖Δ‖ ^ 2) * (Δ (coord x)) ^ 2 +
        3 * (Λ ^ 2 * (r ^ (-a.alpha) - 1) ^ 2) * (V a h_r x) ^ 2 +
        3 * (Λ ^ 2 * ‖hE‖ ^ 2) * (∫ w in S_r, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2 := by
    intro x hx
    have hrx_cl : r⁻¹ • x ∈ closedBall (0 : Space a.N) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (zero_lt_one.trans hr1)).le,
        inv_mul_eq_div]
      exact (div_le_one (zero_lt_one.trans hr1)).mpr ((mem_ball_zero_iff.mp hx).le.trans hr1.le)
    have heq1 := heq_ball x (ball_subset_closedBall hx)
    have heq2 := heq_ball (r⁻¹ • x) hrx_cl
    rw [coord_inv_smul hr1.le hx] at heq2
    have hTopΔ : Top Δ (coord x) = V a Δ x := by
      rw [hTop Δ (coord x)]
      apply V_round ha Δ
      rw [ray_norm he]
      exact min_eq_left (mem_ball_zero_iff.mp hx).le
    have hVsub : V a Δ x = V a h_r x - V a hE x := by
      unfold V
      have hfn : (fun y => rieszKernel a.N a.alpha (x - y) * Δ (coord y)) =
          fun y => rieszKernel a.N a.alpha (x - y) * h_r (coord y) -
            rieszKernel a.N a.alpha (x - y) * hE (coord y) := by
        funext y
        change rieszKernel a.N a.alpha (x - y) * (h_r (coord y) - hE (coord y)) = _
        ring
      rw [hfn, integral_sub (Vint ha x h_r) (Vint ha x hE)]
    have hsplit := riesz_dilate_split ha hE hr1 x
    have hdiffF : Ffun a (h_r (coord x)) - Ffun a (hE (coord x)) =
        Λ * (V a Δ x + (r ^ (-a.alpha) - 1) * V a h_r x + r ^ (-a.alpha) * A_r x) := by
      have hr_eq : h_r (coord x) = hE (scaledSeg hr1.le (coord x)) := rfl
      rw [hr_eq, heq2, heq1, hsplit, hVsub]
      dsimp only [A_r, S_r]
      ring
    have hsb_hE : sb a * hE (coord x) = Real.exp (a.p * z.2 (coord x)) := by
      change sb a * ((1 / sb a) * expo a.p z.2 (coord x)) = _
      rw [expo_apply, ← mul_assoc, mul_one_div_cancel hsb.ne', one_mul]
    set u1 := -(Ffun a (h_r (coord x)) - Ffun a (hE (coord x)) -
      (sb a / bval a) * ellfun a (sb a * hE (coord x)) * (h_r (coord x) - hE (coord x)))
    set u2 := Λ * (r ^ (-a.alpha) - 1) * V a h_r x
    set u3 := Λ * r ^ (-a.alpha) * A_r x
    have hT_eq : (sb a / bval a) * ellfun a (Real.exp (a.p * z.2 (coord x))) * Δ (coord x) -
        Λ * Top Δ (coord x) = u1 + u2 + u3 := by
      dsimp only [u1, u2, u3]
      have hΔx : Δ (coord x) = h_r (coord x) - hE (coord x) := rfl
      rw [hTopΔ, hsb_hE, hΔx, hdiffF]
      ring
    have hrem : |u1| ≤ KF * (Δ (coord x)) ^ 2 := by
      dsimp only [u1]
      rw [abs_neg]
      exact htaylor (coord x) (scaledSeg hr1.le (coord x))
    have hu1sq : u1 ^ 2 ≤ KF ^ 2 * ‖Δ‖ ^ 2 * (Δ (coord x)) ^ 2 := by
      have h1 : u1 ^ 2 ≤ (KF * (Δ (coord x)) ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrem 2
      have hΔn : (Δ (coord x)) ^ 2 ≤ ‖Δ‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ Δ.norm_coe_le_norm _) 2
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔn (sq_nonneg KF)) (sq_nonneg (Δ (coord x)))
      have heq_sq : (KF * (Δ (coord x)) ^ 2) ^ 2 = KF ^ 2 * (Δ (coord x)) ^ 2 * (Δ (coord x)) ^ 2 := by ring
      linarith only [h1, hmul, heq_sq]
    have hrneg : r ^ (-a.alpha) ≤ 1 := by
      rw [Real.rpow_neg (zero_le_one.trans hr1.le)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hr1.le ha.alpha_pos.le)
    have hu3sq : u3 ^ 2 ≤ Λ ^ 2 * ‖hE‖ ^ 2 * (∫ w in S_r, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2 := by
      have h1 : |u3| ≤ Λ * (‖hE‖ * ∫ w in S_r, rieszKernel a.N a.alpha (x - w) ∂volume) := by
        dsimp only [u3]
        rw [abs_mul, abs_mul, abs_of_pos hΛ, abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hr1) _)]
        calc Λ * r ^ (-a.alpha) * |A_r x|
            ≤ Λ * 1 * |A_r x| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrneg hΛ.le) (abs_nonneg _)
          _ = Λ * |A_r x| := by ring
          _ ≤ Λ * (‖hE‖ * ∫ w in S_r, rieszKernel a.N a.alpha (x - w) ∂volume) :=
              mul_le_mul_of_nonneg_left (hAr_bd x) hΛ.le
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      have heq_sq : (Λ * (‖hE‖ * ∫ w in S_r, rieszKernel a.N a.alpha (x - w) ∂volume)) ^ 2 =
          Λ ^ 2 * ‖hE‖ ^ 2 * (∫ w in S_r, rieszKernel a.N a.alpha (x - w) ∂volume) ^ 2 := by ring
      linarith only [h2, heq_sq]
    have hu2sq : u2 ^ 2 = Λ ^ 2 * (r ^ (-a.alpha) - 1) ^ 2 * (V a h_r x) ^ 2 := by dsimp only [u2]; ring
    rw [hT_eq]
    have h3sq : (u1 + u2 + u3) ^ 2 ≤ 3 * u1 ^ 2 + 3 * u2 ^ 2 + 3 * u3 ^ 2 := by
      nlinarith only [sq_nonneg (u1 - u2), sq_nonneg (u2 - u3), sq_nonneg (u3 - u1)]
    linarith only [h3sq, hu1sq, hu2sq, hu3sq]
  have hint_Δ : Integrable (fun y => (Δ (coord y)) ^ 2) μ :=
    (integrable_const (‖Δ‖ ^ 2)).mono' (((Δ.continuous.comp coord_cont).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ Δ.norm_coe_le_norm _) 2)
  have hint_V : Integrable (fun y => (V a h_r y) ^ 2) μ :=
    ((Vcont ha h_r).pow 2).integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  have hint_K : Integrable (fun y => (∫ w in S_r, rieszKernel a.N a.alpha (y - w) ∂volume) ^ 2) μ := by
    let B_S := Ct ^ (1 / t) * (volume.real S_r) ^ (1 - 1 / t)
    have hmeasK : AEStronglyMeasurable
        (fun y => (∫ w in S_r, rieszKernel a.N a.alpha (y - w) ∂volume) ^ 2) μ := by
      have hmP : AEStronglyMeasurable (fun p : Space a.N × Space a.N =>
          rieszKernel a.N a.alpha (p.1 - p.2)) (μ.prod (volume.restrict S_r)) :=
        ((rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      exact (hmP.integral_prod_right').pow 2
    refine (integrable_const (B_S ^ 2)).mono' hmeasK ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _)
      (annulus_riesz_linf ha ht1 htN hSm hS2 (ball_subset_ball (by norm_num) hy)) 2
  have hint_lhs : Integrable (fun y =>
      ((sb a / bval a) * ellfun a (Real.exp (a.p * z.2 (coord y))) * Δ (coord y) -
        Λ * Top Δ (coord y)) ^ 2) μ := by
    have hexp : Continuous (fun y : Space a.N => Real.exp (a.p * z.2 (coord y))) :=
      Real.continuous_exp.comp (continuous_const.mul (z.2.continuous.comp coord_cont))
    have hpos : ∀ y : Space a.N, Real.exp (a.p * z.2 (coord y)) ≠ 0 := fun _ => (Real.exp_pos _).ne'
    have hell : Continuous (fun y : Space a.N => ellfun a (Real.exp (a.p * z.2 (coord y)))) :=
      (continuous_const.mul (hexp.rpow_const fun y => Or.inl (hpos y))).add
        (continuous_const.mul (hexp.rpow_const fun y => Or.inl (hpos y)))
    have hcont : Continuous (fun y : Space a.N =>
        ((sb a / bval a) * ellfun a (Real.exp (a.p * z.2 (coord y))) * Δ (coord y) -
          Λ * Top Δ (coord y)) ^ 2) :=
      (((continuous_const.mul hell).mul (Δ.continuous.comp coord_cont)).sub
        (continuous_const.mul ((Top Δ).continuous.comp coord_cont))).pow 2
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hhi1 := hint_Δ.const_mul (3 * (KF ^ 2 * ‖Δ‖ ^ 2))
  have hhi2 := hint_V.const_mul (3 * (Λ ^ 2 * (r ^ (-a.alpha) - 1) ^ 2))
  have hhi3 := hint_K.const_mul (3 * (Λ ^ 2 * ‖hE‖ ^ 2))
  have hmono := integral_mono_ae hint_lhs ((hhi1.add hhi2).add hhi3) (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hpt_op x hx)
  have hadd1 := integral_add (hhi1.add hhi2) hhi3
  have hadd2 := integral_add hhi1 hhi2
  simp only [Pi.add_apply] at hmono hadd1 hadd2
  rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hV_bd : (∫ y, (V a h_r y) ^ 2 ∂μ) ≤
      K1 ^ 2 * (‖hE‖ ^ 2 * volume.real (ball (0 : Space a.N) 1)) := by
    refine (hriesz h_r).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K1))
    have hhr_norm : ∀ y : Space a.N, (h_r (coord y)) ^ 2 ≤ ‖hE‖ ^ 2 := fun y => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm _) 2
    have hint_hr : Integrable (fun y => (h_r (coord y)) ^ 2) μ :=
      (integrable_const (‖hE‖ ^ 2)).mono' (((h_r.continuous.comp coord_cont).pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hhr_norm y)
    have hle := integral_mono hint_hr (integrable_const (‖hE‖ ^ 2)) hhr_norm
    simpa only [integral_const, smul_eq_mul, μ, Spectral079.coreMeasure,
      Measure.restrict_apply_univ, measureReal_def, mul_comm] using hle
  have hK_bd : (∫ y, (∫ w in S_r, rieszKernel a.N a.alpha (y - w) ∂volume) ^ 2 ∂μ) ≤
      Ct ^ (2 / t) * ((r ^ a.N - 1) * volume.real (ball (0 : Space a.N) 1)) ^ (3 - 2 / t) := by
    have h1 := annulus_riesz_l2 ha ht1 ht2 htN hSm hS2
    rwa [annulus_volume_real ha.1 hr1.le] at h1
  have hco := (hcoer Δ).trans (mul_le_mul_of_nonneg_left hmono hC.le)
  have hΔ_nonneg : 0 ≤ ∫ y, (Δ (coord y)) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have habsorb : C * (3 * (KF ^ 2 * ‖Δ‖ ^ 2) * ∫ y, (Δ (coord y)) ^ 2 ∂μ) ≤
      (1 / 2) * ∫ y, (Δ (coord y)) ^ 2 ∂μ := by
    have h1 : C * (3 * (KF ^ 2 * ‖Δ‖ ^ 2)) ≤ 1 / 2 := by
      have : C * (3 * (KF ^ 2 * ‖Δ‖ ^ 2)) = 3 * C * KF ^ 2 * ‖Δ‖ ^ 2 := by ring
      linarith only [this, hhalf]
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ_nonneg
    simpa only [mul_assoc] using h2
  have hV_term : 3 * (Λ ^ 2 * (r ^ (-a.alpha) - 1) ^ 2) * ∫ y, (V a h_r y) ^ 2 ∂μ ≤
      3 * (Λ ^ 2 * (r ^ (-a.alpha) - 1) ^ 2) * (K1 ^ 2 * (‖hE‖ ^ 2 * volume.real (ball (0 : Space a.N) 1))) :=
    mul_le_mul_of_nonneg_left hV_bd (by positivity)
  have hK_term : 3 * (Λ ^ 2 * ‖hE‖ ^ 2) * ∫ y, (∫ w in S_r, rieszKernel a.N a.alpha (y - w) ∂volume) ^ 2 ∂μ ≤
      3 * (Λ ^ 2 * ‖hE‖ ^ 2) * (Ct ^ (2 / t) *
        ((r ^ a.N - 1) * volume.real (ball (0 : Space a.N) 1)) ^ (3 - 2 / t)) :=
    mul_le_mul_of_nonneg_left hK_bd (by positivity)
  have hsum : C * (3 * (Λ ^ 2 * (r ^ (-a.alpha) - 1) ^ 2) * ∫ y, (V a h_r y) ^ 2 ∂μ +
        3 * (Λ ^ 2 * ‖hE‖ ^ 2) * ∫ y, (∫ w in S_r, rieszKernel a.N a.alpha (y - w) ∂volume) ^ 2 ∂μ) ≤
      3 * C * (Λ ^ 2 * (K1 ^ 2 * (‖hE‖ ^ 2 * volume.real (ball (0 : Space a.N) 1)))) * (r ^ (-a.alpha) - 1) ^ 2 +
      3 * C * (Λ ^ 2 * (‖hE‖ ^ 2 * Ct ^ (2 / t))) *
        ((r ^ a.N - 1) * volume.real (ball (0 : Space a.N) 1)) ^ (3 - 2 / t) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hV_term hK_term) hC.le
    have h2 : C * (3 * (Λ ^ 2 * (r ^ (-a.alpha) - 1) ^ 2) * (K1 ^ 2 * (‖hE‖ ^ 2 * volume.real (ball (0 : Space a.N) 1))) +
          3 * (Λ ^ 2 * ‖hE‖ ^ 2) * (Ct ^ (2 / t) *
            ((r ^ a.N - 1) * volume.real (ball (0 : Space a.N) 1)) ^ (3 - 2 / t))) =
        3 * C * (Λ ^ 2 * (K1 ^ 2 * (‖hE‖ ^ 2 * volume.real (ball (0 : Space a.N) 1)))) * (r ^ (-a.alpha) - 1) ^ 2 +
        3 * C * (Λ ^ 2 * (‖hE‖ ^ 2 * Ct ^ (2 / t))) *
          ((r ^ a.N - 1) * volume.real (ball (0 : Space a.N) 1)) ^ (3 - 2 / t) := by ring
    exact h1.trans_eq h2
  have hdist : C * (3 * (KF ^ 2 * ‖Δ‖ ^ 2) * ∫ y, (Δ (coord y)) ^ 2 ∂μ +
        3 * (Λ ^ 2 * (r ^ (-a.alpha) - 1) ^ 2) * ∫ y, (V a h_r y) ^ 2 ∂μ +
        3 * (Λ ^ 2 * ‖hE‖ ^ 2) * ∫ y, (∫ w in S_r, rieszKernel a.N a.alpha (y - w) ∂volume) ^ 2 ∂μ) =
      C * (3 * (KF ^ 2 * ‖Δ‖ ^ 2) * ∫ y, (Δ (coord y)) ^ 2 ∂μ) +
      C * (3 * (Λ ^ 2 * (r ^ (-a.alpha) - 1) ^ 2) * ∫ y, (V a h_r y) ^ 2 ∂μ +
        3 * (Λ ^ 2 * ‖hE‖ ^ 2) * ∫ y, (∫ w in S_r, rieszKernel a.N a.alpha (y - w) ∂volume) ^ 2 ∂μ) := by ring
  linarith only [hco, hdist, habsorb, hsum]

theorem dilation_l2_tendsto (ha : a.IsAdmissible) (hp : 2 < a.p)
    {e : Space a.N} (he : ‖e‖ = 1) {Top : E →L[ℝ] E} (hTop : Samples a e Top)
    {z : Z} (hsys : system a Top z = (z.1, 0))
    {C : ℝ} (hC : 0 < C)
    (hcoer : ∀ f : E,
      (∫ y, (f (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) ≤
        C * ∫ y, ((sb a / bval a) * ellfun a (Real.exp (a.p * z.2 (coord y))) * f (coord y) -
          ((Real.exp z.1) ^ a.alpha * sb a / bval a) * Top f (coord y)) ^ 2
            ∂Spectral079.coreMeasure a.N 1) :
    let hE : E := (1 / sb a) • expo a.p z.2
    Tendsto (fun r : ℝ =>
      if hr : 1 ≤ r then
        (∫ y, ((dilateE hE hr - hE) (coord y)) ^ 2 ∂Spectral079.coreMeasure a.N 1) / (r - 1)
      else 0) (𝓝[>] 1) (𝓝 0) := by
  intro hE
  have hsb := sb_pos ha hp
  have hhE_pos : ∀ s : Segment, 0 < hE s := fun s => by
    change 0 < (1 / sb a) * expo a.p z.2 s
    rw [expo_apply]; positivity
  obtain ⟨u0, hu0, hu0_le⟩ : ∃ u0 : ℝ, 0 < u0 ∧ ∀ s : Segment, u0 ≤ hE s := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_univ.exists_isMinOn ⟨⟨0, le_rfl, zero_le_one⟩, mem_univ _⟩
      hE.continuous.continuousOn
    exact ⟨hE s₀, hhE_pos s₀, fun s => hs₀ (mem_univ s)⟩
  obtain ⟨v0, hv0_le⟩ : ∃ v0 : ℝ, ∀ s : Segment, hE s ≤ v0 :=
    ⟨‖hE‖, fun s => (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hE.norm_coe_le_norm s)⟩
  obtain ⟨KF, hKF, htaylor⟩ := Ffun_taylor_bound ha hp (v := v0) hu0
  obtain ⟨t, ht1, ht2, htN⟩ := exists_riesz_exp ha
  obtain ⟨K1, _, hriesz⟩ := l2_riesz_bound ha
  let Λ := (Real.exp z.1) ^ a.alpha * sb a / bval a
  let Ct := ∫ u in ball (0 : Space a.N) 4, (rieszKernel a.N a.alpha u) ^ t ∂volume
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 1,
      1 < r ∧ r < 2 ∧
      ∀ hr : 1 ≤ r, 3 * C * KF ^ 2 * ‖dilateE hE hr - hE‖ ^ 2 ≤ 1 / 2 := by
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 1, r < 2 :=
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_lt_two)
    have h3 : ∀ᶠ r : ℝ in 𝓝[>] 1,
        3 * C * KF ^ 2 * (if hr : 1 ≤ r then ‖dilateE hE hr - hE‖ else 0) ^ 2 < 1 / 2 := by
      have htend : Tendsto (fun r : ℝ =>
          3 * C * KF ^ 2 * (if hr : 1 ≤ r then ‖dilateE hE hr - hE‖ else 0) ^ 2) (𝓝[>] 1) (𝓝 0) := by
        simpa using ((dilateE_tendsto hE).pow 2).const_mul (3 * C * KF ^ 2)
      exact htend.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
    refine ⟨hr1, hr2, fun hr => ?_⟩
    simp only [hr, ↓reduceDIte] at hr3
    exact hr3.le
  refine squeeze_zero' ?_ ?_
    (dilation_rhs_tendsto (α := a.alpha) (N := a.N) ht1
      (6 * C * (Λ ^ 2 * (K1 ^ 2 * (‖hE‖ ^ 2 * volume.real (ball (0 : Space a.N) 1)))))
      (6 * C * (Λ ^ 2 * (‖hE‖ ^ 2 * Ct ^ (2 / t))))
      (volume.real (ball (0 : Space a.N) 1)) ENNReal.toReal_nonneg)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    simp only [hr.le, ↓reduceDIte]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sub_nonneg.mpr hr.le)
  · filter_upwards [hsmall] with r ⟨hr1, hr2, hhalf⟩
    simp only [hr1.le, ↓reduceDIte]
    exact div_le_div_of_nonneg_right
      (dilation_l2_bound_single ha hp he hTop hsys hC hKF ht1 ht2 htN hriesz hcoer
        (fun s1 s2 => htaylor (hE s1) ⟨hu0_le s1, hv0_le s1⟩ (hE s2) ⟨hu0_le s2, hv0_le s2⟩)
        hr1 hr2 (hhalf hr1.le))
      (sub_nonneg.mpr hr1.le)

end DilationStep

end Tf079Part02
