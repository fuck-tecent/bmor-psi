import Conjectures.Tfc.Tf004.LargeQProfile
import Conjectures.Tfc.Tf004.LargeQGrowth
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf018

open TfcTf000 TfcTf000.BoundaryScalar TfcTf000.Endpoint TfcTf000.RadialBoundary
open TfcTf000.SmallSetInteraction TfcTf000.LargeQ

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure (Space N)).IsAddHaarMeasure)

local instance (N : ℕ) : (lebesgue N).IsAddLeftInvariant :=
  inferInstanceAs ((volume : Measure (Space N)).IsAddLeftInvariant)

local instance (N : ℕ) : (lebesgue N).IsAddRightInvariant :=
  inferInstanceAs ((volume : Measure (Space N)).IsAddRightInvariant)

local instance (N : ℕ) : (lebesgue N).IsNegInvariant :=
  inferInstanceAs ((volume : Measure (Space N)).IsNegInvariant)

local instance (N : ℕ) : SFinite (lebesgue N) :=
  inferInstanceAs (SFinite (volume : Measure (Space N)))

def qMid (p : ℝ) : ℝ := (2 * p + TfcTf000.LargeQ.threshold p) / 2

private theorem qMid_eq {p : ℝ} (hp2 : 2 < p) :
    qMid p = 2 * p + p / (p - 2) := by
  unfold qMid TfcTf000.LargeQ.threshold
  have hp : p - 2 ≠ 0 := (sub_pos.mpr hp2).ne'
  field_simp [hp]
  ring

private theorem profileDensity_nonneg {N : ℕ} (s : ℝ) (v : Profile N) (y : Space N) :
    0 ≤ profileDensity s v y := by
  by_cases hy : y ∈ unitBall N
  · simp only [profileDensity, indicator_of_mem hy, absPow]
    exact Real.rpow_nonneg (abs_nonneg _) _
  · simp only [profileDensity, indicator_of_notMem hy, le_refl]

private theorem profileDensity_rpow {N : ℕ} {s r : ℝ} (hr : 0 < r)
    (v : Profile N) (y : Space N) :
    (profileDensity s v y) ^ r = profileDensity (s * r) v y := by
  by_cases hy : y ∈ unitBall N
  · simp only [profileDensity, indicator_of_mem hy, absPow,
      ← Real.rpow_mul (abs_nonneg (v y))]
  · simp only [profileDensity, indicator_of_notMem hy, Real.zero_rpow hr.ne']

private theorem profileDensity_mono_exp {N : ℕ} {s1 s2 : ℝ} (hs : s1 ≤ s2)
    {v : Profile N} (hv1 : ∀ y ∈ closedUnitBall N, 1 ≤ v y) (y : Space N) :
    profileDensity s1 v y ≤ profileDensity s2 v y := by
  by_cases hy : y ∈ unitBall N
  · have hvy : 1 ≤ |v y| :=
      (hv1 y (Metric.ball_subset_closedBall hy)).trans (le_abs_self _)
    simp only [profileDensity, indicator_of_mem hy, absPow]
    exact Real.rpow_le_rpow_of_exponent_le hvy hs
  · simp only [profileDensity, indicator_of_notMem hy, le_refl]

private theorem cutoff_mul_integrable {N : ℕ} (hN : 1 ≤ N) {alpha s : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hs : 0 ≤ s)
    {v : Profile N} (hvC : ContinuousOn v (closedUnitBall N)) (x : Space N) :
    Integrable (fun y => kernelCutoff N alpha 2 (x - y) * profileDensity s v y)
      (lebesgue N) := by
  obtain ⟨Cs, _, hCs⟩ := profileDensity_bound hs hvC
  have hK : Integrable (fun y => kernelCutoff N alpha 2 (x - y)) (lebesgue N) :=
    (kernelCutoff_integrable hN ha haN 2).comp_sub_left x
  have hmaj : Integrable (fun y => Cs * kernelCutoff N alpha 2 (x - y)) (lebesgue N) :=
    hK.const_mul Cs
  have hmeas : AEStronglyMeasurable
      (fun y => kernelCutoff N alpha 2 (x - y) * profileDensity s v y) (lebesgue N) :=
    hK.aestronglyMeasurable.mul (profileDensity_integrable hs hvC).aestronglyMeasurable
  refine hmaj.mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernelCutoff_nonneg ha haN (x - y)),
    ← Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hCs y) (kernelCutoff_nonneg ha haN (x - y))

private theorem kernelCutoff_rpow_integrable {N : ℕ} (hN : 1 ≤ N) {alpha t : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (ht : 0 < t)
    (hnear : ((N : ℝ) - alpha) * t < (N : ℝ)) :
    Integrable (fun z : Space N => |kernelCutoff N alpha 2 z| ^ t) (lebesgue N) := by
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
  have hsing : ((N : ℝ) - alpha) * t < (Module.finrank ℝ (Space N) : ℝ) := by
    simpa [Space] using hnear
  have hpow : IntegrableOn (fun z : Space N => ‖rieszKernel N alpha z‖ ^ t)
      (Metric.ball 0 2) (lebesgue N) := by
    apply integrableOn_ball_of_norm_le_rpow hdim hsing
      (C := (rieszConstant N alpha) ^ t) ?_
      (((rieszKernel_measurable N alpha).norm.pow measurable_const).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        norm_rieszKernel_rpow ha haN]
      have he : (alpha - (N : ℝ)) * t = -(((N : ℝ) - alpha) * t) := by ring
      simp only [he, le_refl])
  have hi := hpow.integrable_indicator measurableSet_ball
  apply hi.congr
  filter_upwards [] with z
  by_cases hz : z ∈ Metric.ball (0 : Space N) 2 <;>
    simp [kernelCutoff, hz, Real.norm_eq_abs, Real.zero_rpow ht.ne']

private theorem uniform_profileDensity_two_mul_bound
    {N : ℕ} {alpha p : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp2 : 2 < p) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ q : ℝ, qMid p ≤ q → q < threshold p →
        let params : Parameters := ⟨N, alpha, p, q⟩
        ∀ {u : Profile N} (hu : IsGroundState params u)
          (w : WeakRadialWitness u),
          (∫ x, profileDensity (2 * p) (innerProfile (params := params) w) x ∂lebesgue N) ≤ C0 := by
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 2 := sub_pos.mpr hp2
  have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNa_pos : 0 < (N : ℝ) - alpha := sub_pos.mpr haN
  have hqm_eq := qMid_eq hp2
  have hdp_pos : 0 < p / (p - 2) := div_pos hp0 hp_sub
  have hqm_gt_2p : 2 * p < qMid p := by linarith
  have hqm_gt_2 : 2 < qMid p := by linarith
  have hthr_pos : 0 < threshold p := by linarith [threshold_gt_two_mul hp2]
  let etaMax : ℝ := p * ((N : ℝ) - alpha) * threshold p / ((p - 2) * (2 * p * alpha))
  have hetaMax_nn : 0 ≤ etaMax :=
    div_nonneg (mul_nonneg (mul_nonneg hp0.le hNa_pos.le) hthr_pos.le)
      (mul_pos hp_sub (mul_pos (by linarith) ha)).le
  let C0 : ℝ := ballVolume N * (1 + etaMax) ^ (qMid p / (qMid p - 2))
  have hC0_nn : 0 ≤ C0 :=
    mul_nonneg (ballVolume_pos N).le (Real.rpow_nonneg (by linarith) _)
  refine ⟨C0, hC0_nn, ?_⟩
  intro q hq_lo hq_hi params u hu w
  have hq_gt_2p : 2 * p < q := hqm_gt_2p.trans_le hq_lo
  have hpq : p < q := by linarith
  have hq_gt_2 : 2 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hp_adm := hu.isAdmissible
  have hR : 0 < w.supportRadius := w.supportRadius_pos hp_adm hu.isSolution hp2
  have hL : 0 < jumpValue p q := Endpoint.jumpValue_pos hp2 hpq
  have hA : 0 < massL2 u := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  let wn : Profile N := radialNormalizedProfile params w
  let v : Profile N := innerProfile (params := params) w
  have hwn_adm := radialNormalizedProfile_admissible (params := params) w hu hp2
  have hwn_ball := radialNormalizedProfile_ballProfile (params := params) w hu hp2
  have hden_lo : 2 * p * alpha ≤ q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p := by
    have hmul : 2 * p * ((N : ℝ) + alpha) ≤ q * ((N : ℝ) + alpha) :=
      mul_le_mul_of_nonneg_right hq_gt_2p.le (by linarith)
    linarith
  have hden_pos : 0 < q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p :=
    lt_of_lt_of_le (mul_pos (by linarith) ha) hden_lo
  let etaQ : ℝ := p * ((N : ℝ) - alpha) * (q - 2) /
    ((p - 2) * (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p))
  have hetaQ_nn : 0 ≤ etaQ :=
    div_nonneg (mul_nonneg (mul_nonneg hp0.le hNa_pos.le) (sub_pos.mpr hq_gt_2).le)
      (mul_pos hp_sub hden_pos).le
  have hratio : localLq q wn / massL2 wn = 1 + etaQ := by
    change localLq q (normalizedProfile w.supportRadius (jumpValue p q) u) /
        massL2 (normalizedProfile w.supportRadius (jumpValue p q) u) = 1 + etaQ
    rw [normalizedProfile_moment_ratio hA q hR hL]
    have hgr : localLq q u / massL2 u =
        q * ((N : ℝ) * p - ((N : ℝ) + alpha)) /
          (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p) :=
      ground_moment_ratio (params := params) hu
    rw [hgr, Endpoint.jumpValue_power hp2 hpq]
    dsimp only [etaQ]
    generalize hd : q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p = d at hden_pos ⊢
    field_simp [hden_pos.ne', hp_sub.ne', (sub_pos.mpr hpq).ne', hq0.ne']
    rw [← hd]
    ring
  have hmom := (ball_moment_bounds hq_gt_2 hwn_adm.1 hwn_adm.2 hwn_ball hetaQ_nn hratio).2.2
  have hetaQ_le : etaQ ≤ etaMax := by
    dsimp only [etaQ, etaMax]
    have hnum_le : p * ((N : ℝ) - alpha) * (q - 2) ≤ p * ((N : ℝ) - alpha) * threshold p :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hp0.le hNa_pos.le)
    have hden_le : (p - 2) * (2 * p * alpha) ≤
        (p - 2) * (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hden_lo hp_sub.le
    exact div_le_div₀ (mul_nonneg (mul_nonneg hp0.le hNa_pos.le) hthr_pos.le)
      hnum_le (mul_pos hp_sub (mul_pos (by linarith) ha)) hden_le
  have hexp_le : q / (q - 2) ≤ qMid p / (qMid p - 2) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hq_gt_2) (sub_pos.mpr hqm_gt_2)).2
    nlinarith
  have hrpow_le : (1 + etaQ) ^ (q / (q - 2)) ≤ (1 + etaMax) ^ (qMid p / (qMid p - 2)) := by
    calc
      (1 + etaQ) ^ (q / (q - 2)) ≤ (1 + etaMax) ^ (q / (q - 2)) :=
        Real.rpow_le_rpow (by linarith) (by linarith)
          (div_nonneg hq0.le (sub_pos.mpr hq_gt_2).le)
      _ ≤ (1 + etaMax) ^ (qMid p / (qMid p - 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
  have hwn_le_C0 : localLq q wn ≤ C0 :=
    hmom.trans (mul_le_mul_of_nonneg_left hrpow_le (ballVolume_pos N).le)
  have hvC : ContinuousOn v (closedUnitBall N) :=
    innerProfile_continuousOn (params := params) w hu hp2
  have hv1 : ∀ y ∈ closedUnitBall N, 1 ≤ v y :=
    fun y hy => (innerProfile_floor_and_equation (params := params) w hu hp2 (x := y) hy).1
  have hae : localLq q wn = ∫ x, profileDensity q v x ∂lebesgue N := by
    unfold localLq
    apply integral_congr_ae
    filter_upwards [innerProfile_ae_original (params := params) w hu hp2] with x hx
    dsimp only [wn, absPow]
    rw [hx]
    by_cases hxb : x ∈ unitBall N
    · simp only [supportedInnerProfile, profileDensity, params, indicator_of_mem hxb, absPow, v]
    · simp only [supportedInnerProfile, profileDensity, params, indicator_of_notMem hxb,
        abs_zero, Real.zero_rpow hq0.ne']
  calc
    (∫ x, profileDensity (2 * p) v x ∂lebesgue N) ≤
        ∫ x, profileDensity q v x ∂lebesgue N :=
      integral_mono (profileDensity_integrable (by linarith) hvC)
        (profileDensity_integrable hq0.le hvC)
        (profileDensity_mono_exp hq_gt_2p.le hv1)
    _ = localLq q wn := hae.symm
    _ ≤ C0 := hwn_le_C0

private theorem innerProfile_rpow_le_cutoff_convolution
    {N : ℕ} (hN : 1 ≤ N) {alpha p : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp2 : 2 < p) :
    ∃ C_eq : ℝ, 0 < C_eq ∧
      ∀ q : ℝ, qMid p ≤ q → q < threshold p →
        let params : Parameters := ⟨N, alpha, p, q⟩
        ∀ {u : Profile N} (hu : IsGroundState params u)
          (w : WeakRadialWitness u) {x : Space N},
          x ∈ closedUnitBall N →
          (innerProfile (params := params) w x) ^ (p + p / (p - 2)) ≤
            C_eq * ∫ y, kernelCutoff N alpha 2 (x - y) *
              profileDensity p (innerProfile (params := params) w) y ∂lebesgue N := by
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 2 := sub_pos.mpr hp2
  let cKer : ℝ := rieszConstant N alpha * (2 : ℝ) ^ (alpha - (N : ℝ)) * ballVolume N
  have hcKer : 0 < cKer :=
    mul_pos (mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos two_pos _))
      (ballVolume_pos N)
  let C_eq : ℝ := (p / (p - 2)) / cKer
  have hC_eq : 0 < C_eq := div_pos (div_pos hp0 hp_sub) hcKer
  refine ⟨C_eq, hC_eq, ?_⟩
  intro q hq_lo _ params u hu w x hx
  let v : Profile N := innerProfile (params := params) w
  have hqm_eq := qMid_eq hp2
  have hqp_ge : p + p / (p - 2) ≤ q - p := by linarith
  have hpq : p < q := by linarith [div_pos hp0 hp_sub]
  have hq0 : 0 < q := by linarith
  have hq_gt_2 : 2 < q := by linarith
  have hvC : ContinuousOn v (closedUnitBall N) :=
    innerProfile_continuousOn (params := params) w hu hp2
  have hv1 : ∀ y ∈ closedUnitBall N, 1 ≤ v y :=
    fun y hy => (innerProfile_floor_and_equation (params := params) w hu hp2 (x := y) hy).1
  have : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space N) (zero_le_one : (0 : ℝ) ≤ 1)
  have heB : e ∈ closedUnitBall N := by
    simp only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he, le_refl]
  have hnorm_eq := innerProfile_normalized_equation (params := params) w hu hp2 he hx
  let L : ℝ := jumpValue p q
  have hL : 0 < L := Endpoint.jumpValue_pos hp2 hpq
  have hvx1 : 1 ≤ v x := hv1 x hx
  have hvx0 : 0 ≤ v x := zero_le_one.trans hvx1
  have hnum_lo : L ^ (q - p) * (v x) ^ (q - p) ≤ boundaryNonlinearity p q (L * v x) := by
    rw [ ← Real.mul_rpow hL.le hvx0, boundaryNonlinearity]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (mul_nonneg hL.le hvx0) _)
  have hLpow : L ^ (2 - p) * L ^ (q - 2) = L ^ (q - p) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hLjp : L ^ (q - 2) * (2 * (q - p)) = q * (p - 2) := by
    dsimp only [L]
    rw [Endpoint.jumpValue_power hp2 hpq]
    field_simp [(sub_pos.mpr hpq).ne']
  have hF_id : boundaryNonlinearity p q L * (q * (p - 2)) = L ^ (q - p) * (p * (q - 2)) := by
    unfold boundaryNonlinearity
    calc
      (L ^ (2 - p) + L ^ (q - p)) * (q * (p - 2)) =
          L ^ (2 - p) * (L ^ (q - 2) * (2 * (q - p))) + L ^ (q - p) * (q * (p - 2)) := by
        rw [add_mul, ← hLjp]
      _ = (L ^ (2 - p) * L ^ (q - 2)) * (2 * (q - p)) + L ^ (q - p) * (q * (p - 2)) := by ring
      _ = L ^ (q - p) * (p * (q - 2)) := by rw [hLpow]; ring
  have hF_up : boundaryNonlinearity p q L ≤ L ^ (q - p) * (p / (p - 2)) := by
    have hqp2_pos : 0 < q * (p - 2) := mul_pos hq0 hp_sub
    refine le_of_mul_le_mul_right ?_ hqp2_pos
    rw [hF_id]
    have hmul : L ^ (q - p) * (p / (p - 2)) * (q * (p - 2)) = L ^ (q - p) * (p * q) := by
      field_simp [hp_sub.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg hL.le _)
  have hFL_pos : 0 < boundaryNonlinearity p q L := boundaryNonlinearity_pos hL
  have hKe_lo : cKer ≤ profileKernel N alpha p v e :=
    profileKernel_lower hN ha haN hp0.le hvC hv1 heB
  have hKe_pos : 0 < profileKernel N alpha p v e := hcKer.trans_le hKe_lo
  have hKx_nn : 0 ≤ profileKernel N alpha p v x :=
    (profileKernel_pos hN ha haN hp0.le hvC hv1 hx).le
  have hratio_le : profileKernel N alpha p v x / profileKernel N alpha p v e ≤
      profileKernel N alpha p v x / cKer :=
    div_le_div_of_nonneg_left hKx_nn hcKer hKe_lo
  have hLqp_pos : 0 < L ^ (q - p) := Real.rpow_pos_of_pos hL _
  have hv_qp : (v x) ^ (q - p) ≤ C_eq * profileKernel N alpha p v x := by
    have h1 : L ^ (q - p) * (v x) ^ (q - p) ≤
        (L ^ (q - p) * (p / (p - 2))) * (profileKernel N alpha p v x / cKer) := by
      calc
        L ^ (q - p) * (v x) ^ (q - p) ≤ boundaryNonlinearity p q (L * v x) := hnum_lo
        _ = boundaryNonlinearity p q L *
            (profileKernel N alpha p v x / profileKernel N alpha p v e) := by
          have heq' : boundaryNonlinearity p q (L * v x) / boundaryNonlinearity p q L =
              profileKernel N alpha p v x / profileKernel N alpha p v e := hnorm_eq
          rw [(div_eq_iff hFL_pos.ne').mp heq', mul_comm]
        _ ≤ (L ^ (q - p) * (p / (p - 2))) * (profileKernel N alpha p v x / cKer) :=
          mul_le_mul hF_up hratio_le (div_nonneg hKx_nn hKe_pos.le)
            (mul_nonneg hLqp_pos.le (div_pos hp0 hp_sub).le)
    have h2 : L ^ (q - p) * (v x) ^ (q - p) ≤
        L ^ (q - p) * (C_eq * profileKernel N alpha p v x) := by
      refine h1.trans_eq ?_
      dsimp only [C_eq]
      ring
    exact le_of_mul_le_mul_left h2 hLqp_pos
  have hcut : profileKernel N alpha p v x =
      ∫ y, kernelCutoff N alpha 2 (x - y) * profileDensity p v y ∂lebesgue N := by
    unfold profileKernel densityPotential
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      dsimp only
      by_cases hy : y ∈ unitBall N
      · have hx1 : ‖x‖ ≤ 1 := by
          simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
        have hy1 : ‖y‖ < 1 := by
          simpa only [unitBall, Metric.mem_ball, dist_zero_right] using hy
        have hxy : x - y ∈ Metric.ball (0 : Space N) 2 := by
          rw [Metric.mem_ball, dist_zero_right]
          exact (norm_sub_le x y).trans_lt (by linarith)
        rw [kernelCutoff, indicator_of_mem hxy]
      · simp only [profileDensity, indicator_of_notMem hy, mul_zero]
  calc
    (v x) ^ (p + p / (p - 2)) ≤ (v x) ^ (q - p) :=
      Real.rpow_le_rpow_of_exponent_le hvx1 hqp_ge
    _ ≤ C_eq * profileKernel N alpha p v x := hv_qp
    _ = C_eq * ∫ y, kernelCutoff N alpha 2 (x - y) * profileDensity p v y ∂lebesgue N := by
      rw [hcut]

private theorem l1_young_power_step
    {N : ℕ} (hN : 1 ≤ N) {alpha p C_eq : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp2 : 2 < p) (hC_eq : 0 ≤ C_eq)
    {v : Profile N} (hvC : ContinuousOn v (closedUnitBall N))
    (hv1 : ∀ y ∈ closedUnitBall N, 1 ≤ v y)
    (heq : ∀ x ∈ closedUnitBall N,
      (v x) ^ (p + p / (p - 2)) ≤
        C_eq * ∫ y, kernelCutoff N alpha 2 (x - y) * profileDensity p v y ∂lebesgue N)
    {sigma : ℝ} (hsigma : 2 * p ≤ sigma) :
    (∫ x, profileDensity (sigma + p / (p - 2)) v x ∂lebesgue N) ≤
      (C_eq * ((2 : ℝ) ^ alpha * kernelMassOne N alpha)) *
        (∫ x, profileDensity sigma v x ∂lebesgue N) := by
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 2 := sub_pos.mpr hp2
  have hdp : 0 < p / (p - 2) := div_pos hp0 hp_sub
  let a : ℝ := sigma - p
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hsigma0 : 0 < sigma := by linarith
  let r : ℝ := sigma / a
  let s : ℝ := sigma / p
  have hr1 : 1 < r := by dsimp [r]; exact (lt_div_iff₀ ha0).2 (by dsimp [a]; linarith)
  have hs1 : 1 < s := by dsimp [s]; exact (lt_div_iff₀ hp0).2 (by linarith)
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hbal : 1 / r + 1 / s = 1 := by
    dsimp [r, s, a]
    field_simp [hsigma0.ne', ha0.ne', hp0.ne']
    ring
  have hconj : r.HolderConjugate s :=
    Real.holderConjugate_iff.mpr ⟨hr1, by simpa only [one_div] using hbal⟩
  have har : a * r = sigma := by dsimp [r]; exact mul_div_cancel₀ sigma ha0.ne'
  have hps : p * s = sigma := by dsimp [s]; exact mul_div_cancel₀ sigma hp0.ne'
  let Icut : ℝ := (2 : ℝ) ^ alpha * kernelMassOne N alpha
  have hK_int : Integrable (kernelCutoff N alpha 2) (lebesgue N) :=
    kernelCutoff_integrable hN ha haN 2
  have hK_mass (x : Space N) :
      (∫ y, kernelCutoff N alpha 2 (x - y) ∂lebesgue N) = Icut := by
    calc
      (∫ y, kernelCutoff N alpha 2 (x - y) ∂lebesgue N) =
          ∫ z, kernelCutoff N alpha 2 z ∂lebesgue N :=
        integral_sub_left_eq_self (kernelCutoff N alpha 2) (lebesgue N) x
      _ = ∫ z in Metric.ball (0 : Space N) 2, rieszKernel N alpha z ∂lebesgue N :=
        integral_indicator measurableSet_ball
      _ = Icut := kernel_ball_integral_scale two_pos
  have hsigma_int : Integrable (profileDensity sigma v) (lebesgue N) :=
    profileDensity_integrable hsigma0.le hvC
  have hpoint (x : Space N) :
      profileDensity (sigma + p / (p - 2)) v x ≤
        C_eq * ((profileDensity sigma v x / r) * Icut +
          ∫ y, kernelCutoff N alpha 2 (x - y) * (profileDensity sigma v y / s) ∂lebesgue N) := by
    have hrow_p : Integrable
        (fun y => kernelCutoff N alpha 2 (x - y) * profileDensity p v y) (lebesgue N) :=
      cutoff_mul_integrable hN ha haN hp0.le hvC x
    have hrow_1 : Integrable
        (fun y => kernelCutoff N alpha 2 (x - y) * (profileDensity sigma v x / r))
        (lebesgue N) :=
      (hK_int.comp_sub_left x).mul_const (profileDensity sigma v x / r)
    have hrow_2 : Integrable
        (fun y => kernelCutoff N alpha 2 (x - y) * (profileDensity sigma v y / s))
        (lebesgue N) := by
      simpa only [mul_div_assoc] using
        (cutoff_mul_integrable hN ha haN hsigma0.le hvC x).div_const s
    have hstep1 : profileDensity (sigma + p / (p - 2)) v x ≤
        C_eq * ∫ y, (profileDensity a v x) *
          (kernelCutoff N alpha 2 (x - y) * profileDensity p v y) ∂lebesgue N := by
      by_cases hx : x ∈ unitBall N
      · have hxB : x ∈ closedUnitBall N := Metric.ball_subset_closedBall hx
        have hvx : 0 < v x := zero_lt_one.trans_le (hv1 x hxB)
        have hsplit : profileDensity (sigma + p / (p - 2)) v x =
            profileDensity a v x * (v x) ^ (p + p / (p - 2)) := by
          simp only [profileDensity, indicator_of_mem hx, absPow, abs_of_pos hvx]
          have hexp : sigma + p / (p - 2) = a + (p + p / (p - 2)) := by dsimp [a]; ring
          rw [hexp, Real.rpow_add hvx]
        rw [hsplit, integral_const_mul]
        calc
          profileDensity a v x * (v x) ^ (p + p / (p - 2)) ≤
              profileDensity a v x *
                (C_eq * ∫ y, kernelCutoff N alpha 2 (x - y) * profileDensity p v y ∂lebesgue N) :=
            mul_le_mul_of_nonneg_left (heq x hxB) (profileDensity_nonneg a v x)
          _ = C_eq * (profileDensity a v x *
                ∫ y, kernelCutoff N alpha 2 (x - y) * profileDensity p v y ∂lebesgue N) := by ring
      · simp only [profileDensity, indicator_of_notMem hx, zero_mul, integral_zero, mul_zero,
          le_refl]
    have hstep2 : (∫ y, (profileDensity a v x) *
          (kernelCutoff N alpha 2 (x - y) * profileDensity p v y) ∂lebesgue N) ≤
        (profileDensity sigma v x / r) * Icut +
          ∫ y, kernelCutoff N alpha 2 (x - y) * (profileDensity sigma v y / s) ∂lebesgue N := by
      have hmono : (∫ y, (profileDensity a v x) *
            (kernelCutoff N alpha 2 (x - y) * profileDensity p v y) ∂lebesgue N) ≤
          ∫ y, (kernelCutoff N alpha 2 (x - y) * (profileDensity sigma v x / r) +
            kernelCutoff N alpha 2 (x - y) * (profileDensity sigma v y / s)) ∂lebesgue N := by
        refine integral_mono (hrow_p.const_mul (profileDensity a v x)) (hrow_1.add hrow_2)
          (fun y => ?_)
        have hyoung := Real.young_inequality_of_nonneg
          (profileDensity_nonneg a v x) (profileDensity_nonneg p v y) hconj
        rw [profileDensity_rpow hr0 v x, har, profileDensity_rpow hs0 v y, hps] at hyoung
        have hmul := mul_le_mul_of_nonneg_left hyoung (kernelCutoff_nonneg (r := 2) ha haN (x - y))
        linarith
      refine hmono.trans_eq ?_
      rw [integral_add hrow_1 hrow_2, integral_mul_const, hK_mass x, mul_comm Icut]
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hC_eq)
  have hprod : Integrable
      (fun z : Space N × Space N =>
        kernelCutoff N alpha 2 (z.1 - z.2) * (profileDensity sigma v z.2 / s))
      ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hK_int hsigma_int ⊢
    exact (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hK_int.mul_prod (hsigma_int.div_const s))
  have hconv_int : Integrable
      (fun x => ∫ y, kernelCutoff N alpha 2 (x - y) * (profileDensity sigma v y / s) ∂lebesgue N)
      (lebesgue N) :=
    hprod.integral_prod_left
  have hrhs_int : Integrable
      (fun x => C_eq * ((profileDensity sigma v x / r) * Icut +
        ∫ y, kernelCutoff N alpha 2 (x - y) * (profileDensity sigma v y / s) ∂lebesgue N))
      (lebesgue N) :=
    (((hsigma_int.div_const r).mul_const Icut).add hconv_int).const_mul C_eq
  have hconv_val :
      (∫ x, (∫ y, kernelCutoff N alpha 2 (x - y) *
        (profileDensity sigma v y / s) ∂lebesgue N) ∂lebesgue N) =
        Icut * ((∫ y, profileDensity sigma v y ∂lebesgue N) / s) := by
    rw [integral_integral_swap hprod]
    calc
      (∫ y, (∫ x, kernelCutoff N alpha 2 (x - y) *
          (profileDensity sigma v y / s) ∂lebesgue N) ∂lebesgue N) =
        ∫ y, ((∫ x, kernelCutoff N alpha 2 (x - y) ∂lebesgue N) *
          (profileDensity sigma v y / s)) ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => integral_mul_const _ _
      _ = ∫ y, Icut * (profileDensity sigma v y / s) ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          have hx_eq : (∫ x, kernelCutoff N alpha 2 (x - y) ∂lebesgue N) = Icut := by
            calc
              (∫ x, kernelCutoff N alpha 2 (x - y) ∂lebesgue N) =
                  ∫ z, kernelCutoff N alpha 2 z ∂lebesgue N :=
                integral_sub_right_eq_self (kernelCutoff N alpha 2) y
              _ = ∫ z in Metric.ball (0 : Space N) 2, rieszKernel N alpha z ∂lebesgue N :=
                integral_indicator measurableSet_ball
              _ = Icut := kernel_ball_integral_scale two_pos
          dsimp only
          rw [hx_eq]
      _ = Icut * ((∫ y, profileDensity sigma v y ∂lebesgue N) / s) := by
        rw [integral_const_mul, integral_div]
  calc
    (∫ x, profileDensity (sigma + p / (p - 2)) v x ∂lebesgue N) ≤
        ∫ x, C_eq * ((profileDensity sigma v x / r) * Icut +
          ∫ y, kernelCutoff N alpha 2 (x - y) * (profileDensity sigma v y / s) ∂lebesgue N)
          ∂lebesgue N :=
      integral_mono (profileDensity_integrable (by linarith) hvC) hrhs_int hpoint
    _ = C_eq * (((∫ x, profileDensity sigma v x ∂lebesgue N) / r) * Icut +
          Icut * ((∫ y, profileDensity sigma v y ∂lebesgue N) / s)) := by
      rw [integral_const_mul, integral_add ((hsigma_int.div_const r).mul_const Icut) hconv_int,
        integral_mul_const, integral_div, hconv_val]
    _ = (C_eq * Icut) * ((∫ x, profileDensity sigma v x ∂lebesgue N) * (1 / r + 1 / s)) := by
      ring
    _ = (C_eq * Icut) * (∫ x, profileDensity sigma v x ∂lebesgue N) := by
      rw [hbal, mul_one]

theorem exists_innerProfile_peak_bound
    (N : ℕ) (hN : 1 ≤ N) (alpha p : ℝ)
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp2 : 2 < p) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ q : ℝ, qMid p ≤ q → q < TfcTf000.LargeQ.threshold p →
        let params : TfcTf000.Parameters := ⟨N, alpha, p, q⟩
        ∀ {u : TfcTf000.Profile N}
          (hu : TfcTf000.IsGroundState params u)
          (w : TfcTf000.RadialBoundary.WeakRadialWitness u)
          (x : TfcTf000.Space N),
          x ∈ TfcTf000.LargeQ.closedUnitBall N →
          TfcTf000.LargeQ.innerProfile (params := params) w x ≤ M := by
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 2 := sub_pos.mpr hp2
  let dp : ℝ := p / (p - 2)
  have hdp : 0 < dp := div_pos hp0 hp_sub
  obtain ⟨C0, hC0, hC0_bound⟩ := uniform_profileDensity_two_mul_bound (N := N) ha haN hp2
  obtain ⟨C_eq, hC_eq, hC_eq_bound⟩ := innerProfile_rpow_le_cutoff_convolution hN ha haN hp2
  let Icut : ℝ := (2 : ℝ) ^ alpha * kernelMassOne N alpha
  have hIcut : 0 ≤ Icut :=
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (kernelMassOne_nonneg ha haN)
  let Astep : ℝ := C_eq * Icut
  have hAstep : 0 ≤ Astep := mul_nonneg hC_eq.le hIcut
  obtain ⟨K, hK⟩ := exists_nat_gt (((N : ℝ) * p / alpha) / dp)
  let sigmaK : ℝ := 2 * p + (K : ℝ) * dp
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsigmaK_crit : (N : ℝ) * p / alpha < sigmaK := by
    have hmul : (N : ℝ) * p / alpha < (K : ℝ) * dp := (div_lt_iff₀ hdp).1 hK
    dsimp [sigmaK]
    linarith
  have hcritp : p < (N : ℝ) * p / alpha := (lt_div_iff₀ ha).2 (by nlinarith)
  have hsp : p < sigmaK := hcritp.trans hsigmaK_crit
  have hsigmaK0 : 0 < sigmaK := hp0.trans hsp
  have hden : 0 < sigmaK - p := sub_pos.mpr hsp
  let rf : ℝ := sigmaK / p
  let tf : ℝ := sigmaK / (sigmaK - p)
  have hrf : 1 < rf := by dsimp [rf]; exact (lt_div_iff₀ hp0).2 (by linarith)
  have htf : 1 < tf := by dsimp [tf]; exact (lt_div_iff₀ hden).2 (by linarith)
  have hrf0 : 0 < rf := zero_lt_one.trans hrf
  have htf0 : 0 < tf := zero_lt_one.trans htf
  have hbal : 1 / tf + 1 / rf = 1 := by
    dsimp [rf, tf]
    field_simp [hsigmaK0.ne', hden.ne', hp0.ne']
    ring
  have hconj : tf.HolderConjugate rf :=
    Real.holderConjugate_iff.mpr ⟨htf, by simpa only [one_div] using hbal⟩
  have hprf : p * rf = sigmaK := by dsimp [rf]; exact mul_div_cancel₀ sigmaK hp0.ne'
  have hnear : ((N : ℝ) - alpha) * tf < (N : ℝ) := by
    dsimp [tf]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).2
    have hlarge := (div_lt_iff₀ ha).1 hsigmaK_crit
    nlinarith [hlarge]
  have hKP : Integrable (fun z : Space N => |kernelCutoff N alpha 2 z| ^ tf) (lebesgue N) :=
    kernelCutoff_rpow_integrable hN ha haN htf0 hnear
  let Itf : ℝ := ∫ z, |kernelCutoff N alpha 2 z| ^ tf ∂lebesgue N
  let BK : ℝ := Astep ^ K * C0
  let M0 : ℝ := C_eq * (Itf / tf + BK / rf)
  let M : ℝ := max 1 M0
  refine ⟨M, le_max_left 1 M0, ?_⟩
  intro q hq_lo hq_hi params u hu w x hx
  let v : Profile N := innerProfile (params := params) w
  have hvC : ContinuousOn v (closedUnitBall N) :=
    innerProfile_continuousOn (params := params) w hu hp2
  have hv1 : ∀ y ∈ closedUnitBall N, 1 ≤ v y :=
    fun y hy => (innerProfile_floor_and_equation (params := params) w hu hp2 (x := y) hy).1
  have heq : ∀ z ∈ closedUnitBall N,
      (v z) ^ (p + dp) ≤
        C_eq * ∫ y, kernelCutoff N alpha 2 (z - y) * profileDensity p v y ∂lebesgue N :=
    fun z hz => hC_eq_bound q hq_lo hq_hi hu w hz
  have hiter : ∀ k : ℕ,
      (∫ z, profileDensity (2 * p + (k : ℝ) * dp) v z ∂lebesgue N) ≤ Astep ^ k * C0 := by
    intro k
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul] using
        hC0_bound q hq_lo hq_hi hu w
    | succ k ih =>
      have hk_nn : 0 ≤ (k : ℝ) * dp := mul_nonneg (Nat.cast_nonneg k) hdp.le
      have hstep := l1_young_power_step hN ha haN hp2 hC_eq.le hvC hv1 heq
        (sigma := 2 * p + (k : ℝ) * dp) (by linarith)
      have hexp : 2 * p + ((k + 1 : ℕ) : ℝ) * dp = (2 * p + (k : ℝ) * dp) + dp := by
        push_cast
        ring
      rw [hexp, pow_succ', mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hAstep)
  have hBK : (∫ y, profileDensity sigmaK v y ∂lebesgue N) ≤ BK := hiter K
  have hkx : Integrable (fun y => |kernelCutoff N alpha 2 (x - y)| ^ tf) (lebesgue N) :=
    hKP.comp_sub_left x
  have hsigmaK_int : Integrable (profileDensity sigmaK v) (lebesgue N) :=
    profileDensity_integrable hsigmaK0.le hvC
  have hrow_p : Integrable
      (fun y => kernelCutoff N alpha 2 (x - y) * profileDensity p v y) (lebesgue N) :=
    cutoff_mul_integrable hN ha haN hp0.le hvC x
  have hconv_le :
      (∫ y, kernelCutoff N alpha 2 (x - y) * profileDensity p v y ∂lebesgue N) ≤
        Itf / tf + BK / rf := by
    have hmono :
        (∫ y, kernelCutoff N alpha 2 (x - y) * profileDensity p v y ∂lebesgue N) ≤
          ∫ y, (|kernelCutoff N alpha 2 (x - y)| ^ tf / tf +
            profileDensity sigmaK v y / rf) ∂lebesgue N := by
      refine integral_mono hrow_p ((hkx.div_const tf).add (hsigmaK_int.div_const rf)) (fun y => ?_)
      have hyoung := Real.young_inequality_of_nonneg
        (kernelCutoff_nonneg (r := 2) ha haN (x - y)) (profileDensity_nonneg p v y) hconj
      rw [profileDensity_rpow hrf0 v y, hprf] at hyoung
      simpa only [abs_of_nonneg (kernelCutoff_nonneg (r := 2) ha haN (x - y))] using hyoung
    have hval :
        (∫ y, (|kernelCutoff N alpha 2 (x - y)| ^ tf / tf +
          profileDensity sigmaK v y / rf) ∂lebesgue N) =
          Itf / tf + (∫ y, profileDensity sigmaK v y ∂lebesgue N) / rf := by
      rw [integral_add (hkx.div_const tf) (hsigmaK_int.div_const rf), integral_div, integral_div,
        integral_sub_left_eq_self (fun z => |kernelCutoff N alpha 2 z| ^ tf) (lebesgue N) x]
    rw [hval] at hmono
    have hBK_div : (∫ y, profileDensity sigmaK v y ∂lebesgue N) / rf ≤ BK / rf :=
      div_le_div_of_nonneg_right hBK hrf0.le
    linarith
  have hv_rpow : (v x) ^ (p + dp) ≤ M0 :=
    (heq x hx).trans (mul_le_mul_of_nonneg_left hconv_le hC_eq.le)
  have hv_le_M0 : v x ≤ M0 := by
    calc
      v x = (v x) ^ (1 : ℝ) := (Real.rpow_one (v x)).symm
      _ ≤ (v x) ^ (p + dp) := Real.rpow_le_rpow_of_exponent_le (hv1 x hx) (by linarith)
      _ ≤ M0 := hv_rpow
  exact hv_le_M0.trans (le_max_right 1 M0)

end TfcTf018
