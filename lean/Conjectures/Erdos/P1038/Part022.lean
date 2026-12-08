import Conjectures.Erdos.P1038.Part022L

section
open scoped ENNReal
open MeasureTheory Set
namespace Erdos1038
noncomputable section
def positiveBufferDistanceLeft (s : ℝ) : ℝ := 2 * s ^ 2
def positiveBufferRatio (alpha : ℝ) : ℝ := alpha / (1 - alpha)
lemma positiveBufferDistanceLeft_pos {s : ℝ} (hs : 0 < s) :
    0 < positiveBufferDistanceLeft s := by
  simp only [positiveBufferDistanceLeft]
  positivity
lemma positiveBufferDistanceLeft_lt_two {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) : positiveBufferDistanceLeft s < 2 := by
  simp only [positiveBufferDistanceLeft]
  have hprod : 0 < (1 - s) * (1 + s) :=
    mul_pos (sub_pos.mpr hs1) (by linarith)
  nlinarith
lemma positiveBufferRatio_nonneg {alpha : ℝ} (halpha : 0 ≤ alpha)
    (halpha1 : alpha < 1) : 0 ≤ positiveBufferRatio alpha := by
  exact div_nonneg halpha (sub_nonneg.mpr halpha1.le)
lemma positiveBufferRatio_add_one {alpha : ℝ} (halpha1 : alpha < 1) :
    positiveBufferRatio alpha + 1 = 1 / (1 - alpha) := by
  unfold positiveBufferRatio
  field_simp [(sub_pos.mpr halpha1).ne']
  ring
lemma positiveBufferRatio_div_add_one {alpha : ℝ} (halpha1 : alpha < 1) :
    positiveBufferRatio alpha / (positiveBufferRatio alpha + 1) = alpha := by
  rw [positiveBufferRatio_add_one halpha1]
  unfold positiveBufferRatio
  field_simp [(sub_pos.mpr halpha1).ne']
lemma platformThreshold_positiveBufferRatio {alpha : ℝ} (halpha1 : alpha < 1) :
    platformThreshold (positiveBufferRatio alpha) = 2 * alpha ^ 2 := by
  rw [platformThreshold, positiveBufferRatio_div_add_one halpha1]
lemma positiveBuffer_threshold_le {s alpha : ℝ} (hs : 0 ≤ s)
    (hs1 : s < 1) (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    platformThreshold (positiveBufferRatio alpha) ≤
      positiveBufferDistanceLeft s := by
  have halpha1 : alpha < 1 := halphas.trans_lt hs1
  rw [platformThreshold_positiveBufferRatio halpha1]
  simp only [positiveBufferDistanceLeft]
  nlinarith [(sq_le_sq₀ halpha hs).2 halphas]
lemma one_sub_mul_positiveBufferRatio {alpha : ℝ} (halpha1 : alpha < 1) :
    (1 - alpha) * positiveBufferRatio alpha = alpha := by
  unfold positiveBufferRatio
  field_simp [(sub_pos.mpr halpha1).ne']
lemma platformCapacity_positiveBufferDistanceLeft (s : ℝ) :
    platformCapacity (positiveBufferDistanceLeft s) = (1 - s ^ 2) / 2 := by
  simp only [platformCapacity, positiveBufferDistanceLeft]
  ring
lemma platformD0_positiveBufferDistanceLeft {s : ℝ} (hs : 0 ≤ s) :
    platformD0 (positiveBufferDistanceLeft s) = (1 + s) ^ 2 / 2 := by
  have hsqrt : Real.sqrt (2 * positiveBufferDistanceLeft s) = 2 * s := by
    rw [positiveBufferDistanceLeft]
    have : 2 * (2 * s ^ 2) = (2 * s) ^ 2 := by ring
    rw [this, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
  rw [platformD0, hsqrt]
  simp only [positiveBufferDistanceLeft]
  ring
lemma platformCapacity_positiveBufferDistanceLeft_s
    {q : ℝ} (hq : q ≠ -1) :
    platformCapacity (positiveBufferDistanceLeft (s q)) = H q := by
  rw [platformCapacity_positiveBufferDistanceLeft,
    H_eq_half_one_sub_s_sq q hq]
lemma platformD0_positiveBufferDistanceLeft_s
    {q : ℝ} (hq : 0 < q) (hqOne : q < 1) :
    platformD0 (positiveBufferDistanceLeft (s q)) = H q / q := by
  have hq1 : q ≠ -1 := by linarith
  have hsnonneg : 0 ≤ s q := by
    rw [s]
    exact div_nonneg (by linarith) (by linarith)
  rw [platformD0_positiveBufferDistanceLeft hsnonneg, one_add_s q hq1, H]
  field_simp [hq.ne', (by linarith : (1 + q) ≠ 0)]
def positiveBufferContinuousDistanceMeasure (s alpha : ℝ) : Measure ℝ :=
  platformConstantReferenceMeasure (positiveBufferRatio alpha)
    (positiveBufferDistanceLeft s)
theorem isProbabilityMeasure_positiveBufferContinuousDistanceMeasure
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    IsProbabilityMeasure (positiveBufferContinuousDistanceMeasure s alpha) := by
  apply isProbabilityMeasure_platformConstantReferenceMeasure
  · exact positiveBufferRatio_nonneg halpha (halphas.trans_lt hs1)
  · exact positiveBufferDistanceLeft_pos hs
  · exact (positiveBufferDistanceLeft_lt_two hs hs1).le
  · exact positiveBuffer_threshold_le hs.le hs1 halpha halphas
def positiveBufferRootCoordinate (d : ℝ) : ℝ := d - 1
def positiveBufferContinuousRootMeasure (s alpha : ℝ) : Measure ℝ :=
  Measure.map positiveBufferRootCoordinate
    (positiveBufferContinuousDistanceMeasure s alpha)
theorem isProbabilityMeasure_positiveBufferContinuousRootMeasure
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    IsProbabilityMeasure (positiveBufferContinuousRootMeasure s alpha) := by
  letI : IsProbabilityMeasure (positiveBufferContinuousDistanceMeasure s alpha) :=
    isProbabilityMeasure_positiveBufferContinuousDistanceMeasure hs hs1 halpha halphas
  unfold positiveBufferContinuousRootMeasure
  infer_instance
theorem positiveBufferContinuousRootMeasure_compl_support
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    positiveBufferContinuousRootMeasure s alpha
        (Icc (positiveBufferDistanceLeft s - 1) 1)ᶜ = 0 := by
  have hmap : Measurable positiveBufferRootCoordinate := by
    unfold positiveBufferRootCoordinate
    fun_prop
  rw [positiveBufferContinuousRootMeasure,
    Measure.map_apply hmap measurableSet_Icc.compl]
  have hpreimage :
      positiveBufferRootCoordinate ⁻¹'
          (Icc (positiveBufferDistanceLeft s - 1) 1)ᶜ =
        (Icc (positiveBufferDistanceLeft s) 2)ᶜ := by
    ext d
    simp only [mem_preimage, mem_compl_iff, mem_Icc,
      positiveBufferRootCoordinate]
    constructor <;> intro h hIcc
    · apply h
      constructor <;> linarith [hIcc.1, hIcc.2]
    · apply h
      constructor <;> linarith [hIcc.1, hIcc.2]
  rw [hpreimage]
  exact platformConstantReferenceMeasure_compl_Icc
    (positiveBufferRatio alpha) (positiveBufferDistanceLeft_lt_two hs hs1).le
theorem integrable_platformConstantReferenceMeasure_log_kernel
    {k a d : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Integrable (fun e : ℝ ↦ Real.log |d - e|)
      (platformConstantReferenceMeasure k a) := by
  let G : ℝ → ℝ := fun e ↦ Real.log |d - e|
  let rho : ℝ → ℝ := fun theta ↦
    (1 / Real.pi) * platformAngularDensity k a theta
  have hDistance : Measurable (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  have hG : Measurable G := by
    dsimp only [G]
    fun_prop
  have hRho : Measurable (fun theta ↦ ENNReal.ofReal (rho theta)) := by
    apply Measurable.ennreal_ofReal
    dsimp only [rho, platformAngularDensity, platformDensityCoefficient,
      platformAngularDistance]
    fun_prop
  rw [platformConstantReferenceMeasure]
  rw [integrable_map_measure hG.aestronglyMeasurable hDistance.aemeasurable]
  rw [platformAngularReferenceMeasure]
  apply (integrable_withDensity_iff hRho
    (ae_of_all _ fun theta ↦ ENNReal.ofReal_lt_top)).2
  have han : AnalyticOnNhd ℝ
      (fun theta : ℝ ↦ d - platformAngularDistance a theta) Set.univ :=
    fun _ _ ↦ by
      unfold platformAngularDistance
      fun_prop
  have hmer : MeromorphicOn
      (fun theta : ℝ ↦ d - platformAngularDistance a theta)
      (Set.uIcc 0 Real.pi) :=
    fun theta _htheta ↦ han.meromorphicOn theta (Set.mem_univ theta)
  have hkernel : IntervalIntegrable
      (fun theta : ℝ ↦ Real.log |d - platformAngularDistance a theta|)
      volume 0 Real.pi := by
    simpa only [Real.norm_eq_abs] using!
      MeromorphicOn.intervalIntegrable_log_norm hmer
  have hdensity : ContinuousOn (platformAngularDensity k a)
      (Set.uIcc 0 Real.pi) := by
    have hdistance : ContinuousOn (platformAngularDistance a)
        (Set.uIcc 0 Real.pi) := by
      unfold platformAngularDistance
      fun_prop
    have hdistanceNe : ∀ theta ∈ Set.uIcc (0 : ℝ) Real.pi,
        platformAngularDistance a theta ≠ 0 := by
      intro theta htheta
      rw [uIcc_of_le Real.pi_pos.le] at htheta
      exact (platformAngularDistance_pos ha ha2.le htheta).ne'
    unfold platformAngularDensity platformDensityCoefficient
    exact continuousOn_const.add continuousOn_const |>.sub
      (continuousOn_const.div hdistance hdistanceNe)
  have hrhoContinuous : ContinuousOn rho (Set.uIcc 0 Real.pi) := by
    exact continuousOn_const.mul hdensity
  have hweighted : IntervalIntegrable
      (fun theta : ℝ ↦ rho theta *
        G (platformAngularDistance a theta)) volume 0 Real.pi := by
    have h := hkernel.continuousOn_mul hrhoContinuous
    simpa only [G, rho, mul_comm] using! h
  apply hweighted.1.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with theta htheta
  have hthetaIcc : theta ∈ Icc (0 : ℝ) Real.pi :=
    ⟨htheta.1.le, htheta.2⟩
  have hrhoNonneg : 0 ≤ rho theta :=
    mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le)
      (platformAngularDensity_nonneg hk ha ha2.le hthreshold hthetaIcc)
  rw [ENNReal.toReal_ofReal hrhoNonneg]
  simp only [Function.comp_apply]
  ring
theorem integrable_positiveBufferContinuousRootMeasure_log_kernel
    {s alpha x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s)
    (hx : x ∈ Icc (positiveBufferDistanceLeft s - 1) 1) :
    Integrable (fun y : ℝ ↦ Real.log |x - y|)
      (positiveBufferContinuousRootMeasure s alpha) := by
  let G : ℝ → ℝ := fun y ↦ Real.log |x - y|
  have hG : Measurable G := by
    dsimp only [G]
    fun_prop
  have hshift : Measurable positiveBufferRootCoordinate := by
    unfold positiveBufferRootCoordinate
    fun_prop
  rw [positiveBufferContinuousRootMeasure]
  rw [integrable_map_measure hG.aestronglyMeasurable hshift.aemeasurable]
  have hd : x + 1 ∈ Icc (positiveBufferDistanceLeft s) 2 := by
    constructor <;> linarith [hx.1, hx.2]
  have hbase := integrable_platformConstantReferenceMeasure_log_kernel
    (positiveBufferRatio_nonneg halpha (halphas.trans_lt hs1))
    (positiveBufferDistanceLeft_pos hs)
    (positiveBufferDistanceLeft_lt_two hs hs1)
    (positiveBuffer_threshold_le hs.le hs1 halpha halphas)
    (d := x + 1)
  apply hbase.congr
  filter_upwards with e
  simp only [Function.comp_apply, G, positiveBufferRootCoordinate]
  congr 2
  ring
def positiveBufferMeasure (s alpha : ℝ) : Measure ℝ :=
  ENNReal.ofReal alpha • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal (1 - alpha) • positiveBufferContinuousRootMeasure s alpha
theorem integral_positiveBufferContinuousRootMeasure_log_kernel
    {s alpha x : ℝ} :
    (∫ y : ℝ, Real.log |x - y|
        ∂(positiveBufferContinuousRootMeasure s alpha)) =
      ∫ e : ℝ, Real.log |(x + 1) - e|
        ∂(positiveBufferContinuousDistanceMeasure s alpha) := by
  have hshift : Measurable positiveBufferRootCoordinate := by
    unfold positiveBufferRootCoordinate
    fun_prop
  have hkernel : Measurable (fun y : ℝ ↦ Real.log |x - y|) := by
    fun_prop
  rw [positiveBufferContinuousRootMeasure,
    integral_map hshift.aemeasurable hkernel.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with e
  simp only [positiveBufferRootCoordinate]
  congr 2
  ring
def positiveBufferPotential (s alpha x : ℝ) : ℝ :=
  ∫ y : ℝ, Real.log |x - y| ∂(positiveBufferMeasure s alpha)
def positiveBufferPlatformValue (s alpha : ℝ) : ℝ :=
  (1 - alpha) * Real.log (platformCapacity (positiveBufferDistanceLeft s)) +
    alpha * Real.log (platformD0 (positiveBufferDistanceLeft s))
theorem positiveBufferPlatformValue_s_A_eq_zero
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling) :
    positiveBufferPlatformValue (s q) (A q) = 0 := by
  have hqOne : q < 1 := mem_Ioo_zero_qCeiling_imp_lt_one hq
  have hH : 0 < H q := H_pos hq.1
  have hlogq : Real.log q ≠ 0 := log_q_ne_zero hq.1 hqOne
  rw [positiveBufferPlatformValue,
    platformCapacity_positiveBufferDistanceLeft_s
      (ne_of_gt (by linarith [hq.1] : (-1 : ℝ) < q)),
    platformD0_positiveBufferDistanceLeft_s hq.1 hqOne,
    Real.log_div hH.ne' hq.1.ne', A]
  field_simp [hlogq]
  ring
theorem positiveBufferPotential_eq_platformValue
    {s alpha x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s)
    (hx : x ∈ Icc (positiveBufferDistanceLeft s - 1) 1) :
    positiveBufferPotential s alpha x =
      (1 - alpha) *
          Real.log (platformCapacity (positiveBufferDistanceLeft s)) +
        alpha * Real.log (platformD0 (positiveBufferDistanceLeft s)) := by
  let kernel : ℝ → ℝ := fun y ↦ Real.log |x - y|
  have halpha1 : alpha < 1 := halphas.trans_lt hs1
  have hcontinuous : Integrable kernel
      (positiveBufferContinuousRootMeasure s alpha) := by
    exact integrable_positiveBufferContinuousRootMeasure_log_kernel
      hs hs1 halpha halphas hx
  have hatomScaled : Integrable kernel
      (ENNReal.ofReal alpha • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by finiteness)).smul_measure (by simp)
  have hcontinuousScaled : Integrable kernel
      (ENNReal.ofReal (1 - alpha) •
        positiveBufferContinuousRootMeasure s alpha) :=
    hcontinuous.smul_measure (by simp)
  have hdistance : 0 < x + 1 := by
    have hd0 := positiveBufferDistanceLeft_pos hs
    linarith [hx.1]
  have hd : x + 1 ∈ Icc (positiveBufferDistanceLeft s) 2 := by
    constructor <;> linarith [hx.1, hx.2]
  have hplatform :=
    integral_platformConstantReferenceMeasure_log_potential
      (positiveBufferRatio_nonneg halpha halpha1)
      (positiveBufferDistanceLeft_pos hs)
      (positiveBufferDistanceLeft_lt_two hs hs1)
      (positiveBuffer_threshold_le hs.le hs1 halpha halphas)
      hd
  change positiveBufferRatio alpha * Real.log (x + 1) +
      (∫ e : ℝ, Real.log |(x + 1) - e|
        ∂(positiveBufferContinuousDistanceMeasure s alpha)) =
      Real.log (platformCapacity (positiveBufferDistanceLeft s)) +
        positiveBufferRatio alpha *
          Real.log (platformD0 (positiveBufferDistanceLeft s)) at hplatform
  rw [positiveBufferPotential, positiveBufferMeasure,
    integral_add_measure hatomScaled hcontinuousScaled,
    integral_smul_measure, integral_dirac, integral_smul_measure,
    ENNReal.toReal_ofReal halpha,
    ENNReal.toReal_ofReal (sub_nonneg.mpr halpha1.le)]
  simp only [kernel, smul_eq_mul]
  rw [show x - (-1 : ℝ) = x + 1 by ring, abs_of_pos hdistance,
    integral_positiveBufferContinuousRootMeasure_log_kernel]
  calc
    alpha * Real.log (x + 1) +
          (1 - alpha) *
            (∫ e : ℝ, Real.log |(x + 1) - e|
              ∂(positiveBufferContinuousDistanceMeasure s alpha)) =
        (1 - alpha) *
          (positiveBufferRatio alpha * Real.log (x + 1) +
            ∫ e : ℝ, Real.log |(x + 1) - e|
              ∂(positiveBufferContinuousDistanceMeasure s alpha)) := by
      have hterm :
          alpha * Real.log (x + 1) =
            ((1 - alpha) * positiveBufferRatio alpha) *
              Real.log (x + 1) := by
        rw [one_sub_mul_positiveBufferRatio halpha1]
      rw [hterm]
      ring
    _ = (1 - alpha) *
        (Real.log (platformCapacity (positiveBufferDistanceLeft s)) +
          positiveBufferRatio alpha *
            Real.log (platformD0 (positiveBufferDistanceLeft s))) := by
      rw [hplatform]
    _ = (1 - alpha) *
          Real.log (platformCapacity (positiveBufferDistanceLeft s)) +
        alpha * Real.log (platformD0 (positiveBufferDistanceLeft s)) := by
      have hterm :
          alpha * Real.log (platformD0 (positiveBufferDistanceLeft s)) =
            ((1 - alpha) * positiveBufferRatio alpha) *
              Real.log (platformD0 (positiveBufferDistanceLeft s)) := by
        rw [one_sub_mul_positiveBufferRatio halpha1]
      rw [hterm]
      ring
theorem positiveBufferPotential_eq_value
    {s alpha x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s)
    (hx : x ∈ Icc (positiveBufferDistanceLeft s - 1) 1) :
    positiveBufferPotential s alpha x =
      positiveBufferPlatformValue s alpha := by
  simpa only [positiveBufferPlatformValue] using!
    positiveBufferPotential_eq_platformValue hs hs1 halpha halphas hx
theorem positiveBufferPlatformValue_strictMono
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    StrictMono (positiveBufferPlatformValue s) := by
  have hcapPos : 0 < platformCapacity (positiveBufferDistanceLeft s) :=
    platformCapacity_pos (positiveBufferDistanceLeft_lt_two hs hs1)
  have hDPos : 0 < platformD0 (positiveBufferDistanceLeft s) := by
    rw [platformD0_positiveBufferDistanceLeft hs.le]
    positivity
  have hcapD :
      platformCapacity (positiveBufferDistanceLeft s) <
        platformD0 (positiveBufferDistanceLeft s) := by
    rw [platformCapacity_positiveBufferDistanceLeft,
      platformD0_positiveBufferDistanceLeft hs.le]
    nlinarith [sq_pos_of_pos hs]
  have hlog :
      Real.log (platformCapacity (positiveBufferDistanceLeft s)) <
        Real.log (platformD0 (positiveBufferDistanceLeft s)) :=
    Real.strictMonoOn_log hcapPos hDPos hcapD
  intro alpha beta halphaBeta
  have hslope : 0 <
      Real.log (platformD0 (positiveBufferDistanceLeft s)) -
        Real.log (platformCapacity (positiveBufferDistanceLeft s)) :=
    sub_pos.mpr hlog
  calc
    positiveBufferPlatformValue s alpha =
        Real.log (platformCapacity (positiveBufferDistanceLeft s)) +
          alpha *
            (Real.log (platformD0 (positiveBufferDistanceLeft s)) -
              Real.log (platformCapacity (positiveBufferDistanceLeft s))) := by
      unfold positiveBufferPlatformValue
      ring
    _ < Real.log (platformCapacity (positiveBufferDistanceLeft s)) +
          beta *
            (Real.log (platformD0 (positiveBufferDistanceLeft s)) -
              Real.log (platformCapacity (positiveBufferDistanceLeft s))) :=
      by
        simpa only [add_comm] using!
          show _ from add_lt_add_left (mul_lt_mul_of_pos_right halphaBeta hslope)
            (Real.log (platformCapacity (positiveBufferDistanceLeft s)))
    _ = positiveBufferPlatformValue s beta := by
      unfold positiveBufferPlatformValue
      ring
theorem positiveBufferPotential_pos_of_reference_zero
    {s alphaZero alpha x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s)
    (hzero : positiveBufferPlatformValue s alphaZero = 0)
    (halphaGreater : alphaZero < alpha)
    (hx : x ∈ Icc (positiveBufferDistanceLeft s - 1) 1) :
    0 < positiveBufferPotential s alpha x := by
  rw [positiveBufferPotential_eq_value hs hs1 halpha halphas hx]
  have hlt := positiveBufferPlatformValue_strictMono hs hs1 halphaGreater
  simpa only [hzero] using! hlt
theorem positiveBufferPotential_s_pos_of_A_lt
    {q alpha x : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (halpha : 0 ≤ alpha) (hAalpha : A q < alpha)
    (halphas : alpha ≤ s q)
    (hx : x ∈ Icc (positiveBufferDistanceLeft (s q) - 1) 1) :
    0 < positiveBufferPotential (s q) alpha x := by
  have hs := s_mem_Ioo_of_mem_Ioo hq
  exact positiveBufferPotential_pos_of_reference_zero
    hs.1 hs.2 halpha halphas
    (positiveBufferPlatformValue_s_A_eq_zero hq) hAalpha hx
theorem positiveBufferMeasure_apply_univ
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    positiveBufferMeasure s alpha Set.univ = 1 := by
  letI : IsProbabilityMeasure (positiveBufferContinuousRootMeasure s alpha) :=
    isProbabilityMeasure_positiveBufferContinuousRootMeasure hs hs1 halpha halphas
  rw [positiveBufferMeasure, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply]
  simp only [measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add halpha (sub_nonneg.mpr (halphas.trans_lt hs1).le)]
  norm_num
theorem isProbabilityMeasure_positiveBufferMeasure
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    IsProbabilityMeasure (positiveBufferMeasure s alpha) :=
  ⟨positiveBufferMeasure_apply_univ hs hs1 halpha halphas⟩
def positiveBufferProbability
    (s alpha : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) : ProbabilityMeasure ℝ :=
  ⟨positiveBufferMeasure s alpha,
    isProbabilityMeasure_positiveBufferMeasure hs hs1 halpha halphas⟩
theorem positiveBufferMeasure_compl_rootInterval
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    positiveBufferMeasure s alpha (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  have hcontinuous :
      positiveBufferContinuousRootMeasure s alpha (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    apply le_antisymm
    · calc
        positiveBufferContinuousRootMeasure s alpha (Icc (-1 : ℝ) 1)ᶜ ≤
            positiveBufferContinuousRootMeasure s alpha
              (Icc (positiveBufferDistanceLeft s - 1) 1)ᶜ := by
          apply measure_mono
          intro x hx hxsupport
          apply hx
          constructor
          · have hd0 : 0 ≤ positiveBufferDistanceLeft s :=
              (positiveBufferDistanceLeft_pos hs).le
            linarith [hxsupport.1]
          · exact hxsupport.2
        _ = 0 := positiveBufferContinuousRootMeasure_compl_support hs hs1
    · exact bot_le
  rw [positiveBufferMeasure, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, hcontinuous]
  have hminus : (-1 : ℝ) ∉ (Icc (-1 : ℝ) 1)ᶜ := by simp
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp [hminus]
theorem positiveBufferProbability_supported
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    IsRootIntervalSupported
      (positiveBufferProbability s alpha hs hs1 halpha halphas) := by
  apply (prob_compl_eq_zero_iff measurableSet_Icc).1
  exact positiveBufferMeasure_compl_rootInterval hs hs1
end
end Erdos1038
end
section
open scoped ENNReal Real BigOperators Polynomial
open Filter MeasureTheory Set Polynomial Topology
namespace Erdos1038
noncomputable section
def logarithmicPotentialPointwise (P : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  ∫ t, logKernel t x ∂(P : Measure ℝ)
theorem integrable_logKernel_prod_supported
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P)
    {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun z : ℝ × ℝ ↦ logKernel z.1 z.2)
      ((P : Measure ℝ).prod (volume.restrict (Icc a b))) := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ logKernel z.1 z.2)
      ((P : Measure ℝ).prod (volume.restrict (Icc a b))) := by
    apply Measurable.aestronglyMeasurable
    unfold logKernel
    fun_prop
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards with t
    exact integrableOn_logKernel_Icc hab
  · have hnorm (t : ℝ) :
        (∫ x, ‖logKernel t x‖ ∂volume.restrict (Icc a b)) =
          ‖logKernelLp a b t hab‖ := by
      symm
      exact L1.norm_of_fun_eq_integral_norm (integrableOn_logKernel_Icc hab)
    simp_rw [hnorm]
    have hstrong : AEStronglyMeasurable
        (fun t : ℝ ↦ ‖logKernelLp a b t hab‖) (P : Measure ℝ) :=
      (continuous_logKernelLp hab).norm.measurable.aestronglyMeasurable
    refine Integrable.mono' (integrable_const
      ‖logKernelRootIntervalBCF a b hab‖) hstrong ?_
    have hsupp : ∀ᵐ t ∂(P : Measure ℝ), t ∈ RootInterval :=
      (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hP
    filter_upwards [hsupp] with t ht
    simpa only [norm_norm] using!
      (logKernelRootIntervalBCF a b hab).norm_coe_le_norm ⟨t, ht⟩
theorem integrable_logKernelLp_supported
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P)
    {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun t ↦ logKernelLp a b t hab) (P : Measure ℝ) := by
  have hstrong : AEStronglyMeasurable
      (fun t : ℝ ↦ logKernelLp a b t hab) (P : Measure ℝ) :=
    (continuous_logKernelLp hab).aestronglyMeasurable
  refine Integrable.mono' (integrable_const
    ‖logKernelRootIntervalBCF a b hab‖) hstrong ?_
  have hsupp : ∀ᵐ t ∂(P : Measure ℝ), t ∈ RootInterval :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hP
  filter_upwards [hsupp] with t ht
  exact (logKernelRootIntervalBCF a b hab).norm_coe_le_norm ⟨t, ht⟩
theorem logarithmicPotentialLp_ae_eq_pointwise
    (P : ProbabilityMeasure ℝ) (hP : IsRootIntervalSupported P)
    {a b : ℝ} (hab : a ≤ b) :
    logarithmicPotentialLp a b hab P hP =ᵐ[volume.restrict (Icc a b)]
      logarithmicPotentialPointwise P := by
  let mu : Measure ℝ := volume.restrict (Icc a b)
  let v : ℝ → ℝ := fun x ↦ logarithmicPotentialLp a b hab P hP x
  let w : ℝ → ℝ := logarithmicPotentialPointwise P
  have hprod := integrable_logKernel_prod_supported P hP hab
  have hv : Integrable v mu := L1.integrable_coeFn _
  have hw : Integrable w mu := by
    simpa only [w, logarithmicPotentialPointwise, logKernel, mu] using!
      hprod.integral_prod_right
  apply Integrable.ae_eq_of_forall_setIntegral_eq v w hv hw
  intro S hS hSfinite
  let T : Lp ℝ 1 mu →L[ℝ] ℝ := ContinuousLinearMap.mk
    { toFun := fun u ↦ ∫ x in S, u x ∂mu
      map_add' := fun u z ↦ by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add u z))]
        change (∫ x in S, (u x + z x) ∂mu) =
          (∫ x in S, u x ∂mu) + ∫ x in S, z x ∂mu
        rw [integral_add (L1.integrable_coeFn u).integrableOn
          (L1.integrable_coeFn z).integrableOn]
      map_smul' := fun c u ↦ by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c u))]
        change (∫ x in S, c * u x ∂mu) = c * ∫ x in S, u x ∂mu
        rw [integral_const_mul] }
    (continuous_setIntegral S)
  have hK := integrable_logKernelLp_supported P hP hab
  change T (logarithmicPotentialLp a b hab P hP) =
    ∫ x in S, w x ∂mu
  rw [logarithmicPotentialLp_eq_integral]
  rw [← T.integral_comp_comm hK]
  change (∫ t, ∫ x in S, logKernelLp a b t hab x ∂mu ∂(P : Measure ℝ)) =
    ∫ x in S, w x ∂mu
  have hinner (t : ℝ) :
      (∫ x in S, logKernelLp a b t hab x ∂mu) =
        ∫ x in S, logKernel t x ∂mu := by
    exact integral_congr_ae (ae_restrict_of_ae (logKernelLp_coeFn hab))
  simp_rw [hinner]
  have hprodS : Integrable (fun z : ℝ × ℝ ↦ logKernel z.1 z.2)
      ((P : Measure ℝ).prod (mu.restrict S)) := by
    have h : IntegrableOn (fun z : ℝ × ℝ ↦ logKernel z.1 z.2)
        (univ ×ˢ S) ((P : Measure ℝ).prod mu) := hprod.integrableOn
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h
  simpa only [w, logarithmicPotentialPointwise] using!
    (integral_integral_swap hprodS)
theorem logarithmicPotentialLp_positiveBuffer_ae
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s)
    {a b : ℝ} (hab : a ≤ b) :
    logarithmicPotentialLp a b hab
        (positiveBufferProbability s alpha hs hs1 halpha halphas)
        (positiveBufferProbability_supported hs hs1 halpha halphas)
      =ᵐ[volume.restrict (Icc a b)] positiveBufferPotential s alpha := by
  have h := logarithmicPotentialLp_ae_eq_pointwise
    (positiveBufferProbability s alpha hs hs1 halpha halphas)
    (positiveBufferProbability_supported hs hs1 halpha halphas) hab
  simpa only [logarithmicPotentialPointwise, logKernel,
    positiveBufferProbability, positiveBufferPotential] using! h
theorem logarithmicPotentialLp_positiveBuffer_ae_eq_platformValue_on_support
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    logarithmicPotentialLp (positiveBufferDistanceLeft s - 1) 1 (by
        have := positiveBufferDistanceLeft_lt_two hs hs1
        linarith)
        (positiveBufferProbability s alpha hs hs1 halpha halphas)
        (positiveBufferProbability_supported hs hs1 halpha halphas)
      =ᵐ[volume.restrict (Icc (positiveBufferDistanceLeft s - 1) 1)]
        fun _ ↦ (1 - alpha) *
            Real.log (platformCapacity (positiveBufferDistanceLeft s)) +
          alpha * Real.log (platformD0 (positiveBufferDistanceLeft s)) := by
  have hae := logarithmicPotentialLp_positiveBuffer_ae
    hs hs1 halpha halphas (a := positiveBufferDistanceLeft s - 1) (b := 1) (by
      have := positiveBufferDistanceLeft_lt_two hs hs1
      linarith)
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with x hx hmem
  rw [hx, positiveBufferPotential_eq_platformValue hs hs1 halpha halphas hmem]
theorem volume_setOn_Icc_congr_of_ae_eq
    {a b : ℝ} {u v : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Icc a b)] v) (R : ℝ → Prop) :
    volume {x | x ∈ Icc a b ∧ R (u x)} =
      volume {x | x ∈ Icc a b ∧ R (v x)} := by
  apply measure_congr
  have huv' := (ae_restrict_iff' measurableSet_Icc).mp huv
  filter_upwards [huv'] with x hx
  change (x ∈ Icc a b ∧ R (u x)) ↔ (x ∈ Icc a b ∧ R (v x))
  by_cases hmem : x ∈ Icc a b
  · simp only [hmem, true_and]
    rw [hx hmem]
  · simp only [hmem, false_and]
theorem volume_logarithmicPotentialLp_positiveBuffer_zeroSet_eq
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        logarithmicPotentialLp (-2) 2 (by norm_num)
          (positiveBufferProbability s alpha hs hs1 halpha halphas)
          (positiveBufferProbability_supported hs hs1 halpha halphas) x = 0} =
      volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        positiveBufferPotential s alpha x = 0} := by
  exact volume_setOn_Icc_congr_of_ae_eq
    (logarithmicPotentialLp_positiveBuffer_ae hs hs1 halpha halphas
      (a := -2) (b := 2) (by norm_num)) (· = 0)
theorem volume_logarithmicPotentialLp_positiveBuffer_negativeSet_eq
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        logarithmicPotentialLp (-2) 2 (by norm_num)
          (positiveBufferProbability s alpha hs hs1 halpha halphas)
          (positiveBufferProbability_supported hs hs1 halpha halphas) x < 0} =
      volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        positiveBufferPotential s alpha x < 0} := by
  exact volume_setOn_Icc_congr_of_ae_eq
    (logarithmicPotentialLp_positiveBuffer_ae hs hs1 halpha halphas
      (a := -2) (b := 2) (by norm_num)) (· < 0)
theorem exists_admissiblePolynomials_sublevelVolume_tendsto_positiveBuffer
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s)
    (hzero : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      positiveBufferPotential s alpha x = 0} = 0) :
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop
        (𝓝 (volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
          positiveBufferPotential s alpha x < 0})) := by
  have hzeroLp : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      logarithmicPotentialLp (-2) 2 (by norm_num)
        (positiveBufferProbability s alpha hs hs1 halpha halphas)
        (positiveBufferProbability_supported hs hs1 halpha halphas) x = 0} = 0 := by
    rw [volume_logarithmicPotentialLp_positiveBuffer_zeroSet_eq
      hs hs1 halpha halphas, hzero]
  have h := exists_admissiblePolynomials_sublevelVolume_tendsto
    (positiveBufferProbability s alpha hs hs1 halpha halphas)
    (positiveBufferProbability_supported hs hs1 halpha halphas) hzeroLp
  simpa only [volume_logarithmicPotentialLp_positiveBuffer_negativeSet_eq
    hs hs1 halpha halphas] using! h
theorem exists_admissiblePolynomials_sublevelVolume_tendsto_positiveBuffer_of_eq
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s)
    (hzero : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      positiveBufferPotential s alpha x = 0} = 0)
    {V : ℝ≥0∞}
    (hvolume : volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      positiveBufferPotential s alpha x < 0} = V) :
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop (𝓝 V) := by
  simpa only [hvolume] using!
    exists_admissiblePolynomials_sublevelVolume_tendsto_positiveBuffer
      hs hs1 halpha halphas hzero
end
end Erdos1038
end
section
open scoped ENNReal
open Filter MeasureTheory Set Topology
namespace Erdos1038
noncomputable section
theorem exists_subseq_diagonal_tendsto
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {u : ℕ → ℕ → X} {v : ℕ → X} {V : X}
    (hu : ∀ n, Tendsto (u n) atTop (𝓝 (v n)))
    (hv : Tendsto v atTop (𝓝 V)) :
    ∃ k m : ℕ → ℕ, Tendsto (fun n ↦ u (k n) (m n)) atTop (𝓝 V) := by
  obtain ⟨idx, hidx, hB⟩ := (nhds_basis_opens V).exists_antitone_subbasis
  let B : ℕ → Set X := fun n ↦ idx n
  have hexv : ∀ n, ∃ k, v k ∈ B n := by
    intro n
    have hmem : B n ∈ 𝓝 V := hB.mem n
    exact (hv.eventually hmem).exists
  choose k hk using hexv
  have hexu : ∀ n, ∃ m, u (k n) m ∈ B n := by
    intro n
    have hopen : IsOpen (B n) := (hidx n).2
    have hnhds : B n ∈ 𝓝 (v (k n)) := hopen.mem_nhds (hk n)
    exact ((hu (k n)).eventually hnhds).exists
  choose m hm using hexu
  refine ⟨k, m, (atTop_basis.tendsto_iff hB.toHasBasis).2 ?_⟩
  intro j hj
  refine ⟨j, trivial, ?_⟩
  intro n hn
  exact hB.antitone hn (hm n)
theorem exists_admissiblePolynomials_tendsto_of_recoverableVolumes
    {V : ℕ → ℝ≥0∞} {target : ℝ≥0∞}
    (hrecover : ∀ n, ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun j ↦ sublevelVolume (f j).1) atTop (𝓝 (V n)))
    (hV : Tendsto V atTop (𝓝 target)) :
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop (𝓝 target) := by
  choose f hf using hrecover
  obtain ⟨k, m, hdiag⟩ := exists_subseq_diagonal_tendsto
    (u := fun n j ↦ sublevelVolume (f n j).1) hf hV
  let g : ℕ → AdmissiblePolynomial := fun n ↦ f (k n) (m n)
  exact ⟨g, hdiag⟩
theorem exists_admissiblePolynomials_tendsto_of_positiveBuffers
    (s alpha : ℕ → ℝ)
    (hs : ∀ n, 0 < s n) (hs1 : ∀ n, s n < 1)
    (halpha : ∀ n, 0 ≤ alpha n) (halphas : ∀ n, alpha n ≤ s n)
    (hzero : ∀ n, volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      positiveBufferPotential (s n) (alpha n) x = 0} = 0)
    {target : ℝ≥0∞}
    (hvolume : Tendsto (fun n ↦ volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      positiveBufferPotential (s n) (alpha n) x < 0})
      atTop (𝓝 target)) :
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop (𝓝 target) := by
  apply exists_admissiblePolynomials_tendsto_of_recoverableVolumes
    (V := fun n ↦ volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      positiveBufferPotential (s n) (alpha n) x < 0})
  · intro n
    exact exists_admissiblePolynomials_sublevelVolume_tendsto_positiveBuffer
      (hs n) (hs1 n) (halpha n) (halphas n) (hzero n)
  · exact hvolume
end
end Erdos1038
end
section
open scoped ENNReal
open Filter MeasureTheory Set Topology
namespace Erdos1038
noncomputable section
def positiveBufferAlpha (q : ℝ) (n : ℕ) : ℝ :=
  A q + (s q - A q) / (n + 2)
theorem positiveBufferAlpha_nonneg
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) (n : ℕ) :
    0 ≤ positiveBufferAlpha q n := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hA : 0 < A q := A_pos_of_mem_Ioo hqdom
  have hAs : A q < s q := A_lt_s_of_pos_lt_qSoft hq hqs
  unfold positiveBufferAlpha
  have hquot : 0 ≤ (s q - A q) / ((n : ℝ) + 2) := by
    exact div_nonneg (sub_nonneg.mpr hAs.le) (by positivity)
  linarith
theorem A_lt_positiveBufferAlpha
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) (n : ℕ) :
    A q < positiveBufferAlpha q n := by
  have hAs : A q < s q := A_lt_s_of_pos_lt_qSoft hq hqs
  unfold positiveBufferAlpha
  have hden : 0 < (n : ℝ) + 2 := by positivity
  have hquot : 0 < (s q - A q) / ((n : ℝ) + 2) :=
    div_pos (sub_pos.mpr hAs) hden
  linarith
theorem positiveBufferAlpha_le_s
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) (n : ℕ) :
    positiveBufferAlpha q n ≤ s q := by
  have hAs : A q < s q := A_lt_s_of_pos_lt_qSoft hq hqs
  have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hdiff : 0 ≤ s q - A q := (sub_pos.mpr hAs).le
  have hquot : (s q - A q) / ((n : ℝ) + 2) ≤ s q - A q := by
    exact div_le_self hdiff hden
  unfold positiveBufferAlpha
  linarith
theorem tendsto_positiveBufferAlpha
    {q : ℝ} : Tendsto (positiveBufferAlpha q) atTop (𝓝 (A q)) := by
  have htwo : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2)) atTop (𝓝 0) := by
    have hshift :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
        (tendsto_add_atTop_nat 2)
    simpa [Function.comp_def, Nat.cast_add] using! hshift
  have hscaled : Tendsto
      (fun n : ℕ ↦ (s q - A q) * ((1 : ℝ) / (n + 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using! tendsto_const_nhds.mul htwo
  have hconst : Tendsto (fun _n : ℕ ↦ A q) atTop (𝓝 (A q)) :=
    tendsto_const_nhds
  have hadd := hconst.add hscaled
  have hfun : positiveBufferAlpha q =
      fun n : ℕ ↦ A q + (s q - A q) * ((n : ℝ) + 2)⁻¹ := by
    funext n
    simp only [positiveBufferAlpha, div_eq_mul_inv]
  rw [hfun]
  simpa only [one_div, add_zero] using! hadd
def PositiveBufferRecoveryAt (q : ℝ) : Prop :=
  (∀ n : ℕ, volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
      positiveBufferPotential (s q) (positiveBufferAlpha q n) x = 0} = 0) ∧
    Tendsto
      (fun n ↦ volume {x | x ∈ Icc (-2 : ℝ) 2 ∧
        positiveBufferPotential (s q) (positiveBufferAlpha q n) x < 0})
      atTop (𝓝 (ENNReal.ofReal (Lambda q)))
theorem exists_recoveryPolynomials_of_positiveBufferRecoveryAt
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft)
    (hcertificate : PositiveBufferRecoveryAt q) :
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop
        (𝓝 (ENNReal.ofReal (Lambda q))) := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hs := s_mem_Ioo_of_mem_Ioo hqdom
  exact exists_admissiblePolynomials_tendsto_of_positiveBuffers
    (fun _n ↦ s q) (positiveBufferAlpha q)
    (fun _n ↦ hs.1) (fun _n ↦ hs.2)
    (positiveBufferAlpha_nonneg hq hqs)
    (positiveBufferAlpha_le_s hq hqs)
    hcertificate.1 hcertificate.2
def PositiveBufferRecoveryCertificate : Prop :=
  0 < qStar ∧ qStar < qSoft ∧ PositiveBufferRecoveryAt qStar
theorem mainTheorem_recovery_clause_of_positiveBufferRecoveryCertificate
    (hcertificate : PositiveBufferRecoveryCertificate) :
    ∃ f : ℕ → AdmissiblePolynomial,
      Tendsto (fun n ↦ sublevelVolume (f n).1) atTop
        (𝓝 (ENNReal.ofReal L)) := by
  obtain ⟨hq, hqs, hrecovery⟩ := hcertificate
  simpa only [L] using!
    exists_recoveryPolynomials_of_positiveBufferRecoveryAt hq hqs hrecovery
end
end Erdos1038
end
section
open scoped ENNReal Real
open MeasureTheory Set
namespace Erdos1038
noncomputable section
theorem integrable_positiveBufferContinuousRootMeasure_log_kernel_global
    {s alpha x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    Integrable (fun y : ℝ ↦ Real.log |x - y|)
      (positiveBufferContinuousRootMeasure s alpha) := by
  let G : ℝ → ℝ := fun y ↦ Real.log |x - y|
  have hG : Measurable G := by
    dsimp only [G]
    fun_prop
  have hshift : Measurable positiveBufferRootCoordinate := by
    unfold positiveBufferRootCoordinate
    fun_prop
  rw [positiveBufferContinuousRootMeasure]
  rw [integrable_map_measure hG.aestronglyMeasurable hshift.aemeasurable]
  have hbase := integrable_platformConstantReferenceMeasure_log_kernel
    (positiveBufferRatio_nonneg halpha (halphas.trans_lt hs1))
    (positiveBufferDistanceLeft_pos hs)
    (positiveBufferDistanceLeft_lt_two hs hs1)
    (positiveBuffer_threshold_le hs.le hs1 halpha halphas)
    (d := x + 1)
  apply hbase.congr
  filter_upwards with e
  simp only [Function.comp_apply, G, positiveBufferRootCoordinate]
  congr 2
  ring
theorem positiveBufferPotential_eq_atom_add_continuous
    {s alpha x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    positiveBufferPotential s alpha x =
      alpha * Real.log |x + 1| +
        (1 - alpha) *
          (∫ e : ℝ, Real.log |(x + 1) - e|
            ∂(positiveBufferContinuousDistanceMeasure s alpha)) := by
  let kernel : ℝ → ℝ := fun y ↦ Real.log |x - y|
  have halpha1 : alpha < 1 := halphas.trans_lt hs1
  have hcontinuous : Integrable kernel
      (positiveBufferContinuousRootMeasure s alpha) :=
    integrable_positiveBufferContinuousRootMeasure_log_kernel_global
      hs hs1 halpha halphas
  have hatomScaled : Integrable kernel
      (ENNReal.ofReal alpha • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by finiteness)).smul_measure (by simp)
  have hcontinuousScaled : Integrable kernel
      (ENNReal.ofReal (1 - alpha) •
        positiveBufferContinuousRootMeasure s alpha) :=
    hcontinuous.smul_measure (by simp)
  rw [positiveBufferPotential, positiveBufferMeasure,
    integral_add_measure hatomScaled hcontinuousScaled,
    integral_smul_measure, integral_dirac, integral_smul_measure,
    ENNReal.toReal_ofReal halpha,
    ENNReal.toReal_ofReal (sub_nonneg.mpr halpha1.le)]
  simp only [kernel, smul_eq_mul]
  rw [show x - (-1 : ℝ) = x + 1 by ring,
    integral_positiveBufferContinuousRootMeasure_log_kernel]
theorem positiveBufferPotential_eq_atom_add_root
    {s alpha x : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    positiveBufferPotential s alpha x =
      alpha * Real.log |x + 1| +
        (1 - alpha) *
          (∫ y : ℝ, Real.log |x - y|
            ∂(positiveBufferContinuousRootMeasure s alpha)) := by
  let kernel : ℝ → ℝ := fun y ↦ Real.log |x - y|
  have halpha1 : alpha < 1 := halphas.trans_lt hs1
  have hcontinuous : Integrable kernel
      (positiveBufferContinuousRootMeasure s alpha) :=
    integrable_positiveBufferContinuousRootMeasure_log_kernel_global
      hs hs1 halpha halphas
  have hatomScaled : Integrable kernel
      (ENNReal.ofReal alpha • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by finiteness)).smul_measure (by simp)
  have hcontinuousScaled : Integrable kernel
      (ENNReal.ofReal (1 - alpha) •
        positiveBufferContinuousRootMeasure s alpha) :=
    hcontinuous.smul_measure (by simp)
  rw [positiveBufferPotential, positiveBufferMeasure,
    integral_add_measure hatomScaled hcontinuousScaled,
    integral_smul_measure, integral_dirac, integral_smul_measure,
    ENNReal.toReal_ofReal halpha,
    ENNReal.toReal_ofReal (sub_nonneg.mpr halpha1.le)]
  simp only [kernel, smul_eq_mul]
  rw [show x - (-1 : ℝ) = x + 1 by ring]
theorem concaveOn_integral_log_abs_sub_of_ae_ge
    (mu : Measure ℝ) {c : ℝ}
    (hsupport : ∀ᵐ y ∂mu, c ≤ y)
    (hintegrable : ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ Real.log |x - y|) mu) :
    ConcaveOn ℝ (Iio c)
      (fun x : ℝ ↦ ∫ y : ℝ, Real.log |x - y| ∂mu) := by
  refine ⟨convex_Iio c, ?_⟩
  intro x hx z hz a b ha hb hab
  have hcombo : Integrable
      (fun y : ℝ ↦ Real.log |(a • x + b • z) - y|) mu :=
    hintegrable _
  have hxint := hintegrable x
  have hzint := hintegrable z
  simp only [smul_eq_mul]
  calc
    a * (∫ y : ℝ, Real.log |x - y| ∂mu) +
          b * (∫ y : ℝ, Real.log |z - y| ∂mu) =
        ∫ y : ℝ,
          (a * Real.log |x - y| + b * Real.log |z - y|) ∂mu := by
      rw [integral_add (hxint.const_mul a) (hzint.const_mul b),
        integral_const_mul, integral_const_mul]
    _ ≤ ∫ y : ℝ, Real.log |(a * x + b * z) - y| ∂mu := by
      apply integral_mono_ae ((hxint.const_mul a).add (hzint.const_mul b))
        hcombo
      filter_upwards [hsupport] with y hy
      have hxy : 0 < y - x := sub_pos.mpr (hx.trans_le hy)
      have hzy : 0 < y - z := sub_pos.mpr (hz.trans_le hy)
      have hleft := strictConcaveOn_log_Ioi.concaveOn.2
        hxy hzy ha hb hab
      have hdist :
          y - (a * x + b * z) = a * (y - x) + b * (y - z) := by
        calc
          y - (a * x + b * z) = (a + b) * y - (a * x + b * z) := by
            rw [hab]
            ring
          _ = a * (y - x) + b * (y - z) := by ring
      have hcomboMem : a * x + b * z ∈ Iio c := by
        simpa only [smul_eq_mul] using! (convex_Iio c) hx hz ha hb hab
      have hcomboLt : a * x + b * z < y := hcomboMem.trans_le hy
      change a * Real.log |x - y| + b * Real.log |z - y| ≤
        Real.log |(a * x + b * z) - y|
      rw [abs_of_neg (sub_neg.mpr (hx.trans_le hy)),
        abs_of_neg (sub_neg.mpr (hz.trans_le hy)),
        abs_of_neg (sub_neg.mpr hcomboLt)]
      simp only [neg_sub]
      simpa only [smul_eq_mul, hdist] using! hleft
theorem concaveOn_integral_log_abs_sub_of_ae_le
    (mu : Measure ℝ) {c : ℝ}
    (hsupport : ∀ᵐ y ∂mu, y ≤ c)
    (hintegrable : ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ Real.log |x - y|) mu) :
    ConcaveOn ℝ (Ioi c)
      (fun x : ℝ ↦ ∫ y : ℝ, Real.log |x - y| ∂mu) := by
  refine ⟨convex_Ioi c, ?_⟩
  intro x hx z hz a b ha hb hab
  have hcombo : Integrable
      (fun y : ℝ ↦ Real.log |(a • x + b • z) - y|) mu :=
    hintegrable _
  have hxint := hintegrable x
  have hzint := hintegrable z
  simp only [smul_eq_mul]
  calc
    a * (∫ y : ℝ, Real.log |x - y| ∂mu) +
          b * (∫ y : ℝ, Real.log |z - y| ∂mu) =
        ∫ y : ℝ,
          (a * Real.log |x - y| + b * Real.log |z - y|) ∂mu := by
      rw [integral_add (hxint.const_mul a) (hzint.const_mul b),
        integral_const_mul, integral_const_mul]
    _ ≤ ∫ y : ℝ, Real.log |(a * x + b * z) - y| ∂mu := by
      apply integral_mono_ae ((hxint.const_mul a).add (hzint.const_mul b))
        hcombo
      filter_upwards [hsupport] with y hy
      have hxy : 0 < x - y := sub_pos.mpr (hy.trans_lt hx)
      have hzy : 0 < z - y := sub_pos.mpr (hy.trans_lt hz)
      have hleft := strictConcaveOn_log_Ioi.concaveOn.2
        hxy hzy ha hb hab
      have hdist :
          (a * x + b * z) - y = a * (x - y) + b * (z - y) := by
        calc
          (a * x + b * z) - y =
              (a * x + b * z) - (a + b) * y := by
            rw [hab]
            ring
          _ = a * (x - y) + b * (z - y) := by ring
      have hcomboMem : a * x + b * z ∈ Ioi c := by
        simpa only [smul_eq_mul] using! (convex_Ioi c) hx hz ha hb hab
      have hcomboGt : y < a * x + b * z := hy.trans_lt hcomboMem
      change a * Real.log |x - y| + b * Real.log |z - y| ≤
        Real.log |(a * x + b * z) - y|
      rw [abs_of_pos hxy, abs_of_pos hzy, abs_of_pos (sub_pos.mpr hcomboGt)]
      simpa only [smul_eq_mul, hdist] using! hleft
theorem strictConcaveOn_log_abs_sub_left (c : ℝ) :
    StrictConcaveOn ℝ (Iio c) (fun x : ℝ ↦ Real.log |x - c|) := by
  refine ⟨convex_Iio c, ?_⟩
  intro x hx z hz hxz a b ha hb hab
  have hxc : 0 < c - x := sub_pos.mpr hx
  have hzc : 0 < c - z := sub_pos.mpr hz
  have hdistNe : c - x ≠ c - z := by
    intro h
    apply hxz
    linarith
  have hlog := strictConcaveOn_log_Ioi.2
    hxc hzc hdistNe ha hb hab
  have hcombo : a * x + b * z < c := by
    simpa only [smul_eq_mul] using! (convex_Iio c) hx hz ha.le hb.le hab
  have hdist :
      c - (a * x + b * z) = a * (c - x) + b * (c - z) := by
    calc
      c - (a * x + b * z) = (a + b) * c - (a * x + b * z) := by
        rw [hab]
        ring
      _ = a * (c - x) + b * (c - z) := by ring
  simp only [smul_eq_mul]
  rw [abs_of_neg (sub_neg.mpr hx), abs_of_neg (sub_neg.mpr hz),
    abs_of_neg (sub_neg.mpr hcombo)]
  simp only [neg_sub]
  simpa only [smul_eq_mul, hdist] using! hlog
theorem strictConcaveOn_log_abs_sub_right (c : ℝ) :
    StrictConcaveOn ℝ (Ioi c) (fun x : ℝ ↦ Real.log |x - c|) := by
  refine ⟨convex_Ioi c, ?_⟩
  intro x hx z hz hxz a b ha hb hab
  have hxc : 0 < x - c := sub_pos.mpr hx
  have hzc : 0 < z - c := sub_pos.mpr hz
  have hdistNe : x - c ≠ z - c := by
    intro h
    apply hxz
    linarith
  have hlog := strictConcaveOn_log_Ioi.2
    hxc hzc hdistNe ha hb hab
  have hcombo : c < a * x + b * z := by
    simpa only [smul_eq_mul] using! (convex_Ioi c) hx hz ha.le hb.le hab
  have hdist :
      (a * x + b * z) - c = a * (x - c) + b * (z - c) := by
    calc
      (a * x + b * z) - c =
          (a * x + b * z) - (a + b) * c := by
        rw [hab]
        ring
      _ = a * (x - c) + b * (z - c) := by ring
  simp only [smul_eq_mul]
  rw [abs_of_pos hxc, abs_of_pos hzc, abs_of_pos (sub_pos.mpr hcombo)]
  simpa only [smul_eq_mul, hdist] using! hlog
theorem strictConcaveOn_const_mul_of_pos
    {D : Set ℝ} {f : ℝ → ℝ} {r : ℝ}
    (hf : StrictConcaveOn ℝ D f) (hr : 0 < r) :
    StrictConcaveOn ℝ D (fun x ↦ r * f x) := by
  refine ⟨hf.1, ?_⟩
  intro x hx z hz hxz a b ha hb hab
  have h := hf.2 hx hz hxz ha hb hab
  have hmul := mul_lt_mul_of_pos_left h hr
  simp only [smul_eq_mul] at hmul ⊢
  calc
    a * (r * f x) + b * (r * f z) =
        r * (a * f x + b * f z) := by ring
    _ < r * f (a * x + b * z) := hmul
theorem positiveBufferContinuousPotential_concaveOn_left
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    ConcaveOn ℝ (Iio (positiveBufferDistanceLeft s - 1))
      (fun x : ℝ ↦ ∫ y : ℝ, Real.log |x - y|
        ∂(positiveBufferContinuousRootMeasure s alpha)) := by
  have hsuppMem : ∀ᵐ y ∂(positiveBufferContinuousRootMeasure s alpha),
      y ∈ Icc (positiveBufferDistanceLeft s - 1) 1 :=
    mem_ae_iff.mpr
      (positiveBufferContinuousRootMeasure_compl_support hs hs1)
  apply concaveOn_integral_log_abs_sub_of_ae_ge
  · filter_upwards [hsuppMem] with y hy
    exact hy.1
  · intro x
    exact integrable_positiveBufferContinuousRootMeasure_log_kernel_global
      hs hs1 halpha halphas
theorem positiveBufferContinuousPotential_concaveOn_right
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    ConcaveOn ℝ (Ioi 1)
      (fun x : ℝ ↦ ∫ y : ℝ, Real.log |x - y|
        ∂(positiveBufferContinuousRootMeasure s alpha)) := by
  have hsuppMem : ∀ᵐ y ∂(positiveBufferContinuousRootMeasure s alpha),
      y ∈ Icc (positiveBufferDistanceLeft s - 1) 1 :=
    mem_ae_iff.mpr
      (positiveBufferContinuousRootMeasure_compl_support hs hs1)
  apply concaveOn_integral_log_abs_sub_of_ae_le
  · filter_upwards [hsuppMem] with y hy
    exact hy.2
  · intro x
    exact integrable_positiveBufferContinuousRootMeasure_log_kernel_global
      hs hs1 halpha halphas
theorem positiveBufferPotential_strictConcaveOn_left
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 < alpha) (halphas : alpha ≤ s) :
    StrictConcaveOn ℝ (Iio (-1 : ℝ))
      (positiveBufferPotential s alpha) := by
  let C : ℝ → ℝ := fun x ↦
    ∫ y : ℝ, Real.log |x - y|
      ∂(positiveBufferContinuousRootMeasure s alpha)
  have hleft : (-1 : ℝ) ≤ positiveBufferDistanceLeft s - 1 := by
    linarith [positiveBufferDistanceLeft_pos hs]
  have hCwide : ConcaveOn ℝ (Iio (positiveBufferDistanceLeft s - 1)) C := by
    simpa only [C] using! positiveBufferContinuousPotential_concaveOn_left
      hs hs1 halpha.le halphas
  have hC : ConcaveOn ℝ (Iio (-1 : ℝ)) C :=
    hCwide.subset (Iio_subset_Iio hleft) (convex_Iio (-1 : ℝ))
  have hatom : StrictConcaveOn ℝ (Iio (-1 : ℝ))
      (fun x : ℝ ↦ alpha * Real.log |x + 1|) := by
    have hbase := strictConcaveOn_log_abs_sub_left (-1 : ℝ)
    have hrewrite : (fun x : ℝ ↦ Real.log |x + 1|) =
        fun x : ℝ ↦ Real.log |x - (-1 : ℝ)| := by
      funext x
      congr 2
    have hbase' : StrictConcaveOn ℝ (Iio (-1 : ℝ))
        (fun x : ℝ ↦ Real.log |x + 1|) := by
      rw [hrewrite]
      exact hbase
    exact strictConcaveOn_const_mul_of_pos hbase' halpha
  have hCscaled : ConcaveOn ℝ (Iio (-1 : ℝ))
      (fun x ↦ (1 - alpha) * C x) := by
    simpa only [smul_eq_mul] using!
      hC.smul (sub_nonneg.mpr (halphas.trans_lt hs1).le)
  have hsum := hatom.add_concaveOn hCscaled
  apply hsum.congr
  intro x hx
  simp only [Pi.add_apply]
  rw [positiveBufferPotential_eq_atom_add_root
    hs hs1 halpha.le halphas]
theorem positiveBufferPotential_strictConcaveOn_gap
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 < alpha) (halphas : alpha ≤ s) :
    StrictConcaveOn ℝ
      (Ioo (-1 : ℝ) (positiveBufferDistanceLeft s - 1))
      (positiveBufferPotential s alpha) := by
  let C : ℝ → ℝ := fun x ↦
    ∫ y : ℝ, Real.log |x - y|
      ∂(positiveBufferContinuousRootMeasure s alpha)
  let D : Set ℝ :=
    Ioo (-1 : ℝ) (positiveBufferDistanceLeft s - 1)
  have hCwide : ConcaveOn ℝ (Iio (positiveBufferDistanceLeft s - 1)) C := by
    simpa only [C] using! positiveBufferContinuousPotential_concaveOn_left
      hs hs1 halpha.le halphas
  have hC : ConcaveOn ℝ D C :=
    hCwide.subset Ioo_subset_Iio_self
      (convex_Ioo (-1 : ℝ) (positiveBufferDistanceLeft s - 1))
  have hatomBase : StrictConcaveOn ℝ D
      (fun x : ℝ ↦ Real.log |x + 1|) := by
    have hwide := strictConcaveOn_log_abs_sub_right (-1 : ℝ)
    have hrewrite : (fun x : ℝ ↦ Real.log |x + 1|) =
        fun x : ℝ ↦ Real.log |x - (-1 : ℝ)| := by
      funext x
      congr 2
    rw [hrewrite]
    exact hwide.subset Ioo_subset_Ioi_self
      (convex_Ioo (-1 : ℝ) (positiveBufferDistanceLeft s - 1))
  have hatom : StrictConcaveOn ℝ D
      (fun x : ℝ ↦ alpha * Real.log |x + 1|) :=
    strictConcaveOn_const_mul_of_pos hatomBase halpha
  have hCscaled : ConcaveOn ℝ D
      (fun x ↦ (1 - alpha) * C x) := by
    simpa only [smul_eq_mul] using!
      hC.smul (sub_nonneg.mpr (halphas.trans_lt hs1).le)
  have hsum := hatom.add_concaveOn hCscaled
  apply hsum.congr
  intro x hx
  simp only [Pi.add_apply]
  rw [positiveBufferPotential_eq_atom_add_root
    hs hs1 halpha.le halphas]
theorem positiveBufferPotential_strictConcaveOn_right
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 < alpha) (halphas : alpha ≤ s) :
    StrictConcaveOn ℝ (Ioi (1 : ℝ))
      (positiveBufferPotential s alpha) := by
  let C : ℝ → ℝ := fun x ↦
    ∫ y : ℝ, Real.log |x - y|
      ∂(positiveBufferContinuousRootMeasure s alpha)
  have hC : ConcaveOn ℝ (Ioi (1 : ℝ)) C := by
    simpa only [C] using! positiveBufferContinuousPotential_concaveOn_right
      hs hs1 halpha.le halphas
  have hatomBase : StrictConcaveOn ℝ (Ioi (1 : ℝ))
      (fun x : ℝ ↦ Real.log |x + 1|) := by
    have hwide := strictConcaveOn_log_abs_sub_right (-1 : ℝ)
    have hrewrite : (fun x : ℝ ↦ Real.log |x + 1|) =
        fun x : ℝ ↦ Real.log |x - (-1 : ℝ)| := by
      funext x
      congr 2
    rw [hrewrite]
    exact hwide.subset (Ioi_subset_Ioi (by norm_num : (-1 : ℝ) ≤ 1))
      (convex_Ioi (1 : ℝ))
  have hatom : StrictConcaveOn ℝ (Ioi (1 : ℝ))
      (fun x : ℝ ↦ alpha * Real.log |x + 1|) :=
    strictConcaveOn_const_mul_of_pos hatomBase halpha
  have hCscaled : ConcaveOn ℝ (Ioi (1 : ℝ))
      (fun x ↦ (1 - alpha) * C x) := by
    simpa only [smul_eq_mul] using!
      hC.smul (sub_nonneg.mpr (halphas.trans_lt hs1).le)
  have hsum := hatom.add_concaveOn hCscaled
  apply hsum.congr
  intro x hx
  simp only [Pi.add_apply]
  rw [positiveBufferPotential_eq_atom_add_root
    hs hs1 halpha.le halphas]
theorem finite_zeroSet_of_strictConcaveOn
    {D : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ D f) :
    {x : ℝ | x ∈ D ∧ f x = 0}.Finite := by
  let Z : Set ℝ := {x : ℝ | x ∈ D ∧ f x = 0}
  by_contra hfinite
  have hZinf : Z.Infinite := hfinite
  obtain ⟨x, hxZ, _hxempty⟩ := hZinf.exists_notMem_finset ∅
  obtain ⟨y, hyZ, hyx⟩ := hZinf.exists_notMem_finset {x}
  obtain ⟨z, hzZ, hzxy⟩ := hZinf.exists_notMem_finset {x, y}
  have hxy : x ≠ y := by
    have hyx' : y ≠ x := by
      simpa only [Finset.mem_singleton] using! hyx
    exact hyx'.symm
  have hzpair : z ≠ x ∧ z ≠ y := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using! hzxy
  have hzx : z ≠ x := by
    exact hzpair.1
  have hzy : z ≠ y := by
    exact hzpair.2
  have hnoThree : ∀ {a b c : ℝ}, a ∈ Z → b ∈ Z → c ∈ Z →
      a < b → b < c → False := by
    intro a b c haZ hbZ hcZ hab hbc
    have hac : a < c := hab.trans hbc
    let w : ℝ := (c - b) / (c - a)
    let v : ℝ := (b - a) / (c - a)
    have hden : 0 < c - a := sub_pos.mpr hac
    have hw : 0 < w := div_pos (sub_pos.mpr hbc) hden
    have hv : 0 < v := div_pos (sub_pos.mpr hab) hden
    have hwv : w + v = 1 := by
      dsimp only [w, v]
      field_simp [hden.ne']
      ring
    have hcombo : w * a + v * c = b := by
      dsimp only [w, v]
      field_simp [hden.ne']
      ring
    have hstrict := hf.2 haZ.1 hcZ.1 (ne_of_lt hac) hw hv hwv
    simp only [smul_eq_mul, haZ.2, hcZ.2, mul_zero, add_zero,
      hcombo, hbZ.2] at hstrict
    exact (lt_irrefl (0 : ℝ)) hstrict
  rcases lt_or_gt_of_ne hxy with hxylt | hyxlt
  · rcases lt_trichotomy z x with hzxlt | hzxeq | hxzlt
    · exact hnoThree hzZ hxZ hyZ hzxlt hxylt
    · exact hzx hzxeq
    · rcases lt_trichotomy z y with hzylt | hzyeq | hyzlt
      · exact hnoThree hxZ hzZ hyZ hxzlt hzylt
      · exact hzy hzyeq
      · exact hnoThree hxZ hyZ hzZ hxylt hyzlt
  · rcases lt_trichotomy z y with hzylt | hzyeq | hyzlt
    · exact hnoThree hzZ hyZ hxZ hzylt hyxlt
    · exact hzy hzyeq
    · rcases lt_trichotomy z x with hzxlt | hzxeq | hxzlt
      · exact hnoThree hyZ hzZ hxZ hyzlt hzxlt
      · exact hzx hzxeq
      · exact hnoThree hyZ hxZ hzZ hyxlt hxzlt
theorem finite_positiveBufferPotential_zeroSet_s_of_A_lt
    {q alpha : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (halpha : 0 ≤ alpha) (hAalpha : A q < alpha)
    (halphas : alpha ≤ s q) :
    {x : ℝ | x ∈ Icc (-2 : ℝ) 2 ∧
      positiveBufferPotential (s q) alpha x = 0}.Finite := by
  let U : ℝ → ℝ := positiveBufferPotential (s q) alpha
  let ell : ℝ := positiveBufferDistanceLeft (s q) - 1
  let Zleft : Set ℝ := {x : ℝ | x ∈ Iio (-1 : ℝ) ∧ U x = 0}
  let Zgap : Set ℝ := {x : ℝ | x ∈ Ioo (-1 : ℝ) ell ∧ U x = 0}
  let Zright : Set ℝ := {x : ℝ | x ∈ Ioi (1 : ℝ) ∧ U x = 0}
  let Cover : Set ℝ :=
    Zleft ∪ ({-1} ∪ (Zgap ∪ Zright))
  have hs := s_mem_Ioo_of_mem_Ioo hq
  have halphaPos : 0 < alpha :=
    (A_pos_of_mem_Ioo hq).trans hAalpha
  have hleftConcave : StrictConcaveOn ℝ (Iio (-1 : ℝ)) U := by
    simpa only [U] using! positiveBufferPotential_strictConcaveOn_left
      hs.1 hs.2 halphaPos halphas
  have hgapConcave : StrictConcaveOn ℝ (Ioo (-1 : ℝ) ell) U := by
    simpa only [U, ell] using! positiveBufferPotential_strictConcaveOn_gap
      hs.1 hs.2 halphaPos halphas
  have hrightConcave : StrictConcaveOn ℝ (Ioi (1 : ℝ)) U := by
    simpa only [U] using! positiveBufferPotential_strictConcaveOn_right
      hs.1 hs.2 halphaPos halphas
  have hZleft : Zleft.Finite := by
    simpa only [Zleft] using!
      finite_zeroSet_of_strictConcaveOn hleftConcave
  have hZgap : Zgap.Finite := by
    simpa only [Zgap] using!
      finite_zeroSet_of_strictConcaveOn hgapConcave
  have hZright : Zright.Finite := by
    simpa only [Zright] using!
      finite_zeroSet_of_strictConcaveOn hrightConcave
  have hCover : Cover.Finite := by
    dsimp only [Cover]
    exact hZleft.union ((Set.finite_singleton (-1 : ℝ)).union
      (hZgap.union hZright))
  apply hCover.subset
  intro x hx
  have hxzero : U x = 0 := by
    simpa only [U] using! hx.2
  by_cases hxleft : x < -1
  · exact Or.inl ⟨hxleft, hxzero⟩
  by_cases hxatom : x = -1
  · exact Or.inr (Or.inl hxatom)
  have hxatomRight : -1 < x :=
    lt_of_le_of_ne (le_of_not_gt hxleft) (Ne.symm hxatom)
  by_cases hxgap : x < ell
  · exact Or.inr (Or.inr (Or.inl ⟨⟨hxatomRight, hxgap⟩, hxzero⟩))
  have hellx : ell ≤ x := le_of_not_gt hxgap
  by_cases hxsupportRight : x ≤ 1
  · have hpos : 0 < U x := by
      simpa only [U, ell] using! positiveBufferPotential_s_pos_of_A_lt
        hq halpha hAalpha halphas ⟨hellx, hxsupportRight⟩
    rw [hxzero] at hpos
    exact False.elim ((lt_irrefl (0 : ℝ)) hpos)
  · exact Or.inr (Or.inr (Or.inr
      ⟨lt_of_not_ge hxsupportRight, hxzero⟩))
theorem volume_positiveBufferPotential_zeroSet_s_of_A_lt
    {q alpha : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (halpha : 0 ≤ alpha) (hAalpha : A q < alpha)
    (halphas : alpha ≤ s q) :
    volume {x : ℝ | x ∈ Icc (-2 : ℝ) 2 ∧
      positiveBufferPotential (s q) alpha x = 0} = 0 := by
  exact (finite_positiveBufferPotential_zeroSet_s_of_A_lt
    hq halpha hAalpha halphas).measure_zero volume
end
end Erdos1038
end
section
open scoped ENNReal Real
open Filter MeasureTheory Set Topology
namespace Erdos1038
noncomputable section
theorem integral_intervalEquilibrium_log_exterior_left
    {A B d : ℝ} (hAB : A < B) (hd : d < A) :
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          Real.log |d - intervalAngularDistance A B theta|) =
      Real.log (intervalExteriorD0 (A - d) (B - d)) := by
  have hA : 0 < A - d := sub_pos.mpr hd
  have hAB' : A - d < B - d := sub_lt_sub_right hAB d
  have hExt := integral_intervalEquilibrium_log_exterior hA hAB'
  rw [← hExt]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta htheta
  rw [uIcc_of_le Real.pi_pos.le] at htheta
  have hcos : Real.cos theta ≤ 1 := Real.cos_le_one theta
  have hJge : A ≤ intervalAngularDistance A B theta := by
    unfold intervalAngularDistance
    nlinarith
  have hpos : 0 < intervalAngularDistance A B theta - d :=
    sub_pos.mpr (hd.trans_le hJge)
  have htranslate :
      intervalAngularDistance (A - d) (B - d) theta =
        intervalAngularDistance A B theta - d := by
    unfold intervalAngularDistance
    ring
  change Real.log |d - intervalAngularDistance A B theta| =
    Real.log (intervalAngularDistance (A - d) (B - d) theta)
  rw [abs_of_neg (sub_neg.mpr (hd.trans_le hJge)), neg_sub, htranslate]
theorem integral_intervalEquilibrium_log_exterior_right
    {A B d : ℝ} (hAB : A < B) (hd : B < d) :
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          Real.log |d - intervalAngularDistance A B theta|) =
      Real.log (intervalExteriorD0 (d - B) (d - A)) := by
  have hA : 0 < d - B := sub_pos.mpr hd
  have hAB' : d - B < d - A := sub_lt_sub_left hAB d
  have hExt := integral_intervalEquilibrium_log_exterior hA hAB'
  rw [← hExt]
  congr 1
  calc
    (∫ theta : ℝ in 0..Real.pi,
        Real.log |d - intervalAngularDistance A B theta|) =
        ∫ theta : ℝ in 0..Real.pi,
          Real.log |d - intervalAngularDistance A B (Real.pi - theta)| := by
      symm
      simpa only [sub_self, sub_zero] using!
        (intervalIntegral.integral_comp_sub_left
          (a := 0) (b := Real.pi)
          (fun theta : ℝ ↦
            Real.log |d - intervalAngularDistance A B theta|) Real.pi)
    _ = ∫ theta : ℝ in 0..Real.pi,
        Real.log (intervalAngularDistance (d - B) (d - A) theta) := by
      apply intervalIntegral.integral_congr
      intro theta htheta
      rw [uIcc_of_le Real.pi_pos.le] at htheta
      have hcosUpper : Real.cos theta ≤ 1 := Real.cos_le_one theta
      have hJle : intervalAngularDistance A B (Real.pi - theta) ≤ B := by
        unfold intervalAngularDistance
        rw [Real.cos_pi_sub]
        nlinarith
      have hpos : 0 < d - intervalAngularDistance A B (Real.pi - theta) :=
        sub_pos.mpr (hJle.trans_lt hd)
      have hreflect :
          intervalAngularDistance (d - B) (d - A) theta =
            d - intervalAngularDistance A B (Real.pi - theta) := by
        unfold intervalAngularDistance
        rw [Real.cos_pi_sub]
        ring
      change Real.log |d - intervalAngularDistance A B (Real.pi - theta)| =
        Real.log (intervalAngularDistance (d - B) (d - A) theta)
      rw [abs_of_pos hpos, ← hreflect]
def oneCutExteriorDistance (q u : ℝ) : ℝ :=
  H q * (q + q⁻¹ - u - u⁻¹)
theorem positiveBufferDistanceLeft_sub_oneCutExteriorDistance
    {q u : ℝ} (hq : q ≠ 0) (hqNeg : q ≠ -1) (hu : u ≠ 0) :
    positiveBufferDistanceLeft (s q) - oneCutExteriorDistance q u =
      H q * (u - 1) ^ 2 / u := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hqNeg
    linarith
  have hpoly : 1 + q * 2 + q ^ 2 ≠ 0 := by
    rw [show 1 + q * 2 + q ^ 2 = (1 + q) ^ 2 by ring]
    exact pow_ne_zero 2 hden
  rw [positiveBufferDistanceLeft, oneCutExteriorDistance, s, H]
  field_simp [hq, hu, hden, hpoly]
  ring
theorem two_sub_oneCutExteriorDistance
    {q u : ℝ} (hq : q ≠ 0) (hqNeg : q ≠ -1) (hu : u ≠ 0) :
    2 - oneCutExteriorDistance q u =
      H q * (u + 1) ^ 2 / u := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hqNeg
    linarith
  have hpoly : 1 + q * 2 + q ^ 2 ≠ 0 := by
    rw [show 1 + q * 2 + q ^ 2 = (1 + q) ^ 2 by ring]
    exact pow_ne_zero 2 hden
  rw [oneCutExteriorDistance, H]
  field_simp [hq, hu, hden, hpoly]
  ring
theorem intervalExteriorD0_oneCutExteriorDistance
    {q u : ℝ} (hq : 0 < q) (hu : 1 < u) :
    intervalExteriorD0
        (positiveBufferDistanceLeft (s q) - oneCutExteriorDistance q u)
        (2 - oneCutExteriorDistance q u) =
      H q * u := by
  have hH : 0 < H q := H_pos hq
  have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1).trans hu
  have hleft := positiveBufferDistanceLeft_sub_oneCutExteriorDistance
    hq.ne' (by linarith) hu0.ne'
  have hright := two_sub_oneCutExteriorDistance hq.ne' (by linarith) hu0.ne'
  have hsqrt : Real.sqrt
      ((positiveBufferDistanceLeft (s q) - oneCutExteriorDistance q u) *
        (2 - oneCutExteriorDistance q u)) =
      H q * (u ^ 2 - 1) / u := by
    rw [hleft, hright]
    have htarget : 0 < H q * (u ^ 2 - 1) / u := by
      exact div_pos (mul_pos hH (by nlinarith)) hu0
    rw [show
      (H q * (u - 1) ^ 2 / u) * (H q * (u + 1) ^ 2 / u) =
        (H q * (u ^ 2 - 1) / u) ^ 2 by
          field_simp [hu0.ne']
          ring]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos htarget]
  rw [intervalExteriorD0, hsqrt, hleft, hright]
  field_simp [hu0.ne']
  ring
theorem integral_platformEquilibrium_log_oneCutExteriorDistance
    {q u : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling) (hu : 1 < u) :
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          Real.log |oneCutExteriorDistance q u -
            platformAngularDistance
              (positiveBufferDistanceLeft (s q)) theta|) =
      Real.log (H q * u) := by
  have hs := s_mem_Ioo_of_mem_Ioo hq
  have hdistLeft : oneCutExteriorDistance q u <
      positiveBufferDistanceLeft (s q) := by
    rw [← sub_pos]
    rw [positiveBufferDistanceLeft_sub_oneCutExteriorDistance
      hq.1.ne' (by linarith [hq.1])
      ((by norm_num : (0 : ℝ) < 1).trans hu).ne']
    exact div_pos
      (mul_pos (H_pos hq.1) (sq_pos_of_pos (sub_pos.mpr hu)))
      ((by norm_num : (0 : ℝ) < 1).trans hu)
  have hAB : positiveBufferDistanceLeft (s q) < 2 :=
    positiveBufferDistanceLeft_lt_two hs.1 hs.2
  have h := integral_intervalEquilibrium_log_exterior_left hAB hdistLeft
  rw [← intervalExteriorD0_oneCutExteriorDistance hq.1 hu]
  simpa only [platformAngularDistance_eq_intervalAngularDistance] using! h
theorem integral_platformBalayage_log_exterior_decomp
    {a d : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (hdleft : d < a) (hdzero : d ≠ 0) :
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          (Real.sqrt (2 * a) / platformAngularDistance a theta) *
            Real.log |d - platformAngularDistance a theta|) =
      Real.log |d| +
        (1 / Real.pi) *
          (∫ psi : ℝ in 0..Real.pi,
            Real.log |d⁻¹ -
              intervalAngularDistance (1 / 2 : ℝ) a⁻¹ psi|) -
        Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) := by
  let J : ℝ → ℝ := intervalAngularDistance (1 / 2 : ℝ) a⁻¹
  have hJ : (1 / 2 : ℝ) < a⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) ha]
    exact ha2
  have hJmem : ∀ psi ∈ Icc (0 : ℝ) Real.pi,
      J psi ∈ Icc (1 / 2 : ℝ) a⁻¹ := by
    intro psi hpsi
    rw [← intervalAngularDistance_image_Icc hJ]
    exact ⟨psi, hpsi, rfl⟩
  have hJpos : ∀ psi ∈ Icc (0 : ℝ) Real.pi, 0 < J psi := by
    intro psi hpsi
    exact (by norm_num : (0 : ℝ) < 1 / 2) |>.trans_le (hJmem psi hpsi).1
  have hneq : ∀ psi ∈ Icc (0 : ℝ) Real.pi, d⁻¹ - J psi ≠ 0 := by
    intro psi hpsi heq
    have hmem := hJmem psi hpsi
    by_cases hdneg : d < 0
    · have hinvneg : d⁻¹ < 0 := inv_lt_zero'.mpr hdneg
      linarith [hJpos psi hpsi]
    · have hdpos : 0 < d := lt_of_le_of_ne (le_of_not_gt hdneg) (Ne.symm hdzero)
      have hinv : a⁻¹ < d⁻¹ := (inv_lt_inv₀ ha hdpos).mpr hdleft
      linarith [hmem.2]
  have hdecomp :
      (∫ psi : ℝ in 0..Real.pi,
          Real.log |d - (J psi)⁻¹|) =
        ∫ psi : ℝ in 0..Real.pi,
          Real.log |d| + Real.log |d⁻¹ - J psi| - Real.log (J psi) := by
    apply intervalIntegral.integral_congr
    intro psi hpsi
    rw [uIcc_of_le Real.pi_pos.le] at hpsi
    have hJp := hJpos psi hpsi
    have hne := hneq psi hpsi
    have hfactor : d - (J psi)⁻¹ =
        d * (J psi - d⁻¹) / J psi := by
      field_simp [hdzero, hJp.ne']
    have hsub : J psi - d⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hne (sub_eq_zero.mpr h.symm))
    change Real.log |d - (J psi)⁻¹| =
      Real.log |d| + Real.log |d⁻¹ - J psi| - Real.log (J psi)
    rw [hfactor, abs_div, abs_mul,
      Real.log_div
        (mul_ne_zero (abs_ne_zero.mpr hdzero) (abs_ne_zero.mpr hsub))
        (abs_ne_zero.mpr hJp.ne'),
      Real.log_mul (abs_ne_zero.mpr hdzero) (abs_ne_zero.mpr hsub),
      abs_of_pos hJp, abs_sub_comm]
  have hEqIntegrable : IntervalIntegrable
      (fun psi : ℝ ↦ Real.log |d⁻¹ - J psi|)
      volume 0 Real.pi := by
    have han : AnalyticOnNhd ℝ (fun psi ↦ d⁻¹ - J psi) Set.univ :=
      fun _ _ ↦ by
        dsimp only [J, intervalAngularDistance]
        fun_prop
    have hmer : MeromorphicOn (fun psi ↦ d⁻¹ - J psi)
        (Set.uIcc 0 Real.pi) :=
      fun x _hx ↦ han.meromorphicOn x (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using!
      MeromorphicOn.intervalIntegrable_log_norm hmer
  have hJIntegrable : IntervalIntegrable
      (fun psi : ℝ ↦ Real.log (J psi)) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    have hJcont : ContinuousOn J (Set.uIcc 0 Real.pi) := by
      unfold J intervalAngularDistance
      fun_prop
    exact hJcont.log (fun psi hpsi ↦ by
      rw [uIcc_of_le Real.pi_pos.le] at hpsi
      exact (hJpos psi hpsi).ne')
  have hExt := integral_intervalEquilibrium_log_exterior
    (show (0 : ℝ) < 1 / 2 by norm_num) hJ
  change (1 / Real.pi) *
      (∫ psi : ℝ in 0..Real.pi, Real.log (J psi)) =
    Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) at hExt
  have hInv := integral_platformBalayage_comp_eq_invertedInterval ha ha2
    (fun e ↦ Real.log |d - e|)
  change (∫ theta : ℝ in 0..Real.pi,
      (Real.sqrt (2 * a) / platformAngularDistance a theta) *
        Real.log |d - platformAngularDistance a theta|) =
    ∫ psi : ℝ in 0..Real.pi,
      Real.log |d - (J psi)⁻¹| at hInv
  rw [hInv, hdecomp,
    intervalIntegral.integral_sub
      ((intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ ↦ Real.log |d|) volume 0 Real.pi).add hEqIntegrable)
      hJIntegrable,
    intervalIntegral.integral_add intervalIntegrable_const hEqIntegrable,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  let IE : ℝ := ∫ psi : ℝ in 0..Real.pi,
    Real.log |d⁻¹ - J psi|
  let IJ : ℝ := ∫ psi : ℝ in 0..Real.pi, Real.log (J psi)
  change (1 / Real.pi) * (Real.pi * Real.log |d| + IE - IJ) =
    Real.log |d| + (1 / Real.pi) * IE -
      Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹)
  change (1 / Real.pi) * IJ =
    Real.log (intervalExteriorD0 (1 / 2 : ℝ) a⁻¹) at hExt
  rw [← hExt]
  field_simp [Real.pi_ne_zero]
theorem oneCutExteriorDistance_factor
    {q u : ℝ} (hq : q ≠ 0) (hqNeg : q ≠ -1) (hu : u ≠ 0) :
    oneCutExteriorDistance q u =
      H q * (u - q) * (1 - q * u) / (q * u) := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hqNeg
    linarith
  have hpoly : 1 + q * 2 + q ^ 2 ≠ 0 := by
    rw [show 1 + q * 2 + q ^ 2 = (1 + q) ^ 2 by ring]
    exact pow_ne_zero 2 hden
  rw [oneCutExteriorDistance, H]
  field_simp [hq, hu, hden, hpoly]
  ring
theorem intervalExteriorD0_inverted_positiveBufferDistanceLeft
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling) :
    intervalExteriorD0 (1 / 2 : ℝ)
        (positiveBufferDistanceLeft (s q))⁻¹ =
      1 / (2 * (1 - q) ^ 2) := by
  have hq1 : q < 1 := mem_Ioo_zero_qCeiling_imp_lt_one hq
  have hden : 1 + q ≠ 0 := ne_of_gt (by linarith [hq.1])
  have hsubPos : 0 < 1 - q := sub_pos.mpr hq1
  have hsub : 1 - q ≠ 0 := by linarith
  have hratio : 0 < (1 + q) / (2 * (1 - q)) :=
    div_pos (by linarith [hq.1]) (mul_pos (by norm_num) hsubPos)
  have hprod :
      (1 / 2 : ℝ) * (positiveBufferDistanceLeft (s q))⁻¹ =
        ((1 + q) / (2 * (1 - q))) ^ 2 := by
    rw [positiveBufferDistanceLeft, s]
    field_simp [hden, hsub]
  rw [intervalExteriorD0, hprod, Real.sqrt_sq_eq_abs,
    abs_of_pos hratio, positiveBufferDistanceLeft, s]
  field_simp [hden, hsub]
  ring
theorem intervalExteriorD0_inverted_oneCut_inner
    {q u : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (hu : 1 < u) (huq : u < q⁻¹) :
    intervalExteriorD0
        ((oneCutExteriorDistance q u)⁻¹ -
          (positiveBufferDistanceLeft (s q))⁻¹)
        ((oneCutExteriorDistance q u)⁻¹ - (1 / 2 : ℝ)) =
      q * (u - q) /
        (2 * (1 - q) ^ 2 * (1 - q * u)) := by
  have hq1 : q < 1 := mem_Ioo_zero_qCeiling_imp_lt_one hq
  have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1).trans hu
  have huqsub : 0 < u - q := sub_pos.mpr (hq1.trans hu)
  have h1qu : 0 < 1 - q * u := by
    have hmul := mul_lt_mul_of_pos_left huq hq.1
    rw [mul_inv_cancel₀ hq.1.ne'] at hmul
    linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1pq : 0 < 1 + q := by linarith [hq.1]
  have hH : 0 < H q := H_pos hq.1
  have hdFactor := oneCutExteriorDistance_factor hq.1.ne'
    (by linarith [hq.1]) hu0.ne'
  have hdpos : 0 < oneCutExteriorDistance q u := by
    rw [hdFactor]
    exact div_pos (mul_pos (mul_pos hH huqsub) h1qu)
      (mul_pos hq.1 hu0)
  let T : ℝ :=
    q * (1 + q) * (u ^ 2 - 1) /
      (2 * (1 - q) * (u - q) * (1 - q * u))
  have hT : 0 < T := by
    dsimp only [T]
    exact div_pos
      (mul_pos (mul_pos hq.1 h1pq) (by nlinarith : 0 < u ^ 2 - 1))
      (mul_pos (mul_pos (mul_pos (by norm_num) h1q) huqsub) h1qu)
  have hsq :
      ((oneCutExteriorDistance q u)⁻¹ -
          (positiveBufferDistanceLeft (s q))⁻¹) *
        ((oneCutExteriorDistance q u)⁻¹ - (1 / 2 : ℝ)) =
      T ^ 2 := by
    rw [hdFactor, H, positiveBufferDistanceLeft, s]
    dsimp only [T]
    field_simp [hq.1.ne', hu0.ne', h1qu.ne', huqsub.ne', h1q.ne', h1pq.ne']
    ring
  have hsqrt : Real.sqrt
      (((oneCutExteriorDistance q u)⁻¹ -
          (positiveBufferDistanceLeft (s q))⁻¹) *
        ((oneCutExteriorDistance q u)⁻¹ - (1 / 2 : ℝ))) = T := by
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hT]
  rw [intervalExteriorD0, hsqrt, hdFactor, H,
    positiveBufferDistanceLeft, s]
  dsimp only [T]
  field_simp [hq.1.ne', hu0.ne', h1qu.ne', huqsub.ne', h1q.ne', h1pq.ne']
  ring
theorem intervalExteriorD0_inverted_oneCut_outer
    {q u : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (huq : q⁻¹ < u) :
    intervalExteriorD0
        ((1 / 2 : ℝ) - (oneCutExteriorDistance q u)⁻¹)
        ((positiveBufferDistanceLeft (s q))⁻¹ -
          (oneCutExteriorDistance q u)⁻¹) =
      q * (u - q) /
        (2 * (1 - q) ^ 2 * (q * u - 1)) := by
  have hq1 : q < 1 := mem_Ioo_zero_qCeiling_imp_lt_one hq
  have hu : 1 < u := (one_lt_inv_q hq.1 hq1).trans huq
  have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1).trans hu
  have huqsub : 0 < u - q := sub_pos.mpr (hq1.trans hu)
  have hqu : 0 < q * u - 1 := by
    have hmul := mul_lt_mul_of_pos_left huq hq.1
    rw [mul_inv_cancel₀ hq.1.ne'] at hmul
    linarith
  have h1quNe : 1 - q * u ≠ 0 := by linarith [hqu]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1pq : 0 < 1 + q := by linarith [hq.1]
  have hH : 0 < H q := H_pos hq.1
  have hdFactor := oneCutExteriorDistance_factor hq.1.ne'
    (by linarith [hq.1]) hu0.ne'
  have hdneg : oneCutExteriorDistance q u < 0 := by
    rw [hdFactor]
    have hneg : 1 - q * u < 0 := by linarith [hqu]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hH huqsub) hneg)
      (mul_pos hq.1 hu0)
  let T : ℝ :=
    q * (1 + q) * (u ^ 2 - 1) /
      (2 * (1 - q) * (u - q) * (q * u - 1))
  have hT : 0 < T := by
    dsimp only [T]
    exact div_pos
      (mul_pos (mul_pos hq.1 h1pq) (by nlinarith : 0 < u ^ 2 - 1))
      (mul_pos (mul_pos (mul_pos (by norm_num) h1q) huqsub) hqu)
  have hsq :
      ((1 / 2 : ℝ) - (oneCutExteriorDistance q u)⁻¹) *
        ((positiveBufferDistanceLeft (s q))⁻¹ -
          (oneCutExteriorDistance q u)⁻¹) =
      T ^ 2 := by
    rw [hdFactor, H, positiveBufferDistanceLeft, s]
    dsimp only [T]
    field_simp [hq.1.ne', hu0.ne', hqu.ne', h1quNe, huqsub.ne',
      h1q.ne', h1pq.ne']
    ring
  have hsqrt : Real.sqrt
      (((1 / 2 : ℝ) - (oneCutExteriorDistance q u)⁻¹) *
        ((positiveBufferDistanceLeft (s q))⁻¹ -
          (oneCutExteriorDistance q u)⁻¹)) = T := by
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hT]
  rw [intervalExteriorD0, hsqrt, hdFactor, H,
    positiveBufferDistanceLeft, s]
  dsimp only [T]
  field_simp [hq.1.ne', hu0.ne', hqu.ne', h1quNe, huqsub.ne',
    h1q.ne', h1pq.ne']
  ring
theorem integral_platformBalayage_log_oneCut_inner
    {q u : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (hu : 1 < u) (huq : u < q⁻¹) :
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          (Real.sqrt (2 * positiveBufferDistanceLeft (s q)) /
              platformAngularDistance
                (positiveBufferDistanceLeft (s q)) theta) *
            Real.log |oneCutExteriorDistance q u -
              platformAngularDistance
                (positiveBufferDistanceLeft (s q)) theta|) =
      Real.log (H q * (u - q) ^ 2 / u) := by
  have hq1 : q < 1 := mem_Ioo_zero_qCeiling_imp_lt_one hq
  have hs := s_mem_Ioo_of_mem_Ioo hq
  have ha : 0 < positiveBufferDistanceLeft (s q) :=
    positiveBufferDistanceLeft_pos hs.1
  have ha2 : positiveBufferDistanceLeft (s q) < 2 :=
    positiveBufferDistanceLeft_lt_two hs.1 hs.2
  have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1).trans hu
  have huqsub : 0 < u - q := sub_pos.mpr (hq1.trans hu)
  have h1qu : 0 < 1 - q * u := by
    have hmul := mul_lt_mul_of_pos_left huq hq.1
    rw [mul_inv_cancel₀ hq.1.ne'] at hmul
    linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hdFactor := oneCutExteriorDistance_factor hq.1.ne'
    (by linarith [hq.1]) hu0.ne'
  have hH : 0 < H q := H_pos hq.1
  have hdpos : 0 < oneCutExteriorDistance q u := by
    rw [hdFactor]
    exact div_pos (mul_pos (mul_pos hH huqsub) h1qu)
      (mul_pos hq.1 hu0)
  have hdleft : oneCutExteriorDistance q u <
      positiveBufferDistanceLeft (s q) := by
    rw [← sub_pos,
      positiveBufferDistanceLeft_sub_oneCutExteriorDistance
        hq.1.ne' (by linarith [hq.1]) hu0.ne']
    exact div_pos (mul_pos hH (sq_pos_of_pos (sub_pos.mpr hu))) hu0
  have hJ : (1 / 2 : ℝ) < (positiveBufferDistanceLeft (s q))⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) ha]
    exact ha2
  have hwinv : (positiveBufferDistanceLeft (s q))⁻¹ <
      (oneCutExteriorDistance q u)⁻¹ :=
    (inv_lt_inv₀ ha hdpos).mpr hdleft
  have hEq := integral_intervalEquilibrium_log_exterior_right hJ hwinv
  have hEq' :
      (1 / Real.pi) *
          (∫ psi : ℝ in 0..Real.pi,
            Real.log |(oneCutExteriorDistance q u)⁻¹ -
              intervalAngularDistance (1 / 2 : ℝ)
                (positiveBufferDistanceLeft (s q))⁻¹ psi|) =
        Real.log
          (q * (u - q) /
            (2 * (1 - q) ^ 2 * (1 - q * u))) := by
    rw [intervalExteriorD0_inverted_oneCut_inner hq hu huq] at hEq
    exact hEq
  have hdecomp := integral_platformBalayage_log_exterior_decomp
    ha ha2 hdleft hdpos.ne'
  rw [hEq', intervalExteriorD0_inverted_positiveBufferDistanceLeft hq]
    at hdecomp
  let E : ℝ := q * (u - q) /
    (2 * (1 - q) ^ 2 * (1 - q * u))
  let D : ℝ := 1 / (2 * (1 - q) ^ 2)
  have hE : 0 < E := by
    dsimp only [E]
    exact div_pos (mul_pos hq.1 huqsub)
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h1q)) h1qu)
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  have hproduct :
      |oneCutExteriorDistance q u| * E / D =
        H q * (u - q) ^ 2 / u := by
    rw [abs_of_pos hdpos, hdFactor, H]
    dsimp only [E, D]
    field_simp [hq.1.ne', hu0.ne', huqsub.ne', h1qu.ne', h1q.ne']
  change _ = Real.log |oneCutExteriorDistance q u| + Real.log E - Real.log D
    at hdecomp
  rw [hdecomp]
  calc
    Real.log |oneCutExteriorDistance q u| + Real.log E - Real.log D =
        Real.log (|oneCutExteriorDistance q u| * E / D) := by
      rw [Real.log_div (mul_ne_zero (abs_ne_zero.mpr hdpos.ne') hE.ne') hD.ne',
        Real.log_mul (abs_ne_zero.mpr hdpos.ne') hE.ne']
    _ = Real.log (H q * (u - q) ^ 2 / u) := by rw [hproduct]
theorem integral_platformBalayage_log_oneCut_outer
    {q u : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (huq : q⁻¹ < u) :
    (1 / Real.pi) *
        (∫ theta : ℝ in 0..Real.pi,
          (Real.sqrt (2 * positiveBufferDistanceLeft (s q)) /
              platformAngularDistance
                (positiveBufferDistanceLeft (s q)) theta) *
            Real.log |oneCutExteriorDistance q u -
              platformAngularDistance
                (positiveBufferDistanceLeft (s q)) theta|) =
      Real.log (H q * (u - q) ^ 2 / u) := by
  have hq1 : q < 1 := mem_Ioo_zero_qCeiling_imp_lt_one hq
  have hs := s_mem_Ioo_of_mem_Ioo hq
  have ha : 0 < positiveBufferDistanceLeft (s q) :=
    positiveBufferDistanceLeft_pos hs.1
  have ha2 : positiveBufferDistanceLeft (s q) < 2 :=
    positiveBufferDistanceLeft_lt_two hs.1 hs.2
  have hu : 1 < u := (one_lt_inv_q hq.1 hq1).trans huq
  have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1).trans hu
  have huqsub : 0 < u - q := sub_pos.mpr (hq1.trans hu)
  have hqu : 0 < q * u - 1 := by
    have hmul := mul_lt_mul_of_pos_left huq hq.1
    rw [mul_inv_cancel₀ hq.1.ne'] at hmul
    linarith
  have h1quNeg : 1 - q * u < 0 := by linarith [hqu]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hdFactor := oneCutExteriorDistance_factor hq.1.ne'
    (by linarith [hq.1]) hu0.ne'
  have hH : 0 < H q := H_pos hq.1
  have hdneg : oneCutExteriorDistance q u < 0 := by
    rw [hdFactor]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hH huqsub) h1quNeg)
      (mul_pos hq.1 hu0)
  have hdleft : oneCutExteriorDistance q u <
      positiveBufferDistanceLeft (s q) := hdneg.trans
        (positiveBufferDistanceLeft_pos hs.1)
  have hJ : (1 / 2 : ℝ) < (positiveBufferDistanceLeft (s q))⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) ha]
    exact ha2
  have hwinv : (oneCutExteriorDistance q u)⁻¹ < (1 / 2 : ℝ) :=
    (inv_lt_zero'.mpr hdneg).trans (by norm_num)
  have hEq := integral_intervalEquilibrium_log_exterior_left hJ hwinv
  have hEq' :
      (1 / Real.pi) *
          (∫ psi : ℝ in 0..Real.pi,
            Real.log |(oneCutExteriorDistance q u)⁻¹ -
              intervalAngularDistance (1 / 2 : ℝ)
                (positiveBufferDistanceLeft (s q))⁻¹ psi|) =
        Real.log
          (q * (u - q) /
            (2 * (1 - q) ^ 2 * (q * u - 1))) := by
    rw [intervalExteriorD0_inverted_oneCut_outer hq huq] at hEq
    exact hEq
  have hdecomp := integral_platformBalayage_log_exterior_decomp
    ha ha2 hdleft hdneg.ne
  rw [hEq', intervalExteriorD0_inverted_positiveBufferDistanceLeft hq]
    at hdecomp
  let E : ℝ := q * (u - q) /
    (2 * (1 - q) ^ 2 * (q * u - 1))
  let D : ℝ := 1 / (2 * (1 - q) ^ 2)
  have hE : 0 < E := by
    dsimp only [E]
    exact div_pos (mul_pos hq.1 huqsub)
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h1q)) hqu)
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  have hproduct :
      |oneCutExteriorDistance q u| * E / D =
        H q * (u - q) ^ 2 / u := by
    rw [abs_of_neg hdneg, hdFactor, H]
    dsimp only [E, D]
    field_simp [hq.1.ne', hu0.ne', huqsub.ne', hqu.ne', h1q.ne']
    ring
  change _ = Real.log |oneCutExteriorDistance q u| + Real.log E - Real.log D
    at hdecomp
  rw [hdecomp]
  calc
    Real.log |oneCutExteriorDistance q u| + Real.log E - Real.log D =
        Real.log (|oneCutExteriorDistance q u| * E / D) := by
      rw [Real.log_div (mul_ne_zero (abs_ne_zero.mpr hdneg.ne) hE.ne') hD.ne',
        Real.log_mul (abs_ne_zero.mpr hdneg.ne) hE.ne']
    _ = Real.log (H q * (u - q) ^ 2 / u) := by rw [hproduct]
theorem positiveBufferPotential_eq_equilibrium_add_atom_sub_balayage
    {s alpha d : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (halpha : 0 ≤ alpha) (halphas : alpha ≤ s) :
    positiveBufferPotential s alpha (d - 1) =
      (1 / Real.pi) *
          (∫ theta : ℝ in 0..Real.pi,
            Real.log |d -
              platformAngularDistance (positiveBufferDistanceLeft s) theta|) +
        alpha *
          (Real.log |d| -
            (1 / Real.pi) *
              (∫ theta : ℝ in 0..Real.pi,
                (Real.sqrt (2 * positiveBufferDistanceLeft s) /
                    platformAngularDistance
                      (positiveBufferDistanceLeft s) theta) *
                  Real.log |d -
                    platformAngularDistance
                      (positiveBufferDistanceLeft s) theta|)) := by
  let a : ℝ := positiveBufferDistanceLeft s
  let F : ℝ → ℝ := fun theta ↦
    Real.log |d - platformAngularDistance a theta|
  let W : ℝ → ℝ := fun theta ↦
    (Real.sqrt (2 * a) / platformAngularDistance a theta) * F theta
  have halpha1 : alpha < 1 := halphas.trans_lt hs1
  have ha : 0 < a := positiveBufferDistanceLeft_pos hs
  have ha2 : a < 2 := positiveBufferDistanceLeft_lt_two hs hs1
  have hF : IntervalIntegrable F volume 0 Real.pi := by
    have han : AnalyticOnNhd ℝ
        (fun theta ↦ d - platformAngularDistance a theta) Set.univ :=
      fun _ _ ↦ by
        unfold platformAngularDistance
        fun_prop
    have hmer : MeromorphicOn
        (fun theta ↦ d - platformAngularDistance a theta)
        (Set.uIcc 0 Real.pi) :=
      fun x _hx ↦ han.meromorphicOn x (Set.mem_univ x)
    simpa only [F, Real.norm_eq_abs] using!
      MeromorphicOn.intervalIntegrable_log_norm hmer
  have hweight : ContinuousOn
      (fun theta : ℝ ↦
        Real.sqrt (2 * a) / platformAngularDistance a theta)
      (Set.uIcc 0 Real.pi) := by
    have hd : Continuous (platformAngularDistance a) := by
      unfold platformAngularDistance
      exact continuous_const.sub (continuous_const.mul Real.continuous_cos)
    exact continuousOn_const.div hd.continuousOn (by
      intro theta htheta
      rw [uIcc_of_le Real.pi_pos.le] at htheta
      exact (platformAngularDistance_pos ha ha2.le htheta).ne')
  have hW : IntervalIntegrable W volume 0 Real.pi := by
    simpa only [W, mul_comm] using! hF.continuousOn_mul hweight
  have hAngular :=
    integral_platformConstantReferenceMeasure_log_kernel_eq_angular
      (positiveBufferRatio_nonneg halpha halpha1) ha ha2
      (positiveBuffer_threshold_le hs.le hs1 halpha halphas)
      (d := d)
  change
      (∫ e : ℝ, Real.log |d - e|
        ∂(positiveBufferContinuousDistanceMeasure s alpha)) =
        (1 / Real.pi) *
          (∫ theta : ℝ in 0..Real.pi,
            F theta * platformAngularDensity
              (positiveBufferRatio alpha) a theta) at hAngular
  have hdensity :
      (1 - alpha) *
          (∫ theta : ℝ in 0..Real.pi,
            F theta * platformAngularDensity
              (positiveBufferRatio alpha) a theta) =
        (∫ theta : ℝ in 0..Real.pi, F theta) -
          alpha * (∫ theta : ℝ in 0..Real.pi, W theta) := by
    calc
      (1 - alpha) *
            (∫ theta : ℝ in 0..Real.pi,
              F theta * platformAngularDensity
                (positiveBufferRatio alpha) a theta) =
          ∫ theta : ℝ in 0..Real.pi,
            (1 - alpha) *
              (F theta * platformAngularDensity
                (positiveBufferRatio alpha) a theta) := by
        rw [intervalIntegral.integral_const_mul]
      _ = ∫ theta : ℝ in 0..Real.pi,
          (F theta - alpha * W theta) := by
        apply intervalIntegral.integral_congr
        intro theta htheta
        simp only [F, W, platformAngularDensity,
          platformDensityCoefficient, positiveBufferRatio]
        field_simp [(sub_pos.mpr halpha1).ne']
        ring
      _ = (∫ theta : ℝ in 0..Real.pi, F theta) -
            alpha * (∫ theta : ℝ in 0..Real.pi, W theta) := by
        rw [intervalIntegral.integral_sub hF (hW.const_mul alpha),
          intervalIntegral.integral_const_mul]
  have hatom : (d - 1) + 1 = d := by ring
  rw [positiveBufferPotential_eq_atom_add_continuous
    hs hs1 halpha halphas, hatom, hAngular]
  change alpha * Real.log |d| +
      (1 - alpha) *
        ((1 / Real.pi) *
          (∫ theta : ℝ in 0..Real.pi,
            F theta * platformAngularDensity
              (positiveBufferRatio alpha) a theta)) =
    (1 / Real.pi) * (∫ theta : ℝ in 0..Real.pi, F theta) +
      alpha *
        (Real.log |d| -
          (1 / Real.pi) *
            (∫ theta : ℝ in 0..Real.pi, W theta))
  calc
    alpha * Real.log |d| +
          (1 - alpha) *
            ((1 / Real.pi) *
              (∫ theta : ℝ in 0..Real.pi,
                F theta * platformAngularDensity
                  (positiveBufferRatio alpha) a theta)) =
        alpha * Real.log |d| +
          (1 / Real.pi) *
            ((1 - alpha) *
              (∫ theta : ℝ in 0..Real.pi,
                F theta * platformAngularDensity
                  (positiveBufferRatio alpha) a theta)) := by ring
    _ = alpha * Real.log |d| +
          (1 / Real.pi) *
            ((∫ theta : ℝ in 0..Real.pi, F theta) -
              alpha * (∫ theta : ℝ in 0..Real.pi, W theta)) := by
      rw [hdensity]
    _ = (1 / Real.pi) * (∫ theta : ℝ in 0..Real.pi, F theta) +
          alpha *
            (Real.log |d| -
              (1 / Real.pi) *
                (∫ theta : ℝ in 0..Real.pi, W theta)) := by ring
theorem oneCutExterior_log_identity
    {q u : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (hu : 1 < u) (huinv : u ≠ q⁻¹) :
    Real.log (H q * u) +
        A q *
          (Real.log |oneCutExteriorDistance q u| -
            Real.log (H q * (u - q) ^ 2 / u)) =
      -exteriorFunction q u := by
  have hq1 : q < 1 := mem_Ioo_zero_qCeiling_imp_lt_one hq
  have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 1).trans hu
  have huqsub : 0 < u - q := sub_pos.mpr (hq1.trans hu)
  have hH : 0 < H q := H_pos hq.1
  have hlogq : Real.log q ≠ 0 := log_q_ne_zero hq.1 hq1
  have h1qu : 1 - q * u ≠ 0 := by
    intro hzero
    apply huinv
    field_simp [hq.1.ne']
    linarith
  have hdFactor := oneCutExteriorDistance_factor hq.1.ne'
    (by linarith [hq.1]) hu0.ne'
  have hdabs : |oneCutExteriorDistance q u| =
      H q * (u - q) * |1 - q * u| / (q * u) := by
    rw [hdFactor, abs_div, abs_mul, abs_mul, abs_mul,
      abs_of_pos hH, abs_of_pos huqsub, abs_of_pos hq.1,
      abs_of_pos hu0]
  have hlogE : Real.log (H q * u) =
      Real.log (H q) + Real.log u := by
    rw [Real.log_mul hH.ne' hu0.ne']
  have hlogB : Real.log (H q * (u - q) ^ 2 / u) =
      Real.log (H q) + 2 * Real.log (u - q) - Real.log u := by
    rw [Real.log_div
      (mul_ne_zero hH.ne' (pow_ne_zero 2 huqsub.ne')) hu0.ne',
      Real.log_mul hH.ne' (pow_ne_zero 2 huqsub.ne'), Real.log_pow]
    norm_num
  have hlogd : Real.log |oneCutExteriorDistance q u| =
      Real.log (H q) + Real.log (u - q) + Real.log |1 - q * u| -
        Real.log q - Real.log u := by
    rw [hdabs,
      Real.log_div
        (mul_ne_zero
          (mul_ne_zero hH.ne' huqsub.ne') (abs_ne_zero.mpr h1qu))
        (mul_ne_zero hq.1.ne' hu0.ne'),
      Real.log_mul (mul_ne_zero hH.ne' huqsub.ne')
        (abs_ne_zero.mpr h1qu),
      Real.log_mul hH.ne' huqsub.ne',
      Real.log_mul hq.1.ne' hu0.ne']
    ring
  have hlogR :
      Real.log ((u - q) / |1 - q * u|) =
        Real.log (u - q) - Real.log |1 - q * u| := by
    rw [Real.log_div huqsub.ne' (abs_ne_zero.mpr h1qu)]
  have hAlogq : A q * Real.log q = Real.log (H q) := by
    rw [A]
    field_simp [hlogq]
  rw [exteriorFunction, hlogE, hlogB, hlogd, hlogR]
  nlinarith
theorem positiveBufferPotential_zeroPlatform_oneCut_inner
    {q u : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (hqs : q ≤ qSoft) (hu : 1 < u) (huq : u < q⁻¹) :
    positiveBufferPotential (s q) (A q)
        (oneCutExteriorDistance q u - 1) =
      -exteriorFunction q u := by
  have hs := s_mem_Ioo_of_mem_Ioo hq
  have hA := A_mem_Ioo_of_mem_Ioo hq
  have hAle : A q ≤ s q := A_le_s_of_pos_le_qSoft hq.1 hqs
  rw [positiveBufferPotential_eq_equilibrium_add_atom_sub_balayage
    hs.1 hs.2 hA.1.le hAle,
    integral_platformEquilibrium_log_oneCutExteriorDistance hq hu,
    integral_platformBalayage_log_oneCut_inner hq hu huq]
  exact oneCutExterior_log_identity hq hu (ne_of_lt huq)
theorem positiveBufferPotential_zeroPlatform_oneCut_outer
    {q u : ℝ} (hq : q ∈ Ioo (0 : ℝ) qCeiling)
    (hqs : q ≤ qSoft) (huq : q⁻¹ < u) :
    positiveBufferPotential (s q) (A q)
        (oneCutExteriorDistance q u - 1) =
      -exteriorFunction q u := by
  have hq1 : q < 1 := mem_Ioo_zero_qCeiling_imp_lt_one hq
  have hu : 1 < u := (one_lt_inv_q hq.1 hq1).trans huq
  have hs := s_mem_Ioo_of_mem_Ioo hq
  have hA := A_mem_Ioo_of_mem_Ioo hq
  have hAle : A q ≤ s q := A_le_s_of_pos_le_qSoft hq.1 hqs
  rw [positiveBufferPotential_eq_equilibrium_add_atom_sub_balayage
    hs.1 hs.2 hA.1.le hAle,
    integral_platformEquilibrium_log_oneCutExteriorDistance hq hu,
    integral_platformBalayage_log_oneCut_outer hq huq]
  exact oneCutExterior_log_identity hq hu (ne_of_gt huq)
theorem hasDerivAt_oneCutExteriorDistance
    {q u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (oneCutExteriorDistance q)
      (H q * (-1 + (u ^ 2)⁻¹)) u := by
  unfold oneCutExteriorDistance
  have hinner := (((hasDerivAt_const u q).add
      (hasDerivAt_const u q⁻¹)).sub (hasDerivAt_id u)).sub
        (hasDerivAt_inv hu)
  have hinner' : HasDerivAt
      (fun x : ℝ ↦ q + q⁻¹ - x - x⁻¹)
      (-1 + (u ^ 2)⁻¹) u := by
    convert! hinner using 1
    ring
  exact hinner'.const_mul (H q)
theorem oneCutExteriorDistance_strictAntiOn_Ici
    {q : ℝ} (hq : 0 < q) :
    StrictAntiOn (oneCutExteriorDistance q) (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ))
  · intro u hu
    change 1 ≤ u at hu
    exact (hasDerivAt_oneCutExteriorDistance
      (q := q) (u := u) (by linarith)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    change 1 < u at hu
    rw [(hasDerivAt_oneCutExteriorDistance
      (q := q) (u := u) (by linarith)).deriv]
    have hinv : (u ^ 2)⁻¹ < 1 := by
      rw [inv_lt_one₀ (sq_pos_of_pos (by linarith))]
      nlinarith
    apply mul_neg_of_pos_of_neg (H_pos hq)
    linarith
theorem tendsto_oneCutExteriorDistance_atTop
    {q : ℝ} (hq : 0 < q) :
    Tendsto (oneCutExteriorDistance q) atTop atBot := by
  unfold oneCutExteriorDistance
  apply Tendsto.const_mul_atBot (H_pos hq)
  have hc : Tendsto (fun _ : ℝ ↦ q + q⁻¹) atTop
      (nhds (q + q⁻¹)) := tendsto_const_nhds
  have hsmall : Tendsto (fun u : ℝ ↦ q + q⁻¹ - u⁻¹) atTop
      (nhds (q + q⁻¹)) := by
    simpa using! hc.sub tendsto_inv_atTop_zero
  have hlarge : Tendsto (fun u : ℝ ↦ -u) atTop atBot :=
    tendsto_neg_atTop_atBot
  convert! hsmall.add_atBot hlarge using 1
  ext u
  ring
theorem oneCutExteriorDistance_one
    {q : ℝ} (hq : 0 < q) :
    oneCutExteriorDistance q 1 = positiveBufferDistanceLeft (s q) := by
  have h := positiveBufferDistanceLeft_sub_oneCutExteriorDistance
    hq.ne' (by linarith) (by norm_num : (1 : ℝ) ≠ 0)
  norm_num at h
  linarith
theorem oneCutExteriorDistance_inv
    (q : ℝ) :
    oneCutExteriorDistance q q⁻¹ = 0 := by
  rw [oneCutExteriorDistance, inv_inv]
  ring
theorem existsUnique_oneCutExteriorDistance_eq
    {q d : ℝ} (hq : 0 < q)
    (hd : d < positiveBufferDistanceLeft (s q)) :
    ∃! u : ℝ, 1 < u ∧ oneCutExteriorDistance q u = d := by
  have hcont : ContinuousOn (oneCutExteriorDistance q) (Ici 1) := by
    intro u hu
    change 1 ≤ u at hu
    exact (hasDerivAt_oneCutExteriorDistance
      (q := q) (u := u) (by linarith)).continuousAt.continuousWithinAt
  have himage : d ∈ oneCutExteriorDistance q '' Ici 1 := by
    apply isPreconnected_Ici.intermediate_value_Iic
      (a := (1 : ℝ)) (l := atTop)
      self_mem_Ici (le_principal_iff.mpr (Ici_mem_atTop 1))
      hcont (tendsto_oneCutExteriorDistance_atTop hq)
    rw [oneCutExteriorDistance_one hq]
    exact hd.le
  obtain ⟨u, hu1, hud⟩ := himage
  have hu : 1 < u := by
    apply lt_of_le_of_ne hu1
    intro heq
    subst u
    rw [oneCutExteriorDistance_one hq] at hud
    linarith
  refine ⟨u, ⟨hu, hud⟩, ?_⟩
  intro v hv
  by_contra huv
  rcases lt_or_gt_of_ne huv with huv | huv
  · have hstrict := oneCutExteriorDistance_strictAntiOn_Ici hq
      hv.1.le hu.le huv
    linarith [hud, hv.2]
  · have hstrict := oneCutExteriorDistance_strictAntiOn_Ici hq
      hu.le hv.1.le huv
    linarith [hud, hv.2]
end
end Erdos1038
end
section
open Filter Set
open scoped Topology
namespace Erdos1038
noncomputable section
def scaledInnerResidual (p : ℝ × ℝ) : ℝ :=
  A p.1 * Real.log ((p.2 - p.1 ^ 2) / (1 - p.2)) -
    Real.log p.2 - scaledD p.1
def scaledOuterResidual (p : ℝ × ℝ) : ℝ :=
  A p.1 * Real.log ((p.2 - p.1 ^ 2) / (p.2 - 1)) -
    Real.log p.2 - scaledD p.1
def scaledInnerPartialZ (q z : ℝ) : ℝ :=
  A q * (1 / (z - q ^ 2) + 1 / (1 - z)) - 1 / z
def scaledOuterPartialZ (q z : ℝ) : ℝ :=
  A q * (1 / (z - q ^ 2) - 1 / (z - 1)) - 1 / z
def scaledDprime (q : ℝ) : ℝ := -2 / (1 + q)
def scaledInnerPartialQ (q z : ℝ) : ℝ :=
  Aprime q * Real.log ((z - q ^ 2) / (1 - z)) -
    A q * (2 * q) / (z - q ^ 2) - scaledDprime q
def scaledOuterPartialQ (q z : ℝ) : ℝ :=
  Aprime q * Real.log ((z - q ^ 2) / (z - 1)) -
    A q * (2 * q) / (z - q ^ 2) - scaledDprime q
def scaledZPlusSlope (q : ℝ) : ℝ :=
  -scaledInnerPartialQ q (zPlus q) / scaledInnerPartialZ q (zPlus q)
def scaledZMinusSlope (q : ℝ) : ℝ :=
  -scaledOuterPartialQ q (zMinus q) / scaledOuterPartialZ q (zMinus q)
def scaledH (q : ℝ) : ℝ := 2 / (1 + q) ^ 2
def scaledK (q : ℝ) : ℝ := 2 * q ^ 2 / (1 + q) ^ 2
def scaledHprime (q : ℝ) : ℝ := -4 / (1 + q) ^ 3
def scaledKprime (q : ℝ) : ℝ := 4 * q / (1 + q) ^ 3
def scaledLambdaDerivativeFormula (q : ℝ) : ℝ :=
  scaledHprime q * (zMinus q - zPlus q) +
    scaledH q * (scaledZMinusSlope q - scaledZPlusSlope q) +
    scaledKprime q * ((zMinus q)⁻¹ - (zPlus q)⁻¹) +
    scaledK q *
      (-scaledZMinusSlope q / zMinus q ^ 2 +
        scaledZPlusSlope q / zPlus q ^ 2)
theorem scaledInnerResidual_eq_scaledResidual {q z : ℝ} (hz : z < 1) :
    scaledInnerResidual (q, z) = scaledResidual q z := by
  rw [scaledInnerResidual, scaledResidual, abs_of_pos (sub_pos.mpr hz)]
theorem scaledOuterResidual_eq_scaledResidual {q z : ℝ} (hz : 1 < z) :
    scaledOuterResidual (q, z) = scaledResidual q z := by
  rw [scaledOuterResidual, scaledResidual, abs_of_neg (sub_neg.mpr hz)]
  congr 3
  ring_nf
theorem hasDerivAt_scaledD {q : ℝ} (hq : q ≠ -1) :
    HasDerivAt scaledD (scaledDprime q) q := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hq
    linarith
  have hbase : HasDerivAt (fun x : ℝ ↦ 2 / (1 + x) ^ 2)
      (-4 / (1 + q) ^ 3) q := by
    have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 q := by
      simpa using! (hasDerivAt_const q (1 : ℝ)).add (hasDerivAt_id q)
    have hpow := hadd.pow 2
    have hconst := hasDerivAt_const q (2 : ℝ)
    have hquot := hconst.div hpow (pow_ne_zero 2 hden)
    convert! hquot using 1
    · simp only [Pi.pow_apply]
      field_simp [hden]
      ring
  unfold scaledD scaledDprime
  have hlog := hbase.log (by positivity : 2 / (1 + q) ^ 2 ≠ 0)
  convert! hlog using 1
  field_simp [hden]
  ring
theorem contDiffAt_scaledD {q : ℝ} (hq : q ≠ -1) :
    ContDiffAt ℝ ⊤ scaledD q := by
  have hbase : 1 + q ≠ 0 := by
    intro h
    apply hq
    linarith
  have hden : (1 + q) ^ 2 ≠ 0 := pow_ne_zero 2 hbase
  unfold scaledD
  have hnum : ContDiffAt ℝ ⊤ (fun _ : ℝ ↦ (2 : ℝ)) q := contDiffAt_const
  have hadd : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ 1 + x) q :=
    contDiffAt_const.add contDiffAt_id
  exact (hnum.div (hadd.pow 2) hden).log
    (by positivity : 2 / (1 + q) ^ 2 ≠ 0)
theorem contDiffAt_scaledInnerResidual {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hz0 : 0 < z)
    (hqz : q ^ 2 < z) (hz1 : z < 1) :
    ContDiffAt ℝ ⊤ scaledInnerResidual (q, z) := by
  have hnum : z - q ^ 2 ≠ 0 := (sub_pos.mpr hqz).ne'
  have hden : 1 - z ≠ 0 := (sub_pos.mpr hz1).ne'
  have harg : (z - q ^ 2) / (1 - z) ≠ 0 := div_ne_zero hnum hden
  have hA : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ A p.1) (q, z) :=
    ContDiffAt.comp (f := fun p : ℝ × ℝ ↦ p.1) (g := A)
      (q, z) (contDiffAt_A hq hq1) contDiffAt_fst
  have hnumcd : ContDiffAt ℝ ⊤
      (fun p : ℝ × ℝ ↦ p.2 - p.1 ^ 2) (q, z) :=
    contDiffAt_snd.sub (contDiffAt_fst.pow 2)
  have hdencd : ContDiffAt ℝ ⊤
      (fun p : ℝ × ℝ ↦ 1 - p.2) (q, z) :=
    contDiffAt_const.sub contDiffAt_snd
  have hlogarg := (hnumcd.div hdencd hden).log harg
  have hsnd : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) (q, z) := contDiffAt_snd
  have hlogz := hsnd.log hz0.ne'
  have hD := (contDiffAt_scaledD (by linarith : q ≠ -1)).comp
    (q, z) contDiffAt_fst
  exact (hA.mul hlogarg).sub hlogz |>.sub hD
theorem contDiffAt_scaledOuterResidual {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hqz : q ^ 2 < z) (hz1 : 1 < z) :
    ContDiffAt ℝ ⊤ scaledOuterResidual (q, z) := by
  have hnum : z - q ^ 2 ≠ 0 := (sub_pos.mpr hqz).ne'
  have hden : z - 1 ≠ 0 := (sub_pos.mpr hz1).ne'
  have harg : (z - q ^ 2) / (z - 1) ≠ 0 := div_ne_zero hnum hden
  have hA : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ A p.1) (q, z) :=
    ContDiffAt.comp (f := fun p : ℝ × ℝ ↦ p.1) (g := A)
      (q, z) (contDiffAt_A hq hq1) contDiffAt_fst
  have hnumcd : ContDiffAt ℝ ⊤
      (fun p : ℝ × ℝ ↦ p.2 - p.1 ^ 2) (q, z) :=
    contDiffAt_snd.sub (contDiffAt_fst.pow 2)
  have hdencd : ContDiffAt ℝ ⊤
      (fun p : ℝ × ℝ ↦ p.2 - 1) (q, z) :=
    contDiffAt_snd.sub contDiffAt_const
  have hlogarg := (hnumcd.div hdencd hden).log harg
  have hsnd : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) (q, z) := contDiffAt_snd
  have hlogz := hsnd.log (by linarith : z ≠ 0)
  have hD := (contDiffAt_scaledD (by linarith : q ≠ -1)).comp
    (q, z) contDiffAt_fst
  exact (hA.mul hlogarg).sub hlogz |>.sub hD
theorem hasDerivAt_scaledInnerResidual_right {q z : ℝ}
    (hz0 : 0 < z) (hqz : q ^ 2 < z) (hz1 : z < 1) :
    HasDerivAt (fun w : ℝ ↦ scaledInnerResidual (q, w))
      (scaledInnerPartialZ q z) z := by
  have hnum : z - q ^ 2 ≠ 0 := (sub_pos.mpr hqz).ne'
  have hden : 1 - z ≠ 0 := (sub_pos.mpr hz1).ne'
  have harg : (z - q ^ 2) / (1 - z) ≠ 0 := div_ne_zero hnum hden
  have hn := (hasDerivAt_id z).sub_const (q ^ 2)
  have hd := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)
  have hlog := (hn.div hd hden).log harg
  have hmain := hlog.const_mul (A q)
  have hzlog := Real.hasDerivAt_log hz0.ne'
  have h := (hmain.sub hzlog).sub_const (scaledD q)
  convert! h using 1
  · rw [scaledInnerPartialZ]
    simp only [Pi.sub_apply, Pi.div_apply, id_eq]
    field_simp [hnum, hden, hz0.ne']
    ring
theorem hasDerivAt_scaledOuterResidual_right {q z : ℝ}
    (hqz : q ^ 2 < z) (hz1 : 1 < z) :
    HasDerivAt (fun w : ℝ ↦ scaledOuterResidual (q, w))
      (scaledOuterPartialZ q z) z := by
  have hnum : z - q ^ 2 ≠ 0 := (sub_pos.mpr hqz).ne'
  have hden : z - 1 ≠ 0 := (sub_pos.mpr hz1).ne'
  have hn := (hasDerivAt_id z).sub_const (q ^ 2)
  have hd := (hasDerivAt_id z).sub_const 1
  have harg : (z - q ^ 2) / (z - 1) ≠ 0 := div_ne_zero hnum hden
  have hlog := (hn.div hd hden).log harg
  have hmain := hlog.const_mul (A q)
  have hzlog := Real.hasDerivAt_log (by linarith : z ≠ 0)
  have h := (hmain.sub hzlog).sub_const (scaledD q)
  convert! h using 1
  · rw [scaledOuterPartialZ]
    simp only [Pi.div_apply, id_eq]
    field_simp [hnum, hden, (by linarith : z ≠ 0)]
theorem hasDerivAt_scaledInnerResidual_left {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hqz : q ^ 2 < z) (hz1 : z < 1) :
    HasDerivAt (fun r : ℝ ↦ scaledInnerResidual (r, z))
      (scaledInnerPartialQ q z) q := by
  have hnum : z - q ^ 2 ≠ 0 := (sub_pos.mpr hqz).ne'
  have hden : 1 - z ≠ 0 := (sub_pos.mpr hz1).ne'
  have harg : (z - q ^ 2) / (1 - z) ≠ 0 := div_ne_zero hnum hden
  have hn : HasDerivAt (fun r : ℝ ↦ z - r ^ 2) (-2 * q) q := by
    convert! (hasDerivAt_const q z).sub ((hasDerivAt_id q).pow 2) using 1
    simp
  have hquot := hn.div_const (1 - z)
  have hlog := hquot.log harg
  have hmain := (hasDerivAt_A hq hq1).mul hlog
  have h := (hmain.sub_const (Real.log z)).sub
    (hasDerivAt_scaledD (by linarith : q ≠ -1))
  convert! h using 1
  · rw [scaledInnerPartialQ]
    field_simp [hnum, hden]
    ring
theorem hasDerivAt_scaledOuterResidual_left {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hqz : q ^ 2 < z) (hz1 : 1 < z) :
    HasDerivAt (fun r : ℝ ↦ scaledOuterResidual (r, z))
      (scaledOuterPartialQ q z) q := by
  have hnum : z - q ^ 2 ≠ 0 := (sub_pos.mpr hqz).ne'
  have hden : z - 1 ≠ 0 := (sub_pos.mpr hz1).ne'
  have harg : (z - q ^ 2) / (z - 1) ≠ 0 := div_ne_zero hnum hden
  have hn : HasDerivAt (fun r : ℝ ↦ z - r ^ 2) (-2 * q) q := by
    convert! (hasDerivAt_const q z).sub ((hasDerivAt_id q).pow 2) using 1
    simp
  have hquot := hn.div_const (z - 1)
  have hlog := hquot.log harg
  have hmain := (hasDerivAt_A hq hq1).mul hlog
  have h := (hmain.sub_const (Real.log z)).sub
    (hasDerivAt_scaledD (by linarith : q ≠ -1))
  convert! h using 1
  · rw [scaledOuterPartialQ]
    field_simp [hnum, hden]
    ring
theorem zPlus_sq_q_lt {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    q ^ 2 < zPlus q := by
  rw [zPlus, pow_two]
  exact mul_lt_mul_of_pos_left
    ((q_lt_one_of_pos_le_qSoft hq hqs.le).trans (uPlus_spec hq hqs).1) hq
theorem zMinus_sq_q_lt {q : ℝ} (hq : 0 < q) (hqs : q ≤ qSoft) :
    q ^ 2 < zMinus q := by
  rw [zMinus, pow_two]
  exact mul_lt_mul_of_pos_left
    ((q_lt_one_of_pos_le_qSoft hq hqs).trans (one_lt_inv_q hq
      (q_lt_one_of_pos_le_qSoft hq hqs)) |>.trans (uMinus_spec hq hqs).1) hq
theorem scaledInnerPartialZ_zPlus_eq {q : ℝ} (hq : 0 < q)
    (hqs : q < qSoft) :
    scaledInnerPartialZ q (zPlus q) = innerPartialU q (uPlus q) / q := by
  have hu0 : uPlus q ≠ 0 :=
    ((show (0 : ℝ) < 1 by norm_num).trans (uPlus_spec hq hqs).1).ne'
  have huq : uPlus q - q ≠ 0 := by
    have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
    exact (sub_pos.mpr (hq1.trans (uPlus_spec hq hqs).1)).ne'
  have hqu : 1 - q * uPlus q ≠ 0 := by
    have hlt := (uPlus_spec hq hqs).2.1
    have := mul_lt_mul_of_pos_left hlt hq
    rw [mul_inv_cancel₀ hq.ne'] at this
    linarith
  rw [scaledInnerPartialZ, zPlus, innerPartialU, innerNumerator, exteriorB]
  field_simp [hq.ne', hu0, huq, hqu]
  ring
theorem scaledOuterPartialZ_zMinus_eq {q : ℝ} (hq : 0 < q)
    (hqs : q ≤ qSoft) :
    scaledOuterPartialZ q (zMinus q) = outerPartialU q (uMinus q) / q := by
  have hu0 : uMinus q ≠ 0 :=
    ((inv_pos.mpr hq).trans (uMinus_spec hq hqs).1).ne'
  have huq : uMinus q - q ≠ 0 := by
    have hq1 := q_lt_one_of_pos_le_qSoft hq hqs
    exact (sub_pos.mpr (hq1.trans (one_lt_inv_q hq hq1) |>.trans
      (uMinus_spec hq hqs).1)).ne'
  have hqu : q * uMinus q - 1 ≠ 0 := by
    have hlt := (uMinus_spec hq hqs).1
    have := mul_lt_mul_of_pos_left hlt hq
    rw [mul_inv_cancel₀ hq.ne'] at this
    linarith
  rw [scaledOuterPartialZ, zMinus, outerPartialU]
  field_simp [hq.ne', hu0, huq, hqu]
  ring
theorem hasDerivAt_zPlus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    HasDerivAt zPlus (scaledZPlusSlope q) q := by
  have hz : HasDerivAt zPlus
      (uPlus q + q * uPlusSlopeFormula q) q := by
    have hu : HasDerivAt uPlus (uPlusSlope q) q := by
      simpa only [uPlusSlope] using! hasDerivAt_uPlus hq hqs
    rw [uPlusSlope_eq_formula hq hqs] at hu
    simpa only [zPlus, one_mul] using! (hasDerivAt_id q).mul hu
  have hzp0 := zPlus_pos hq hqs
  have hzq := zPlus_sq_q_lt hq hqs
  have hz1 := zPlus_lt_one hq hqs
  have hf : HasFDerivAt scaledInnerResidual
      (fderiv ℝ scaledInnerResidual (q, zPlus q)) (q, zPlus q) :=
    ((contDiffAt_scaledInnerResidual hq
      (q_lt_one_of_pos_le_qSoft hq hqs.le) hzp0 hzq hz1).differentiableAt
      (by simp)).hasFDerivAt
  have hx := hasDerivAt_scaledInnerResidual_left hq
    (q_lt_one_of_pos_le_qSoft hq hqs.le) hzq hz1
  have hy := hasDerivAt_scaledInnerResidual_right hzp0 hzq hz1
  have heq : (fun r : ℝ ↦ scaledInnerResidual (r, zPlus r)) =ᶠ[𝓝 q]
      fun _ ↦ scaledInnerResidual (q, zPlus q) := by
    filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqs] with r hr0 hrs
    rw [scaledInnerResidual_eq_scaledResidual (zPlus_lt_one hr0 hrs),
      scaledResidual_zPlus hr0 hrs,
      scaledInnerResidual_eq_scaledResidual hz1,
      scaledResidual_zPlus hq hqs]
  have hvertical : scaledInnerPartialZ q (zPlus q) ≠ 0 := by
    rw [scaledInnerPartialZ_zPlus_eq hq hqs]
    exact div_ne_zero (innerPartialU_uPlus_pos hq hqs).ne' hq.ne'
  have hslope' := implicit_derivative_eq hf hx hy hz rfl heq hvertical
  convert! hz using 1
  rw [scaledZPlusSlope, hslope']
theorem hasDerivAt_zMinus {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    HasDerivAt zMinus (scaledZMinusSlope q) q := by
  have hz : HasDerivAt zMinus
      (uMinus q + q * uMinusSlopeFormula q) q := by
    have hu : HasDerivAt uMinus (uMinusSlope q) q := by
      simpa only [uMinusSlope] using! hasDerivAt_uMinus hq hqs
    rw [uMinusSlope_eq_formula hq hqs] at hu
    simpa only [zMinus, one_mul] using! (hasDerivAt_id q).mul hu
  have hz1 := one_lt_zMinus hq hqs.le
  have hzq := zMinus_sq_q_lt hq hqs.le
  have hf : HasFDerivAt scaledOuterResidual
      (fderiv ℝ scaledOuterResidual (q, zMinus q)) (q, zMinus q) :=
    ((contDiffAt_scaledOuterResidual hq
      (q_lt_one_of_pos_le_qSoft hq hqs.le) hzq hz1).differentiableAt
      (by simp)).hasFDerivAt
  have hx := hasDerivAt_scaledOuterResidual_left hq
    (q_lt_one_of_pos_le_qSoft hq hqs.le) hzq hz1
  have hy := hasDerivAt_scaledOuterResidual_right hzq hz1
  have heq : (fun r : ℝ ↦ scaledOuterResidual (r, zMinus r)) =ᶠ[𝓝 q]
      fun _ ↦ scaledOuterResidual (q, zMinus q) := by
    filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqs] with r hr0 hrs
    rw [scaledOuterResidual_eq_scaledResidual (one_lt_zMinus hr0 hrs.le),
      scaledResidual_zMinus hr0 hrs.le,
      scaledOuterResidual_eq_scaledResidual hz1,
      scaledResidual_zMinus hq hqs.le]
  have hvertical : scaledOuterPartialZ q (zMinus q) ≠ 0 := by
    rw [scaledOuterPartialZ_zMinus_eq hq hqs.le]
    exact div_ne_zero (outerPartialU_uMinus_neg hq hqs.le).ne hq.ne'
  have hslope := implicit_derivative_eq hf hx hy hz rfl heq hvertical
  convert! hz using 1
  rw [scaledZMinusSlope, hslope]
theorem hasDerivAt_scaledH {q : ℝ} (hq : q ≠ -1) :
    HasDerivAt scaledH (scaledHprime q) q := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hq
    linarith
  unfold scaledH scaledHprime
  have h := (hasDerivAt_const q (2 : ℝ)).div
    (((hasDerivAt_const q (1 : ℝ)).add (hasDerivAt_id q)).pow 2)
      (pow_ne_zero 2 hden)
  convert! h using 1
  simp only [Pi.pow_apply, Pi.add_apply, id_eq]
  field_simp [hden]
  ring
theorem hasDerivAt_scaledK {q : ℝ} (hq : q ≠ -1) :
    HasDerivAt scaledK (scaledKprime q) q := by
  have hden : 1 + q ≠ 0 := by
    intro h
    apply hq
    linarith
  unfold scaledK scaledKprime
  have hnum := (hasDerivAt_id q).pow 2 |>.const_mul 2
  have hdenD := ((hasDerivAt_const q (1 : ℝ)).add (hasDerivAt_id q)).pow 2
  have h := hnum.div hdenD (pow_ne_zero 2 hden)
  convert! h using 1
  simp only [Pi.pow_apply, Pi.add_apply, id_eq]
  field_simp [hden]
  ring
theorem LambdaDerivativeFormula_eq_scaled {q : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) :
    LambdaDerivativeFormula q = scaledLambdaDerivativeFormula q := by
  have hevent : Lambda =ᶠ[𝓝 q]
      fun r ↦ scaledLambdaExpression r (zPlus r) (zMinus r) := by
    filter_upwards [Ioi_mem_nhds hq, Iio_mem_nhds hqs] with r hr0 hrs
    exact Lambda_eq_scaledLambdaExpression hr0 hrs
  have hzp := hasDerivAt_zPlus hq hqs
  have hzm := hasDerivAt_zMinus hq hqs
  have hh := hasDerivAt_scaledH (by linarith : q ≠ -1)
  have hk := hasDerivAt_scaledK (by linarith : q ≠ -1)
  have hdiff := hzm.sub hzp
  have hinvm := hasDerivAt_inv
    ((show (0 : ℝ) < 1 by norm_num).trans (one_lt_zMinus hq hqs.le)).ne' |>.comp q hzm
  have hinvp := hasDerivAt_inv (ne_of_gt (zPlus_pos hq hqs)) |>.comp q hzp
  have hscaled : HasDerivAt
      (fun r ↦ scaledLambdaExpression r (zPlus r) (zMinus r))
      (scaledLambdaDerivativeFormula q) q := by
    have hmain := hh.mul hdiff
    have hsmall := hk.mul (hinvm.sub hinvp)
    have hsum := hmain.add hsmall
    convert! hsum using 1
    funext r
    simp only [scaledLambdaExpression, scaledH, scaledK, Pi.add_apply,
      Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
    ring
    unfold scaledLambdaDerivativeFormula
    simp only [Pi.sub_apply, Function.comp_apply]
    ring
  have hLambda : HasDerivAt Lambda (scaledLambdaDerivativeFormula q) q :=
    hscaled.congr_of_eventuallyEq hevent
  have horig := hasDerivAt_Lambda hq hqs
  rw [LambdaDerivative_eq_formula hq hqs] at horig
  exact horig.unique hLambda
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
theorem scaledInnerResidual_eq_exteriorFunction_div {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hqz : q < z) (hz1 : z < 1) :
    scaledInnerResidual (q, z) = exteriorFunction q (z / q) := by
  have hu0 : 0 < z / q := div_pos (hq.trans hqz) hq
  have hqu : q < z / q := by
    rw [lt_div_iff₀ hq]
    nlinarith
  have hpole : q * (z / q) ≠ 1 := by
    rw [mul_div_cancel₀ _ hq.ne']
    exact hz1.ne
  rw [scaledInnerResidual_eq_scaledResidual hz1]
  convert! scaledResidual_mul_eq_exteriorFunction hq hq1 hu0 hqu hpole using 1
  field_simp [hq.ne']
theorem scaledOuterResidual_eq_exteriorFunction_div {q z : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hz1 : 1 < z) :
    scaledOuterResidual (q, z) = exteriorFunction q (z / q) := by
  have hu0 : 0 < z / q := div_pos (by linarith) hq
  have hqu : q < z / q := by
    rw [lt_div_iff₀ hq]
    nlinarith
  have hpole : q * (z / q) ≠ 1 := by
    rw [mul_div_cancel₀ _ hq.ne']
    exact hz1.ne'
  rw [scaledOuterResidual_eq_scaledResidual hz1]
  convert! scaledResidual_mul_eq_exteriorFunction hq hq1 hu0 hqu hpole using 1
  field_simp [hq.ne']
theorem exteriorFunction_inner_neg_before_uPlus {q u : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) (hu1 : 1 < u)
    (huq : u < q⁻¹) (huplus : u < uPlus q) :
    exteriorFunction q u < 0 := by
  have hroot : exteriorFunction q (uPlus q) = 0 :=
    exteriorEquation_iff_exteriorFunction_eq_zero.1 (uPlus_spec hq hqs).2.2
  rcases le_total u (innerCritical q) with huc | hcu
  · have hanti := exteriorFunction_strictAntiOn_one_critical hq hqs
      ⟨le_rfl, (innerCritical_gt_one hq hqs).le⟩ ⟨hu1.le, huc⟩ hu1
    rw [exteriorFunction_one (q_lt_one_of_pos_le_qSoft hq hqs.le)] at hanti
    exact hanti
  · have hmono := exteriorFunction_strictMonoOn_after_critical hq hqs
      ⟨hcu, huq⟩
      ⟨(innerCritical_lt_uPlus hq hqs).le, (uPlus_spec hq hqs).2.1⟩ huplus
    rwa [hroot] at hmono
theorem exteriorFunction_inner_pos_after_uPlus {q u : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) (huq : u < q⁻¹)
    (hplusu : uPlus q < u) :
    0 < exteriorFunction q u := by
  have hroot : exteriorFunction q (uPlus q) = 0 :=
    exteriorEquation_iff_exteriorFunction_eq_zero.1 (uPlus_spec hq hqs).2.2
  have hmono := exteriorFunction_strictMonoOn_after_critical hq hqs
    ⟨(innerCritical_lt_uPlus hq hqs).le, (uPlus_spec hq hqs).2.1⟩
    ⟨(innerCritical_lt_uPlus hq hqs).trans hplusu |>.le, huq⟩ hplusu
  rwa [hroot] at hmono
theorem scaledInnerResidual_neg_imp_lt_zPlus {q a : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) (hqa : q < a) (ha1 : a < 1)
    (hneg : scaledInnerResidual (q, a) < 0) :
    a < zPlus q := by
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hu1 : 1 < a / q := (lt_div_iff₀ hq).2 (by simpa using! hqa)
  have huq : a / q < q⁻¹ := by
    rw [← one_div, div_lt_div_iff_of_pos_right hq]
    exact ha1
  by_contra hn
  have hle : zPlus q ≤ a := le_of_not_gt hn
  have huple : uPlus q ≤ a / q := by
    rw [zPlus] at hle
    exact (le_div_iff₀ hq).2 (by simpa [mul_comm] using! hle)
  rcases huple.eq_or_lt with heq | hlt
  · have hzero : exteriorFunction q (a / q) = 0 := by
      rw [← heq]
      exact exteriorEquation_iff_exteriorFunction_eq_zero.1
        (uPlus_spec hq hqs).2.2
    rw [scaledInnerResidual_eq_exteriorFunction_div hq hq1 hqa ha1,
      hzero] at hneg
    exact lt_irrefl 0 hneg
  · have hpos := exteriorFunction_inner_pos_after_uPlus hq hqs huq hlt
    rw [scaledInnerResidual_eq_exteriorFunction_div hq hq1 hqa ha1] at hneg
    linarith
theorem scaledInnerResidual_pos_imp_zPlus_lt {q b : ℝ}
    (hq : 0 < q) (hqs : q < qSoft) (hqb : q < b) (hb1 : b < 1)
    (hpos : 0 < scaledInnerResidual (q, b)) :
    zPlus q < b := by
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs.le
  have hu1 : 1 < b / q := (lt_div_iff₀ hq).2 (by simpa using! hqb)
  have huq : b / q < q⁻¹ := by
    rw [← one_div, div_lt_div_iff_of_pos_right hq]
    exact hb1
  by_contra hn
  have hle : b ≤ zPlus q := le_of_not_gt hn
  have hule : b / q ≤ uPlus q := by
    rw [zPlus] at hle
    exact (div_le_iff₀ hq).2 (by simpa [mul_comm] using! hle)
  rcases hule.eq_or_lt with heq | hlt
  · have hzero : exteriorFunction q (b / q) = 0 := by
      rw [heq]
      exact exteriorEquation_iff_exteriorFunction_eq_zero.1
        (uPlus_spec hq hqs).2.2
    rw [scaledInnerResidual_eq_exteriorFunction_div hq hq1 hqb hb1,
      hzero] at hpos
    exact lt_irrefl 0 hpos
  · have hneg := exteriorFunction_inner_neg_before_uPlus hq hqs hu1 huq hlt
    rw [scaledInnerResidual_eq_exteriorFunction_div hq hq1 hqb hb1] at hpos
    linarith
theorem scaledOuterResidual_pos_imp_lt_zMinus {q a : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) (ha1 : 1 < a)
    (hpos : 0 < scaledOuterResidual (q, a)) :
    a < zMinus q := by
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs
  have huq : q⁻¹ < a / q := by
    rw [← one_div, div_lt_div_iff_of_pos_right hq]
    exact ha1
  by_contra hn
  have hle : zMinus q ≤ a := le_of_not_gt hn
  have humle : uMinus q ≤ a / q := by
    rw [zMinus] at hle
    exact (le_div_iff₀ hq).2 (by simpa [mul_comm] using! hle)
  rcases humle.eq_or_lt with heq | hlt
  · have hzero : exteriorFunction q (a / q) = 0 := by
      rw [← heq]
      exact exteriorEquation_iff_exteriorFunction_eq_zero.1
        (uMinus_spec hq hqs).2
    rw [scaledOuterResidual_eq_exteriorFunction_div hq hq1 ha1, hzero] at hpos
    exact lt_irrefl 0 hpos
  · have hanti : exteriorFunction q (a / q) < exteriorFunction q (uMinus q) :=
      exteriorFunction_strictAntiOn_outer hq hqs
        (uMinus_spec hq hqs).1 huq hlt
    have hzero := exteriorEquation_iff_exteriorFunction_eq_zero.1
      (uMinus_spec hq hqs).2
    rw [hzero] at hanti
    rw [scaledOuterResidual_eq_exteriorFunction_div hq hq1 ha1] at hpos
    linarith
theorem scaledOuterResidual_neg_imp_zMinus_lt {q b : ℝ}
    (hq : 0 < q) (hqs : q ≤ qSoft) (hb1 : 1 < b)
    (hneg : scaledOuterResidual (q, b) < 0) :
    zMinus q < b := by
  have hq1 := q_lt_one_of_pos_le_qSoft hq hqs
  have huq : q⁻¹ < b / q := by
    rw [← one_div, div_lt_div_iff_of_pos_right hq]
    exact hb1
  by_contra hn
  have hle : b ≤ zMinus q := le_of_not_gt hn
  have hule : b / q ≤ uMinus q := by
    rw [zMinus] at hle
    exact (div_le_iff₀ hq).2 (by simpa [mul_comm] using! hle)
  rcases hule.eq_or_lt with heq | hlt
  · have hzero : exteriorFunction q (b / q) = 0 := by
      rw [heq]
      exact exteriorEquation_iff_exteriorFunction_eq_zero.1
        (uMinus_spec hq hqs).2
    rw [scaledOuterResidual_eq_exteriorFunction_div hq hq1 hb1, hzero] at hneg
    exact lt_irrefl 0 hneg
  · have hanti : exteriorFunction q (uMinus q) < exteriorFunction q (b / q) :=
      exteriorFunction_strictAntiOn_outer hq hqs huq
        (uMinus_spec hq hqs).1 hlt
    have hzero := exteriorEquation_iff_exteriorFunction_eq_zero.1
      (uMinus_spec hq hqs).2
    rw [hzero] at hanti
    rw [scaledOuterResidual_eq_exteriorFunction_div hq hq1 hb1] at hneg
    linarith
theorem scaledRoots_mem_Ioo_of_endpoint_signs {q ap bp am bm : ℝ}
    (hq : 0 < q) (hqs : q < qSoft)
    (hqap : q < ap) (hapbp : ap < bp) (hbp1 : bp < 1)
    (h1am : 1 < am) (hambm : am < bm)
    (hpLo : scaledInnerResidual (q, ap) < 0)
    (hpHi : 0 < scaledInnerResidual (q, bp))
    (hmLo : 0 < scaledOuterResidual (q, am))
    (hmHi : scaledOuterResidual (q, bm) < 0) :
    zPlus q ∈ Ioo ap bp ∧ zMinus q ∈ Ioo am bm := by
  exact ⟨⟨scaledInnerResidual_neg_imp_lt_zPlus hq hqs hqap
      (hapbp.trans hbp1) hpLo,
    scaledInnerResidual_pos_imp_zPlus_lt hq hqs (hqap.trans hapbp) hbp1 hpHi⟩,
    ⟨scaledOuterResidual_pos_imp_lt_zMinus hq hqs.le h1am hmLo,
      scaledOuterResidual_neg_imp_zMinus_lt hq hqs.le
        (h1am.trans hambm) hmHi⟩⟩
end
end Erdos1038
end
