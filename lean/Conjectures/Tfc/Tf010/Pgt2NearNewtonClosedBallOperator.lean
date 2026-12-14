import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf001.SmallSetInteraction
import Conjectures.Tfc.Tf010.NearNewtonRieszMap
import Conjectures.Tfc.Tf010.NearNewtonRieszParameter
import Conjectures.Tfc.Tf010.Pgt2NearNewtonMatchedKernel
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.NewtonRepresentation
open TfcTf000.SmallSetInteraction TfcTf000.PotentialRegularity

abbrev ClosedUnitBall (N : ℕ) : Type :=
  Metric.closedBall (0 : Space N) 1

abbrev ClosedProfileSpace (N : ℕ) : Type :=
  C(ClosedUnitBall N, ℝ)

def closedRadialSubspace (N : ℕ) : ClosedSubmodule ℝ (ClosedProfileSpace N) :=
  ⨅ (x : ClosedUnitBall N) (y : ClosedUnitBall N) (_h : ‖(x : Space N)‖ = ‖(y : Space N)‖),
      (⊥ : ClosedSubmodule ℝ ℝ).comap
        ((ContinuousMap.evalCLM ℝ x : ClosedProfileSpace N →L[ℝ] ℝ) -
          (ContinuousMap.evalCLM ℝ y : ClosedProfileSpace N →L[ℝ] ℝ))

def closedBoundaryZeroSubspace (N : ℕ) : ClosedSubmodule ℝ (ClosedProfileSpace N) :=
  ⨅ (x : ClosedUnitBall N) (_h : ‖(x : Space N)‖ = 1),
      (⊥ : ClosedSubmodule ℝ ℝ).comap
        (ContinuousMap.evalCLM ℝ x : ClosedProfileSpace N →L[ℝ] ℝ)

def closedTangentSubspace (N : ℕ) : ClosedSubmodule ℝ (ClosedProfileSpace N) :=
  closedRadialSubspace N ⊓ closedBoundaryZeroSubspace N

abbrev ClosedProfileTangent (N : ℕ) : Type :=
  ↥(closedTangentSubspace N)

def closedTangentInclusion (N : ℕ) : ClosedProfileTangent N →L[ℝ] ClosedProfileSpace N :=
  (closedTangentSubspace N).toSubmodule.subtypeL

def closedProfileExtension {N : ℕ} (v : ClosedProfileSpace N) : Profile N := by
  classical
  exact fun y => if hy : y ∈ Metric.closedBall (0 : Space N) 1 then v ⟨y, hy⟩ else 0

def closedProfileDensity {N : ℕ} (v : ClosedProfileSpace N) : Profile N :=
  (Metric.ball (0 : Space N) 1).indicator (closedProfileExtension v)

def closedProfileKernelValue {N : ℕ} (alpha : ℝ)
    (v : ClosedProfileSpace N) (x : Space N) : ℝ :=
  ∫ y, ‖x - y‖ ^ (alpha - (N : ℝ)) * closedProfileDensity v y ∂lebesgue N

theorem closedProfile_tangent_properties {N : ℕ}
    (eta : ClosedProfileTangent N) :
    (∀ x y : ClosedUnitBall N, ‖(x : Space N)‖ = ‖(y : Space N)‖ →
      closedTangentInclusion N eta x = closedTangentInclusion N eta y) ∧
    (∀ x : ClosedUnitBall N, ‖(x : Space N)‖ = 1 →
      closedTangentInclusion N eta x = 0) ∧
    ContinuousOn (closedProfileExtension (closedTangentInclusion N eta))
      (Metric.closedBall (0 : Space N) 1) := by
  have hmem : (eta : ClosedProfileSpace N) ∈ closedTangentSubspace N := eta.2
  have hrad : ∀ x y : ClosedUnitBall N,
      ‖(x : Space N)‖ = ‖(y : Space N)‖ →
        (eta : ClosedProfileSpace N) x = (eta : ClosedProfileSpace N) y := by
    simpa [closedTangentSubspace, closedRadialSubspace,
      closedBoundaryZeroSubspace, sub_eq_zero] using
      (ClosedSubmodule.mem_inf.mp hmem).1
  have hbnd : ∀ x : ClosedUnitBall N, ‖(x : Space N)‖ = 1 →
      (eta : ClosedProfileSpace N) x = 0 := by
    simpa [closedBoundaryZeroSubspace] using
      (ClosedSubmodule.mem_inf.mp hmem).2
  refine ⟨?_, ?_, ?_⟩
  · exact hrad
  · exact hbnd
  · apply continuousOn_iff_continuous_restrict.mpr
    have hext : (fun x : ClosedUnitBall N =>
        closedProfileExtension (closedTangentInclusion N eta) x.1) =
        (eta : ClosedProfileSpace N) := by
      funext x
      simp only [closedProfileExtension, dif_pos x.2]
      rfl
    change Continuous (fun x : ClosedUnitBall N =>
      closedProfileExtension (closedTangentInclusion N eta) x.1)
    rw [hext]
    exact (eta : ClosedProfileSpace N).continuous

theorem closedProfile_density_inputs {N : ℕ} (v : ClosedProfileSpace N) :
    Integrable (closedProfileDensity v) (lebesgue N) ∧
    (∀ᵐ y ∂lebesgue N, ‖closedProfileDensity v y‖ ≤ ‖v‖) ∧
    (∀ y : Space N, y ∉ Metric.ball (0 : Space N) 1 →
      closedProfileDensity v y = 0) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    unfold lebesgue
    infer_instance
  have hext : ContinuousOn (closedProfileExtension v)
      (Metric.closedBall (0 : Space N) 1) := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hEq : (fun x : ClosedUnitBall N => closedProfileExtension v x.1) = v := by
      funext x
      simp only [closedProfileExtension, dif_pos x.2]
    change Continuous (fun x : ClosedUnitBall N => closedProfileExtension v x.1)
    rw [hEq]
    exact v.continuous
  have hball : ContinuousOn (closedProfileExtension v)
      (Metric.ball (0 : Space N) 1) :=
    hext.mono Metric.ball_subset_closedBall
  have hbound : ∀ y : Space N, ‖closedProfileExtension v y‖ ≤ ‖v‖ := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : Space N) 1
    · simpa only [closedProfileExtension, dif_pos hy] using v.norm_coe_le_norm ⟨y, hy⟩
    · simp only [closedProfileExtension, dif_neg hy, norm_zero]
      exact norm_nonneg v
  have hi : IntegrableOn (closedProfileExtension v) (Metric.ball (0 : Space N) 1)
      (lebesgue N) :=
    IntegrableOn.of_bound (measure_ball_lt_top (μ := lebesgue N))
      (hball.aestronglyMeasurable (μ := lebesgue N) measurableSet_ball) ‖v‖
      (Eventually.of_forall hbound)
  refine ⟨?_, Eventually.of_forall ?_, ?_⟩
  · exact (MeasureTheory.integrable_indicator_iff
      (f := closedProfileExtension v) (μ := lebesgue N) measurableSet_ball).mpr hi
  · intro y
    by_cases hy : y ∈ Metric.ball (0 : Space N) 1
    · simpa only [closedProfileDensity, Set.indicator_of_mem hy] using hbound y
    · simp only [closedProfileDensity, Set.indicator_of_notMem hy, norm_zero]
      exact norm_nonneg v
  · intro y hy
    exact Set.indicator_of_notMem hy _

theorem closedProfile_kernel_rows_continuous {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (v : ClosedProfileSpace N) :
    (∀ x : Space N, Integrable
      (fun y => ‖x - y‖ ^ (alpha - (N : ℝ)) * closedProfileDensity v y)
      (lebesgue N)) ∧ Continuous (closedProfileKernelValue alpha v) := by
  let G : ℝ := rieszConstant N alpha
  have hG : 0 < G := rieszConstant_pos ha haN
  have hinput := closedProfile_density_inputs v
  have hlocal (x : Space N) : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖closedProfileDensity v y‖ ≤ K := by
    refine ⟨1, zero_lt_one, ‖v‖, norm_nonneg v, ?_⟩
    filter_upwards [hinput.2.1] with y hy
    exact fun _ => hy
  have hrow (x : Space N) : Integrable
      (fun y => rieszKernel N alpha (x - y) * closedProfileDensity v y)
      (lebesgue N) := densityPotential_row_integrable hN ha haN hinput.1 (hlocal x)
  have hvalue (x : Space N) :
      densityPotential N alpha (closedProfileDensity v) x =
        G * closedProfileKernelValue alpha v x := by
    unfold densityPotential closedProfileKernelValue
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [rieszKernel_eq_norm_rpow haN]
    dsimp [G]
    ring
  refine ⟨?_, ?_⟩
  · intro x
    have hGamma0 : rieszConstant N alpha ≠ 0 := hG.ne'
    have hdiv := (hrow x).div_const G
    convert hdiv using 1
    funext y
    rw [rieszKernel_eq_norm_rpow haN]
    dsimp [G]
    field_simp [hGamma0] <;> ring
  · have hc : Continuous (densityPotential N alpha (closedProfileDensity v)) :=
      continuous_iff_continuousAt.mpr fun x =>
        densityPotential_continuousAt hN ha haN hinput.1 (hlocal x)
    have hfun : (fun x => densityPotential N alpha (closedProfileDensity v) x / G) =
        closedProfileKernelValue alpha v := by
      funext x
      rw [hvalue x]
      field_simp [hG.ne']
    rw [← hfun]
    exact hc.div_const G

theorem closedProfile_kernel_CLM_exists {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    ∃ K : ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N,
      ∀ (v : ClosedProfileSpace N) (x : ClosedUnitBall N),
        K v x = closedProfileKernelValue alpha v x.1 := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by
    unfold lebesgue
    infer_instance
  letI : (lebesgue N).IsOpenPosMeasure := by
    unfold lebesgue
    infer_instance
  let S : Set (Space N) := Metric.ball 0 1
  have hSf : lebesgue N S ≠ (∞ : ℝ≥0∞) := by dsimp [S]; exact measure_ball_ne_top
  have hm : 0 < (lebesgue N).real S :=
    ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne' hSf
  let G : ℝ := rieszConstant N alpha
  have hG : 0 < G := rieszConstant_pos ha haN
  let B : ℝ := |smallSetConstant N alpha| * ((lebesgue N).real S) ^ (alpha / (N : ℝ)) / G
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let L : ClosedProfileSpace N →ₗ[ℝ] ClosedProfileSpace N :=
    { toFun := fun v =>
        ⟨fun x => closedProfileKernelValue alpha v x.1,
          (closedProfile_kernel_rows_continuous hN ha haN v).2.comp continuous_subtype_val⟩
      map_add' := by
        intro v z
        ext x
        have hd : closedProfileDensity (v + z) = closedProfileDensity v + closedProfileDensity z := by
          funext y
          by_cases hy : y ∈ Metric.ball (0 : Space N) 1
          · have hyc : y ∈ Metric.closedBall (0 : Space N) 1 := Metric.ball_subset_closedBall hy
            simp only [closedProfileDensity, Set.indicator_of_mem hy,
              closedProfileExtension, dif_pos hyc, ContinuousMap.add_apply, Pi.add_apply]
          · simp only [closedProfileDensity, Set.indicator_of_notMem hy, Pi.add_apply, add_zero]
        change closedProfileKernelValue alpha (v + z) x.1 =
          closedProfileKernelValue alpha v x.1 + closedProfileKernelValue alpha z x.1
        unfold closedProfileKernelValue
        rw [hd]
        simp only [Pi.add_apply, mul_add]
        exact integral_add ((closedProfile_kernel_rows_continuous hN ha haN v).1 x.1)
          ((closedProfile_kernel_rows_continuous hN ha haN z).1 x.1)
      map_smul' := by
        intro c v
        ext x
        have hd : closedProfileDensity (c • v) = c • closedProfileDensity v := by
          funext y
          by_cases hy : y ∈ Metric.ball (0 : Space N) 1
          · have hyc : y ∈ Metric.closedBall (0 : Space N) 1 := Metric.ball_subset_closedBall hy
            simp only [closedProfileDensity, Set.indicator_of_mem hy,
              closedProfileExtension, dif_pos hyc, ContinuousMap.smul_apply, Pi.smul_apply]
          · simp only [closedProfileDensity, Set.indicator_of_notMem hy, Pi.smul_apply, smul_zero]
        change closedProfileKernelValue alpha (c • v) x.1 = c * closedProfileKernelValue alpha v x.1
        unfold closedProfileKernelValue
        rw [hd, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  have hbound (v : ClosedProfileSpace N) : ‖L v‖ ≤ B * ‖v‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hB (norm_nonneg v))).mpr
    intro x
    have hv := closedProfile_density_inputs v
    have hrow := densityPotential_row_bound hN ha haN measurableSet_ball hSf hm
      hv.1.aestronglyMeasurable (Eventually.of_forall hv.2.2) (norm_nonneg v) hv.2.1 x.1
    have heq : densityPotential N alpha (closedProfileDensity v) x.1 =
        G * closedProfileKernelValue alpha v x.1 := by
      unfold densityPotential closedProfileKernelValue
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [rieszKernel_eq_norm_rpow haN]
      dsimp [G]
      ring
    change ‖closedProfileKernelValue alpha v x.1‖ ≤ B * ‖v‖
    have hn : G * ‖closedProfileKernelValue alpha v x.1‖ ≤
        ‖v‖ * |smallSetConstant N alpha| * ((lebesgue N).real S) ^ (alpha / (N : ℝ)) := by
      calc
        _ = ‖densityPotential N alpha (closedProfileDensity v) x.1‖ := by
          rw [heq, norm_mul, Real.norm_of_nonneg hG.le]
        _ ≤ ‖v‖ * smallSetConstant N alpha * ((lebesgue N).real S) ^ (alpha / (N : ℝ)) := hrow.2
        _ ≤ _ := by
          gcongr
          exact le_abs_self _
    calc
      _ ≤ (‖v‖ * |smallSetConstant N alpha| *
          ((lebesgue N).real S) ^ (alpha / (N : ℝ))) / G := by
        apply (le_div_iff₀ hG).mpr
        simpa only [mul_comm G] using hn
      _ = B * ‖v‖ := by dsimp [B]; ring
  refine ⟨L.mkContinuous B hbound, ?_⟩
  intro v x
  rfl

def closedProfileKernelCLM (N : ℕ) (alpha : ℝ) :
    ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N :=
  if h : 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) then
      Classical.choose (closedProfile_kernel_CLM_exists h.1 h.2.1 h.2.2)
    else 0

theorem closedProfileKernelCLM_apply {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (v : ClosedProfileSpace N) (x : ClosedUnitBall N) :
    closedProfileKernelCLM N alpha v x = closedProfileKernelValue alpha v x.1 := by
  have h : 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) := ⟨hN, ha, haN⟩
  rw [closedProfileKernelCLM, dif_pos h]
  exact Classical.choose_spec (closedProfile_kernel_CLM_exists hN ha haN) v x

theorem closedProfileKernelCLM_compact {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
    IsCompactOperator (closedProfileKernelCLM N alpha) := by
  let K := closedProfileKernelCLM N alpha
  let G : ℝ := rieszConstant N alpha
  have hG : 0 < G := rieszConstant_pos ha haN
  let rho : Profile N := closedProfileDensity (ContinuousMap.const (ClosedUnitBall N) (1 : ℝ))
  have hrho : Integrable rho (lebesgue N) := (closedProfile_density_inputs _).1
  have hrho0 : ∀ y, 0 ≤ rho y := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : Space N) 1
    · have hyc := Metric.ball_subset_closedBall hy
      simp only [rho, closedProfileDensity, Set.indicator_of_mem hy,
        closedProfileExtension, dif_pos hyc, ContinuousMap.const_apply, zero_le_one]
    · simp only [rho, closedProfileDensity, Set.indicator_of_notMem hy, le_refl]
  have hdom (v : ClosedProfileSpace N) (hv : ‖v‖ ≤ 1) (y : Space N) :
      ‖closedProfileDensity v y‖ ≤ rho y := by
    by_cases hy : y ∈ Metric.ball (0 : Space N) 1
    · have hyc := Metric.ball_subset_closedBall hy
      simpa only [rho, closedProfileDensity, Set.indicator_of_mem hy,
        closedProfileExtension, dif_pos hyc, ContinuousMap.const_apply] using
          (v.norm_coe_le_norm ⟨y, hyc⟩).trans hv
    · simp only [rho, closedProfileDensity, Set.indicator_of_notMem hy, norm_zero, le_refl]
  have hnormized (v : ClosedProfileSpace N) (x : ClosedUnitBall N) :
      densityPotential N alpha (closedProfileDensity v) x.1 = G * K v x := by
    change densityPotential N alpha (closedProfileDensity v) x.1 =
      G * closedProfileKernelCLM N alpha v x
    rw [closedProfileKernelCLM_apply hN ha haN]
    unfold densityPotential closedProfileKernelValue
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [rieszKernel_eq_norm_rpow haN]
    dsimp [G]
    ring
  let H := (ContinuousMap.linearIsometryBoundedOfCompact (ClosedUnitBall N) ℝ ℝ :
    ClosedProfileSpace N ≃ₗᵢ[ℝ] BoundedContinuousFunction (ClosedUnitBall N) ℝ).toHomeomorph
  let S : Set (ClosedProfileSpace N) := Metric.closedBall 0 1
  let A : Set (BoundedContinuousFunction (ClosedUnitBall N) ℝ) := H '' (K '' S)
  have hequi : Equicontinuous ((↑) : A → ClosedUnitBall N → ℝ) := by
    intro z
    apply Metric.equicontinuousAt_iff_right.mpr
    intro epsilon hepsilon
    let M : ℝ := kernelMassOne N alpha
    have hM : 0 ≤ M := kernelMassOne_nonneg ha haN
    have ht : Tendsto (fun d : ℝ => d ^ alpha * M) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun d : ℝ => d ^ alpha * M) :=
        (Real.continuous_rpow_const ha.le).mul_const M
      simpa only [Real.zero_rpow ha.ne', zero_mul] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hsmall : ∀ᶠ d : ℝ in 𝓝 0, d ^ alpha * M < G * epsilon / 4 :=
      (tendsto_order.mp ht).2 _ (by positivity)
    obtain ⟨b, hb, hbs⟩ := Metric.mem_nhds_iff.mp hsmall
    let d : ℝ := min 1 (b / 2)
    have hd : 0 < d := by dsimp [d]; positivity
    have hd1 : d ≤ 1 := min_le_left _ _
    have hdb : d < b := by
      dsimp [d]
      linarith [min_le_right (1 : ℝ) (b / 2)]
    have hdsmall : d ^ alpha * M < G * epsilon / 4 :=
      hbs (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hd.le] using hdb)
    let C : ℝ := G * d ^ (alpha - (N : ℝ))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let F : Space N → Space N → ℝ := fun x y =>
      ‖clippedKernel N alpha d (x - y) - clippedKernel N alpha d (z.1 - y)‖ * rho y
    let D : Space N → ℝ := fun x => ∫ y, F x y ∂lebesgue N
    have hFm (x : Space N) : AEStronglyMeasurable (F x) (lebesgue N) := by
      exact (((clippedKernel_continuous hd).comp (continuous_const.sub continuous_id)).sub
        ((clippedKernel_continuous hd).comp (continuous_const.sub continuous_id))).norm.aestronglyMeasurable.mul
          hrho.aestronglyMeasurable
    have hFbound (x y : Space N) : ‖F x y‖ ≤ 2 * C * rho y := by
      dsimp only [F]
      rw [norm_mul, norm_norm, Real.norm_of_nonneg (hrho0 y)]
      have h1 : |clippedKernel N alpha d (x - y)| ≤
          rieszConstant N alpha * d ^ (alpha - (N : ℝ)) := by
        simpa only [Real.norm_eq_abs] using clippedKernel_norm_le ha haN hd (x - y)
      have h2 : |clippedKernel N alpha d (z.1 - y)| ≤
          rieszConstant N alpha * d ^ (alpha - (N : ℝ)) := by
        simpa only [Real.norm_eq_abs] using clippedKernel_norm_le ha haN hd (z.1 - y)
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le (clippedKernel N alpha d (x - y))
          (clippedKernel N alpha d (z.1 - y))).trans
          (by dsimp [C, G]; linarith)) (hrho0 y)
    have hBi : Integrable (fun y => 2 * C * rho y) (lebesgue N) := by
      convert hrho.const_mul (2 * C) using 1 <;> rfl
    have hDi (x : Space N) : Integrable (F x) (lebesgue N) :=
      hBi.mono' (hFm x) (Eventually.of_forall (hFbound x))
    have hDc : Continuous D := MeasureTheory.continuous_of_dominated hFm
      (fun x => Eventually.of_forall (hFbound x)) hBi
      (Eventually.of_forall fun y =>
        (((clippedKernel_continuous hd).comp (continuous_id.sub continuous_const)).sub
          continuous_const).norm.mul continuous_const)
    have hDz : D z.1 = 0 := by simp only [D, F, sub_self, norm_zero, zero_mul, integral_zero]
    have hDn : ∀ᶠ x : ClosedUnitBall N in 𝓝 z, D x.1 < G * epsilon / 2 := by
      apply (isOpen_lt (hDc.comp continuous_subtype_val) continuous_const).mem_nhds
      change D z.1 < G * epsilon / 2
      rw [hDz]
      positivity
    have hxn : ∀ᶠ x : ClosedUnitBall N in 𝓝 z, dist x.1 z.1 < 1 := by
      simpa only [Metric.mem_ball] using
        (continuous_subtype_val.tendsto z).eventually (Metric.ball_mem_nhds z.1 zero_lt_one)
    filter_upwards [hDn, hxn] with x hxD hxz
    intro f
    rcases f.2 with ⟨g, ⟨v, hv, rfl⟩, hf⟩
    have hfval (y : ClosedUnitBall N) : f.1 y = (K v) y := by
      have hval := congrArg (fun w : BoundedContinuousFunction (ClosedUnitBall N) ℝ => w y) hf
      change (ContinuousMap.linearIsometryBoundedOfCompact (ClosedUnitBall N) ℝ ℝ (K v)) y =
        f.1 y at hval
      simpa only [ContinuousMap.linearIsometryBoundedOfCompact_apply_apply] using hval.symm
    rw [hfval z, hfval x]
    have hvn : ‖v‖ ≤ 1 := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hv
    have hvi := (closedProfile_density_inputs v).1
    have hvbound : ∀ᵐ y ∂lebesgue N, ‖closedProfileDensity v y‖ ≤ 1 :=
      Eventually.of_forall fun y => by
        by_cases hy : y ∈ Metric.ball (0 : Space N) 1
        · simpa only [rho, closedProfileDensity, Set.indicator_of_mem hy,
            closedProfileExtension, dif_pos (Metric.ball_subset_closedBall hy), ContinuousMap.const_apply]
            using hdom v hvn y
        · simp only [closedProfileDensity, Set.indicator_of_notMem hy, norm_zero, zero_le_one]
    have helocal : ∀ᵐ y ∂lebesgue N,
        y ∈ Metric.ball z.1 2 → ‖closedProfileDensity v y‖ ≤ 1 := by
      filter_upwards [hvbound] with y hy
      exact fun _ => hy
    have hex := densityPotential_clipped_error hN ha haN hvi (by norm_num : 0 < (2 : ℝ))
      zero_le_one helocal hd (by simpa using hd1)
      (by simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0)] using hxz)
    have hez := densityPotential_clipped_error hN ha haN hvi (by norm_num : 0 < (2 : ℝ))
      zero_le_one helocal hd (by simpa using hd1)
      (by simp : dist z.1 z.1 < (2 : ℝ) / 2)
    have hrowx := clippedPotential_row_integrable ha haN hd hvi x.1
    have hrowz := clippedPotential_row_integrable ha haN hd hvi z.1
    have hidiff : Integrable (fun y =>
        (clippedKernel N alpha d (x.1 - y) - clippedKernel N alpha d (z.1 - y)) *
          closedProfileDensity v y) (lebesgue N) := by
      convert hrowx.sub hrowz using 1
      funext y
      dsimp
      ring
    have heq : clippedPotential N alpha d (closedProfileDensity v) x.1 -
        clippedPotential N alpha d (closedProfileDensity v) z.1 =
        ∫ y, (clippedKernel N alpha d (x.1 - y) - clippedKernel N alpha d (z.1 - y)) *
          closedProfileDensity v y ∂lebesgue N := by
      unfold clippedPotential
      rw [← integral_sub hrowx hrowz]
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    have hclip : ‖clippedPotential N alpha d (closedProfileDensity v) x.1 -
        clippedPotential N alpha d (closedProfileDensity v) z.1‖ ≤ D x.1 := by
      rw [heq]
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono hidiff.norm (hDi x.1)
      intro y
      change ‖(clippedKernel N alpha d (x.1 - y) -
        clippedKernel N alpha d (z.1 - y)) * closedProfileDensity v y‖ ≤
        ‖clippedKernel N alpha d (x.1 - y) - clippedKernel N alpha d (z.1 - y)‖ * rho y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hdom v hvn y) (norm_nonneg _)
    have hP : ‖densityPotential N alpha (closedProfileDensity v) x.1 -
        densityPotential N alpha (closedProfileDensity v) z.1‖ < G * epsilon := by
      calc
        _ ≤ ‖densityPotential N alpha (closedProfileDensity v) x.1 -
              clippedPotential N alpha d (closedProfileDensity v) x.1‖ +
            ‖clippedPotential N alpha d (closedProfileDensity v) x.1 -
              clippedPotential N alpha d (closedProfileDensity v) z.1‖ +
            ‖clippedPotential N alpha d (closedProfileDensity v) z.1 -
              densityPotential N alpha (closedProfileDensity v) z.1‖ := by
          calc
            _ = ‖(densityPotential N alpha (closedProfileDensity v) x.1 -
                clippedPotential N alpha d (closedProfileDensity v) x.1) +
              (clippedPotential N alpha d (closedProfileDensity v) x.1 -
                clippedPotential N alpha d (closedProfileDensity v) z.1) +
              (clippedPotential N alpha d (closedProfileDensity v) z.1 -
                densityPotential N alpha (closedProfileDensity v) z.1)‖ := by congr 1; ring
            _ ≤ _ :=
              (norm_add_le
                ((densityPotential N alpha (closedProfileDensity v) x.1 -
                    clippedPotential N alpha d (closedProfileDensity v) x.1) +
                  (clippedPotential N alpha d (closedProfileDensity v) x.1 -
                    clippedPotential N alpha d (closedProfileDensity v) z.1))
                (clippedPotential N alpha d (closedProfileDensity v) z.1 -
                  densityPotential N alpha (closedProfileDensity v) z.1)).trans
                (add_le_add_left
                  (norm_add_le
                    (densityPotential N alpha (closedProfileDensity v) x.1 -
                      clippedPotential N alpha d (closedProfileDensity v) x.1)
                    (clippedPotential N alpha d (closedProfileDensity v) x.1 -
                      clippedPotential N alpha d (closedProfileDensity v) z.1))
                  ‖clippedPotential N alpha d (closedProfileDensity v) z.1 -
                    densityPotential N alpha (closedProfileDensity v) z.1‖)
        _ ≤ 2 * (d ^ alpha * M) + D x.1 := by
          have herrorx : ‖densityPotential N alpha (closedProfileDensity v) x.1 -
              clippedPotential N alpha d (closedProfileDensity v) x.1‖ ≤ d ^ alpha * M := by
            simpa only [one_mul, M] using hex.2
          have herrorz : ‖clippedPotential N alpha d (closedProfileDensity v) z.1 -
              densityPotential N alpha (closedProfileDensity v) z.1‖ ≤ d ^ alpha * M := by
            rw [norm_sub_rev (clippedPotential N alpha d (closedProfileDensity v) z.1)
              (densityPotential N alpha (closedProfileDensity v) z.1)]
            simpa only [one_mul, M] using hez.2
          calc
            _ ≤ (d ^ alpha * M) + D x.1 + (d ^ alpha * M) := by
              exact add_le_add (add_le_add herrorx hclip) herrorz
            _ = _ := by ring
        _ < G * epsilon := by linarith
    change dist (K v z) (K v x) < epsilon
    rw [dist_eq_norm, norm_sub_rev]
    have hnorm : ‖densityPotential N alpha (closedProfileDensity v) x.1 -
        densityPotential N alpha (closedProfileDensity v) z.1‖ = G * ‖K v x - K v z‖ := by
      rw [hnormized v x, hnormized v z, ← mul_sub, norm_mul, Real.norm_of_nonneg hG.le]
    rw [hnorm] at hP
    exact lt_of_mul_lt_mul_left hP hG.le
  have hbounded : ∀ (f : BoundedContinuousFunction (ClosedUnitBall N) ℝ) (x : ClosedUnitBall N),
      f ∈ A → f x ∈ Metric.closedBall (0 : ℝ) ‖K‖ := by
    intro f x hf
    rcases hf with ⟨g, ⟨v, hv, rfl⟩, rfl⟩
    have hvn : ‖v‖ ≤ 1 := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hv
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖K v x‖ ≤ ‖K‖
    exact (K v).norm_coe_le_norm x |>.trans
      ((K.le_opNorm v).trans (by nlinarith [norm_nonneg K]))
  have hc : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℝ) ‖K‖) (isCompact_closedBall _ _) A hbounded hequi
  change IsCompactOperator K.toLinearMap
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall K.toLinearMap zero_lt_one).mpr
  change IsCompact (closure (K '' S))
  have heq : H.symm '' closure A = closure (K '' S) := by
    change H.symm '' closure (H '' (K '' S)) = closure (K '' S)
    rw [← H.image_closure]
    simp only [Set.image_image, Function.comp_def, Homeomorph.symm_apply_apply, Set.image_id']
  rw [← heq]
  exact hc.image H.symm.continuous

private theorem closedProfileKernelCLM_bare_parameter_estimate {N : ℕ} (hN : 1 ≤ N)
    {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (hce : c ≤ e)
    (heb : e < b) (hbN : b < (N : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
      ‖rieszConstant N alpha • closedProfileKernelCLM N alpha -
        rieszConstant N beta • closedProfileKernelCLM N beta‖ ≤
          B * |alpha - beta| := by
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  let S : Set (Space N) := Metric.ball 0 1
  let rho : Profile N := closedProfileDensity (ContinuousMap.const (ClosedUnitBall N) (1 : ℝ))
  have hrho := closedProfile_density_inputs (ContinuousMap.const (ClosedUnitBall N) (1 : ℝ))
  have hRhoBound : ∀ᵐ y ∂lebesgue N, ‖rho y‖ ≤ 1 := by
    filter_upwards [] with y
    by_cases hy : y ∈ Metric.ball (0 : Space N) 1
    · simp only [rho, closedProfileDensity, Set.indicator_of_mem hy,
        closedProfileExtension, dif_pos (Metric.ball_subset_closedBall hy),
        ContinuousMap.const_apply, norm_one, le_refl]
    · simp only [rho, closedProfileDensity, Set.indicator_of_notMem hy,
        norm_zero, zero_le_one]
  have hSf : lebesgue N S ≠ (∞ : ℝ≥0∞) := by dsimp [S]; exact measure_ball_ne_top
  have hSr : 0 < (lebesgue N).real S :=
    ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne' hSf
  have haN : a < (N : ℝ) := lt_trans hac (lt_of_le_of_lt hce (lt_trans heb hbN))
  have hb : 0 < b := lt_trans ha (lt_trans hac (lt_of_le_of_lt hce heb))
  have hdom (v : ClosedProfileSpace N) (y : Space N) :
      ‖closedProfileDensity v y‖ ≤ ‖v‖ * rho y := by
    by_cases hy : y ∈ Metric.ball (0 : Space N) 1
    · have hyc := Metric.ball_subset_closedBall hy
      simpa only [S, rho, closedProfileDensity, Set.indicator_of_mem hy,
        closedProfileExtension, dif_pos hyc, ContinuousMap.const_apply, mul_one] using
          v.norm_coe_le_norm ⟨y, hyc⟩
    · simp only [rho, closedProfileDensity, Set.indicator_of_notMem hy, norm_zero, mul_zero, le_refl]
  have hrhon : ∀ y, 0 ≤ rho y := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : Space N) 1
    · simp only [rho, closedProfileDensity, Set.indicator_of_mem hy,
        closedProfileExtension, dif_pos (Metric.ball_subset_closedBall hy), ContinuousMap.const_apply,
        zero_le_one]
    · simp only [rho, closedProfileDensity, Set.indicator_of_notMem hy, le_refl]
  let Ca : ℝ := smallSetConstant N a * ((lebesgue N).real S) ^ (a / (N : ℝ))
  let Cb : ℝ := smallSetConstant N b * ((lebesgue N).real S) ^ (b / (N : ℝ))
  have hCa : 0 ≤ Ca := mul_nonneg (smallSetConstant_pos ha haN).le (Real.rpow_nonneg hSr.le _)
  have hCb : 0 ≤ Cb := mul_nonneg (smallSetConstant_pos hb hbN).le (Real.rpow_nonneg hSr.le _)
  have hPa (x : Space N) : Integrable
      (fun y => rieszKernel N a (x - y) * rho y) (lebesgue N) ∧
      ‖densityPotential N a rho x‖ ≤ Ca := by
    simpa only [Ca, one_mul] using densityPotential_row_bound hN ha haN
      measurableSet_ball hSf hSr hrho.1.aestronglyMeasurable
      (Eventually.of_forall hrho.2.2) zero_le_one
      hRhoBound x
  have hPb (x : Space N) : Integrable
      (fun y => rieszKernel N b (x - y) * rho y) (lebesgue N) ∧
      ‖densityPotential N b rho x‖ ≤ Cb := by
    simpa only [Cb, one_mul] using densityPotential_row_bound hN hb hbN
      measurableSet_ball hSf hSr hrho.1.aestronglyMeasurable
      (Eventually.of_forall hrho.2.2) zero_le_one
      hRhoBound x
  obtain ⟨A, hA, hAlip⟩ := TfcTf000.NearNewtonRieszParameter.rieszKernel_parameter_lipschitz
    ha hac hce heb hbN
  let J : ℝ := Ca + Cb
  have hJ : 0 ≤ J := add_nonneg hCa hCb
  let T : ℝ → ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N :=
    fun t => rieszConstant N t • closedProfileKernelCLM N t
  have hvalid {t : ℝ} (ht : t ∈ Icc c e) : 0 < t ∧ t < (N : ℝ) :=
    ⟨lt_of_lt_of_le (ha.trans hac) ht.1, lt_of_le_of_lt ht.2 (heb.trans hbN)⟩
  have hT (t : ℝ) (ht : t ∈ Icc c e) (v : ClosedProfileSpace N) (x : ClosedUnitBall N) :
      T t v x = densityPotential N t (closedProfileDensity v) x.1 := by
    simp only [T, ContinuousLinearMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [closedProfileKernelCLM_apply hN (hvalid ht).1 (hvalid ht).2]
    unfold closedProfileKernelValue densityPotential
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [rieszKernel_eq_norm_rpow (hvalid ht).2]
    ring
  have hTi (t : ℝ) (ht : t ∈ Icc c e) (v : ClosedProfileSpace N) (x : ClosedUnitBall N) :
      Integrable (fun y => rieszKernel N t (x.1 - y) * closedProfileDensity v y)
        (lebesgue N) := by
    exact densityPotential_row_integrable hN (hvalid ht).1 (hvalid ht).2
      (closedProfile_density_inputs v).1 ⟨1, zero_lt_one, ‖v‖, norm_nonneg v, by
        filter_upwards [(closedProfile_density_inputs v).2.1] with y hy
        exact fun _ => hy⟩
  have hTlip : ∀ t ∈ Icc c e, ∀ r ∈ Icc c e, ‖T t - T r‖ ≤ A * J * |t - r| := by
    intro t ht r hr
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    have hi : Integrable (fun y =>
        (rieszKernel N t (x.1 - y) - rieszKernel N r (x.1 - y)) * closedProfileDensity v y)
        (lebesgue N) := by
      convert (hTi t ht v x).sub (hTi r hr v x) using 1
      funext y
      dsimp
      ring
    have hmajor : Integrable (fun y => A * |t - r| * ‖v‖ *
        ((rieszKernel N a (x.1 - y) + rieszKernel N b (x.1 - y)) * rho y))
        (lebesgue N) := by
      convert ((hPa x.1).1.add (hPb x.1).1).const_mul (A * |t - r| * ‖v‖) using 1
      funext y
      dsimp
      ring
    have heq : T t v x - T r v x = ∫ y,
        (rieszKernel N t (x.1 - y) - rieszKernel N r (x.1 - y)) * closedProfileDensity v y
        ∂lebesgue N := by
      rw [hT t ht v x, hT r hr v x]
      unfold densityPotential
      rw [← integral_sub (hTi t ht v x) (hTi r hr v x)]
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    have hmajorle : ∀ y, ‖(rieszKernel N t (x.1 - y) - rieszKernel N r (x.1 - y)) *
        closedProfileDensity v y‖ ≤ A * |t - r| * ‖v‖ *
          ((rieszKernel N a (x.1 - y) + rieszKernel N b (x.1 - y)) * rho y) := by
      intro y
      rw [norm_mul, Real.norm_eq_abs]
      have hk0 : 0 ≤ rieszKernel N a (x.1 - y) + rieszKernel N b (x.1 - y) := by
        exact add_nonneg (rieszKernel_nonneg ha haN _) (rieszKernel_nonneg hb hbN _)
      calc
        _ ≤ (A * |t - r| * (rieszKernel N a (x.1 - y) + rieszKernel N b (x.1 - y))) *
            (‖v‖ * rho y) := mul_le_mul (hAlip t ht r hr _) (hdom v y)
              (norm_nonneg _) (mul_nonneg (mul_nonneg hA (abs_nonneg _)) hk0)
        _ = _ := by ring
    calc
      ‖((T t - T r) v) x‖ = ‖T t v x - T r v x‖ := rfl
      _ ≤ ∫ y, A * |t - r| * ‖v‖ *
          ((rieszKernel N a (x.1 - y) + rieszKernel N b (x.1 - y)) * rho y) ∂lebesgue N := by
        rw [heq]
        exact (norm_integral_le_integral_norm _).trans (integral_mono hi.norm hmajor hmajorle)
      _ = A * |t - r| * ‖v‖ * (densityPotential N a rho x.1 + densityPotential N b rho x.1) := by
        rw [integral_const_mul]
        have heqf : (fun y => (rieszKernel N a (x.1 - y) + rieszKernel N b (x.1 - y)) * rho y) =
            (fun y => rieszKernel N a (x.1 - y) * rho y) +
              (fun y => rieszKernel N b (x.1 - y) * rho y) := by funext y; dsimp; ring
        rw [heqf, integral_add' (hPa x.1).1 (hPb x.1).1]
        rfl
      _ ≤ A * |t - r| * ‖v‖ * (Ca + Cb) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_abs_self _ |>.trans (hPa x.1).2)
            (le_abs_self _ |>.trans (hPb x.1).2))
          (mul_nonneg (mul_nonneg hA (abs_nonneg (t - r))) (norm_nonneg v))
      _ = (A * J * |t - r|) * ‖v‖ := by dsimp [J]; ring
  refine ⟨A * J, mul_nonneg hA hJ, ?_⟩
  intro t ht r hr
  change ‖T t - T r‖ ≤ (A * J) * |t - r|
  exact hTlip t ht r hr

private theorem closedProfileKernelCLM_inverse_scalar_bounds {N : ℕ} (hN : 1 ≤ N)
    {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (hce : c ≤ e)
    (heb : e < b) (hbN : b < (N : ℝ)) :
    ∃ Cg M : ℝ, 0 ≤ Cg ∧ 0 ≤ M ∧
      (∀ t ∈ Icc c e, rieszConstant N t ≠ 0) ∧
      (∀ t ∈ Icc c e, ‖(rieszConstant N t)⁻¹‖ ≤ Cg) ∧
      (∀ t ∈ Icc c e, ∀ r ∈ Icc c e,
        ‖(rieszConstant N t)⁻¹ - (rieszConstant N r)⁻¹‖ ≤ M * |t - r|) := by
  have hvalid {t : ℝ} (ht : t ∈ Icc c e) : 0 < t ∧ t < (N : ℝ) :=
    ⟨lt_of_lt_of_le (ha.trans hac) ht.1, lt_of_le_of_lt ht.2 (heb.trans hbN)⟩
  have hGamma : ContinuousOn (rieszConstant N) (Icc c e) := by
    intro t ht
    exact (TfcTf000.NearNewtonRieszParameter.rieszConstant_contDiffAt (hvalid ht).1
      (hvalid ht).2).continuousAt.continuousWithinAt
  have hGamma0 : ∀ t ∈ Icc c e, rieszConstant N t ≠ 0 :=
    fun t ht => (rieszConstant_pos (hvalid ht).1 (hvalid ht).2).ne'
  let g : ℝ → ℝ := fun t => (rieszConstant N t)⁻¹
  let gprime : ℝ → ℝ := fun t => -deriv (rieszConstant N) t / (rieszConstant N t) ^ 2
  have hg : ContinuousOn g (Icc c e) := hGamma.inv₀ hGamma0
  have hgp : ContinuousOn gprime (Icc c e) := by
    exact ((TfcTf000.NearNewtonRieszParameter.rieszConstant_deriv_continuousOn N).mono
      (fun t ht => hvalid ht)).neg.div (hGamma.pow 2) (fun t ht => pow_ne_zero _ (hGamma0 t ht))
  obtain ⟨Cg0, hCg0⟩ := isCompact_Icc.bddAbove_image hg.norm
  obtain ⟨M0, hM0⟩ := isCompact_Icc.bddAbove_image hgp.norm
  let Cg := max Cg0 0
  let M := max M0 0
  have hCg : 0 ≤ Cg := le_max_right _ _
  have hM : 0 ≤ M := le_max_right _ _
  have hgbound : ∀ t ∈ Icc c e, ‖g t‖ ≤ Cg := by
    intro t ht
    exact (hCg0 ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hgpbound : ∀ t ∈ Icc c e, ‖gprime t‖ ≤ M := by
    intro t ht
    exact (hM0 ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hgd : ∀ t ∈ Icc c e, HasDerivAt g (gprime t) t := by
    intro t ht
    have hGd := (TfcTf000.NearNewtonRieszParameter.rieszConstant_contDiffAt (hvalid ht).1
      (hvalid ht).2).differentiableAt (by simp) |>.hasDerivAt
    exact hGd.inv (hGamma0 t ht)
  have hglip : ∀ t ∈ Icc c e, ∀ r ∈ Icc c e, ‖g t - g r‖ ≤ M * |t - r| := by
    intro t ht r hr
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hgd s hs).hasDerivWithinAt) hgpbound (convex_Icc _ _) hr ht
    simpa only [Real.norm_eq_abs] using hmv
  exact ⟨Cg, M, hCg, hM, hGamma0, hgbound, hglip⟩

private theorem closedProfileKernelCLM_normalized_parameter_estimate {N : ℕ}
    {c e B Cg M : ℝ} (hce : c ≤ e) (hB : 0 ≤ B) (hCg : 0 ≤ Cg) (hM : 0 ≤ M)
    (hBare : ∀ t ∈ Icc c e, ∀ r ∈ Icc c e,
      ‖rieszConstant N t • closedProfileKernelCLM N t -
        rieszConstant N r • closedProfileKernelCLM N r‖ ≤ B * |t - r|)
    (hGamma0 : ∀ t ∈ Icc c e, rieszConstant N t ≠ 0)
    (hInvBound : ∀ t ∈ Icc c e, ‖(rieszConstant N t)⁻¹‖ ≤ Cg)
    (hInvLip : ∀ t ∈ Icc c e, ∀ r ∈ Icc c e,
      ‖(rieszConstant N t)⁻¹ - (rieszConstant N r)⁻¹‖ ≤ M * |t - r|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
      ‖closedProfileKernelCLM N alpha - closedProfileKernelCLM N beta‖ ≤
        C * |alpha - beta| := by
  let T : ℝ → ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N :=
    fun t => rieszConstant N t • closedProfileKernelCLM N t
  let g : ℝ → ℝ := fun t => (rieszConstant N t)⁻¹
  let U : ℝ := ‖T c‖ + B * (e - c)
  have hU : 0 ≤ U := by
    exact add_nonneg (norm_nonneg (T c)) (mul_nonneg hB (sub_nonneg.mpr hce))
  have hTlip : ∀ t ∈ Icc c e, ∀ r ∈ Icc c e, ‖T t - T r‖ ≤ B * |t - r| := hBare
  have hTbound : ∀ r ∈ Icc c e, ‖T r‖ ≤ U := by
    intro r hr
    calc
      ‖T r‖ = ‖(T r - T c) + T c‖ := by rw [sub_add_cancel]
      _ ≤ ‖T r - T c‖ + ‖T c‖ :=
        ContinuousLinearMap.opNorm_add_le (T r - T c) (T c)
      _ ≤ B * |r - c| + ‖T c‖ := by
        exact add_le_add (hTlip r hr c ⟨le_rfl, hce⟩) (le_rfl : ‖T c‖ ≤ ‖T c‖)
      _ ≤ U := by
        have hscalar : B * |r - c| ≤ B * (e - c) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 c) hB
        change B * |r - c| + ‖T c‖ ≤ ‖T c‖ + B * (e - c)
        calc
          _ ≤ B * (e - c) + ‖T c‖ := add_le_add hscalar (le_rfl : ‖T c‖ ≤ ‖T c‖)
          _ = _ := add_comm _ _
  refine ⟨Cg * B + M * U, add_nonneg (mul_nonneg hCg hB) (mul_nonneg hM hU), ?_⟩
  intro t ht r hr
  have hNormalize (s : ℝ) (hs : s ∈ Icc c e) :
      g s • T s = closedProfileKernelCLM N s := by
    dsimp only [g, T]
    rw [smul_smul, inv_mul_cancel₀ (hGamma0 s hs), one_smul]
  have heq : closedProfileKernelCLM N t - closedProfileKernelCLM N r =
      g t • (T t - T r) + (g t - g r) • T r := by
    calc
      _ = g t • T t - g r • T r := by rw [hNormalize t ht, hNormalize r hr]
      _ = _ := by
        ext v x
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, ContinuousMap.sub_apply,
          ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
        ring
  rw [heq]
  calc
    _ ≤ ‖g t • (T t - T r)‖ + ‖(g t - g r) • T r‖ :=
      ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ ‖g t‖ * ‖T t - T r‖ + ‖g t - g r‖ * ‖T r‖ := by
      exact add_le_add (ContinuousLinearMap.opNorm_smul_le (g t) (T t - T r))
        (ContinuousLinearMap.opNorm_smul_le (g t - g r) (T r))
    _ ≤ Cg * (B * |t - r|) + (M * |t - r|) * U := by
      exact add_le_add (mul_le_mul (hInvBound t ht) (hTlip t ht r hr)
        (norm_nonneg (T t - T r)) hCg)
        (mul_le_mul (hInvLip t ht r hr) (hTbound r hr) (norm_nonneg (T r))
          (mul_nonneg hM (abs_nonneg (t - r))))
    _ = (Cg * B + M * U) * |t - r| := by ring

theorem closedProfileKernelCLM_parameter_lipschitz {N : ℕ} (hN : 1 ≤ N)
    {a c e b : ℝ} (ha : 0 < a) (hac : a < c) (hce : c ≤ e)
    (heb : e < b) (hbN : b < (N : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
      ‖closedProfileKernelCLM N alpha - closedProfileKernelCLM N beta‖ ≤
        C * |alpha - beta| := by
  obtain ⟨B, hB, hBare⟩ :=
    closedProfileKernelCLM_bare_parameter_estimate hN ha hac hce heb hbN
  obtain ⟨Cg, M, hCg, hM, hGamma0, hInvBound, hInvLip⟩ :=
    closedProfileKernelCLM_inverse_scalar_bounds hN ha hac hce heb hbN
  exact closedProfileKernelCLM_normalized_parameter_estimate hce hB hCg hM
    hBare hGamma0 hInvBound hInvLip

theorem closedProfileKernelCLM_radial {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {v : ClosedProfileSpace N} (hv : v ∈ closedRadialSubspace N) :
    closedProfileKernelCLM N alpha v ∈ closedRadialSubspace N := by
  have hvr : ∀ x y : ClosedUnitBall N, ‖(x : Space N)‖ = ‖(y : Space N)‖ → v x = v y := by
    simpa [closedRadialSubspace, sub_eq_zero] using hv
  have hrr : ∀ x y : Space N, ‖x‖ = ‖y‖ → closedProfileDensity v x = closedProfileDensity v y := by
    intro x y hxy
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · have hy : y ∈ Metric.ball (0 : Space N) 1 := by
        simpa only [Metric.mem_ball, dist_zero_right, ← hxy] using hx
      simpa only [closedProfileDensity, Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        closedProfileExtension, dif_pos (Metric.ball_subset_closedBall hx),
        dif_pos (Metric.ball_subset_closedBall hy)] using
        hvr ⟨x, Metric.ball_subset_closedBall hx⟩ ⟨y, Metric.ball_subset_closedBall hy⟩ hxy
    · have hy : y ∉ Metric.ball (0 : Space N) 1 := by
        simpa only [Metric.mem_ball, dist_zero_right, ← hxy] using hx
      simp only [closedProfileDensity, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  have hG : rieszConstant N alpha ≠ 0 := (rieszConstant_pos ha haN).ne'
  have hEq (x : ClosedUnitBall N) :
      densityPotential N alpha (closedProfileDensity v) x.1 =
        rieszConstant N alpha * closedProfileKernelCLM N alpha v x := by
    rw [closedProfileKernelCLM_apply hN ha haN]
    unfold densityPotential closedProfileKernelValue
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [rieszKernel_eq_norm_rpow haN]
    ring
  have hRad : ∀ x y : ClosedUnitBall N, ‖(x : Space N)‖ = ‖(y : Space N)‖ →
      closedProfileKernelCLM N alpha v x = closedProfileKernelCLM N alpha v y := by
    intro x y hxy
    have h := TfcTf000.NearNewtonRieszMap.densityPotential_radial haN (closedProfileDensity v) hrr hxy
    rw [hEq x, hEq y] at h
    exact mul_left_cancel₀ hG h
  simpa [closedRadialSubspace, sub_eq_zero] using hRad

theorem closedProfileKernelCLM_pos {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {v : ClosedProfileSpace N} (hv : ∀ x : ClosedUnitBall N, 0 < v x)
    (x : ClosedUnitBall N) : 0 < closedProfileKernelCLM N alpha v x := by
  letI : Fact (0 < N) := ⟨lt_of_lt_of_le Nat.zero_lt_one hN⟩
  letI : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : Nontrivial (Space N) := inferInstance
  letI : NullSingletonClass (lebesgue N) := by unfold lebesgue; infer_instance
  let f : Space N → ℝ := fun y =>
    ‖x.1 - y‖ ^ (alpha - (N : ℝ)) * closedProfileDensity v y
  have hfi : Integrable f (lebesgue N) :=
    (closedProfile_kernel_rows_continuous hN ha haN v).1 x.1
  have hfn : ∀ y, 0 ≤ f y := by
    intro y
    apply mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hy : y ∈ Metric.ball (0 : Space N) 1
    · simpa only [closedProfileDensity, Set.indicator_of_mem hy, closedProfileExtension,
        dif_pos (Metric.ball_subset_closedBall hy)] using (hv ⟨y, Metric.ball_subset_closedBall hy⟩).le
    · simp only [closedProfileDensity, Set.indicator_of_notMem hy, le_refl]
  have hsubset : Metric.ball (0 : Space N) 1 \ {x.1} ⊆ Function.support f := by
    intro y hy
    have hyc := Metric.ball_subset_closedBall hy.1
    have hxy : x.1 - y ≠ 0 := by
      intro h
      exact hy.2 (by exact (sub_eq_zero.mp h).symm)
    have hfpos : 0 < f y := by
      simpa only [f, closedProfileDensity, Set.indicator_of_mem hy.1,
        closedProfileExtension, dif_pos hyc] using
          mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hxy) _) (hv ⟨y, hyc⟩)
    exact hfpos.ne'
  have hnull : lebesgue N (Metric.ball (0 : Space N) 1 ∩ {x.1}) = 0 :=
    measure_mono_null Set.inter_subset_right (measure_singleton _)
  have hsupport : 0 < lebesgue N (Function.support f) := by
    have hm : 0 < lebesgue N (Metric.ball (0 : Space N) 1 \ {x.1}) := by
      rw [measure_sdiff_null (measure_singleton _)]
      exact Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one
    exact hm.trans_le (measure_mono hsubset)
  rw [closedProfileKernelCLM_apply hN ha haN]
  exact (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hfn) hfi).mpr hsupport

end TfcTf000.Pgt2NearNewton
