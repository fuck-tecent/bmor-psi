import Conjectures.Erdos.P1017.Part076
import Mathlib.Algebra.Order.Field.Basic

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedCuspSourceFinitePivot
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open WholeSourceChild KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem degree_eq_integral :
    ∀ᵐ x ∂μ, adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x =
      ∫ y, adjacencyKernel W x y ∂μ := by
  filter_upwards [onL2_coe (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ))] with x hx
  change onL2 (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ)) x = _
  rw [hx, applyKernel]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
  simp only [hy, Function.const_apply, mul_one]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem degree_le_of_missing (C T : Set Ω) (hT : MeasurableSet T)
    (hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ T → adjacencyKernel W p.1 p.2 = 0) :
    ∀ᵐ x ∂μ, x ∈ C → adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x ≤ 1 - μ.real T := by
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  filter_upwards [degree_eq_integral (W := W), Measure.ae_ae_of_ae_prod hzero,
    hG.prod_right_ae] with x hx hz hi hC
  rw [hx]
  have hle : (∫ y, adjacencyKernel W x y ∂μ) ≤
      ∫ y, 1 - T.indicator (fun _ => (1 : ℝ)) y ∂μ := by
    apply integral_mono_ae hi ((integrable_const 1).sub ((integrable_const 1).indicator hT))
    filter_upwards [hz] with y hy
    change adjacencyKernel W x y ≤ 1 - T.indicator (fun _ => (1 : ℝ)) y
    by_cases ht : y ∈ T
    · rw [hy hC ht, indicator_of_mem ht]; norm_num
    · rw [indicator_of_notMem ht, sub_zero]
      exact (adjacency_moment_mem W (x, y)).2
  rw [integral_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hT),
    integral_indicator hT, setIntegral_const] at hle
  simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] using hle
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem integral_sourceDirection (P T : Set Ω) (hP : MeasurableSet P)
    (hT : MeasurableSet T) (hPpos : 0 < μ.real P) :
    (∫ x, MissingFlow.OneCenter.sourceDirection μ P T x ∂μ) = 0 := by
  unfold MissingFlow.OneCenter.sourceDirection
  rw [integral_sub ((MissingFlow.OneCenter.integrable_recipientDensity hP).const_mul _)
      ((integrable_const 1).indicator hT), integral_const_mul,
    MissingFlow.OneCenter.integral_recipientDensity hP hPpos, integral_indicator hT,
    setIntegral_const, smul_eq_mul]
  ring
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem degree_sourceDirection (g : Ω → ℝ) (hg : Integrable g μ)
    (P T : Set Ω) (hP : MeasurableSet P) (hT : MeasurableSet T) :
    (∫ x, g x * MissingFlow.OneCenter.sourceDirection μ P T x ∂μ) =
      μ.real T / μ.real P * (∫ x in P, g x ∂μ) - ∫ x in T, g x ∂μ := by
  have he : (fun x => g x * MissingFlow.OneCenter.sourceDirection μ P T x) =
      fun x => μ.real T / μ.real P * P.indicator g x - T.indicator g x := by
    funext x
    by_cases hp : x ∈ P <;> by_cases ht : x ∈ T <;>
      simp [MissingFlow.OneCenter.sourceDirection,
        MissingFlow.AtomicAssignment.recipientDensity, hp, ht, div_eq_mul_inv] <;> ring
  rw [he, integral_sub ((hg.indicator hP).const_mul _) (hg.indicator hT),
    integral_const_mul, integral_indicator hP, integral_indicator hT]
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] [StandardBorelSpace Ω]
  [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem pairing_sourceDirections (K : Ω → Ω → ℝ)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (P T U : Set Ω) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hPP : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ P → K p.1 p.2 = 0)
    (hPT : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ T → K p.1 p.2 = 0)
    (hPU : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ U → K p.1 p.2 = 0) :
    kernelPairing (μ := μ) K (MissingFlow.OneCenter.sourceDirection μ P T)
      (MissingFlow.OneCenter.sourceDirection μ P U) = crossIntegral μ K U T := by
  rw [← pairing_indicator K U T hU hT]
  apply integral_congr_ae
  filter_upwards [hPP, hPT, hsym,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hPU]
    with p hpp hpt hs hup
  change p.2 ∈ P → p.1 ∈ U → K p.2 p.1 = 0 at hup
  by_cases hp : p.1 ∈ P <;> by_cases hq : p.2 ∈ P <;>
    by_cases ht : p.2 ∈ T <;> by_cases hu : p.1 ∈ U <;>
    first
    | simp [hpp hp hq]
    | simp [hpt hp ht]
    | simp [hs.trans (hup hq hu)]
    | simp [MissingFlow.OneCenter.sourceDirection,
        MissingFlow.AtomicAssignment.recipientDensity, hp, hq, ht, hu]
set_option maxHeartbeats 800000 in
theorem cusp_source_finite_pivot_energy_le (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hsourceEdge : 0 < ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) :
    R.cuspRemainderEnergy i / 2 ≤
      ((μ.real (R.cuspSourceRemainder i) + Real.sqrt
        ((μ.real (R.cuspSourceRemainder i)) ^ 2 +
          2 * S.originalAtomMass i * μ.real (R.cuspSourceRemainder i))) / 2) *
        R.cuspCrossEnergy i := by
  let P := {x | S.ρ x = r.val}
  let I := R.cuspSourcePeak i
  let J := R.cuspSourceRemainder i
  let A := S.originalAtomMass i
  let b := S.originalAtomMass r
  let z := μ.real J
  let s := μ.real R.cuspSource
  let q := R.cuspRemainderMissing i
  let deg := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let u := MissingFlow.OneCenter.sourceDirection μ P I
  let v := MissingFlow.OneCenter.sourceDirection μ P J
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hI : MeasurableSet I := R.measurableSet_cuspSourcePeak i
  have hJ : MeasurableSet J := R.measurableSet_cuspSourceRemainder i
  have hA : 0 < A :=
    ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)
  have hb : 0 < b :=
    ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top μ _)
  have hz : 0 < z := R.cuspSourceRemainder_mass_pos i hsourceEdge
  have hmass : μ.real I = A := R.cuspSourcePeak_mass_original i hinside
  have hs : s = A + z := by
    have hm := R.cuspSource_mass_decomposition i
    rw [R.cuspSourcePeak_mass_original i hinside] at hm
    exact hm.symm
  have hdeg : Integrable (deg : Ω → ℝ) μ := (Lp.memLp deg).integrable (by norm_num)
  have hu : Integrable u μ := MissingFlow.OneCenter.integrable_sourceDirection hP hI
  have hv : Integrable v μ := MissingFlow.OneCenter.integrable_sourceDirection hP hJ
  have hum : (∫ x, u x ∂μ) = 0 := integral_sourceDirection P I hP hI hb
  have hvm : (∫ x, v x ∂μ) = 0 := integral_sourceDirection P J hP hJ hb
  have hgeom := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  rw [← hc] at hgeom
  have hPI : Disjoint P I := hgeom.disjoint_IC.mono_right inter_subset_left
  have hPJ : Disjoint P J := hgeom.disjoint_IC.mono_right sdiff_subset
  have hIJ : Disjoint I J := R.cuspSource_disjoint_peak_remainder i
  have hPP := singleton_zero_II (S := S) r
  have hGPJ : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ J → adjacencyKernel W p.1 p.2 = 0 :=
    hgeom.zero_IC.mono (fun _ hp hx hy => hp hx hy.1)
  have hGPI : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ I → adjacencyKernel W p.1 p.2 = 0 :=
    hgeom.zero_IC.mono (fun _ hp hx hy => hp hx hy.1)
  have hGII : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → adjacencyKernel W p.1 p.2 = 0 :=
    (singleton_zero_II (S := S) i).mono (fun _ hp hx hy => hp hx.2 hy.2)
  have hPall : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ P ∪ R.cuspSource →
      adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [hPP, hgeom.zero_IC] with p hp hc hx hy
    exact hy.elim (hp hx) (hc hx)
  have hgp : (∫ x in P, deg x ∂μ) ≤ b * (1 - b - s) := by
    have he := degree_le_of_missing P (P ∪ R.cuspSource)
      (hP.union R.measurableSet_cuspSource) hPall
    have hbnd := integral_mono_ae hdeg.integrableOn (integrable_const (1 - μ.real
      (P ∪ R.cuspSource))).integrableOn ((ae_restrict_iff' hP).mpr he)
    rw [setIntegral_const, measureReal_union hgeom.disjoint_IC R.measurableSet_cuspSource,
      smul_eq_mul] at hbnd
    change (∫ x in P, deg x ∂μ) ≤ b * (1 - (b + s)) at hbnd
    linarith
  have hgi : (∫ x in I, deg x ∂μ) = A * (1 - b - A) := by
    rw [integral_congr_ae ((ae_restrict_iff' hI).mpr
      (R.cusp_source_peak_degree r i hW hd hgap hr hinside)), setIntegral_const,
      smul_eq_mul, hmass]
  have hgj : (∫ x in J, deg x ∂μ) = z * (1 - b) - q := by
    calc
      _ = rowIntegral μ (adjacencyKernel W) J := integral_congr_ae
        (ae_restrict_of_ae (degree_eq_integral (W := W)))
      _ = _ := R.cusp_original_adjacency_row_remainder r i hW hd hgap hr
  have hq0 : 0 ≤ q := integral_nonneg_of_ae (Eventually.of_forall (fun p =>
    sub_nonneg.mpr (adjacency_moment_mem W p).2))
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hGJJ : crossIntegral μ (adjacencyKernel W) J J = z ^ 2 - q := by
    have hq : q = (∫ p in J ×ˢ J, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ) := rfl
    rw [integral_sub (integrable_const 1).integrableOn hG.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod] at hq
    dsimp [crossIntegral, z]
    linarith
  have hqSq : q ≤ z ^ 2 := by
    have hn : 0 ≤ crossIntegral μ (adjacencyKernel W) J J :=
      integral_nonneg_of_ae (Eventually.of_forall (fun p => (adjacency_moment_mem W p).1))
    rw [hGJJ] at hn
    linarith
  have hqAz : q < A * z := R.cusp_remainder_missing_lt_peak_mul_mass i hW hd hgap hpeak hz
  let g := 1 - q / z ^ 2
  let dp := (∫ x in P, deg x ∂μ) / b
  let κ := 1 - b - s - dp
  have hκ : 0 ≤ κ := by
    have hdp : dp ≤ 1 - b - s := (div_le_iff₀ hb).mpr (by nlinarith [hgp])
    dsimp [κ]
    linarith
  have hg : g ∈ Icc (0 : ℝ) 1 := by
    have hqdiv : q / z ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hz)).mpr hqSq
    have hn : 0 ≤ q / z ^ 2 := div_nonneg hq0 (sq_nonneg z)
    constructor <;> dsimp [g] <;> linarith
  have hgEq : g * z ^ 2 = z ^ 2 - q := by dsimp [g]; field_simp
  have hD : 0 < A - (1 - g) * z := by
    have he : (A - (1 - g) * z) * z = A * z - q := by nlinarith only [hgEq]
    nlinarith only [he, hqAz, hz]
  obtain ⟨x, y, hy, hxA, hx0, hxy, hdensity, hprice⟩ :=
    CuspSourceFinitePivot.exists_shift hA hz hg hκ hD
  let f := fun a => -(x / A) * u a - (y / z) * v a
  have hf : Integrable f μ := (hu.const_mul (-(x / A))).sub (hv.const_mul (y / z))
  have hfm : (∫ a, f a ∂μ) = 0 := by
    rw [integral_sub (hu.const_mul _) (hv.const_mul _), integral_const_mul,
      integral_const_mul, hum, hvm]
    ring
  have hfe (a : Ω) : f a = (x / A) * I.indicator (fun _ => 1) a +
      (y / z) * J.indicator (fun _ => 1) a - ((x + y) / b) * P.indicator (fun _ => 1) a := by
    dsimp [f, u, v, MissingFlow.OneCenter.sourceDirection,
      MissingFlow.AtomicAssignment.recipientDensity]
    rw [hmass]
    change -(x / A) * (A * P.indicator (fun _ => b⁻¹) a - I.indicator (fun _ => 1) a) -
      (y / z) * (z * P.indicator (fun _ => b⁻¹) a - J.indicator (fun _ => 1) a) = _
    by_cases ha : a ∈ P
    · rw [indicator_of_mem ha, indicator_of_mem ha]
      field_simp
      ring
    · rw [indicator_of_notMem ha, indicator_of_notMem ha]
      ring
  have hbelow : ∀ᵐ a ∂μ, -1 ≤ f a := Eventually.of_forall (fun a => by
    rw [hfe]
    by_cases haI : a ∈ I
    · have haP : a ∉ P := fun hp => disjoint_left.mp hPI hp haI
      have haJ : a ∉ J := fun hj => disjoint_left.mp hIJ haI hj
      rw [indicator_of_mem haI, indicator_of_notMem haP, indicator_of_notMem haJ]
      simp only [mul_one, mul_zero, add_zero, sub_zero]
      exact (le_div_iff₀ hA).mpr (by linarith)
    · rw [indicator_of_notMem haI]
      have hj : 0 ≤ (y / z) * J.indicator (fun _ => (1 : ℝ)) a :=
        mul_nonneg (div_nonneg hy.le hz.le) (indicator_nonneg (fun _ _ => by norm_num) a)
      have hp : 0 ≤ -((x + y) / b) * P.indicator (fun _ => (1 : ℝ)) a := by
        apply mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hxy hb.le))
        exact indicator_nonneg (fun _ _ => by norm_num) a
      nlinarith)
  have hdu : (∫ a, deg a * u a ∂μ) = -A * (z + κ) := by
    rw [degree_sourceDirection _ hdeg P I hP hI, hmass, hgi]
    change A / b * (∫ a in P, deg a ∂μ) - A * (1 - b - A) = _
    dsimp [κ, dp]
    rw [hs]
    ring
  have hdv : (∫ a, deg a * v a ∂μ) = -z * (A + g * z + κ) := by
    rw [degree_sourceDirection _ hdeg P J hP hJ, hgj]
    change z / b * (∫ a in P, deg a ∂μ) - (z * (1 - b) - q) = _
    dsimp [κ, dp]
    rw [hs]
    linear_combination hgEq
  obtain ⟨B, _, hB⟩ := operator_range_bounded (adjacencyKernel W) (by norm_num)
    (adjacencyKernel_measurable W) (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ))
  have hdegU := integrable_bounded_mul (Lp.memLp deg).aestronglyMeasurable hB hu
  have hdegV := integrable_bounded_mul (Lp.memLp deg).aestronglyMeasurable hB hv
  have hdf : (∫ a, deg a * f a ∂μ) = x * (z + κ) + y * (A + g * z + κ) := by
    have he : (fun a => deg a * f a) =
        fun a => -(x / A) * (deg a * u a) - (y / z) * (deg a * v a) := by
      funext a
      dsimp [f]
      ring
    rw [he, integral_sub (hdegU.const_mul _) (hdegV.const_mul _), integral_const_mul,
      integral_const_mul, hdu, hdv]
    field_simp
    ring
  have hzero (C D : Set Ω)
      (h : ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ D → adjacencyKernel W p.1 p.2 = 0) :
      ∀ᵐ p ∂μ.prod μ, p.1 ∈ C → p.2 ∈ D → shiftedKernel W m p.1 p.2 = 0 := by
    filter_upwards [hW.complementary, h] with p hp hz hx hy
    change (1 - adjacencyKernel W p.1 p.2) * shiftedKernel W m p.1 p.2 = 0 at hp
    simpa only [hz hx hy, sub_zero, one_mul] using hp
  have hMpp := hzero P P hPP
  have hMpi := hzero P I hGPI
  have hMpj := hzero P J hGPJ
  have hMii := hzero I I hGII
  have hMsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 :=
    (shiftedMoment_symm W m).mono (fun _ hp => hp.symm)
  have hqu (K : Ω → Ω → ℝ)
      (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ)) {B : ℝ}
      (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
      (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
      (hpp : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ P → K p.1 p.2 = 0)
      (hpi : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ I → K p.1 p.2 = 0)
      (hii : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I → p.2 ∈ I → K p.1 p.2 = 0) :
      kernelEnergy (μ := μ) K u = 0 := by
    rw [MissingFlow.OneCenter.energy_sourceDirection _ hK hB hsym hP hI hpp hpi]
    apply integral_eq_zero_of_ae
    exact (ae_restrict_iff' (hI.prod hI)).mpr (hii.mono (fun _ hp hx => hp hx.1 hx.2))
  have hGIJ : crossIntegral μ (adjacencyKernel W) J I = A * z := by
    unfold crossIntegral
    have he : (∫ p in J ×ˢ I, adjacencyKernel W p.1 p.2 ∂μ.prod μ) =
        ∫ _p in J ×ˢ I, (1 : ℝ) ∂μ.prod μ := by
      apply integral_congr_ae
      apply (ae_restrict_iff' (hJ.prod hI)).mpr
      filter_upwards [R.cusp_original_remainder_row_event r i hW hd hgap hr] with p hp hx
      have hnP : p.2 ∉ P := fun hy => disjoint_left.mp hPI hy hx.2
      have hnJ : p.2 ∉ J := fun hy => disjoint_left.mp hIJ hx.2 hy
      have h := hp hx.1
      rw [indicator_of_notMem hnP, indicator_of_notMem hnJ] at h
      simpa only [sub_zero, zero_mul] using h
    rw [he, setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod, hmass]
    change z * A = A * z
    ring
  have hGvu : kernelPairing (μ := μ) (adjacencyKernel W) v u = A * z := by
    rw [kernelPairing_symm _ (adjacencyKernel_symm W) v u,
      pairing_sourceDirections _ (adjacencyKernel_symm W) P I J hI hJ hPP hGPI hGPJ]
    exact hGIJ
  have hMvu : kernelPairing (μ := μ) (shiftedKernel W m) v u = A * R.cuspCrossEnergy i := by
    rw [kernelPairing_symm _ hMsym v u,
      pairing_sourceDirections _ hMsym P I J hI hJ hMpp hMpi hMpj]
    change crossIntegral μ (shiftedKernel W m) J I =
      A * (crossIntegral μ (shiftedKernel W m) J I / A)
    field_simp
  have hGv : kernelEnergy (μ := μ) (adjacencyKernel W) v = g * z ^ 2 := by
    rw [MissingFlow.OneCenter.energy_sourceDirection _ (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (adjacencyKernel_symm W) hP hJ hPP hGPJ]
    change crossIntegral μ (adjacencyKernel W) J J = _
    rw [hGJJ, hgEq]
  have hMv : kernelEnergy (μ := μ) (shiftedKernel W m) v = R.cuspRemainderEnergy i :=
    MissingFlow.OneCenter.energy_sourceDirection _ (shiftedKernel_measurable W m)
      (shiftedKernel_bound W m) hMsym hP hJ hMpp hMpj
  let t := -x * z / (A * y)
  have hfs : f = fun a => (-y / z) * (v a - t * u a) := by
    funext a
    dsimp [f, t]
    field_simp
    ring
  have hGf : kernelEnergy (μ := μ) (adjacencyKernel W) f = 2 * x * y + g * y ^ 2 := by
    rw [hfs, kernelEnergy_const_mul, kernelEnergy_sub_mul _ (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (adjacencyKernel_symm W) v u hv hu t,
      hqu (adjacencyKernel W) (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
        (adjacencyKernel_symm W) hPP hGPI hGII, hGv, hGvu]
    dsimp [t]
    field_simp
    ring
  have hMf : kernelEnergy (μ := μ) (shiftedKernel W m) f =
      y ^ 2 / z ^ 2 * (R.cuspRemainderEnergy i + 2 * x * z / y * R.cuspCrossEnergy i) := by
    rw [hfs, kernelEnergy_const_mul, kernelEnergy_sub_mul _ (shiftedKernel_measurable W m)
      (shiftedKernel_bound W m) hMsym v u hv hu t,
      hqu (shiftedKernel W m) (shiftedKernel_measurable W m)
        (shiftedKernel_bound W m) hMsym hMpp hMpi hMii,
      hMv, hMvu]
    dsimp [t]
    field_simp
    ring
  have hreturn : density (integrableTilt W f hf hfm hbelow 1 (by norm_num)) = d := by
    rw [density_integrableTilt, hW.density_eq, hdf, hGf]
    nlinarith only [hdensity]
  have hMf0 : kernelEnergy (μ := μ) (shiftedKernel W m) f ≤ 0 := by
    by_contra hn
    exact hW.no_density_return_of_positive_energy f hf hfm hbelow (lt_of_not_ge hn)
      1 (by norm_num) (by norm_num) hreturn
  have hcore : R.cuspRemainderEnergy i + 2 * x * z / y * R.cuspCrossEnergy i ≤ 0 := by
    rw [hMf] at hMf0
    by_contra hn
    exact (not_lt_of_ge hMf0) (mul_pos
      (div_pos (sq_pos_of_pos hy) (sq_pos_of_pos hz)) (lt_of_not_ge hn))
  have hPhi := R.cuspCrossEnergy_nonnegative hW i
  have hbnd := mul_le_mul_of_nonneg_right hprice hPhi
  change R.cuspRemainderEnergy i / 2 ≤
    ((z + Real.sqrt (z ^ 2 + 2 * A * z)) / 2) * R.cuspCrossEnergy i
  have he : 2 * x * z / y * R.cuspCrossEnergy i =
      -2 * ((-z * x / y) * R.cuspCrossEnergy i) := by ring
  rw [he] at hcore
  linarith only [hcore, hbnd]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspSourceRows
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open WholeSourceChild KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
private theorem pairing_indicator_row (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (f : Ω → ℝ) (hf : Integrable f μ) (C : Set Ω) (hC : MeasurableSet C) :
    kernelPairing (μ := μ) K f (C.indicator (fun _ => 1)) =
      ∫ x in C, applyKernel (μ := μ) K f x ∂μ := by
  rw [kernelPairing, integral_prod _
    (integrable_kernel_bilinear hK hB hf ((integrable_const 1).indicator hC)),
    ← integral_indicator hC]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    by_cases hx : x ∈ C <;> simp [hx, applyKernel])
private theorem pairing_add_left (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (f g h : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    kernelPairing (μ := μ) K (fun x => f x + g x) h =
      kernelPairing (μ := μ) K f h + kernelPairing (μ := μ) K g h := by
  unfold kernelPairing
  simp_rw [mul_add, add_mul]
  exact integral_add (integrable_kernel_bilinear hK hB hf hh)
    (integrable_kernel_bilinear hK hB hg hh)
private theorem charge_row_eq_shifted_add (V : Model Ω μ) (ell : ℝ)
    (C : Set Ω) (hC : MeasurableSet C) :
    rowIntegral μ (chargeKernel V) C = rowIntegral μ (shiftedKernel V ell) C +
      ell * rowIntegral μ (adjacencyKernel V) C := by
  have hi : Integrable (C.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hC
  have hY := integrable_kernel_bilinear (chargeKernel_measurable V)
    (chargeKernel_bound V) (integrable_const (1 : ℝ)) hi
  have hG := integrable_kernel_bilinear (adjacencyKernel_measurable V)
    (adjacencyKernel_bound V) (integrable_const (1 : ℝ)) hi
  have hshift : kernelPairing (μ := μ) (shiftedKernel V ell)
      (fun _ => 1) (C.indicator (fun _ => 1)) =
      kernelPairing (μ := μ) (chargeKernel V) (fun _ => 1) (C.indicator (fun _ => 1)) -
        ell * kernelPairing (μ := μ) (adjacencyKernel V)
          (fun _ => 1) (C.indicator (fun _ => 1)) := by
    unfold kernelPairing
    have heq : (fun p : Ω × Ω => shiftedKernel V ell p.1 p.2 * 1 *
        C.indicator (fun _ => (1 : ℝ)) p.1) = fun p =>
        chargeKernel V p.1 p.2 * 1 * C.indicator (fun _ => (1 : ℝ)) p.1 -
          ell * (adjacencyKernel V p.1 p.2 * 1 * C.indicator (fun _ => (1 : ℝ)) p.1) := by
      funext p
      simp only [shiftedKernel, shiftedMoment_eq, chargeKernel, adjacencyKernel]
      ring
    rw [heq, integral_sub hY (hG.const_mul ell), integral_const_mul]
  rw [pairing_one_indicator _ (shiftedKernel_measurable V ell)
    (shiftedKernel_bound V ell) C hC,
    pairing_one_indicator _ (chargeKernel_measurable V) (chargeKernel_bound V) C hC,
    pairing_one_indicator _ (adjacencyKernel_measurable V) (adjacencyKernel_bound V) C hC]
    at hshift
  linarith
private theorem charge_cross_eq_shifted_add (V : Model Ω μ) (m : ℝ)
    (C D : Set Ω) :
    crossIntegral μ (chargeKernel V) C D = crossIntegral μ (shiftedKernel V m) C D +
      m * crossIntegral μ (adjacencyKernel V) C D := by
  have hM : Integrable (fun p : Ω × Ω => shiftedKernel V m p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (shiftedKernel_measurable V m) (shiftedKernel_bound V m)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel V p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable V) (adjacencyKernel_bound V)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have heq : (fun p : Ω × Ω => chargeKernel V p.1 p.2) =
      fun p => shiftedKernel V m p.1 p.2 + m * adjacencyKernel V p.1 p.2 := by
    funext p
    simp only [shiftedKernel, shiftedMoment_eq, chargeKernel, adjacencyKernel]
    ring
  rw [crossIntegral, heq, integral_add hM.integrableOn (hG.const_mul m).integrableOn,
    integral_const_mul]
  rfl
theorem cuspPartial_cross_remainder_peak (R : S.ReverseRecovery) (i : S.I)
    (K : Ω → Ω → ℝ) :
    crossIntegral R.cuspPartialLaw K (R.cuspSourceRemainder i) (R.cuspSourcePeak i) =
      crossIntegral μ K (R.cuspSourceRemainder i) (R.cuspSourcePeak i) := by
  let : IsProbabilityMeasure R.cuspPartialLaw := R.cuspPartialLaw_probability
  unfold crossIntegral
  rw [← Measure.prod_restrict, R.cuspPartialLaw_restrict_remainder i,
    R.cuspPartialLaw_restrict_peak i, Measure.prod_restrict]
theorem cuspPartial_cross_remainder_remainder (R : S.ReverseRecovery) (i : S.I)
    (K : Ω → Ω → ℝ) :
    crossIntegral R.cuspPartialLaw K (R.cuspSourceRemainder i) (R.cuspSourceRemainder i) =
      crossIntegral μ K (R.cuspSourceRemainder i) (R.cuspSourceRemainder i) := by
  let : IsProbabilityMeasure R.cuspPartialLaw := R.cuspPartialLaw_probability
  unfold crossIntegral
  rw [← Measure.prod_restrict, R.cuspPartialLaw_restrict_remainder i, Measure.prod_restrict]
theorem cuspPartial_shifted_row_total (R : S.ReverseRecovery)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (C : Set Ω) (hC : MeasurableSet C)
    (hkeep : R.cuspPartialLaw.restrict C = μ.restrict C) :
    rowIntegral R.cuspPartialLaw (shiftedKernel W m) C =
      2 * (c - m * d) * μ.real C +
        kernelPairing (μ := μ) (shiftedKernel W m)
          (MissingFlow.direction μ R.cuspPartialFlow) (C.indicator (fun _ => 1)) := by
  let v := MissingFlow.direction μ R.cuspPartialFlow
  have hv : Integrable v μ := MissingFlow.integrable_direction
    (MissingFlow.integrable_sourceSlice R.isFullReverseFlow.integrable
      R.measurableSet_source.compl)
  have hbelow : ∀ᵐ x ∂μ, -1 ≤ v x := MissingFlow.direction_ge_neg_one
    (MissingFlow.nonnegative_sourceSlice R.isFullReverseFlow.nonnegative R.cuspSourceᶜ)
    (R.isFullReverseFlow.retained_supply_le_one R.cuspSource)
  have hw := integrableTiltWeight_integrable v hv 1
  have hw0 := integrableTiltWeight_nonnegative v hbelow 1 ⟨by norm_num, le_rfl⟩
  have hwfun : integrableTiltWeight v 1 = fun x => 1 + v x := by
    funext x
    simp only [integrableTiltWeight, one_mul]
  have hrow (x : Ω) : (∫ y, shiftedKernel W m x y ∂R.cuspPartialLaw) =
      applyKernel (μ := μ) (shiftedKernel W m) (fun y => 1 + v y) x := by
    change (∫ y, shiftedKernel W m x y ∂weightedMeasure (μ := μ)
      (integrableTiltWeight v 1)) = _
    simpa only [hwfun] using
      integral_weightedMeasure_eq_applyKernel (integrableTiltWeight v 1)
        hw.aestronglyMeasurable.aemeasurable hw0 (shiftedKernel W m) x
  have heq : rowIntegral R.cuspPartialLaw (shiftedKernel W m) C =
      kernelPairing (μ := μ) (shiftedKernel W m) (fun y => 1 + v y)
        (C.indicator (fun _ => 1)) := by
    unfold rowIntegral
    rw [hkeep]
    simp_rw [hrow]
    exact (pairing_indicator_row _ (shiftedKernel_measurable W m)
      (shiftedKernel_bound W m) _ ((integrable_const 1).add hv) C hC).symm
  rw [heq, pairing_add_left _ (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    (fun _ => 1) v _ (integrable_const 1) hv ((integrable_const 1).indicator hC),
    pairing_indicator_row _ (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
      (fun _ => 1) (integrable_const 1) C hC]
  have hflat : (∫ x in C, applyKernel (μ := μ) (shiftedKernel W m) (fun _ => 1) x ∂μ) =
      2 * (c - m * d) * μ.real C := by
    rw [integral_congr_ae (ae_restrict_of_ae (hW.stationary.mono (fun x hx => by
      simpa only [applyKernel, mul_one] using hx))), setIntegral_const, smul_eq_mul, mul_comm]
  rw [hflat]
theorem cuspPartial_charge_row_total (R : S.ReverseRecovery)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (C : Set Ω) (hC : MeasurableSet C)
    (hkeep : R.cuspPartialLaw.restrict C = μ.restrict C) :
    rowIntegral R.cuspPartialLaw (chargeKernel W) C =
      2 * (c - m * d) * μ.real C +
        kernelPairing (μ := μ) (shiftedKernel W m)
          (MissingFlow.direction μ R.cuspPartialFlow) (C.indicator (fun _ => 1)) +
        m * rowIntegral R.cuspPartialLaw (adjacencyKernel W) C := by
  let : IsProbabilityMeasure R.cuspPartialLaw := R.cuspPartialLaw_probability
  have h := charge_row_eq_shifted_add R.cuspPartialModel m C hC
  change rowIntegral R.cuspPartialLaw (chargeKernel W) C =
    rowIntegral R.cuspPartialLaw (shiftedKernel W m) C +
      m * rowIntegral R.cuspPartialLaw (adjacencyKernel W) C at h
  rw [R.cuspPartial_shifted_row_total hW C hC hkeep] at h
  exact h
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem cuspPartial_charge_row_head (R : S.ReverseRecovery) (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r}) :
    rowIntegral R.cuspPartialLaw (chargeKernel W) {x | S.ρ x = r.val} =
      S.originalAtomMass r * (2 * (c - m * d) + m +
        (-m) * (S.originalAtomMass r + μ.real R.cuspSource) + R.cuspFlowPeakMean r) := by
  have hb : S.originalAtomMass r ≠ 0 :=
    (ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top μ _)).ne'
  rw [R.cuspPartial_charge_row_total hW _ (S.hfibers r.val r.property).1
    (R.cuspPartialLaw_restrict_head r hW hr),
    R.cuspPartial_adjacency_row_head r hW hd hgap hr]
  change 2 * (c - m * d) * S.originalAtomMass r + _ + _ = _
  unfold cuspFlowPeakMean
  field_simp [hb]
  ring
theorem cuspPartial_charge_row_peak (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    rowIntegral R.cuspPartialLaw (chargeKernel W) (R.cuspSourcePeak i) =
      S.originalAtomMass i * (2 * (c - m * d) + m +
        (-m) * (S.originalAtomMass r + S.originalAtomMass i) +
        R.cuspFlowPeakMean r - R.cuspPeakCredit r i) := by
  have hA : S.originalAtomMass i ≠ 0 :=
    (ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)).ne'
  rw [R.cuspPartial_charge_row_total hW _ (R.measurableSet_cuspSourcePeak i)
    (R.cuspPartialLaw_restrict_peak i), R.cuspSourcePeak_mass_original i hinside,
    R.cuspPartial_adjacency_row_peak r i hW hd hgap hr hinside]
  unfold cuspPeakCredit
  field_simp [hA]
  ring
theorem cuspPartial_charge_row_remainder (R : S.ReverseRecovery) (r i : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r}) :
    rowIntegral R.cuspPartialLaw (chargeKernel W) (R.cuspSourceRemainder i) =
      μ.real (R.cuspSourceRemainder i) * (2 * (c - m * d) + m +
        (-m) * S.originalAtomMass r + R.cuspFlowPeakMean r) +
        (-m) * R.cuspRemainderMissing i - R.cuspRemainderCredit r i := by
  rw [R.cuspPartial_charge_row_total hW _ (R.measurableSet_cuspSourceRemainder i)
    (R.cuspPartialLaw_restrict_remainder i),
    R.cuspPartial_adjacency_row_remainder r i hW hd hgap hr]
  unfold cuspRemainderCredit
  ring
theorem cuspPartial_charge_cross_remainder_peak (R : S.ReverseRecovery) (r i : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource) :
    crossIntegral R.cuspPartialLaw (chargeKernel W)
      (R.cuspSourceRemainder i) (R.cuspSourcePeak i) =
        S.originalAtomMass i * (R.cuspCrossEnergy i -
          (-m) * μ.real (R.cuspSourceRemainder i)) := by
  let : IsProbabilityMeasure R.cuspPartialLaw := R.cuspPartialLaw_probability
  have hA : S.originalAtomMass i ≠ 0 :=
    (ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ _)).ne'
  have h := charge_cross_eq_shifted_add R.cuspPartialModel m
    (R.cuspSourceRemainder i) (R.cuspSourcePeak i)
  change crossIntegral R.cuspPartialLaw (chargeKernel W) _ _ =
    crossIntegral R.cuspPartialLaw (shiftedKernel W m) _ _ +
      m * crossIntegral R.cuspPartialLaw (adjacencyKernel W) _ _ at h
  rw [h, R.cuspPartial_cross_remainder_peak,
    R.cuspPartial_adjacency_cross_remainder_peak r i hW hd hgap hr hinside]
  unfold cuspCrossEnergy
  field_simp [hA]
  ring
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem cuspPartial_charge_cross_remainder_remainder (R : S.ReverseRecovery) (i : S.I) :
    crossIntegral R.cuspPartialLaw (chargeKernel W)
      (R.cuspSourceRemainder i) (R.cuspSourceRemainder i) =
        R.cuspRemainderEnergy i - (-m) *
          ((μ.real (R.cuspSourceRemainder i)) ^ 2 - R.cuspRemainderMissing i) := by
  let : IsProbabilityMeasure R.cuspPartialLaw := R.cuspPartialLaw_probability
  have h := charge_cross_eq_shifted_add R.cuspPartialModel m
    (R.cuspSourceRemainder i) (R.cuspSourceRemainder i)
  change crossIntegral R.cuspPartialLaw (chargeKernel W) _ _ =
    crossIntegral R.cuspPartialLaw (shiftedKernel W m) _ _ +
      m * crossIntegral R.cuspPartialLaw (adjacencyKernel W) _ _ at h
  rw [h, R.cuspPartial_cross_remainder_remainder,
    R.cuspPartial_adjacency_cross_remainder_remainder]
  unfold cuspRemainderEnergy
  ring
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspSourceScore
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open WholeSourceChild KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
theorem exists_cusp_source_child_score (R : S.ReverseRecovery) (r i : S.I)
    {d c a e : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hr : R.plateau = {r}) (hmissing : 1 - 2 * d = a ^ 2)
    (hvalue : c = (1 - a) * a ^ 2 + e)
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hsourceEdge : 0 < ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ) :
    ∃ child : Model Ω (law R.cuspPartialLaw {x | S.ρ x = r.val}
        (R.cuspSourcePeak i) (R.cuspSourceRemainder i)),
      FullFeasible child ∧
      objective child ≤ max (R.height ^ 2 / 4) (R.cuspOutsideSquares r i) ∧
      objective child - R.height ^ 2 / 4 =
        e + (2 - 2 * a - (-m)) * a ^ 2 / 2 + (-m) * R.cuspOutsideSquares r i / 2 +
          kernelEnergy (μ := μ) (shiftedKernel W m)
            (MissingFlow.direction μ R.cuspPartialFlow) / 2 +
          (-m - 1) * R.height ^ 2 / 4 -
          (R.height / 2 - S.originalAtomMass i) * R.cuspPeakCredit r i -
          ((R.height / 2 - μ.real (R.cuspSourceRemainder i)) /
            μ.real (R.cuspSourceRemainder i)) * R.cuspRemainderCredit r i +
          ((R.height / 2 - S.originalAtomMass i) *
            (R.height / 2 - μ.real (R.cuspSourceRemainder i)) /
            μ.real (R.cuspSourceRemainder i)) * R.cuspCrossEnergy i -
          (S.originalAtomMass i + S.originalAtomMass r) * R.cuspRemainderEnergy i /
            (2 * μ.real (R.cuspSourceRemainder i)) := by
  let : IsProbabilityMeasure R.cuspPartialLaw := R.cuspPartialLaw_probability
  let : NullSingletonClass R.cuspPartialLaw := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hkernel : chargeKernel R.cuspPartialModel = chargeKernel W := by
    funext x y
    exact R.cuspPartialModel_moment CappedColor.charge (x, y)
  have hg := R.cuspPartialLaw_child_graph r i hW hd hgap hr
  have hPS : Disjoint {x | S.ρ x = r.val} R.cuspSource := by
    rw [cuspSource, hr]
    exact S.disjoint_singleton_fiber_source r
  have hPI : Disjoint {x | S.ρ x = r.val} (R.cuspSourcePeak i) :=
    hPS.mono_right inter_subset_left
  have hPJ : Disjoint {x | S.ρ x = r.val} (R.cuspSourceRemainder i) :=
    hPS.mono_right sdiff_subset
  have ha : 0 < R.cuspPartialLaw.real (R.cuspSourcePeak i) := by
    rw [R.cuspPartialLaw_mass_peak i hinside, originalAtomMass]
    exact ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top _ _)
  have hz : 0 < R.cuspPartialLaw.real (R.cuspSourceRemainder i) := by
    rw [R.cuspPartialLaw_mass_remainder i]
    exact R.cuspSourceRemainder_mass_pos i hsourceEdge
  have hsum : S.originalAtomMass i + μ.real (R.cuspSourceRemainder i) =
      μ.real R.cuspSource := by
    simpa only [R.cuspSourcePeak_mass_original i hinside] using
      R.cuspSource_mass_decomposition i
  have hheight : S.originalAtomMass r + S.originalAtomMass i +
      μ.real (R.cuspSourceRemainder i) = R.height := by
    have h := R.singleton_height_eq_mass_add_source r hr
    change R.height = S.originalAtomMass r + μ.real (S.reverseCompulsorySource {r}) at h
    have hs : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
    rw [← hs] at h
    linarith
  have hcurrent : objective R.cuspPartialModel = (1 - a) * a ^ 2 + e +
      (-m) * R.cuspDensityDrop d + kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ R.cuspPartialFlow) / 2 := by
    have h := hW.missing_flow_endpoint_budget R.cuspPartialFlow
      (MissingFlow.integrable_sourceSlice R.isFullReverseFlow.integrable
        R.measurableSet_source.compl)
      (MissingFlow.nonnegative_sourceSlice R.isFullReverseFlow.nonnegative R.cuspSourceᶜ)
      (R.isFullReverseFlow.retained_supply_le_one R.cuspSource)
    change (2 * (c - m * d) + m) + kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ R.cuspPartialFlow) =
      2 * objective R.cuspPartialModel + m * (1 - 2 * density R.cuspPartialModel) at h
    unfold cuspDensityDrop
    nlinarith [hvalue]
  have hrowP : rowIntegral R.cuspPartialLaw (chargeKernel R.cuspPartialModel)
      {x | S.ρ x = r.val} = R.cuspPartialLaw.real {x | S.ρ x = r.val} *
      (2 * (c - m * d) + m + (-m) *
        (R.cuspPartialLaw.real {x | S.ρ x = r.val} +
          R.cuspPartialLaw.real (R.cuspSourcePeak i) +
          R.cuspPartialLaw.real (R.cuspSourceRemainder i)) + R.cuspFlowPeakMean r) := by
    simpa only [hkernel, R.cuspPartialLaw_mass_head r hW hr, R.cuspPartialLaw_mass_peak i hinside,
      R.cuspPartialLaw_mass_remainder i, ← hsum, add_assoc] using
      R.cuspPartial_charge_row_head r hW hd hgap hr
  have hrowI := R.cuspPartial_charge_row_peak r i hW hd hgap hr hinside
  have hrowJ := R.cuspPartial_charge_row_remainder r i hW hd hgap hr
  have hcross := R.cuspPartial_charge_cross_remainder_peak r i hW hd hgap hr hinside
  have hinternal := R.cuspPartial_charge_cross_remainder_remainder i
  have hhole := R.cusp_source_hole_identity r i hW hd hgap hr hinside
  rw [hmissing, ← hsum] at hhole
  obtain ⟨child, hchild, hcost, hscore⟩ := exists_child_with_cusp_score
    R.cuspPartialModel (R.cuspPartialModel_fullFeasible hW.full)
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.measurable_adjacency W m)
    (PhysicalRepresentative.adjacency_symm W m) hg.1 S.collapsedPartLabel
    S.measurable_collapsedPartLabel {x | S.ρ x = r.val} (R.cuspSourcePeak i)
    (R.cuspSourceRemainder i) (S.hfibers r.val r.property).1
    (R.measurableSet_cuspSourcePeak i) (R.measurableSet_cuspSourceRemainder i)
    hPI hPJ (R.cuspSource_disjoint_peak_remainder i) ha hz hg.2.1 hg.2.2.1
    (hg.2.2.2.mono (fun _ hx => hx.1)) (hg.2.2.2.mono (fun _ hx => hx.2))
    a e (-m) (2 * (c - m * d) + m)
    (R.cuspFlowPeakMean r) (R.cuspPeakCredit r i) (R.cuspRemainderCredit r i)
    (R.cuspCrossEnergy i) (R.cuspRemainderEnergy i) (R.cuspRemainderMissing i)
    (kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow))
    (R.cuspDensityDrop d) hcurrent hrowP
    (by simpa only [hkernel, R.cuspPartialLaw_mass_head r hW hr,
      R.cuspPartialLaw_mass_peak i hinside] using hrowI)
    (by simpa only [hkernel, R.cuspPartialLaw_mass_head r hW hr,
      R.cuspPartialLaw_mass_remainder i] using hrowJ)
    (by simpa only [hkernel, R.cuspPartialLaw_mass_peak i hinside,
      R.cuspPartialLaw_mass_remainder i] using hcross)
    (by simpa only [hkernel, R.cuspPartialLaw_mass_remainder i] using hinternal)
    (by simpa only [R.cuspPartialLaw_mass_head r hW hr, R.cuspPartialLaw_mass_peak i hinside,
      R.cuspPartialLaw_mass_remainder i, cuspOutsideSquares] using hhole)
  rw [R.cuspPartialLaw_halfMass r i hW hr hinside] at hcost hscore
  rw [R.cuspPartialLaw_mass_head r hW hr, R.cuspPartialLaw_mass_peak i hinside,
    R.cuspPartialLaw_mass_remainder i, hheight] at hscore
  have hpow : (R.height / 2) ^ 2 = R.height ^ 2 / 4 := by ring
  exact ⟨child, hchild, by simpa only [hpow, cuspOutsideSquares] using hcost,
    by simpa only [hpow, cuspOutsideSquares] using hscore⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspThreeHighSourceAccounting
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
set_option maxHeartbeats 800000 in
theorem exists_cusp_three_high_normalized_child (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hell : 1 ≤ -m) (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) :
    let T := R.height
    let X := S.originalAtomMass i / T
    let t := μ.real (R.cuspSourceRemainder i) / T
    let y := (1 / 9 : ℝ) / T ^ 2
    let q := R.cuspOutsideSquares r i / T ^ 2
    let e := (c - 2 / 27) / T ^ 2
    let V := kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ R.cuspPartialFlow) / T ^ 2
    let cI := R.cuspPeakCredit r i / T
    let CJ := R.cuspRemainderCredit r i / T ^ 2
    let Phi := R.cuspCrossEnergy i / T
    let FJ := R.cuspRemainderEnergy i / T ^ 2
    0 < e ∧ 0 ≤ V ∧ 0 ≤ cI ∧ 0 ≤ CJ ∧ 0 ≤ Phi ∧ 0 ≤ FJ ∧
      FJ / 2 ≤ ((t + Real.sqrt (t ^ 2 + 2 * X * t)) / 2) * Phi ∧
      e + V / 2 + (X * cI + CJ + X * Phi + FJ / 2) ≤
        ((4 / 3 + m) * (1 - y) - (-m - 1) * q) / 2 ∧
      ∃ C : ℝ, C ≤ max (1 / 4) q ∧
        C - 1 / 4 = e + V / 2 + (4 / 3 + m) * y / 2 + (-m - 1) / 4 + (-m) * q / 2 -
          ((1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ -
            ((1 / 2 - X) * (1 / 2 - t) / t) * Phi + (1 - t) * FJ / (2 * t)) := by
  let T := R.height
  let A := S.originalAtomMass i
  let b := S.originalAtomMass r
  let z := μ.real (R.cuspSourceRemainder i)
  let E := kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow)
  let V := kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow)
  let cI := R.cuspPeakCredit r i
  let CJ := R.cuspRemainderCredit r i
  let Phi := R.cuspCrossEnergy i
  let FJ := R.cuspRemainderEnergy i
  let Q := R.cuspOutsideSquares r i
  let e := c - 2 / 27
  have hdk' : d = (1 - 1 / (3 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  have hp := hW.cusp_contact_parameters 3 (by norm_num) hdk' hgap hglobal
  have hd := hp.1
  have he : 0 < e := by
    have h := hp.2.2.2.2
    rw [hdk] at h
    norm_num at h
    dsimp [e]
    linarith only [h]
  have hsourceEdge := R.cusp_three_source_edge_integral_pos hdk hW hgap hglobal hell
  have hz : 0 < z := R.cuspSourceRemainder_mass_pos i hsourceEdge
  have hA : 0 < A := ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne'
    (measure_ne_top μ _)
  have hT : 0 < T := R.height_pos
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
  have hs : A + z = μ.real R.cuspSource := by
    have h := R.cuspSource_mass_decomposition i
    rwa [R.cuspSourcePeak_mass_original i hinside] at h
  have hheight : T = b + A + z := by
    have h := R.singleton_height_eq_mass_add_source r hr
    change R.height = b + μ.real (S.reverseCompulsorySource {r}) at h
    have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
    rw [← hc, ← hs] at h
    exact h.trans (by ring)
  have hV : 0 ≤ V := R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hd hgap
    R.measurableSet_source.compl
  have hcI : 0 ≤ cI := R.cuspPeakCredit_nonnegative hW hd hgap r i hr hinside
  have hCJ : 0 ≤ CJ := R.cuspRemainderCredit_nonnegative hW hd hgap r i hr
  have hPhi : 0 ≤ Phi := R.cuspCrossEnergy_nonnegative hW i
  have hFJ : 0 ≤ FJ := R.cuspRemainderEnergy_nonnegative hW i
  have htrace := R.cusp_source_finite_pivot_energy_le r i hW hd hgap hr hinside hpeak hsourceEdge
  change FJ / 2 ≤ (z + Real.sqrt (z ^ 2 + 2 * A * z)) / 2 * Phi at htrace
  have hfull := R.cusp_full_flow_energy hW hd hgap r i hr hinside
  change E = V + 2 * (A * cI + CJ) + 2 * A * Phi + FJ at hfull
  have hbudget := R.cusp_three_endpoint_source_budget r hdk hW hgap hglobal hell hr
  rw [← R.cuspOutsideSquares_eq_whole r i] at hbudget
  norm_num only [Nat.cast_ofNat] at hbudget
  change e + E / 2 + (-m - 1) * Q / 2 ≤ (4 / 3 + m) * (T ^ 2 - 1 / 9) / 2 at hbudget
  have hrawbudget : e + V / 2 + (A * cI + CJ + A * Phi + FJ / 2) ≤
      (4 / 3 + m) * (T ^ 2 - 1 / 9) / 2 - (-m - 1) * Q / 2 := by
    linarith only [hfull, hbudget]
  have hvalue : c = (1 - 1 / 3 : ℝ) * (1 / 3 : ℝ) ^ 2 + e := by dsimp [e]; ring
  obtain ⟨child, _, hcost, hscore⟩ := R.exists_cusp_source_child_score r i hW hd hgap hr
    (show 1 - 2 * d = (1 / 3 : ℝ) ^ 2 by norm_num [hdk]) hvalue hinside hsourceEdge
  change objective child ≤ max (T ^ 2 / 4) Q at hcost
  change objective child - T ^ 2 / 4 =
    e + (2 - 2 * (1 / 3) - (-m)) * (1 / 3) ^ 2 / 2 + (-m) * Q / 2 + V / 2 +
      (-m - 1) * T ^ 2 / 4 - (T / 2 - A) * cI - ((T / 2 - z) / z) * CJ +
      ((T / 2 - A) * (T / 2 - z) / z) * Phi - (A + b) * FJ / (2 * z) at hscore
  change 0 < e / T ^ 2 ∧ 0 ≤ V / T ^ 2 ∧ 0 ≤ cI / T ∧ 0 ≤ CJ / T ^ 2 ∧
    0 ≤ Phi / T ∧ 0 ≤ FJ / T ^ 2 ∧
    FJ / T ^ 2 / 2 ≤ ((z / T + Real.sqrt ((z / T) ^ 2 + 2 * (A / T) * (z / T))) / 2) *
      (Phi / T) ∧
    e / T ^ 2 + V / T ^ 2 / 2 + ((A / T) * (cI / T) + CJ / T ^ 2 +
      (A / T) * (Phi / T) + FJ / T ^ 2 / 2) ≤
      ((4 / 3 + m) * (1 - (1 / 9 : ℝ) / T ^ 2) - (-m - 1) * (Q / T ^ 2)) / 2 ∧
    ∃ C : ℝ, C ≤ max (1 / 4) (Q / T ^ 2) ∧
      C - 1 / 4 = e / T ^ 2 + V / T ^ 2 / 2 +
        (4 / 3 + m) * ((1 / 9 : ℝ) / T ^ 2) / 2 + (-m - 1) / 4 + (-m) * (Q / T ^ 2) / 2 -
        ((1 / 2 - A / T) * (cI / T) + ((1 / 2 - z / T) / (z / T)) * (CJ / T ^ 2) -
          ((1 / 2 - A / T) * (1 / 2 - z / T) / (z / T)) * (Phi / T) +
          (1 - z / T) * (FJ / T ^ 2) / (2 * (z / T)))
  refine ⟨div_pos he hT2, div_nonneg hV hT2.le, div_nonneg hcI hT.le,
    div_nonneg hCJ hT2.le, div_nonneg hPhi hT.le, div_nonneg hFJ hT2.le, ?_, ?_,
    objective child / T ^ 2, ?_, ?_⟩
  · have hsqrt : Real.sqrt ((z / T) ^ 2 + 2 * (A / T) * (z / T)) =
        Real.sqrt (z ^ 2 + 2 * A * z) / T := by
      rw [show (z / T) ^ 2 + 2 * (A / T) * (z / T) =
        (z ^ 2 + 2 * A * z) / T ^ 2 by field_simp]
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hT.le]
    rw [hsqrt]
    have hl : FJ / T ^ 2 / 2 = (FJ / 2) / T ^ 2 := by ring
    have hr : ((z / T + Real.sqrt (z ^ 2 + 2 * A * z) / T) / 2) * (Phi / T) =
        ((z + Real.sqrt (z ^ 2 + 2 * A * z)) / 2 * Phi) / T ^ 2 := by ring
    rw [hl, hr]
    exact (div_le_div_iff_of_pos_right hT2).mpr htrace
  · have hl : e / T ^ 2 + V / T ^ 2 / 2 + ((A / T) * (cI / T) + CJ / T ^ 2 +
        (A / T) * (Phi / T) + FJ / T ^ 2 / 2) =
        (e + V / 2 + (A * cI + CJ + A * Phi + FJ / 2)) / T ^ 2 := by ring
    have hr : ((4 / 3 + m) * (1 - (1 / 9 : ℝ) / T ^ 2) - (-m - 1) * (Q / T ^ 2)) / 2 =
        ((4 / 3 + m) * (T ^ 2 - 1 / 9) / 2 - (-m - 1) * Q / 2) / T ^ 2 := by
      field_simp
    rw [hl, hr]
    exact (div_le_div_iff_of_pos_right hT2).mpr hrawbudget
  · rw [show max (1 / 4 : ℝ) (Q / T ^ 2) = max (T ^ 2 / 4) Q / T ^ 2 by
      rw [← max_div_div_right hT2.le]; congr 1; field_simp]
    exact (div_le_div_iff_of_pos_right hT2).mpr hcost
  · have hab : A + b = T - z := by linarith only [hheight]
    rw [show objective child / T ^ 2 - 1 / 4 =
      (objective child - T ^ 2 / 4) / T ^ 2 by field_simp, hscore, hab]
    field_simp
    ring
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- CappedUniversalSet
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def universalSetEdit (C : Set Ω) (z : ((Ω × Ω) × CappedColor)) : CappedColor :=
  if z.1.1 ∈ C ∨ z.1.2 ∈ C then zeroChargePresent else z.2
theorem measurable_universalSetEdit (C : Set Ω) (hC : MeasurableSet C) :
    Measurable (universalSetEdit C) :=
  measurable_const.ite ((hC.preimage (by fun_prop)).union (hC.preimage (by fun_prop)))
    measurable_snd
def universalSet (W : Model Ω μ) (C : Set Ω) (hC : MeasurableSet C) : Model Ω μ :=
  W.edit (universalSetEdit C) (measurable_universalSetEdit C hC)
    (Eventually.of_forall (fun _ _ => by simp [universalSetEdit, or_comm]))
theorem feasible_universalSet (W : Model Ω μ) {r : ℕ} (hW : Feasible r W)
    (C : Set Ω) (hC : MeasurableSet C) : Feasible r (universalSet W C hC) := by
  intro n hn hnr
  filter_upwards [ae_all_subclique_tests W hW n] with x hx
  unfold cliqueLaw universalSet
  rw [DecoratedKernel.sampleLaw_edit]
  have hm : Measurable (fun c : CliquePair n → CappedColor =>
      fun p => universalSetEdit C ((x p.val.1, x p.val.2), c p)) :=
    measurable_pi_iff.mpr (fun p =>
      (measurable_universalSetEdit C hC).comp (measurable_const.prodMk (measurable_pi_apply p)))
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (continuous_violation n).measurable measurable_const)).2
  filter_upwards [hx] with c hc
  have he : (fun p => universalSetEdit C ((x p.val.1, x p.val.2), c p)) =
      universalConfiguration (fun i => decide (x i ∈ C)) c := by
    funext p
    simp [universalSetEdit, universalConfiguration]
  rw [he]
  exact violation_universalConfiguration _ _ (fun k hk hkn e => hc k hk (hkn.trans hnr) e)
theorem fullFeasible_universalSet (W : Model Ω μ) (hW : FullFeasible W)
    (C : Set Ω) (hC : MeasurableSet C) : FullFeasible (universalSet W C hC) :=
  fun r => feasible_universalSet W (hW r) C hC
omit [IsProbabilityMeasure μ] in
theorem moment_universalSet (W : Model Ω μ) (C : Set Ω) (hC : MeasurableSet C)
    (p : Ω × Ω) (h : CappedColor → ℝ) (hh : StronglyMeasurable h) :
    (universalSet W C hC).moment h p =
      if p.1 ∈ C ∨ p.2 ∈ C then h zeroChargePresent else W.moment h p := by
  change (∫ c, h c ∂W.editKernel (universalSetEdit C) p) = _
  rw [DecoratedKernel.editKernel_apply _ _ (measurable_universalSetEdit C hC),
    integral_map_of_stronglyMeasurable (φ := fun c => universalSetEdit C (p, c))
      ((measurable_universalSetEdit C hC).comp measurable_prodMk_left) hh]
  by_cases hp : p.1 ∈ C ∨ p.2 ∈ C
  · simp only [universalSetEdit, hp, ↓reduceIte]
    simp
  · simp only [universalSetEdit, hp, ↓reduceIte]
    rfl
omit [IsProbabilityMeasure μ] in
theorem adjacency_moment_universalSet (W : Model Ω μ) (C : Set Ω) (hC : MeasurableSet C)
    (p : Ω × Ω) :
    (universalSet W C hC).moment CappedColor.adjacency p =
      if p.1 ∈ C ∨ p.2 ∈ C then 1 else W.moment CappedColor.adjacency p := by
  rw [moment_universalSet W C hC p _
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable, adjacency_zeroChargePresent]
omit [IsProbabilityMeasure μ] in
theorem charge_moment_universalSet (W : Model Ω μ) (C : Set Ω) (hC : MeasurableSet C)
    (p : Ω × Ω) :
    (universalSet W C hC).moment CappedColor.charge p =
      if p.1 ∈ C ∨ p.2 ∈ C then 0 else W.moment CappedColor.charge p := by
  rw [moment_universalSet W C hC p _
    CappedColor.continuous_charge.measurable.stronglyMeasurable, charge_zeroChargePresent]
theorem universalSet_independent_comparison (W : Model Ω μ) (P C : Set Ω)
    (hP : MeasurableSet P) (hC : MeasurableSet C) (hCP : C ⊆ P)
    (hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ P →
      W.moment CappedColor.adjacency p = 0) :
    density W + μ.real C * μ.real P - (μ.real C) ^ 2 / 2 ≤
        density (universalSet W C hC) ∧
      objective W - μ.real C * (1 - μ.real P) ≤ objective (universalSet W C hC) := by
  let U := universalSet W C hC
  let Z := C ×ˢ P ∪ (P \ C) ×ˢ C
  let F := C ×ˢ Pᶜ ∪ Pᶜ ×ˢ C
  have hZ : MeasurableSet Z := (hC.prod hP).union ((hP.diff hC).prod hC)
  have hF : MeasurableSet F := (hC.prod hP.compl).union (hP.compl.prod hC)
  have hDZ : Disjoint (C ×ˢ P) ((P \ C) ×ˢ C) := Set.disjoint_left.mpr
    (fun _ hp hq => hq.1.2 hp.1)
  have hDF : Disjoint (C ×ˢ Pᶜ) (Pᶜ ×ˢ C) := Set.disjoint_left.mpr
    (fun _ hp hq => hq.1 (hCP hp.1))
  have hZm : (μ.prod μ).real Z = 2 * μ.real C * μ.real P - (μ.real C) ^ 2 := by
    rw [measureReal_union hDZ ((hP.diff hC).prod hC),
      measureReal_prod_prod, measureReal_prod_prod,
      measureReal_sdiff (μ := μ) hCP hC]
    ring
  have hFm : (μ.prod μ).real F = 2 * μ.real C * (1 - μ.real P) := by
    rw [measureReal_union hDF (hP.compl.prod hC),
      measureReal_prod_prod, measureReal_prod_prod, measureReal_compl hP]
    simp only [probReal_univ]
    ring
  have hA (V : Model Ω μ) : Integrable (V.moment CappedColor.adjacency) (μ.prod μ) :=
    integrable_bounded_moment V CappedColor.adjacency
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2)
  have hY (V : Model Ω μ) : Integrable (V.moment CappedColor.charge) (μ.prod μ) :=
    integrable_bounded_moment V CappedColor.charge
      CappedColor.continuous_charge.measurable.stronglyMeasurable 3 (fun c => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
          (CappedColor.charge_mem c).2.trans (by norm_num)⟩)
  have hAle : ∀ᵐ p ∂μ.prod μ,
      Z.indicator (fun _ => (1 : ℝ)) p ≤
        U.moment CappedColor.adjacency p - W.moment CappedColor.adjacency p := by
    filter_upwards [hind] with p hp
    rw [adjacency_moment_universalSet]
    by_cases hz : p ∈ Z
    · rw [indicator_of_mem hz]
      rcases hz with hz | hz
      · rw [ite_eq_left (Or.inl hz.1), hp (hCP hz.1) hz.2]
        norm_num
      · rw [ite_eq_left (Or.inr hz.2), hp hz.1.1 (hCP hz.2)]
        norm_num
    · rw [indicator_of_notMem hz]
      split_ifs
      · exact sub_nonneg.mpr (adjacency_moment_mem W p).2
      · simp
  have hYle : ∀ᵐ p ∂μ.prod μ,
      W.moment CappedColor.charge p - U.moment CappedColor.charge p ≤
        F.indicator (fun _ => (1 : ℝ)) p := by
    filter_upwards [hind] with p hp
    rw [charge_moment_universalSet]
    by_cases hc : p.1 ∈ C ∨ p.2 ∈ C
    · rw [ite_eq_left hc, sub_zero]
      by_cases hf : p ∈ F
      · rw [indicator_of_mem hf]
        exact (charge_moment_le_adjacency W p).trans (adjacency_moment_mem W p).2
      · rw [indicator_of_notMem hf]
        have hpp : p.1 ∈ P ∧ p.2 ∈ P := by
          rcases hc with hx | hy
          · exact ⟨hCP hx, by by_contra hn; exact hf (Or.inl ⟨hx, hn⟩)⟩
          · exact ⟨by by_contra hn; exact hf (Or.inr ⟨hn, hy⟩), hCP hy⟩
        rw [charge_moment_of_adjacency_zero W p (hp hpp.1 hpp.2)]
    · rw [ite_eq_right hc, sub_self]
      exact indicator_nonneg (fun _ _ => by norm_num) p
  have ha := integral_mono_ae ((integrable_const 1).indicator hZ) ((hA U).sub (hA W)) hAle
  have hy := integral_mono_ae ((hY W).sub (hY U)) ((integrable_const 1).indicator hF) hYle
  simp only [Pi.sub_apply] at ha hy
  rw [integral_indicator hZ, setIntegral_const, smul_eq_mul, mul_one,
    integral_sub (hA U) (hA W), hZm] at ha
  rw [integral_indicator hF, setIntegral_const, smul_eq_mul, mul_one,
    integral_sub (hY W) (hY U), hFm] at hy
  constructor <;> simp only [density, objective] <;> dsimp [U] at ha hy <;>
    linarith only [ha, hy]
end Erdos1017.CappedModel
end
end
-- MultipartiteHeadDustComparison
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.MultipartiteClassMasses
open CappedModel
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
local instance headDustOptionMeasurable : MeasurableSpace (Option ι) := ⊤
theorem objective_le_shrunk_third (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (i : ι) (hT : 1 / 3 < classMass μ q i)
    (hother : ∀ j, j ≠ i → classMass μ q j ≤ 1 / 3) :
    objective W ≤ (1 - 2 * density W - (classMass μ q i) ^ 2) / 3 + 2 / 27 +
      (classMass μ q i - 1 / 3) * (1 - classMass μ q i) := by
  let P := {x | q x = some i}
  let T := classMass μ q i
  have hP : MeasurableSet P := hq (measurableSet_singleton (some i))
  have hT0 : 0 < T := by dsimp [T]; linarith only [hT]
  have hPpos : 0 < μ P := ENNReal.toReal_pos_iff.mp hT0 |>.1
  let w : Fin 2 → ℝ := ![(T - 1 / 3) / T, (1 / 3) / T]
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    fin_cases j
    · exact div_nonneg (by dsimp [T]; linarith only [hT]) hT0.le
    · exact div_nonneg (by norm_num) hT0.le
  have hsum : ∑ j, w j = 1 := by
    simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  obtain ⟨L, hL, hmass⟩ := exists_atomless_class_labels_of_masses P hP hPpos
    (by decide : 0 < 2) w hw hsum
  let C := P ∩ L ⁻¹' {0}
  have hC : MeasurableSet C := hP.inter (hL.measurable (measurableSet_singleton 0))
  have hCP : C ⊆ P := inter_subset_left
  have hCm : μ.real C = T - 1 / 3 := by
    rw [hmass]
    change T * ((T - 1 / 3) / T) = T - 1 / 3
    field_simp
  let q' : Ω → Option ι := fun x => if x ∈ C then none else q x
  have hq' : Measurable q' := measurable_const.ite hC hq
  let U := universalSet W C hC
  have hU : FullFeasible U := fullFeasible_universalSet W hW C hC
  have hmass' (j : ι) : classMass μ q' j =
      if j = i then 1 / 3 else classMass μ q j := by
    have he : {x | q' x = some j} = {x | q x = some j} \ C := by
      ext x
      by_cases hx : x ∈ C <;> simp [q', hx]
    change μ.real {x | q' x = some j} = _
    rw [he]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, measureReal_sdiff (μ := μ) hCP hC, hCm]
      change T - (T - 1 / 3) = 1 / 3
      ring
    · rw [ite_eq_right hj]
      have heq : {x | q x = some j} \ C = {x | q x = some j} := by
        apply sdiff_eq_left.mpr
        apply Set.disjoint_left.mpr
        intro x hx hc
        exact hj (Option.some.inj (hx.symm.trans (hCP hc)))
      rw [heq]
      rfl
  have hsupport' : ∀ᵐ p ∂μ.prod μ, U.moment CappedColor.adjacency p =
      if q' p.1 ≠ q' p.2 ∨ q' p.1 = none then 1 else 0 := by
    filter_upwards [hsupport] with p hp
    rw [adjacency_moment_universalSet]
    by_cases hx : p.1 ∈ C <;> by_cases hy : p.2 ∈ C <;> simp_all [q']
  have hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ P →
      W.moment CappedColor.adjacency p = 0 := by
    filter_upwards [hsupport] with p hp hx hy
    rw [hp]
    simp only [show q p.1 = some i from hx, show q p.2 = some i from hy,
      ne_eq, not_true_eq_false, reduceCtorEq, or_self, ite_false]
  have hcomparison := universalSet_independent_comparison W P C hP hC hCP hind
  rw [hCm] at hcomparison
  change density W + (T - 1 / 3) * T - (T - 1 / 3) ^ 2 / 2 ≤ density U ∧
    objective W - (T - 1 / 3) * (1 - T) ≤ objective U at hcomparison
  have hcost := objective_le_sharp_smallPart U hU q' hq' hsupport' i
    (by rw [hmass']; norm_num) (by rw [hmass']; simp) (by
      intro j
      rw [hmass', hmass']
      simp only [ite_true]
      split_ifs with hj
      · exact le_rfl
      · exact hother j hj)
  have hb := hcost.trans (min_le_right _ _)
  change objective W ≤ (1 - 2 * density W - T ^ 2) / 3 + 2 / 27 +
    (T - 1 / 3) * (1 - T)
  nlinarith only [hcomparison.1, hcomparison.2, hb]
end Erdos1017.MultipartiteClassMasses
end
end
-- SelectedCuspThreeHighTailCap
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem cusp_three_high_outsideSquares_lt_half (R : S.ReverseRecovery) (r : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : 1 ≤ -m)
    (hr : R.plateau = {r}) :
    R.cuspWholeOutsideSquares r / R.height ^ 2 < 1 / 2 := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by rw [hdk]; norm_num
  let T := R.height
  let Q := R.cuspWholeOutsideSquares r
  let ν := missingFlowEndpointLaw μ R.flow
  let := R.isFullReverseFlow.endpoint_probability
  let : NullSingletonClass ν := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hhead : MultipartiteClassMasses.classMass ν S.collapsedPartLabel r = T :=
    (R.classMass_eq_iff hW r).mpr (by rw [hr]; exact Finset.mem_singleton_self r)
  obtain ⟨hcut, hTlo, hThi, _⟩ := R.cusp_three_endpoint_bounds hdk hW hgap hglobal hell
  have hH := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  change 1 - 2 * density R.isFullReverseFlow.endpoint = T ^ 2 + Q at hH
  have hsum := R.isFullReverseFlow.missing_density_eq_classMass_sq hW hd hgap
  have hother (j : S.I) (hj : j ≠ r) :
      MultipartiteClassMasses.classMass ν S.collapsedPartLabel j ≤ 1 / 3 := by
    have hb := R.isFullReverseFlow.classMass_sq_summable.sum_le_tsum {r, j}
      (fun k _ => sq_nonneg (S.reverseClassMass R.flow k))
    have hrj : r ≠ j := Ne.symm hj
    simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hrj), Finset.sum_singleton] at hb
    rw [← hsum] at hb
    change (MultipartiteClassMasses.classMass ν S.collapsedPartLabel r) ^ 2 +
      (MultipartiteClassMasses.classMass ν S.collapsedPartLabel j) ^ 2 ≤ _ at hb
    rw [hhead] at hb
    by_contra hn
    have hlarge := lt_of_not_ge hn
    change 1 / 3 < T at hTlo
    nlinarith only [hb, hcut, hTlo, hlarge]
  have hcost := MultipartiteClassMasses.objective_le_shrunk_third
    R.isFullReverseFlow.endpoint (R.isFullReverseFlow.endpoint_fullFeasible hW.full)
    S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [R.isFullReverseFlow.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp)
    r (hhead ▸ hTlo) hother
  rw [hhead, hH] at hcost
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hp := hW.cusp_contact_parameters 3 (by norm_num)
    (show d = (1 - 1 / (3 : ℝ) ^ 2) / 2 by norm_num [hdk]) hgap hglobal
  have hc : 2 / 27 < c := by
    have h := hp.2.2.2.2
    rw [hdk] at h
    norm_num at h
    linarith only [h]
  have hQ : 0 ≤ Q := tsum_nonneg (fun _ => sq_nonneg _)
  have hproduct := mul_nonneg (show 0 ≤ -m - 1 by linarith only [hell])
    (show 0 ≤ T ^ 2 + Q - 1 / 9 by nlinarith only [hTlo, hQ])
  rw [hdk, hH] at hbudget
  have hcredit : Q / 6 < (T - 1 / 3) * (5 / 6 - 3 * T / 2) := by
    nlinarith only [hcost, hbudget, hE, hc, hproduct, hH]
  have hT0 : 0 < T := R.height_pos
  apply (div_lt_iff₀ (sq_pos_of_pos hT0)).mpr
  by_cases hsmall : T ≤ 7 / 20
  · have hp := mul_nonneg (show 0 ≤ T - 1 / 3 by linarith only [hTlo])
        (show 0 ≤ 3 * T / 2 - 1 / 2 by linarith only [hTlo])
    nlinarith only [hcredit, hp, hsmall, hTlo]
  · have ht := lt_of_not_ge hsmall
    nlinarith only [hcut, hH, ht]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- CuspThreeHighSourcePayment
section
noncomputable section
namespace Erdos1017.CuspThreeHighSourcePayment
theorem cubic_of_endpoint {t r R : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hR : 0 < R)
    (hend : 0 ≤ 3 * R * t + 2 * t ^ 2 - R ^ 3 - 2 * R ^ 2 * t - 3 * R * t ^ 2) :
    0 ≤ 3 * r * t + 2 * t ^ 2 - r ^ 3 - 2 * r ^ 2 * t - 3 * r * t ^ 2 := by
  have hconc : R * (3 * r * t + 2 * t ^ 2 - r ^ 3 - 2 * r ^ 2 * t - 3 * r * t ^ 2) =
      (R - r) * (2 * t ^ 2) +
        r * (3 * R * t + 2 * t ^ 2 - R ^ 3 - 2 * R ^ 2 * t - 3 * R * t ^ 2) +
        r * R * (R - r) * (R + r + 2 * t) := by
    ring
  have h1 : 0 ≤ (R - r) * (2 * t ^ 2) := mul_nonneg (sub_nonneg.mpr hrR) (by positivity)
  have h2 := mul_nonneg hr hend
  have h3 : 0 ≤ r * R * (R - r) * (R + r + 2 * t) :=
    mul_nonneg (mul_nonneg (mul_nonneg hr hR.le) (sub_nonneg.mpr hrR)) (by linarith)
  refine le_of_not_gt fun hneg => ?_
  have hprod := mul_neg_of_pos_of_neg hR hneg
  linarith
theorem radical_gain {t r m : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hrhi : r ^ 2 ≤ 2 * t - t ^ 2) (hm : 0 ≤ m) (hmr : m ≤ r ^ 2)
    (hm9 : m ≤ 9 / 25) :
    m * (r ^ 2 + 2 * r * t + 3 * t ^ 2 - t) ≤ 2 * t * r * (r + t) := by
  have hGd : 0 < 2 * t * r * (r + t) := by positivity
  rcases le_or_gt (r ^ 2 + 2 * r * t + 3 * t ^ 2 - t) 0 with hGn | hGn
  · linarith [mul_nonpos_of_nonneg_of_nonpos hm hGn]
  rcases le_total r (3 / 5) with hr35 | hr35
  · have hP : 0 ≤ 3 * r * t + 2 * t ^ 2 - r ^ 3 - 2 * r ^ 2 * t - 3 * r * t ^ 2 := by
      rcases le_total t (1 / 5) with ht5 | ht5
      · have hbase : 0 ≤ 2 * t - t ^ 2 := by
          nlinarith [mul_pos ht (by linarith : (0 : ℝ) < 2 - t)]
        obtain ⟨R, hR0, hR2⟩ : ∃ R : ℝ, 0 ≤ R ∧ R ^ 2 = 2 * t - t ^ 2 :=
          ⟨Real.sqrt (2 * t - t ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt hbase⟩
        have hrR : r ≤ R := by
          refine le_of_not_gt fun hlt => ?_
          nlinarith [mul_self_lt_mul_self hR0 hlt]
        have hu : 0 ≤ 1 / 5 - t := by linarith
        have hcubic : 0 ≤ 2 - 13 * t + 20 * t ^ 2 - 8 * t ^ 3 := by
          nlinarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu]
        have hside : 2 * t * (1 - t) ≤ R * (1 - 2 * t) := by
          have hleft : 0 ≤ R * (1 - 2 * t) := mul_nonneg hR0 (by linarith)
          refine le_of_not_gt fun hlt => ?_
          have hsq := mul_self_lt_mul_self hleft hlt
          have hexp : R * (1 - 2 * t) * (R * (1 - 2 * t)) =
              (2 * t - t ^ 2) * (1 - 2 * t) ^ 2 := by
            linear_combination (1 - 2 * t) ^ 2 * hR2
          nlinarith [mul_nonneg ht.le hcubic]
        have hend : 0 ≤ 3 * R * t + 2 * t ^ 2 - R ^ 3 - 2 * R ^ 2 * t - 3 * R * t ^ 2 := by
          have heq : 3 * R * t + 2 * t ^ 2 - R ^ 3 - 2 * R ^ 2 * t - 3 * R * t ^ 2 =
              t * (R * (1 - 2 * t) - 2 * t * (1 - t)) := by
            linear_combination (-(R + 2 * t)) * hR2
          rw [heq]
          exact mul_nonneg ht.le (by linarith)
        exact cubic_of_endpoint ht.le hr.le hrR (lt_of_lt_of_le hr hrR) hend
      · exact cubic_of_endpoint ht.le hr.le hr35 (by norm_num)
          (by nlinarith [sq_nonneg t])
    have hcub : r ^ 2 * (r ^ 2 + 2 * r * t + 3 * t ^ 2 - t) ≤ 2 * t * r * (r + t) := by
      nlinarith [mul_nonneg hr.le hP]
    have hscale := mul_le_mul_of_nonneg_right hmr hGn.le
    linarith
  · have ht5 : 1 / 5 ≤ t := by
      refine le_of_not_gt fun hlt => ?_
      nlinarith [sq_nonneg (r - 3 / 5),
        mul_pos (by linarith : (0 : ℝ) < 1 / 5 - t) (by linarith : (0 : ℝ) < 9 / 5 - t)]
    have hs : 0 ≤ r - 3 / 5 := by linarith
    have hw : 0 ≤ t - 1 / 5 := by linarith
    have hP3 : 0 ≤ 50 * t * r * (r + t) - 9 * r * (r + t) - 9 * t * (r + 3 * t - 1) := by
      have heq : 50 * t * r * (r + t) - 9 * r * (r + t) - 9 * t * (r + 3 * t - 1) =
          (t - 1 / 5) * (50 * (r - 3 / 5) ^ 2 + (50 * t + 52) * (r - 3 / 5) +
            3 * t + 84 / 5) + (r - 4 / 5) ^ 2 + 2 / 25 := by
        ring
      have hin : 0 ≤ 50 * (r - 3 / 5) ^ 2 + (50 * t + 52) * (r - 3 / 5) +
          3 * t + 84 / 5 := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 50 * t + 52) hs, sq_nonneg (r - 3 / 5)]
      rw [heq]
      nlinarith [mul_nonneg hw hin, sq_nonneg (r - 4 / 5)]
    have hscale := mul_le_mul_of_nonneg_right hm9 hGn.le
    linarith
theorem head_price {ell X y : ℝ} (hell : 1 ≤ ell) (hell4 : ell < 4 / 3) (hX : 0 < X)
    (hy : 16 / 25 < y) (hy1 : y < 1)
    (hreserve : (4 / 3 - ell) * y < (2 - ell) * X ^ 2) :
    (4 / 3 - ell) * (max (1 / 2 - X) 0 / X) * (1 - y) ≤
      (4 / 3 - ell) * y + (ell - 1) / 2 := by
  have hδ : 0 < 4 / 3 - ell := by linarith
  have ha : 0 < 5 / 3 - ell := by linarith
  have hb : 0 < 2 - ell := by linarith
  have hm : 0 < 1 - y := by linarith
  rcases le_total (1 / 2 - X) 0 with hfar | hnear
  · rw [max_eq_right hfar, zero_div, mul_zero, zero_mul]
    nlinarith [mul_pos hδ (by linarith : (0 : ℝ) < y)]
  rw [max_eq_left hnear]
  have hbal : (4 / 3 - ell) * (2 - ell) ≤ (5 / 3 - ell) ^ 2 := by nlinarith
  have hm2 : (1 - y) ^ 2 ≤ 81 / 625 := by nlinarith [mul_pos hm (sub_pos.mpr hy)]
  have hgap : (4 / 3 - ell) * (2 - ell) * (1 - y) ^ 2 < y * (5 / 3 - ell) ^ 2 := by
    have h1 := mul_le_mul hbal hm2 (sq_nonneg _) (sq_nonneg _)
    nlinarith [mul_pos (sub_pos.mpr hy) (pow_pos ha 2), pow_pos ha 2]
  have hsq : ((4 / 3 - ell) * (1 - y)) ^ 2 < (X * (5 / 3 - ell)) ^ 2 := by
    have hr := mul_lt_mul_of_pos_right hreserve (pow_pos ha 2)
    have hg := mul_lt_mul_of_pos_left hgap hδ
    have hbsq : (2 - ell) * ((4 / 3 - ell) * (1 - y)) ^ 2 <
        (2 - ell) * (X * (5 / 3 - ell)) ^ 2 := by
      nlinarith
    exact lt_of_mul_lt_mul_left hbsq hb.le
  have hlin : (4 / 3 - ell) * (1 - y) ≤ X * (5 / 3 - ell) := by
    refine le_of_not_gt fun hlt => ?_
    nlinarith [mul_self_lt_mul_self (mul_nonneg hX.le ha.le) hlt]
  have heq : (4 / 3 - ell) * ((1 / 2 - X) / X) * (1 - y) =
      (4 / 3 - ell) * (1 / 2 - X) * (1 - y) / X := by
    ring
  rw [heq, div_le_iff₀ hX]
  nlinarith
theorem remainder_price {X t y : ℝ} (ht : 0 < t) (hsum : X + t < 1) (hy0 : 0 ≤ y)
    (hhole : 1 - t ^ 2 - 2 * X * t ≤ y) :
    max (1 / 2 - t) 0 / t * (1 - y) ≤ y := by
  rcases le_total (1 / 2 - t) 0 with hfar | hnear
  · rw [max_eq_right hfar, zero_div, zero_mul]
    exact hy0
  rw [max_eq_left hnear, div_mul_eq_mul_div, div_le_iff₀ ht]
  nlinarith [mul_pos ht (by linarith : (0 : ℝ) < 2 - t - 2 * X)]
theorem correlated_price {X t r y LC LD : ℝ} (hX : 0 < X) (ht : 0 < t)
    (hsum : X + t < 1) (hy : 16 / 25 < y) (hy1 : y < 1) (hr : 0 < r)
    (hr2 : r ^ 2 = t ^ 2 + 2 * X * t) (hhole : 1 - t ^ 2 - 2 * X * t ≤ y)
    (hLC : LC = max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t))
    (hLD : LD = (LC * (r - t) + 1 - t) / r) :
    LD * (1 - y) ≤ y := by
  subst hLD hLC
  have hm : 0 < 1 - y := by linarith
  have hmr : 1 - y ≤ r ^ 2 := by rw [hr2]; linarith
  have hX0 : X ≠ 0 := hX.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hr0 : r ≠ 0 := hr.ne'
  rcases le_or_gt (-(1 / 2 - X) * (1 / 2 - t)) 0 with hC | hC
  · rw [max_eq_right hC, zero_div, zero_mul, zero_add, div_mul_eq_mul_div, div_le_iff₀ hr]
    have hlin : 1 - y ≤ y * r := by
      refine le_of_not_gt fun hlt => ?_
      have hsq := mul_self_lt_mul_self (mul_nonneg (by linarith) hr.le) hlt
      have h1 := mul_le_mul_of_nonneg_left hmr hm.le
      have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 - y ≤ 9 / 25) (sq_nonneg r)
      have h3 := mul_le_mul_of_nonneg_right (by nlinarith : (9 / 25 : ℝ) ≤ y ^ 2)
        (sq_nonneg r)
      nlinarith
    nlinarith [mul_pos ht hm]
  · rw [max_eq_left hC.le]
    have hrhi : r ^ 2 ≤ 2 * t - t ^ 2 := by
      rw [hr2]
      nlinarith [mul_pos ht (by linarith : (0 : ℝ) < 1 - X - t)]
    have hgain := radical_gain ht hr hrhi hm.le hmr (by linarith)
    have hkey : ((X - 1 / 2) * (1 / 2 - t) * (r - t) + X * t * (1 - t + r)) *
        (2 * (r + t)) = (r ^ 2 + 2 * r * t + 3 * t ^ 2 - t) * X := by
      linear_combination (t - 1 / 2) * hr2
    have hval : (-(1 / 2 - X) * (1 / 2 - t) / (X * t) * (r - t) + 1 - t) / r =
        ((X - 1 / 2) * (1 / 2 - t) * (r - t) + X * t * (1 - t)) / (X * t * r) := by
      field_simp
      ring
    rw [hval, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine le_of_not_gt fun hlt => ?_
    have e1 := mul_le_mul_of_nonneg_left hgain hX.le
    have e2 := mul_pos (by linarith : (0 : ℝ) < 2 * (r + t)) (sub_pos.mpr hlt)
    have e3 : ((X - 1 / 2) * (1 / 2 - t) * (r - t) + X * t * (1 - t + r)) *
        (2 * (r + t)) * (1 - y) = (r ^ 2 + 2 * r * t + 3 * t ^ 2 - t) * X * (1 - y) := by
      rw [hkey]
    linarith
theorem source_payment {X t y ell q r LI LJ LC LD L : ℝ}
    (hX : 0 < X) (ht : 0 < t) (hsum : X + t < 1)
    (hy : 16 / 25 < y) (hy1 : y < 1) (hell : 1 ≤ ell) (hell4 : ell < 4 / 3)
    (hq : 0 ≤ q) (hqhalf : q < 1 / 2)
    (hreserve : (4 / 3 - ell) * y < (2 - ell) * X ^ 2)
    (hhole : 1 - t ^ 2 - 2 * X * t ≤ y)
    (hr : 0 < r) (hr2 : r ^ 2 = t ^ 2 + 2 * X * t)
    (hLI : LI = max (1 / 2 - X) 0 / X) (hLJ : LJ = max (1 / 2 - t) 0 / t)
    (hLC : LC = max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t))
    (hLD : LD = (LC * (r - t) + 1 - t) / r) (hL : L = max LI (max LJ LD)) :
    L * ((4 / 3 - ell) * (1 - y) - (ell - 1) * q) / 2 ≤
      (4 / 3 - ell) * y / 2 + (ell - 1) / 4 + ell * q / 2 - max (q - 1 / 4) 0 := by
  have hδ : 0 < 4 / 3 - ell := by linarith
  have hI := head_price hell hell4 hX hy hy1 hreserve
  rw [← hLI] at hI
  have hJ0 := remainder_price ht hsum (by linarith) hhole
  rw [← hLJ] at hJ0
  have hJ : (4 / 3 - ell) * LJ * (1 - y) ≤ (4 / 3 - ell) * y + (ell - 1) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hJ0 hδ.le]
  have hD0 := correlated_price hX ht hsum hy hy1 hr hr2 hhole hLC hLD
  have hD : (4 / 3 - ell) * LD * (1 - y) ≤ (4 / 3 - ell) * y + (ell - 1) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hD0 hδ.le]
  have hLI0 : 0 ≤ LI := by
    rw [hLI]
    exact div_nonneg (le_max_right _ _) hX.le
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact le_trans hLI0 (le_max_left _ _)
  have hLall : (4 / 3 - ell) * L * (1 - y) ≤ (4 / 3 - ell) * y + (ell - 1) / 2 := by
    rw [hL]
    rcases max_choice LI (max LJ LD) with h | h <;> rw [h]
    · exact hI
    · rcases max_choice LJ LD with h' | h' <;> rw [h']
      · exact hJ
      · exact hD
  have hW : L * ((4 / 3 - ell) * (1 - y) - (ell - 1) * q) ≤ (4 / 3 - ell) * L * (1 - y) := by
    nlinarith [mul_nonneg hL0 (mul_nonneg (by linarith : (0 : ℝ) ≤ ell - 1) hq)]
  have hqterm : max (q - 1 / 4) 0 ≤ ell * q / 2 :=
    max_le (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ell - 1) hq])
      (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ell) hq])
  linarith
theorem source_payment_sqrt {X t y ell q : ℝ} (hX : 0 < X) (ht : 0 < t)
    (hsum : X + t < 1) (hy : 16 / 25 < y) (hy1 : y < 1)
    (hell : 1 ≤ ell) (hell4 : ell < 4 / 3) (hq : 0 ≤ q) (hqhalf : q < 1 / 2)
    (hreserve : (4 / 3 - ell) * y < (2 - ell) * X ^ 2)
    (hhole : 1 - t ^ 2 - 2 * X * t ≤ y) :
    max (max (1 / 2 - X) 0 / X) (max (max (1 / 2 - t) 0 / t)
        ((max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t) *
            (Real.sqrt (t ^ 2 + 2 * X * t) - t) + 1 - t) /
          Real.sqrt (t ^ 2 + 2 * X * t))) *
        ((4 / 3 - ell) * (1 - y) - (ell - 1) * q) / 2 ≤
      (4 / 3 - ell) * y / 2 + (ell - 1) / 4 + ell * q / 2 - max (q - 1 / 4) 0 := by
  have hpos : 0 < t ^ 2 + 2 * X * t := by positivity
  exact source_payment (r := Real.sqrt (t ^ 2 + 2 * X * t)) hX ht hsum hy hy1 hell
    hell4 hq hqhalf hreserve hhole (Real.sqrt_pos.2 hpos) (Real.sq_sqrt hpos.le)
    rfl rfl rfl rfl rfl
end Erdos1017.CuspThreeHighSourcePayment
end
end
-- CorrelatedSourceLoss
section
noncomputable section
namespace Erdos1017.CorrelatedSourceLoss
theorem cross_le_max {X t LI LJ LC : ℝ} (hX : 0 < X) (ht : 0 < t)
    (hLI : LI = max (1 / 2 - X) 0 / X) (hLJ : LJ = max (1 / 2 - t) 0 / t)
    (hLC : LC = max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t)) :
    LC ≤ max LI LJ := by
  have hLI0 : 0 ≤ LI := by
    rw [hLI]
    exact div_nonneg (le_max_right _ _) hX.le
  rcases le_or_gt (-(1 / 2 - X) * (1 / 2 - t)) 0 with hC | hC
  · rw [hLC, max_eq_right hC, zero_div]
    exact le_trans hLI0 (le_max_left _ _)
  rw [hLC, max_eq_left hC.le]
  rcases le_total (1 / 2 - X) 0 with hXf | hXn
  · have htn : 0 < 1 / 2 - t := by nlinarith
    refine le_trans ?_ (le_max_right _ _)
    rw [hLJ, max_eq_left htn.le, div_le_div_iff₀ (by positivity) ht]
    nlinarith [mul_nonneg htn.le ht.le]
  · have htf : 1 / 2 - t < 0 := by nlinarith
    refine le_trans ?_ (le_max_left _ _)
    rw [hLI, max_eq_left hXn, div_le_div_iff₀ (by positivity) hX]
    nlinarith [mul_nonneg hXn hX.le]
theorem coefficient_nonneg {X LI LJ LD L : ℝ} (hX : 0 < X)
    (hLI : LI = max (1 / 2 - X) 0 / X) (hL : L = max LI (max LJ LD)) :
    0 ≤ L := by
  rw [hL, hLI]
  exact le_trans (div_nonneg (le_max_right _ _) hX.le) (le_max_left _ _)
theorem source_loss_le {X t r cI CJ Phi FJ LI LJ LC LD L : ℝ}
    (hX : 0 < X) (ht : 0 < t) (hr : 0 < r) (hr2 : r ^ 2 = t ^ 2 + 2 * X * t)
    (hLI : LI = max (1 / 2 - X) 0 / X) (hLJ : LJ = max (1 / 2 - t) 0 / t)
    (hLC : LC = max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t))
    (hLD : LD = (LC * (r - t) + 1 - t) / r) (hL : L = max LI (max LJ LD))
    (hcI : 0 ≤ cI) (hCJ : 0 ≤ CJ) (hPhi : 0 ≤ Phi) (hFJ : 0 ≤ FJ)
    (htrace : FJ / 2 ≤ ((t + r) / 2) * Phi) :
    (1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ -
        ((1 / 2 - X) * (1 / 2 - t) / t) * Phi + (1 - t) * FJ / (2 * t) ≤
      L * (X * cI + CJ + X * Phi + FJ / 2) := by
  have hLIL : LI ≤ L := by
    rw [hL]
    exact le_max_left _ _
  have hLJL : LJ ≤ L := by
    rw [hL]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hLDL : LD ≤ L := by
    rw [hL]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hLCL : LC ≤ L :=
    le_trans (cross_le_max hX ht hLI hLJ hLC) (max_le hLIL hLJL)
  have hI : (1 / 2 - X) * cI ≤ L * (X * cI) := by
    have hLIX : LI * X = max (1 / 2 - X) 0 := by
      rw [hLI]
      field_simp
    have hcoef : 1 / 2 - X ≤ L * X := by
      nlinarith [le_max_left (1 / 2 - X) 0, mul_le_mul_of_nonneg_right hLIL hX.le]
    nlinarith [mul_le_mul_of_nonneg_right hcoef hcI]
  have hJ : ((1 / 2 - t) / t) * CJ ≤ L * CJ := by
    have hcoef : (1 / 2 - t) / t ≤ L := by
      refine le_trans ?_ hLJL
      rw [hLJ]
      exact div_le_div_of_nonneg_right (le_max_left _ _) ht.le
    exact mul_le_mul_of_nonneg_right hcoef hCJ
  have hCX : -((1 / 2 - X) * (1 / 2 - t) / t) ≤ LC * X := by
    have hLCX : LC * X = max (-(1 / 2 - X) * (1 / 2 - t)) 0 / t := by
      rw [hLC]
      field_simp
    rw [hLCX, ← neg_div, neg_mul]
    exact div_le_div_of_nonneg_right (le_max_left _ _) ht.le
  have hpair : LC * X * Phi + ((1 - t) / t) * (FJ / 2) ≤ L * (X * Phi + FJ / 2) := by
    rcases le_or_gt ((1 - t) / t) L with hT | hT
    · nlinarith [mul_le_mul_of_nonneg_right hLCL (mul_nonneg hX.le hPhi),
        mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ FJ / 2)]
    · have hLDr : LD * r = LC * (r - t) + 1 - t := by
        rw [hLD]
        field_simp
      have hLTt : (1 - t) / t * t = 1 - t := div_mul_cancel₀ _ ht.ne'
      have hid : LD * (X + (t + r) / 2) = LC * X + ((1 - t) / t) * ((t + r) / 2) := by
        refine mul_right_cancel₀ (mul_ne_zero hr.ne' ht.ne') ?_
        linear_combination ((X + (t + r) / 2) * t) * hLDr - ((t + r) / 2 * r) * hLTt +
          (LC * t / 2 - (1 - t) / 2) * hr2
      have hh : 0 ≤ X + (t + r) / 2 := by positivity
      have hw := mul_le_mul_of_nonneg_left htrace (sub_pos.mpr hT).le
      have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLDL hh) hPhi
      nlinarith
  have hsplit : (1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ -
        ((1 / 2 - X) * (1 / 2 - t) / t) * Phi + (1 - t) * FJ / (2 * t) =
      (1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ +
        -((1 / 2 - X) * (1 / 2 - t) / t) * Phi + ((1 - t) / t) * (FJ / 2) := by
    ring
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hCX hPhi]
theorem source_loss_le_sqrt {X t cI CJ Phi FJ : ℝ} (hX : 0 < X) (ht : 0 < t)
    (hcI : 0 ≤ cI) (hCJ : 0 ≤ CJ) (hPhi : 0 ≤ Phi) (hFJ : 0 ≤ FJ)
    (htrace : FJ / 2 ≤ ((t + Real.sqrt (t ^ 2 + 2 * X * t)) / 2) * Phi) :
    (1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ -
        ((1 / 2 - X) * (1 / 2 - t) / t) * Phi + (1 - t) * FJ / (2 * t) ≤
      max (max (1 / 2 - X) 0 / X) (max (max (1 / 2 - t) 0 / t)
          ((max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t) *
              (Real.sqrt (t ^ 2 + 2 * X * t) - t) + 1 - t) /
            Real.sqrt (t ^ 2 + 2 * X * t))) *
        (X * cI + CJ + X * Phi + FJ / 2) := by
  have hpos : 0 < t ^ 2 + 2 * X * t := by positivity
  exact source_loss_le (r := Real.sqrt (t ^ 2 + 2 * X * t)) hX ht
    (Real.sqrt_pos.2 hpos) (Real.sq_sqrt hpos.le) rfl rfl rfl rfl rfl
    hcI hCJ hPhi hFJ htrace
end Erdos1017.CorrelatedSourceLoss
end
end
-- SelectedCuspThreeHighSourcePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
theorem no_cusp_three_high_source_peak (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : 1 ≤ -m)
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) : False := by
  let T := R.height
  let X := S.originalAtomMass i / T
  let t := μ.real (R.cuspSourceRemainder i) / T
  let y := (1 / 9 : ℝ) / T ^ 2
  let q := R.cuspOutsideSquares r i / T ^ 2
  let e := (c - 2 / 27) / T ^ 2
  let V := kernelEnergy (μ := μ) (shiftedKernel W m)
    (MissingFlow.direction μ R.cuspPartialFlow) / T ^ 2
  let cI := R.cuspPeakCredit r i / T
  let CJ := R.cuspRemainderCredit r i / T ^ 2
  let Phi := R.cuspCrossEnergy i / T
  let FJ := R.cuspRemainderEnergy i / T ^ 2
  let root := Real.sqrt (t ^ 2 + 2 * X * t)
  let L := max (max (1 / 2 - X) 0 / X) (max (max (1 / 2 - t) 0 / t)
    ((max (-(1 / 2 - X) * (1 / 2 - t)) 0 / (X * t) * (root - t) + 1 - t) / root))
  obtain ⟨hX, ht, hsum, _, hy, hpenalty, hq, _, hreserve, hhole⟩ :=
    R.cusp_three_high_source_normalized_guards r i hdk hW hgap hglobal hell hr hinside hpeak
  change 0 < X at hX
  change 0 < t at ht
  change X + t < 1 at hsum
  change y ∈ Ioo (16 / 25 : ℝ) 1 at hy
  change 0 ≤ q at hq
  change (4 / 3 + m) * y < (2 + m) * X ^ 2 at hreserve
  change 1 - t ^ 2 - 2 * X * t ≤ y at hhole
  obtain ⟨he, hV, hcI, hCJ, hPhi, hFJ, htrace, hbudget, C, hcost, hscore⟩ :=
    R.exists_cusp_three_high_normalized_child r i hdk hW hgap hglobal hell hr hinside hpeak
  change 0 < e at he
  change 0 ≤ V at hV
  change 0 ≤ cI at hcI
  change 0 ≤ CJ at hCJ
  change 0 ≤ Phi at hPhi
  change 0 ≤ FJ at hFJ
  change FJ / 2 ≤ (t + root) / 2 * Phi at htrace
  change e + V / 2 + (X * cI + CJ + X * Phi + FJ / 2) ≤
    ((4 / 3 + m) * (1 - y) - (-m - 1) * q) / 2 at hbudget
  change C ≤ max (1 / 4) q at hcost
  change C - 1 / 4 = e + V / 2 + (4 / 3 + m) * y / 2 + (-m - 1) / 4 +
    (-m) * q / 2 - ((1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ -
      ((1 / 2 - X) * (1 / 2 - t) / t) * Phi + (1 - t) * FJ / (2 * t)) at hscore
  have hqhalf := R.cusp_three_high_outsideSquares_lt_half r hdk hW hgap hglobal hell hr
  rw [← R.cuspOutsideSquares_eq_whole r i] at hqhalf
  change q < 1 / 2 at hqhalf
  have hpayment := CuspThreeHighSourcePayment.source_payment_sqrt hX ht hsum hy.1 hy.2
    hell hpenalty.2 hq hqhalf (by simpa only [sub_neg_eq_add] using hreserve) hhole
  simp only [sub_neg_eq_add] at hpayment
  change L * ((4 / 3 + m) * (1 - y) - (-m - 1) * q) / 2 ≤
    (4 / 3 + m) * y / 2 + (-m - 1) / 4 + (-m) * q / 2 - max (q - 1 / 4) 0 at hpayment
  have hloss := CorrelatedSourceLoss.source_loss_le_sqrt hX ht hcI hCJ hPhi hFJ htrace
  change (1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ -
      ((1 / 2 - X) * (1 / 2 - t) / t) * Phi + (1 - t) * FJ / (2 * t) ≤
    L * (X * cI + CJ + X * Phi + FJ / 2) at hloss
  have hL : 0 ≤ L :=
    (div_nonneg (le_max_right _ _) hX.le).trans (le_max_left _ _)
  have hpaid := mul_le_mul_of_nonneg_left hbudget hL
  have hstrict : 0 < (1 + L) * (e + V / 2) :=
    mul_pos (by linarith only [hL]) (by linarith only [he, hV])
  have hmax : max (q - 1 / 4) 0 = max (1 / 4) q - 1 / 4 := by
    by_cases hqsmall : q ≤ 1 / 4
    · rw [max_eq_right (by linarith), max_eq_left hqsmall]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (le_of_not_ge hqsmall)]
  nlinarith only [hpaid, hpayment, hloss, hscore, hcost, hstrict, hmax]
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- CuspThreeOutsidePeakScalar
section
namespace Erdos1017.CuspThreeOutsidePeakScalar
theorem outside_contradiction {delta R : ℝ} (hdelta : 0 < delta)
    (hdeltaCap : delta ≤ 1 / 3) (hR : 0 < R)
    (hRcap : R < 6 * delta / (3 - delta))
    (hforward : delta < (2 / 3 + delta) * R ^ 2 - (5 / 8) * R ^ 3) : False := by
  let M := 6 * delta / (3 - delta)
  have hden : 0 < 3 - delta := by linarith only [hdeltaCap]
  have hden0 : 3 - delta ≠ 0 := hden.ne'
  have hM : 0 < M := div_pos (mul_pos (by norm_num) hdelta) hden
  have hRM : 0 ≤ M - R := by dsimp [M]; linarith only [hRcap]
  have hdeltaSq : delta ^ 2 ≤ 1 / 9 := by nlinarith only [hdelta, hdeltaCap]
  have hderivative : 19 / 12 ≤ 4 - (79 / 12) * delta - 2 * delta ^ 2 := by
    nlinarith only [hdeltaCap, hdeltaSq]
  have hslope : 0 < 2 / 3 + delta - (15 / 16) * M := by
    have heq : (2 / 3 + delta - (15 / 16) * M) * (3 - delta) =
        (4 - (79 / 12) * delta - 2 * delta ^ 2) / 2 := by
      dsimp [M]
      field_simp
      ring
    apply (mul_pos_iff_of_pos_right hden).mp
    rw [heq]
    linarith only [hderivative]
  have hmonotone : (2 / 3 + delta) * R ^ 2 - (5 / 8) * R ^ 3 ≤
      (2 / 3 + delta) * M ^ 2 - (5 / 8) * M ^ 3 := by
    have hfirst := mul_nonneg hRM (mul_nonneg hslope.le (by linarith : (0 : ℝ) ≤ M + R))
    have hsecond := mul_nonneg (sq_nonneg (M - R)) (by linarith : (0 : ℝ) ≤ M + 2 * R)
    nlinarith only [hfirst, hsecond]
  have hpoly : 99 * delta - 60 * delta ^ 2 - 35 * delta ^ 3 - 27 < 0 := by
    have hslope : 0 ≤ 676 / 9 - (215 / 3) * delta - 35 * delta ^ 2 := by
      nlinarith only [hdeltaCap, hdeltaSq]
    have hpaid := mul_nonneg (by linarith only [hdeltaCap] : (0 : ℝ) ≤ 1 / 3 - delta) hslope
    nlinarith only [hpaid]
  have hendpoint : (2 / 3 + delta) * M ^ 2 - (5 / 8) * M ^ 3 < delta := by
    have heq : ((2 / 3 + delta) * M ^ 2 - (5 / 8) * M ^ 3 - delta) *
        (3 - delta) ^ 3 = delta * (99 * delta - 60 * delta ^ 2 - 35 * delta ^ 3 - 27) := by
      dsimp [M]
      field_simp
      ring
    have hscaled : ((2 / 3 + delta) * M ^ 2 - (5 / 8) * M ^ 3 - delta) *
        (3 - delta) ^ 3 < 0 := by
      rw [heq]
      exact mul_neg_of_pos_of_neg hdelta hpoly
    have hneg : (2 / 3 + delta) * M ^ 2 - (5 / 8) * M ^ 3 - delta < 0 := by
      by_contra hn
      exact not_le_of_gt hscaled (mul_nonneg (le_of_not_gt hn) (pow_pos hden 3).le)
    linarith only [hneg]
  linarith only [hforward, hmonotone, hendpoint]
end Erdos1017.CuspThreeOutsidePeakScalar
end
-- SelectedCuspThreeOutsidePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
set_option maxHeartbeats 800000 in
private theorem three_outside_missing_blocks (R : S.ReverseRecovery) (r i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hout : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∉ {x | S.ρ x = r.val} ∪ R.cuspSource) :
    let b := S.originalAtomMass r
    let A := S.originalAtomMass i
    let s := μ.real R.cuspSource
    let qS := ∫ p in R.cuspSource ×ˢ R.cuspSource, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
    b ^ 2 + 2 * b * s + qS + A ^ 2 ≤ 1 - 2 * d ∧
      b ^ 2 + qS + A ^ 2 ≤ ∑' j, (S.originalAtomMass j) ^ 2 := by
  classical
  let : Countable S.I := S.hI.to_subtype
  let P := {x | S.ρ x = r.val}
  let I := {x | S.ρ x = i.val}
  let C := R.cuspSource
  let Z := MultipartiteClassMasses.independentPairs S.collapsedPartLabel
  let K := fun p : Ω × Ω => 1 - adjacencyKernel W p.1 p.2
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hC : MeasurableSet C := R.measurableSet_cuspSource
  have hZ : MeasurableSet Z :=
    MultipartiteClassMasses.independentPairs_measurable _ S.measurable_collapsedPartLabel
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hK : Integrable K (μ.prod μ) := (integrable_const 1).sub hG
  have hPP := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hP.prod hP)
  have hII := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hI.prod hI)
  have hPC := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hP.prod hC)
  have hCP := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hC.prod hP)
  have hCC := hK.indicator (hC.prod hC)
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hSource : C = S.reverseCompulsorySource {r} := by dsimp [C, cuspSource]; rw [hr]
  rw [← hSource] at hg
  have hout' : ∀ᵐ x ∂μ, x ∈ I → x ∉ P ∪ C := (ae_restrict_iff' hI).mp hout
  have hhalf := S.ae_collapsed_half_support hW hd hgap true
  rw [Measure.prod_restrict] at hhalf
  have hhalf' := (ae_restrict_iff' ((S.measurableSet_half true).prod
    (S.measurableSet_half true))).mp hhalf
  have hevents := (Measure.quasiMeasurePreserving_fst.ae hout').and
    (Measure.quasiMeasurePreserving_snd.ae hout')
  have hle : (∫ p, ((P ×ˢ P).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ C).indicator K p + (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p) +
      (P ×ˢ C).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ P).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤ ∫ p, K p ∂μ.prod μ := by
    apply integral_mono_ae ((((hPP.add hCC).add hII).add hPC).add hCP) hK
    filter_upwards [hevents, hg.zero_II, hg.zero_IC,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
      singleton_zero_II (S := S) i, adjacencyKernel_symm W] with p ho hpp hpc hcp hii hsym
    change (p.2 ∈ P → p.1 ∈ C → adjacencyKernel W p.2 p.1 = 0) at hcp
    have hdis : ∀ ⦃x⦄, x ∈ P → x ∉ C := Set.disjoint_left.mp hg.disjoint_IC
    have hnonneg : 0 ≤ K p := sub_nonneg.mpr (adjacency_moment_mem W p).2
    simp only [Pi.add_apply]
    repeat' rw [Set.indicator_apply]
    by_cases hxp : p.1 ∈ P <;> by_cases hyp : p.2 ∈ P <;>
      by_cases hxc : p.1 ∈ C <;> by_cases hyc : p.2 ∈ C <;>
      by_cases hxi : p.1 ∈ I <;> by_cases hyi : p.2 ∈ I
    all_goals first
      | exact False.elim (hdis hxp hxc)
      | exact False.elim (hdis hyp hyc)
      | exact False.elim (ho.1 hxi (Or.inl hxp))
      | exact False.elim (ho.1 hxi (Or.inr hxc))
      | exact False.elim (ho.2 hyi (Or.inl hyp))
      | exact False.elim (ho.2 hyi (Or.inr hyc))
      | skip
    all_goals try simp only [Set.mem_prod, hxp, hyp, hxc, hyc, hxi, hyi,
      and_self, and_true, and_false, ite_true, ite_false, zero_add, add_zero]
    all_goals first
      | exact le_rfl
      | exact hnonneg
      | dsimp [K]; rw [hpp hxp hyp]; norm_num
      | dsimp [K]; rw [hpc hxp hyc]; norm_num
      | have hz := hsym.trans (hcp hyp hxc); dsimp [K]; rw [hz]; norm_num
      | dsimp [K]; rw [hii hxi hyi]; norm_num
  have hleZ : (∫ p, (P ×ˢ P).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ C).indicator K p + (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤
      ∫ p, Z.indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ := by
    apply integral_mono_ae ((hPP.add hCC).add hII) ((integrable_const 1).indicator hZ)
    filter_upwards [hevents, hhalf'] with p ho hh
    have hdis : ∀ ⦃x⦄, x ∈ P → x ∉ C := Set.disjoint_left.mp hg.disjoint_IC
    have hpZ : p.1 ∈ P → p.2 ∈ P → p ∈ Z := by
      intro hx hy
      apply mem_iUnion.mpr
      exact ⟨r, by simpa only [S.collapsedPartLabel_fiber] using (show p ∈ P ×ˢ P from ⟨hx, hy⟩)⟩
    have hiZ : p.1 ∈ I → p.2 ∈ I → p ∈ Z := by
      intro hx hy
      apply mem_iUnion.mpr
      exact ⟨i, by simpa only [S.collapsedPartLabel_fiber] using (show p ∈ I ×ˢ I from ⟨hx, hy⟩)⟩
    have hcK : p.1 ∈ C → p.2 ∈ C →
        K p = if p ∈ Z then 1 else 0 := by
      intro hx hy
      have he := hh ⟨Or.inl hx.1, Or.inl hy.1⟩
      change adjacencyKernel W p.1 p.2 = _ at he
      dsimp [K]
      rw [he]
      have hz := MultipartiteClassMasses.mem_independentPairs_iff S.collapsedPartLabel p
      change (p ∈ Z ↔ _) at hz
      split_ifs <;> simp_all
    simp only [Pi.add_apply]
    repeat' rw [Set.indicator_apply]
    by_cases hxp : p.1 ∈ P <;> by_cases hyp : p.2 ∈ P <;>
      by_cases hxc : p.1 ∈ C <;> by_cases hyc : p.2 ∈ C <;>
      by_cases hxi : p.1 ∈ I <;> by_cases hyi : p.2 ∈ I
    all_goals first
      | exact False.elim (hdis hxp hxc)
      | exact False.elim (hdis hyp hyc)
      | exact False.elim (ho.1 hxi (Or.inl hxp))
      | exact False.elim (ho.1 hxi (Or.inr hxc))
      | exact False.elim (ho.2 hyi (Or.inl hyp))
      | exact False.elim (ho.2 hyi (Or.inr hyc))
      | skip
    all_goals try simp only [Set.mem_prod, hxp, hyp, hxc, hyc, hxi, hyi,
      and_self, and_true, and_false, ite_true, ite_false, zero_add, add_zero]
    all_goals first
      | rw [ite_eq_left (hpZ hxp hyp)]
      | rw [ite_eq_left (hiZ hxi hyi)]
      | rw [hcK hxc hyc]
      | skip
    all_goals try split_ifs
    all_goals norm_num
  have hrect (D E : Set Ω) (hD : MeasurableSet D) (hE : MeasurableSet E) :
      (∫ p, (D ×ˢ E).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) = μ.real D * μ.real E := by
    rw [integral_indicator (hD.prod hE), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_prod_prod]
  have hadd {f g : Ω × Ω → ℝ} (hf : Integrable f (μ.prod μ))
      (hg : Integrable g (μ.prod μ)) :
      (∫ p, (f + g) p ∂μ.prod μ) = (∫ p, f p ∂μ.prod μ) + ∫ p, g p ∂μ.prod μ :=
    integral_add' hf hg
  have hsum := hadd (((hPP.add hCC).add hII).add hPC) hCP
  rw [hadd ((hPP.add hCC).add hII) hPC, hadd (hPP.add hCC) hII,
    hadd hPP hCC] at hsum
  simp only [Pi.add_apply] at hsum
  rw [hsum, hrect P P hP hP, hrect I I hI hI, hrect P C hP hC, hrect C P hC hP,
    integral_indicator (hC.prod hC), integral_sub (integrable_const 1) hG] at hle
  have hsumZ := hadd (hPP.add hCC) hII
  rw [hadd hPP hCC] at hsumZ
  simp only [Pi.add_apply] at hsumZ
  rw [hsumZ, hrect P P hP hP, hrect I I hI hI, integral_indicator (hC.prod hC),
    integral_indicator hZ, setIntegral_const, smul_eq_mul, mul_one,
    MultipartiteClassMasses.independentPairs_mass _ S.measurable_collapsedPartLabel] at hleZ
  have heq : (∑' j, MultipartiteClassMasses.classMass μ S.collapsedPartLabel j ^ 2) =
      ∑' j, (S.originalAtomMass j) ^ 2 := by
    apply tsum_congr
    intro j
    rw [MultipartiteClassMasses.classMass, S.collapsedPartLabel_fiber]
    rfl
  rw [heq] at hleZ
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have hd' : (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) = 2 * d := by
    have hd' := hW.density_eq
    change (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 = d at hd'
    linarith
  rw [hd'] at hle
  constructor <;> dsimp [originalAtomMass, P, I, C] at * <;> nlinarith
private theorem three_avoiding_forward_split (i : S.I) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : 1 ≤ -m) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L) :
    2 * (c - m * d) + m ≤ 2 * Benchmark.splitValue (S.originalAtomMass i) -
      (-m) * (S.originalAtomMass i) ^ 2 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  change S.forwardClassMass q i = S.originalAtomMass i at hret
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  have hmax (j : S.I) : S.forwardClassMass q j ≤ S.forwardClassMass q i := by
    by_cases hji : j = i
    · rw [hji]
    · have hsep := (hpeak q hq).2.2 j hji
      have hDelta := (S.exists_original_atomic_square_reserve hW hd hgap).1
      linarith
  have hcost := MultipartiteClassMasses.objective_le_split_add_tail hq.endpoint
    (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel S.measurable_collapsedPartLabel
    (by
      filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp) i (hpeak q hq).1 hmax
  change objective hq.endpoint ≤ Benchmark.splitValue (S.forwardClassMass q i) +
    (1 - 2 * density hq.endpoint - (S.forwardClassMass q i) ^ 2) / 2 at hcost
  have hp := hq.classMass_properties
  have hs : Summable (fun j => (S.forwardClassMass q j) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      nlinarith [(hp.1 j).1, (hp.1 j).2])
  have hsingle := hs.le_tsum i (fun _ _ => sq_nonneg _)
  rw [← hq.missing_density_eq_classMass_sq hW hd hgap] at hsingle
  have htail := mul_nonneg (show 0 ≤ -m - 1 by linarith) (sub_nonneg.mpr hsingle)
  have hbudget := hq.endpoint_budget hW
  have hE := hq.energy_nonnegative hW hd hgap
  rw [hret] at hcost htail
  nlinarith only [hcost, htail, hbudget, hE]
set_option maxHeartbeats 800000 in
theorem no_cusp_three_outside_original_peak (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : 1 ≤ -m)
    (hr : R.plateau = {r}) (hpeak : S.IsCommonForwardPeak d c i)
    (hout : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∉ {x | S.ρ x = r.val} ∪ R.cuspSource) : False := by
  have hdk' : d = (1 - 1 / (3 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  obtain ⟨hd, hslope, _, _, hmargin⟩ :=
    hW.cusp_contact_parameters 3 (by norm_num) hdk' hgap hglobal
  norm_num only [Nat.cast_ofNat] at hslope hmargin
  obtain ⟨hDelta, j, hA, hside, hj, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  let b := S.originalAtomMass r
  let A := S.originalAtomMass i
  let s := μ.real R.cuspSource
  let qS := ∫ p in R.cuspSource ×ˢ R.cuspSource,
    1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let QO := R.cuspWholeOutsideSquares r
  let H := 1 - 2 * density R.isFullReverseFlow.endpoint
  let delta := 4 / 3 + m
  let x := 3 * Real.sqrt H
  have hdelta : 0 < delta := by dsimp [delta]; norm_num at hslope; linarith only [hslope.2]
  have hdeltaCap : delta ≤ 1 / 3 := by dsimp [delta]; linarith only [hell]
  have hden : 0 < 3 - delta := by linarith only [hdeltaCap]
  have hH := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  change H = R.height ^ 2 + QO at hH
  have hQ0 : 0 ≤ QO := tsum_nonneg (fun _ => sq_nonneg _)
  let := R.isFullReverseFlow.endpoint_probability
  have hH0 : 0 ≤ H := by dsimp [H]; linarith [(density_mem R.isFullReverseFlow.endpoint).2]
  have hsqrt : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH0
  obtain ⟨hHcap, hheight, _, hcost⟩ := R.cusp_three_endpoint_bounds hdk hW hgap hglobal hell
  change H < 25 / 144 at hHcap
  have hsqrtLower : 1 / 3 < Real.sqrt H := by
    nlinarith only [hsqrt, hH, hQ0, hheight, Real.sqrt_nonneg H]
  have hx : 1 < x := by dsimp [x]; linarith only [hsqrtLower]
  have hxsq : x ^ 2 = 9 * H := by dsimp [x]; rw [mul_pow, hsqrt]; norm_num
  have hc : 2 / 27 < c := by rw [hdk] at hmargin; norm_num at hmargin; linarith
  have hbudget := R.isFullReverseFlow.endpoint_budget hW
  have hE := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have hreverse : 0 < Benchmark.splitValue (Real.sqrt H) - 2 / 27 -
      (-m) * (H - 1 / 9) / 2 := by
    change objective R.isFullReverseFlow.endpoint ≤ Benchmark.splitValue (Real.sqrt H) at hcost
    rw [hdk] at hbudget
    dsimp [H]
    nlinarith only [hc, hcost, hbudget, hE]
  have hcell : Real.sqrt H ∈ Icc (1 / (((1 : ℕ) : ℝ) + 2))
      (1 / (((1 : ℕ) : ℝ) + 1)) := by
    constructor
    · norm_num; exact hsqrtLower.le
    · norm_num; nlinarith only [hsqrt, hHcap, Real.sqrt_nonneg H]
  rw [Benchmark.splitValue_on_cell 1 hcell] at hreverse
  have hprod : 0 < (x - 1) * ((3 + delta) - (3 - delta) * x) := by
    dsimp [Benchmark.splitPolynomial] at hreverse
    norm_num at hreverse
    dsimp [x, delta]
    have hmul := congrArg (fun z : ℝ => m * z) hsqrt
    nlinarith only [hreverse, hsqrt, hmul]
  have hbracket : 0 < (3 + delta) - (3 - delta) * x :=
    (mul_pos_iff_of_pos_left (sub_pos.mpr hx)).mp hprod
  have hxSquare : (3 - delta) ^ 2 * x ^ 2 < (3 + delta) ^ 2 := by
    have hpos : 0 ≤ (3 - delta) * x := mul_nonneg hden.le (by linarith only [hx])
    have hsq := (sq_lt_sq₀ hpos (by linarith only [hdelta] : 0 ≤ 3 + delta)).mpr
      (show (3 - delta) * x < 3 + delta by linarith only [hbracket])
    nlinarith only [hsq]
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hqS : qS = s ^ 2 - ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    dsimp [qS, s]
    rw [integral_sub (integrable_const 1) hG.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod]
    ring
  have hheightEq : R.height = b + s := by
    simpa only [b, s, cuspSource, hr, originalAtomMass] using R.singleton_height_eq_mass_add_source r hr
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  rw [← hSource] at hg
  have hf : MissingFlow.sourceSlice R.cuspSource R.flow =ᵐ[μ.prod μ]
      MissingFlow.OneCenter.sourceDensity μ {x | S.ρ x = r.val} R.cuspSource := by
    filter_upwards [R.sourceSlice_singleton hW r hr] with p hp
    change MissingFlow.sourceSlice R.cuspSource R.flow p =
      MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} p.1 *
        R.cuspSource.indicator (fun _ => 1) p.2
    simpa only [hSource] using hp
  have hdrop : density R.cuspPartialModel - density R.isFullReverseFlow.endpoint =
      (∫ p in R.cuspSource ×ˢ R.cuspSource, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 := by
    have he := R.isFullReverseFlow.endpoint_density_eq_retained_sub (C := R.cuspSource) hg hf
    change density R.isFullReverseFlow.endpoint = density R.cuspPartialModel - _ at he
    linarith
  have hdrop' := R.cuspDensityDrop_nonnegative hW hd hgap
  obtain ⟨hblocks, _⟩ := R.three_outside_missing_blocks r i hW hd hgap hr hout
  change b ^ 2 + 2 * b * s + qS + A ^ 2 ≤ 1 - 2 * d at hblocks
  have hpartial : 1 - 2 * density R.cuspPartialModel =
      b ^ 2 + 2 * b * s + qS + QO := by
    dsimp [H] at hH
    rw [hheightEq] at hH
    nlinarith only [hdrop, hH, hqS]
  have hAQ : A ^ 2 ≤ QO := by
    change 0 ≤ d - density R.cuspPartialModel at hdrop'
    linarith only [hblocks, hpartial, hdrop']
  have hvariance := R.cusp_three_endpoint_source_budget r hdk hW hgap hglobal hell hr
  have hrawVariance : (-m - 1) * QO < delta * (R.height ^ 2 - 1 / 9) := by
    change c - 2 / 27 +
      kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow) / 2 +
      (-m - 1) * QO / 2 ≤ delta * (R.height ^ 2 - 1 / 9) / 2 at hvariance
    linarith only [hvariance, hE, hc]
  have hsmall : (3 * A) ^ 2 < 3 * delta * (x ^ 2 - 1) := by
    rw [hxsq, hH]
    dsimp [delta] at *
    nlinarith only [hrawVariance, hAQ]
  have hRcap : 3 * A < 6 * delta / (3 - delta) := by
    have hscale := mul_lt_mul_of_pos_left hsmall (sq_pos_of_pos hden)
    have hxScale := mul_lt_mul_of_pos_left hxSquare (mul_pos (by norm_num : (0 : ℝ) < 3) hdelta)
    have hfinal : (3 - delta) ^ 2 * (3 * A) ^ 2 < (6 * delta) ^ 2 := by
      nlinarith only [hscale, hxScale]
    apply (lt_div_iff₀ hden).mpr
    have hprod0 : 0 ≤ 3 * A * (3 - delta) := by positivity
    exact (sq_lt_sq₀ hprod0 (by positivity)).mp (by nlinarith only [hfinal])
  have hAlow : 0 < A := hA
  have hRmax : 6 * delta / (3 - delta) ≤ 3 / 4 :=
    (div_le_iff₀ hden).mpr (by linarith only [hdeltaCap])
  have hAcap : A < 1 / 3 := by linarith only [hRcap, hRmax]
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  have hforward := three_avoiding_forward_split i hW hd hgap hell hpeak hnonlow
  have hcurve := Benchmark.splitValue_le_fifteen_sixteenths (r := A) ⟨hAlow.le, hAcap.le⟩
  have hraw : delta / 9 < (2 + m) * A ^ 2 - (15 / 8) * A ^ 3 := by
    change 2 * (c - m * d) + m ≤ 2 * Benchmark.splitValue A - (-m) * A ^ 2 at hforward
    change delta / 9 < 2 * (c - m * d) + m at hmargin
    nlinarith only [hmargin, hforward, hcurve]
  have hnormalized : delta < (2 / 3 + delta) * (3 * A) ^ 2 - (5 / 8) * (3 * A) ^ 3 := by
    dsimp [delta] at *
    nlinarith only [hraw]
  exact CuspThreeOutsidePeakScalar.outside_contradiction hdelta hdeltaCap
    (by positivity : 0 < 3 * A) hRcap hnormalized
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspThreeHighExclusion
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_cusp_three_high_contact (S : SelectedHighLowStructure W m)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : 1 ≤ -m) : False := by
  have hdk' : d = (1 - 1 / (3 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  have hd := (hW.cusp_contact_parameters 3 (by norm_num) hdk' hgap hglobal).1
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  obtain ⟨r, hr⟩ := R.cusp_three_plateau_singleton hdk hW hgap hell
  obtain ⟨_, i, _, _, hpeak, _, _, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  change S.IsCommonForwardPeak d c i at hpeak
  have hir : i ≠ r := by
    intro heq
    subst i
    have hmass := R.common_peak_head_mass r (by rw [hr]; simp) hW hpeak
    change S.originalAtomMass r = R.height at hmass
    obtain ⟨_, _, _, _, _, hcap, _, _⟩ :=
      S.cusp_atom_contact_guards r hW 3 (by norm_num) hdk' hgap hglobal
    have hheight := R.cusp_three_height_gt_third hdk hW hgap hglobal hell
    linarith only [hmass, hcap, hheight]
  have hlocation := S.ae_compulsorySource_iff_fiberPredicate i R.plateau hW
  change ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
    x ∈ R.cuspSource ↔ S.fiberCompulsoryPredicate i R.plateau at hlocation
  by_cases hsource : S.fiberCompulsoryPredicate i R.plateau
  · exact R.no_cusp_three_high_source_peak r i hdk hW hgap hglobal hell hr
      (hlocation.mono (fun _ hx => hx.mpr hsource)) hpeak
  · apply R.no_cusp_three_outside_original_peak r i hdk hW hgap hglobal hell hr hpeak
    filter_upwards [hlocation, ae_restrict_mem (S.hfibers i.val i.property).1] with x hx hi
    intro hmem
    rcases hmem with hhead | hinside
    · exact hir (Subtype.ext (hi.symm.trans hhead))
    · exact hsource (hx.mp hinside)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspThreeExclusion
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_cusp_three_low_contact (S : SelectedHighLowStructure W m)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (hell : -m < 1) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by norm_num [hdk]
  obtain ⟨_, i, _, _, hpeak, _, _, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  change S.IsCommonForwardPeak d c i at hpeak
  have hnonuniv : ¬(∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = i.val then 0 else 1) :=
    fun huniv => S.no_cusp_three_low_slope_universal_peak i hdk hW hgap hglobal hell hpeak huniv
  rcases S.cusp_three_missing_dominant_or_dispersed i hdk hW hgap hglobal hell hpeak
      hnonuniv with hdominant | hdispersed
  · obtain ⟨j, _, hinside, hmass⟩ := hdominant
    have hwhole : μ.real (S.cuspThreeDominantAtom i j) = S.originalAtomMass j := by
      apply measureReal_congr
      filter_upwards [(ae_restrict_iff' (S.hfibers j.val j.property).1).mp hinside]
        with x hx
      change (x ∈ {x | S.ρ x = j.val} ∩ S.cuspThreeMissingRegion i) ↔
        (x ∈ {x | S.ρ x = j.val})
      exact ⟨And.left, fun hj => ⟨hj, hx hj⟩⟩
    have hpartition := (S.cusp_three_dominant_masses i j).1
    rw [hwhole] at hpartition
    apply S.no_cusp_three_dominant_missing_atom i j hdk hW hgap hglobal hell hpeak
    rw [hwhole]
    linarith only [hpartition, hmass]
  · exact S.no_cusp_three_dispersed_missing i hdk hW hgap hglobal hell hpeak hdispersed
theorem no_cusp_three_contact (S : SelectedHighLowStructure W m)
    (hdk : d = 4 / 9) (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  rcases le_or_gt 1 (-m) with hell | hell
  · exact S.no_cusp_three_high_contact hdk hW hgap hglobal hell
  · exact S.no_cusp_three_low_contact hdk hW hgap hglobal hell
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspFourSourceAccounting
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
set_option maxHeartbeats 800000 in
theorem exists_cusp_four_normalized_child (R : S.ReverseRecovery) (r i : S.I)
    (hdk : d = 15 / 32) (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r})
    (hinside : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ R.cuspSource)
    (hpeak : S.IsCommonForwardPeak d c i) :
    let T := R.height
    let X := S.originalAtomMass i / T
    let t := μ.real (R.cuspSourceRemainder i) / T
    let y := (1 / 16 : ℝ) / T ^ 2
    let ρ := (3 / 2 + m) / (-m - 1)
    let q := R.cuspOutsideSquares r i / T ^ 2
    let e := (c - 3 / 64) / T ^ 2
    let V := kernelEnergy (μ := μ) (shiftedKernel W m)
      (MissingFlow.direction μ R.cuspPartialFlow) / T ^ 2
    let cI := R.cuspPeakCredit r i / T
    let CJ := R.cuspRemainderCredit r i / T ^ 2
    let Phi := R.cuspCrossEnergy i / T
    let FJ := R.cuspRemainderEnergy i / T ^ 2
    0 < e ∧ 0 ≤ V ∧ 0 ≤ cI ∧ 0 ≤ CJ ∧ 0 ≤ Phi ∧ 0 ≤ FJ ∧
      FJ / 2 ≤ ((t + Real.sqrt (t ^ 2 + 2 * X * t)) / 2) * Phi ∧
      e + V / 2 + (X * cI + CJ + X * Phi + FJ / 2) ≤
        (-m - 1) / 2 * (ρ * (1 - y) - q) ∧
      ∃ C : ℝ, C ≤ max (1 / 4) q ∧
        C - 1 / 4 = e + V / 2 + (-m - 1) / 2 *
          (ρ * y + 1 / 2 + (3 + 2 * ρ) * q) -
          ((1 / 2 - X) * cI + ((1 / 2 - t) / t) * CJ -
            ((1 / 2 - X) * (1 / 2 - t) / t) * Phi + (1 - t) * FJ / (2 * t)) := by
  let T := R.height
  let A := S.originalAtomMass i
  let b := S.originalAtomMass r
  let z := μ.real (R.cuspSourceRemainder i)
  let E := kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.flow)
  let V := kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ R.cuspPartialFlow)
  let cI := R.cuspPeakCredit r i
  let CJ := R.cuspRemainderCredit r i
  let Phi := R.cuspCrossEnergy i
  let FJ := R.cuspRemainderEnergy i
  let Q := R.cuspOutsideSquares r i
  let e := c - 3 / 64
  let ρ := (3 / 2 + m) / (-m - 1)
  have hdk' : d = (1 - 1 / (4 : ℝ) ^ 2) / 2 := by norm_num [hdk]
  have hp := hW.cusp_contact_parameters 4 (by norm_num) hdk' hgap hglobal
  have hd := hp.1
  have hell : -m ∈ Ioo (11 / 10 : ℝ) (3 / 2) := by
    have h := hp.2.1
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have hden : 0 < -m - 1 := by linarith only [hell.1]
  have he : 0 < e := by
    have h := hp.2.2.2.2
    rw [hdk] at h
    norm_num at h
    dsimp [e]
    linarith only [h]
  have hsourceEdge := R.cusp_source_edge_integral_pos 4 (by norm_num) hdk' hW hgap hglobal
  have hz : 0 < z := R.cuspSourceRemainder_mass_pos i hsourceEdge
  have hA : 0 < A := ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne'
    (measure_ne_top μ _)
  have hT : 0 < T := R.height_pos
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
  have hs : A + z = μ.real R.cuspSource := by
    have h := R.cuspSource_mass_decomposition i
    rwa [R.cuspSourcePeak_mass_original i hinside] at h
  have hheight : T = b + A + z := by
    have h := R.singleton_height_eq_mass_add_source r hr
    change R.height = b + μ.real (S.reverseCompulsorySource {r}) at h
    have hc : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
    rw [← hc, ← hs] at h
    exact h.trans (by ring)
  have hV : 0 ≤ V := R.isFullReverseFlow.sourceSlice_energy_nonnegative hW hd hgap
    R.measurableSet_source.compl
  have hcI : 0 ≤ cI := R.cuspPeakCredit_nonnegative hW hd hgap r i hr hinside
  have hCJ : 0 ≤ CJ := R.cuspRemainderCredit_nonnegative hW hd hgap r i hr
  have hPhi : 0 ≤ Phi := R.cuspCrossEnergy_nonnegative hW i
  have hFJ : 0 ≤ FJ := R.cuspRemainderEnergy_nonnegative hW i
  have htrace := R.cusp_source_finite_pivot_energy_le r i hW hd hgap hr hinside hpeak hsourceEdge
  change FJ / 2 ≤ (z + Real.sqrt (z ^ 2 + 2 * A * z)) / 2 * Phi at htrace
  have hfull := R.cusp_full_flow_energy hW hd hgap r i hr hinside
  change E = V + 2 * (A * cI + CJ) + 2 * A * Phi + FJ at hfull
  have hbudget := R.cusp_endpoint_source_budget r i 4 (by norm_num)
    hdk' hW hgap hglobal hr hinside
  norm_num only [Nat.cast_ofNat] at hbudget
  change e + E / 2 + (-m - 1) * Q / 2 ≤ (3 / 2 + m) * (T ^ 2 - 1 / 16) / 2 at hbudget
  have hrawbudget : e + V / 2 + (A * cI + CJ + A * Phi + FJ / 2) ≤
      (3 / 2 + m) * (T ^ 2 - 1 / 16) / 2 - (-m - 1) * Q / 2 := by
    linarith only [hfull, hbudget]
  have hvalue : c = (1 - 1 / 4 : ℝ) * (1 / 4 : ℝ) ^ 2 + e := by dsimp [e]; ring
  obtain ⟨child, _, hcost, hscore⟩ := R.exists_cusp_source_child_score r i hW hd hgap hr
    (show 1 - 2 * d = (1 / 4 : ℝ) ^ 2 by norm_num [hdk]) hvalue hinside hsourceEdge
  change objective child ≤ max (T ^ 2 / 4) Q at hcost
  change objective child - T ^ 2 / 4 =
    e + (2 - 2 * (1 / 4) - (-m)) * (1 / 4) ^ 2 / 2 + (-m) * Q / 2 + V / 2 +
      (-m - 1) * T ^ 2 / 4 - (T / 2 - A) * cI - ((T / 2 - z) / z) * CJ +
      ((T / 2 - A) * (T / 2 - z) / z) * Phi - (A + b) * FJ / (2 * z) at hscore
  change 0 < e / T ^ 2 ∧ 0 ≤ V / T ^ 2 ∧ 0 ≤ cI / T ∧ 0 ≤ CJ / T ^ 2 ∧
    0 ≤ Phi / T ∧ 0 ≤ FJ / T ^ 2 ∧
    FJ / T ^ 2 / 2 ≤ ((z / T + Real.sqrt ((z / T) ^ 2 + 2 * (A / T) * (z / T))) / 2) *
      (Phi / T) ∧
    e / T ^ 2 + V / T ^ 2 / 2 + ((A / T) * (cI / T) + CJ / T ^ 2 +
      (A / T) * (Phi / T) + FJ / T ^ 2 / 2) ≤
      (-m - 1) / 2 * (ρ * (1 - (1 / 16 : ℝ) / T ^ 2) - Q / T ^ 2) ∧
    ∃ C : ℝ, C ≤ max (1 / 4) (Q / T ^ 2) ∧
      C - 1 / 4 = e / T ^ 2 + V / T ^ 2 / 2 + (-m - 1) / 2 *
        (ρ * ((1 / 16 : ℝ) / T ^ 2) + 1 / 2 + (3 + 2 * ρ) * (Q / T ^ 2)) -
        ((1 / 2 - A / T) * (cI / T) + ((1 / 2 - z / T) / (z / T)) * (CJ / T ^ 2) -
          ((1 / 2 - A / T) * (1 / 2 - z / T) / (z / T)) * (Phi / T) +
          (1 - z / T) * (FJ / T ^ 2) / (2 * (z / T)))
  refine ⟨div_pos he hT2, div_nonneg hV hT2.le, div_nonneg hcI hT.le,
    div_nonneg hCJ hT2.le, div_nonneg hPhi hT.le, div_nonneg hFJ hT2.le, ?_, ?_,
    objective child / T ^ 2, ?_, ?_⟩
  · have hsqrt : Real.sqrt ((z / T) ^ 2 + 2 * (A / T) * (z / T)) =
        Real.sqrt (z ^ 2 + 2 * A * z) / T := by
      rw [show (z / T) ^ 2 + 2 * (A / T) * (z / T) =
        (z ^ 2 + 2 * A * z) / T ^ 2 by field_simp]
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hT.le]
    rw [hsqrt]
    have hl : FJ / T ^ 2 / 2 = (FJ / 2) / T ^ 2 := by ring
    have hr : ((z / T + Real.sqrt (z ^ 2 + 2 * A * z) / T) / 2) * (Phi / T) =
        ((z + Real.sqrt (z ^ 2 + 2 * A * z)) / 2 * Phi) / T ^ 2 := by ring
    rw [hl, hr]
    exact (div_le_div_iff_of_pos_right hT2).mpr htrace
  · have hl : e / T ^ 2 + V / T ^ 2 / 2 + ((A / T) * (cI / T) + CJ / T ^ 2 +
        (A / T) * (Phi / T) + FJ / T ^ 2 / 2) =
        (e + V / 2 + (A * cI + CJ + A * Phi + FJ / 2)) / T ^ 2 := by ring
    have hr : (-m - 1) / 2 * (ρ * (1 - (1 / 16 : ℝ) / T ^ 2) - Q / T ^ 2) =
        ((3 / 2 + m) * (T ^ 2 - 1 / 16) / 2 - (-m - 1) * Q / 2) / T ^ 2 := by
      dsimp [ρ]
      field_simp
    rw [hl, hr]
    exact (div_le_div_iff_of_pos_right hT2).mpr hrawbudget
  · rw [show max (1 / 4 : ℝ) (Q / T ^ 2) = max (T ^ 2 / 4) Q / T ^ 2 by
      rw [← max_div_div_right hT2.le]; congr 1; field_simp]
    exact (div_le_div_iff_of_pos_right hT2).mpr hcost
  · have hab : A + b = T - z := by linarith only [hheight]
    rw [show objective child / T ^ 2 - 1 / 4 =
      (objective child - T ^ 2 / 4) / T ^ 2 by field_simp, hscore, hab]
    dsimp [ρ]
    field_simp
    ring
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
