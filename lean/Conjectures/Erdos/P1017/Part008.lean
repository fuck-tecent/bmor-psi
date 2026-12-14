import Conjectures.Erdos.P1017.Part007
import Mathlib.Tactic.IntervalCases

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CappedAveraging
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def averagedPresentColor (W : Model Ω μ) (p : Ω × Ω) : CappedColor :=
  CappedColor.present (conditionalCharge W p) (conditionalCharge_mem W p)
def averagedPresence (W : Model Ω μ) (p : Ω × Ω) : unitInterval :=
  ⟨W.moment CappedColor.adjacency p, adjacency_moment_mem W p⟩
theorem measurable_averagedPresentColor (W : Model Ω μ) : Measurable (averagedPresentColor W) :=
  (measurable_const.prodMk (measurable_conditionalCharge W)).subtype_mk
theorem measurable_averagedPresence (W : Model Ω μ) : Measurable (averagedPresence W) := by
  exact (W.stronglyMeasurable_moment
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable.subtype_mk
def averagedKernel (W : Model Ω μ) : Kernel (Ω × Ω) CappedColor where
  toFun p := bernoulliMeasure (averagedPresentColor W p) CappedColor.absent (averagedPresence W p)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [bernoulliMeasure_def, Measure.add_apply, Measure.smul_apply]
    have hA := measurable_averagedPresence W
    have hC := (Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp (measurable_averagedPresentColor W))
    have hc : Measurable (fun p => (unitInterval.toNNReal (averagedPresence W p) : ℝ≥0∞)) := by fun_prop
    have hd : Measurable (fun p =>
        (unitInterval.toNNReal (unitInterval.symm (averagedPresence W p)) : ℝ≥0∞)) := by fun_prop
    change Measurable (fun p => (unitInterval.toNNReal (averagedPresence W p) : ℝ≥0∞) *
      Measure.dirac (averagedPresentColor W p) s +
        (unitInterval.toNNReal (unitInterval.symm (averagedPresence W p)) : ℝ≥0∞) *
          Measure.dirac CappedColor.absent s)
    exact (hc.mul hC).add (hd.mul measurable_const)
instance (W : Model Ω μ) : IsMarkovKernel (averagedKernel W) := by
  constructor
  intro p
  change IsProbabilityMeasure (bernoulliMeasure (averagedPresentColor W p) CappedColor.absent
    (averagedPresence W p))
  infer_instance
def averaged (W : Model Ω μ) : Model Ω μ where
  kernel := averagedKernel W
  markov := by infer_instance
  symm := by
    filter_upwards [W.moment_symm CappedColor.adjacency, conditionalCharge_symm W] with p hA hZ
    have ha : averagedPresence W p.swap = averagedPresence W p := Subtype.ext hA
    have hz : averagedPresentColor W p.swap = averagedPresentColor W p :=
      Subtype.ext (Prod.ext rfl hZ)
    change bernoulliMeasure _ _ _ = bernoulliMeasure _ _ _
    rw [ha, hz]
theorem adjacency_moment_averaged (W : Model Ω μ) (p : Ω × Ω) :
    (averaged W).moment CappedColor.adjacency p = W.moment CappedColor.adjacency p := by
  change (∫ c, CappedColor.adjacency c ∂bernoulliMeasure (averagedPresentColor W p)
    CappedColor.absent (averagedPresence W p)) = _
  rw [integral_bernoulliMeasure]
  simp [averagedPresentColor, averagedPresence, CappedColor.present, CappedColor.adjacency,
    CappedColor.absent, smul_eq_mul]
theorem charge_moment_averaged (W : Model Ω μ) (p : Ω × Ω) :
    (averaged W).moment CappedColor.charge p = W.moment CappedColor.charge p := by
  change (∫ c, CappedColor.charge c ∂bernoulliMeasure (averagedPresentColor W p)
    CappedColor.absent (averagedPresence W p)) = _
  rw [integral_bernoulliMeasure]
  simp only [averagedPresentColor, CappedColor.present, CappedColor.charge, CappedColor.absent,
    smul_eq_mul, mul_zero, add_zero]
  change W.moment CappedColor.adjacency p * conditionalCharge W p = W.moment CappedColor.charge p
  rw [charge_eq_conditionalCharge_mul]
  ring
theorem conditionalCharge_averaged (W : Model Ω μ) (p : Ω × Ω) :
    conditionalCharge (averaged W) p = conditionalCharge W p := by
  simp only [conditionalCharge, charge_moment_averaged, adjacency_moment_averaged]
theorem averaged_deterministic (W : Model Ω μ) (p : Ω × Ω) :
    ∀ᵐ c ∂(averaged W).kernel p,
      CappedColor.charge c = conditionalCharge W p * CappedColor.adjacency c := by
  have hs : MeasurableSet {c : CappedColor |
      CappedColor.charge c = conditionalCharge W p * CappedColor.adjacency c} :=
    measurableSet_eq_fun CappedColor.continuous_charge.measurable
      (measurable_const.mul CappedColor.continuous_adjacency.measurable)
  rw [ae_iff]
  change bernoulliMeasure (averagedPresentColor W p) CappedColor.absent (averagedPresence W p)
    {c | ¬(CappedColor.charge c = conditionalCharge W p * CappedColor.adjacency c)} = 0
  apply bernoulliMeasure_apply_of_notMem_of_notMem _ hs.compl
  · simp [averagedPresentColor, CappedColor.present, CappedColor.charge, CappedColor.adjacency]
  · simp
theorem feasible_averaged (W : Model Ω μ) {r : ℕ} (hW : Feasible r W) : Feasible r (averaged W) := by
  intro n hn hnr
  filter_upwards [hW n hn hnr] with x hx
  apply ae_colorViolation_zero_of_moments
    (fun p : CliquePair n => W.kernel (x p.val.1, x p.val.2))
    (fun p : CliquePair n => (averaged W).kernel (x p.val.1, x p.val.2)) hx
    (fun p => adjacency_moment_averaged W (x p.val.1, x p.val.2))
    (fun p => charge_moment_averaged W (x p.val.1, x p.val.2))
    (fun p => conditionalCharge W (x p.val.1, x p.val.2))
    (fun p => averaged_deterministic W (x p.val.1, x p.val.2))
theorem density_averaged (W : Model Ω μ) : density (averaged W) = density W := by
  unfold density
  simp_rw [adjacency_moment_averaged]
theorem objective_averaged (W : Model Ω μ) : objective (averaged W) = objective W := by
  unfold objective
  simp_rw [charge_moment_averaged]
theorem averaged_isFixedMeasureMaximizer (W : Model Ω μ) {r : ℕ}
    (hW : IsFixedMeasureMaximizer r W) : IsFixedMeasureMaximizer r (averaged W) := by
  refine ⟨feasible_averaged W hW.1, ?_⟩
  intro V hV hd
  rw [density_averaged] at hd
  rw [objective_averaged]
  exact hW.2 V hV hd
theorem averaged_isMaximizer (W : Model Ω μ) {r : ℕ}
    (hW : IsMaximizer r W) : IsMaximizer r (averaged W) := by
  refine ⟨feasible_averaged W hW.1, ?_⟩
  intro ν hν hνμ V hV hd
  rw [density_averaged] at hd
  rw [objective_averaged]
  exact hW.2 ν hνμ V hV hd
theorem exists_averaged_maximizer (W : Model Ω μ) {r : ℕ}
    (hW : IsFixedMeasureMaximizer r W) :
    ∃ V : Model Ω μ, IsFixedMeasureMaximizer r V ∧ density V = density W ∧
      objective V = objective W ∧ ∀ p, ∀ᵐ c ∂V.kernel p,
        CappedColor.charge c = conditionalCharge V p * CappedColor.adjacency c := by
  refine ⟨averaged W, averaged_isFixedMeasureMaximizer W hW, density_averaged W,
    objective_averaged W, ?_⟩
  intro p
  rw [conditionalCharge_averaged]
  exact averaged_deterministic W p
end Erdos1017.CappedModel
end
end
-- CappedRegularSelection
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem ae_adjacency_zero_of_moment_zero (W : Model Ω μ) (p : Ω × Ω)
    (hA : W.moment CappedColor.adjacency p = 0) :
    ∀ᵐ c ∂W.kernel p, CappedColor.adjacency c = 0 := by
  exact (integral_eq_zero_iff_of_nonneg (fun c => (CappedColor.adjacency_mem c).1)
    (integrable_color_adjacency W p)).mp hA
theorem ae_adjacency_one_of_moment_one (W : Model Ω μ) (p : Ω × Ω)
    (hA : W.moment CappedColor.adjacency p = 1) :
    ∀ᵐ c ∂W.kernel p, CappedColor.adjacency c = 1 := by
  have ha := integrable_color_adjacency W p
  have hz : (∫ c, 1 - CappedColor.adjacency c ∂W.kernel p) = 0 := by
    rw [integral_sub (f := fun _ => (1 : ℝ)) (g := CappedColor.adjacency) (integrable_const 1) ha]
    change (∫ _c, (1 : ℝ) ∂W.kernel p) - W.moment CappedColor.adjacency p = 0
    simp [hA]
  have he := (integral_eq_zero_iff_of_nonneg
    (fun c => sub_nonneg.mpr (CappedColor.adjacency_mem c).2) ((integrable_const 1).sub ha)).mp hz
  filter_upwards [he] with c hc
  change 1 - CappedColor.adjacency c = 0 at hc
  linarith
theorem shiftedMoment_eq_conditional (W : Model Ω μ) (m : ℝ) (p : Ω × Ω) :
    shiftedMoment W m p = W.moment CappedColor.adjacency p * (conditionalCharge W p - m) := by
  rw [shiftedMoment_eq, charge_eq_conditionalCharge_mul]
  ring
variable [IsProbabilityMeasure μ]
theorem regular_shiftedColor_deterministic (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m : ℝ) (hm : Variation.weightFirstVariation (chargeOperator W) =
      m • Variation.weightFirstVariation (adjacencyOperator W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (hdet : ∀ p, ∀ᵐ c ∂W.kernel p,
      CappedColor.charge c = conditionalCharge W p * CappedColor.adjacency c) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p := by
  filter_upwards [regular_shiftedMoment_complementary W hW m hm hregular] with p hp
  have hM := shiftedMoment_eq_conditional W m p
  by_cases hz : conditionalCharge W p - m = 0
  · have heq : conditionalCharge W p = m := sub_eq_zero.mp hz
    filter_upwards [hdet p] with c hc
    rw [shiftedColor, hc, heq, hM, hz, mul_zero, sub_self]
  · rw [hM] at hp
    have hprod : ((1 - W.moment CappedColor.adjacency p) * W.moment CappedColor.adjacency p) *
        (conditionalCharge W p - m) = 0 := by
      convert hp using 1
      ring
    have hA := (mul_eq_zero.mp hprod).resolve_right hz
    rcases mul_eq_zero.mp hA with hone | hzero
    · have hAone : W.moment CappedColor.adjacency p = 1 := by linarith
      filter_upwards [hdet p, ae_adjacency_one_of_moment_one W p hAone] with c hc ha
      rw [shiftedColor, hc, ha, hM, hAone]
      ring
    · filter_upwards [hdet p, ae_adjacency_zero_of_moment_zero W p hzero] with c hc ha
      rw [shiftedColor, hc, ha, hM, hzero]
      ring
theorem regular_shiftedMoment_mem (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m : ℝ) (hm : Variation.weightFirstVariation (chargeOperator W) =
      m • Variation.weightFirstVariation (adjacencyOperator W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (hd0 : 0 < density W) (hdhalf : density W < 1 / 2) :
    ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4 := by
  have hmlo := (regular_multiplier_bounds W hW m hm hregular hd0 hdhalf).1
  filter_upwards [regular_shiftedMoment_nonnegative W hW m hm hregular] with p hp
  refine ⟨hp, ?_⟩
  rw [shiftedMoment_eq]
  have ha := adjacency_moment_mem W p
  have hy := charge_moment_le_adjacency W p
  have hprod := mul_nonneg (by linarith : 0 ≤ m + 3) ha.1
  nlinarith [ha.2]
end Erdos1017.CappedModel
end
end
-- CappedRegularKernel
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def shiftedKernel (W : Model Ω μ) (m : ℝ) (x y : Ω) : ℝ := shiftedMoment W m (x, y)
theorem shiftedKernel_measurable (W : Model Ω μ) (m : ℝ) :
    AEStronglyMeasurable (fun p : Ω × Ω => shiftedKernel W m p.1 p.2) (μ.prod μ) :=
  (W.stronglyMeasurable_moment (continuous_shiftedColor m).measurable.stronglyMeasurable).aestronglyMeasurable
theorem shiftedKernel_bound (W : Model Ω μ) (m : ℝ) :
    ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ 3 + ‖m‖ := by
  filter_upwards with p
  have h := norm_integral_le_of_norm_le_const (μ := W.kernel p)
    (Filter.Eventually.of_forall (shiftedColor_norm_le m))
  simpa only [shiftedKernel, shiftedMoment, DecoratedKernel.moment, probReal_univ, mul_one] using h
variable [IsProbabilityMeasure μ]
def shiftedOperator (W : Model Ω μ) (m : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  KernelOperator.operator (shiftedKernel W m) (by positivity)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
theorem shiftedOperator_eq (W : Model Ω μ) (m : ℝ) :
    shiftedOperator W m = chargeOperator W - m • adjacencyOperator W := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  simp only [shiftedOperator, chargeOperator, adjacencyOperator, sub_apply, smul_apply,
    inner_sub_left, real_inner_smul_left, KernelOperator.operator_inner]
  have hy := KernelOperator.integrable_bilinear (chargeKernel_measurable W) (chargeKernel_bound W) f g
  have ha := KernelOperator.integrable_bilinear (adjacencyKernel_measurable W) (adjacencyKernel_bound W) f g
  calc
    _ = ∫ p : Ω × Ω, chargeKernel W p.1 p.2 * f p.2 * g p.1 -
        m * (adjacencyKernel W p.1 p.2 * f p.2 * g p.1) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [shiftedKernel, shiftedMoment_eq, chargeKernel, adjacencyKernel]
      ring
    _ = _ := by rw [integral_sub hy (ha.const_mul m), integral_const_mul]
theorem shifted_stationary_value (W : Model Ω μ) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) :
    ν = 2 * (objective W - m * density W) := by
  rw [← integral_shiftedMoment]
  rw [integral_prod _ (integrable_shiftedMoment W m)]
  calc
    ν = ∫ _x : Ω, ν ∂μ := by simp
    _ = _ := (integral_congr_ae hrow).symm
theorem exists_regular_kernel [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (hd0 : 0 < density W) (hdhalf : density W < 1 / 2) :
    ∃ m ν : ℝ, m ∈ Set.Icc (-3) 1 ∧
      Variation.weightFirstVariation (chargeOperator W) =
        m • Variation.weightFirstVariation (adjacencyOperator W) ∧
      (∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4) ∧
      (∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) ∧
      (∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) ∧
      ν = 2 * (objective W - m * density W) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 2 := by
  obtain ⟨m, ν, hm, heigen, hfinite, hindex⟩ := exists_regular_multiplier W hW hregular
  refine ⟨m, ν, regular_multiplier_bounds W hW m hm hregular hd0 hdhalf, hm,
    regular_shiftedMoment_mem W hW m hm hregular hd0 hdhalf,
    regular_shiftedMoment_complementary W hW m hm hregular, ?_⟩
  have hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν := by
    apply KernelOperator.stationary_of_constant_one_eigenvector _ (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m) ν
    change shiftedOperator W m (Lp.const 2 μ (1 : ℝ)) = _
    rwa [shiftedOperator_eq]
  refine ⟨hrow, shifted_stationary_value W m ν hrow, ?_, ?_⟩
  · rwa [shiftedOperator_eq]
  · rwa [shiftedOperator_eq]
end Erdos1017.CappedModel
end
end
-- CappedSingularKernel
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_singular_common_multiplier (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0) :
    ∃ m : ℝ, -3 ≤ m ∧ m ≤ 3 ∧
      (∀ f : Variation.WeightDirections μ,
        Variation.weightSecondVariation (chargeOperator W) f f -
          m * Variation.weightSecondVariation (adjacencyOperator W) f f ≤ 0) ∧
      HasEditSigns W m := by
  let endpoints := {V : Model Ω μ // ∀ p, V.kernel p ≪ (editEnvelope W).kernel p}
  obtain ⟨m, hlo, hhi, hweight, hedit⟩ := exists_singular_multiplier_with_edits W hW hsingular
    (fun V : endpoints => V.val) (fun V => V.property)
  refine ⟨m, hlo, hhi, hweight, ?_⟩
  intro V hV
  exact hedit ⟨V, hV⟩
theorem singular_stationary_index_of_multiplier [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0) (m : ℝ)
    (hweight : ∀ f : Variation.WeightDirections μ,
      Variation.weightSecondVariation (chargeOperator W) f f -
        m * Variation.weightSecondVariation (adjacencyOperator W) f f ≤ 0) :
    ∃ ν : ℝ, (∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 1 := by
  let one := Lp.const 2 μ (1 : ℝ)
  have hyzero := singular_charge_firstVariation_zero W hW hsingular
  obtain ⟨a, ha⟩ := (Variation.weightFirstVariation_eq_zero_iff (adjacencyOperator W)
    (KernelOperator.operator_range_bounded _ _ _ _ one)).mp hsingular
  obtain ⟨y, hy⟩ := (Variation.weightFirstVariation_eq_zero_iff (chargeOperator W)
    (KernelOperator.operator_range_bounded _ _ _ _ one)).mp hyzero
  have hrow : ∀ᵐ x ∂μ, (∫ y', shiftedKernel W m x y' ∂μ) = y - m * a := by
    apply KernelOperator.stationary_of_constant_one_eigenvector _ (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    change shiftedOperator W m one = _
    rw [shiftedOperator_eq]
    change chargeOperator W one - m • adjacencyOperator W one = _
    rw [ha, hy, smul_smul, sub_smul]
  let C := (innerSL ℝ one).toLinearMap
  have htest (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ) (hc : C f = 0) :
      ⟪shiftedOperator W m f, f⟫ ≤ 0 := by
    have hmean : (∫ x, f x ∂μ) = 0 := by
      rw [← KernelOperator.inner_constant_one]
      exact hc
    obtain ⟨g, hg⟩ := Variation.exists_direction_of_bounded_mean_zero f hf hmean
    have h := hweight g
    change ⟪chargeOperator W (Variation.directionToL2 g), Variation.directionToL2 g⟫ -
      m * ⟪adjacencyOperator W (Variation.directionToL2 g), Variation.directionToL2 g⟫ ≤ 0 at h
    rw [hg] at h
    rw [shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
    exact h
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hindex := KernelOperator.positive_subspace_dimension_le_range_constraints
    (shiftedOperator W m) (KernelOperator.operator_isCompact _ _ _ _)
    (KernelOperator.operator_symmetric _ _ _ _ hsym) C (KernelOperator.boundedL2Submodule μ)
    (KernelOperator.operator_range_bounded _ _ _ _) htest
  exact ⟨y - m * a, hrow, hindex.1, by simpa using hindex.2⟩
theorem exists_singular_kernel [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0)
    (hd0 : 0 < density W) (hdhalf : density W < 1 / 2) :
    ∃ m ν : ℝ, m ∈ Set.Icc (-3) 1 ∧ HasEditSigns W m ∧
      (∀ f : Variation.WeightDirections μ,
        Variation.weightSecondVariation (chargeOperator W) f f -
          m * Variation.weightSecondVariation (adjacencyOperator W) f f ≤ 0) ∧
      (∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4) ∧
      (∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) ∧
      (∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) ∧
      ν = 2 * (objective W - m * density W) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 1 := by
  obtain ⟨m, _, _, hweight, hsigns⟩ := exists_singular_common_multiplier W hW hsingular
  obtain ⟨ν, hrow, hfinite, hindex⟩ := singular_stationary_index_of_multiplier W hW hsingular m hweight
  have hbounds := multiplier_bounds_of_editSigns W m hsigns hd0 hdhalf
  refine ⟨m, ν, hbounds, hsigns, hweight, ?_,
    shiftedMoment_complementary_of_editSigns W m hsigns, hrow,
    shifted_stationary_value W m ν hrow, hfinite, hindex⟩
  filter_upwards [shiftedMoment_nonnegative_of_editSigns W m hsigns] with p hp
  refine ⟨hp, ?_⟩
  rw [shiftedMoment_eq]
  have ha := adjacency_moment_mem W p
  have hy := charge_moment_le_adjacency W p
  have hprod := mul_nonneg (by linarith [hbounds.1] : 0 ≤ m + 3) ha.1
  nlinarith [ha.2]
end Erdos1017.CappedModel
end
end
-- CappedShiftedSelection
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem shiftedColor_deterministic_of_complementary (W : Model Ω μ) (m : ℝ)
    (hcomplementary : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ p, ∀ᵐ c ∂W.kernel p,
      CappedColor.charge c = conditionalCharge W p * CappedColor.adjacency c) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p := by
  filter_upwards [hcomplementary] with p hp
  have hM := shiftedMoment_eq_conditional W m p
  by_cases hz : conditionalCharge W p - m = 0
  · have heq : conditionalCharge W p = m := sub_eq_zero.mp hz
    filter_upwards [hdet p] with c hc
    rw [shiftedColor, hc, heq, hM, hz, mul_zero, sub_self]
  · rw [hM] at hp
    have hprod : ((1 - W.moment CappedColor.adjacency p) * W.moment CappedColor.adjacency p) *
        (conditionalCharge W p - m) = 0 := by
      convert hp using 1
      ring
    have hA := (mul_eq_zero.mp hprod).resolve_right hz
    rcases mul_eq_zero.mp hA with hone | hzero
    · have hAone : W.moment CappedColor.adjacency p = 1 := by linarith
      filter_upwards [hdet p, ae_adjacency_one_of_moment_one W p hAone] with c hc ha
      rw [shiftedColor, hc, ha, hM, hAone]
      ring
    · filter_upwards [hdet p, ae_adjacency_zero_of_moment_zero W p hzero] with c hc ha
      rw [shiftedColor, hc, ha, hM, hzero]
      ring
theorem exists_selected_capped_kernel [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (hd0 : 0 < density W) (hdhalf : density W < 1 / 2) :
    ∃ (V : Model Ω μ) (m ν : ℝ), IsMaximizer r V ∧ density V = density W ∧
      objective V = objective W ∧ m ∈ Set.Icc (-3) 1 ∧
      (∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂V.kernel p, shiftedColor m c = shiftedMoment V m p) ∧
      (∀ᵐ p ∂μ.prod μ, shiftedMoment V m p ∈ Set.Icc 0 4) ∧
      (∀ᵐ p ∂μ.prod μ, (1 - V.moment CappedColor.adjacency p) * shiftedMoment V m p = 0) ∧
      (∀ᵐ x ∂μ, (∫ y, shiftedKernel V m x y ∂μ) = ν) ∧
      ν = 2 * (objective V - m * density V) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ≤ 2 := by
  let V := averaged W
  have hV : IsMaximizer r V := averaged_isMaximizer W hW
  have hdV : density V = density W := density_averaged W
  have hcV : objective V = objective W := objective_averaged W
  have hdet (p : Ω × Ω) : ∀ᵐ c ∂V.kernel p,
      CappedColor.charge c = conditionalCharge V p * CappedColor.adjacency c := by
    change ∀ᵐ c ∂(averaged W).kernel p,
      CappedColor.charge c = conditionalCharge (averaged W) p * CappedColor.adjacency c
    rw [conditionalCharge_averaged]
    exact averaged_deterministic W p
  have hex : ∃ m ν : ℝ, m ∈ Set.Icc (-3) 1 ∧
      (∀ᵐ p ∂μ.prod μ, shiftedMoment V m p ∈ Set.Icc 0 4) ∧
      (∀ᵐ p ∂μ.prod μ, (1 - V.moment CappedColor.adjacency p) * shiftedMoment V m p = 0) ∧
      (∀ᵐ x ∂μ, (∫ y, shiftedKernel V m x y ∂μ) = ν) ∧
      ν = 2 * (objective V - m * density V) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ≤ 2 := by
    by_cases hs : Variation.weightFirstVariation (adjacencyOperator V) = 0
    · obtain ⟨m, ν, hm, _, _, hmem, hcomp, hrow, hν, hfinite, hindex⟩ :=
        exists_singular_kernel V hV hs (hdV.symm ▸ hd0) (hdV.symm ▸ hdhalf)
      exact ⟨m, ν, hm, hmem, hcomp, hrow, hν, hfinite, hindex.trans (by norm_num)⟩
    · obtain ⟨m, ν, hm, _, hmem, hcomp, hrow, hν, hfinite, hindex⟩ :=
        exists_regular_kernel V hV hs (hdV.symm ▸ hd0) (hdV.symm ▸ hdhalf)
      exact ⟨m, ν, hm, hmem, hcomp, hrow, hν, hfinite, hindex⟩
  obtain ⟨m, ν, hm, hmem, hcomp, hrow, hν, hfinite, hindex⟩ := hex
  exact ⟨V, m, ν, hV, hdV, hcV, hm,
    shiftedColor_deterministic_of_complementary V m hcomp hdet,
    hmem, hcomp, hrow, hν, hfinite, hindex⟩
end Erdos1017.CappedModel
end
end
-- QuadraticStrictEdit
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
theorem edit_density_zero_of_positive_shift (a b c d e q : ℝ) (hb : 0 < b) (hq : 0 < q)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ τ s : ℝ, 0 ≤ τ → τ < ε → |s| < ε →
      a * τ + (b + c * τ) * s + (d + e * τ) * s ^ 2 = 0 → q * s ^ 2 ≤ 0) : a = 0 := by
  let k := editCorrectionFactor a b c d e
  have hk : ContinuousAt k 0 := editCorrectionFactor_continuousAt_zero a b c d e hb
  have hτ : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
  have hs : ContinuousAt (fun t : ℝ => t ^ 2 * k t) 0 := by fun_prop
  have hsmallτ : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 < ε :=
    hτ.eventually (gt_mem_nhds (by simpa using hε))
  have hsmalls : ∀ᶠ t in 𝓝 (0 : ℝ), |t ^ 2 * k t| < ε :=
    hs.abs.eventually (gt_mem_nhds (by simpa using hε))
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ^ 2 < ε ∧ |t ^ 2 * k t| < ε ∧
      a * t ^ 2 + (b + c * t ^ 2) * (t ^ 2 * k t) +
        (d + e * t ^ 2) * (t ^ 2 * k t) ^ 2 = 0 := by
    filter_upwards [self_mem_nhdsWithin, hsmallτ.filter_mono nhdsWithin_le_nhds,
      hsmalls.filter_mono nhdsWithin_le_nhds,
      (editCorrectionFactor_solves_eventually a b c d e hb).filter_mono nhdsWithin_le_nhds]
      with t ht hτ hs hroot
    exact ⟨ht, hτ, hs, hroot⟩
  obtain ⟨t, ht, hτ, hs, hroot⟩ := hgood.exists
  have hcost := hmax (t ^ 2) (t ^ 2 * k t) (sq_nonneg t) hτ hs hroot
  have hs0 : t ^ 2 * k t = 0 := by
    have hsq : (t ^ 2 * k t) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hcost hq
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  rw [hs0] at hroot
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hroot
  exact (mul_eq_zero.mp hroot).resolve_right (sq_pos_of_pos ht).ne'
end Erdos1017.Variation
end
end
-- CappedStrictEdit
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem density_eq_of_shift_preserving_edit (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (E : AffineEdit W) (m : ℝ)
    (hE : ∀ t, shiftedOperator (E.model t) m = shiftedOperator W m)
    (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (u : Variation.WeightDirections μ)
    (hu : 0 < Variation.weightFirstVariation (adjacencyOperator W) u)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u) :
    density (E.model 1) = density W := by
  let T₀ := adjacencyOperator W
  let T₁ := adjacencyOperator (E.model 1)
  let one := Lp.const 2 μ (1 : ℝ)
  let a := ⟪T₁ one, one⟫ - ⟪T₀ one, one⟫
  let b := Variation.weightFirstVariation T₀ u
  let c := Variation.weightFirstVariation T₁ u - Variation.weightFirstVariation T₀ u
  let d := Variation.weightSecondVariation T₀ u u
  let e := Variation.weightSecondVariation T₁ u u - Variation.weightSecondVariation T₀ u u
  let q := Variation.weightSecondVariation (shiftedOperator W m) u u
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεone : ε ≤ 1 := (div_le_one (by positivity : 0 < ‖u‖ + 1)).mpr (by linarith [norm_nonneg u])
  have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity : ‖u‖ + 1 ≠ 0)
  have hMsym : (shiftedOperator W m).toLinearMap.IsSymmetric := by
    apply KernelOperator.operator_symmetric _ _ _ _
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have ha : a = 0 := by
    apply Variation.edit_density_zero_of_positive_shift a b c d e q hu hq ε hε
    intro τ s hτ hτε hs hroot
    let t : unitInterval := ⟨τ, hτ, (hτε.trans_le hεone).le⟩
    have hnorm : ‖s • u‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
      nlinarith
    have hden := Variation.affine_weight_curve_expansion T₀ T₁
      (adjacencyOperator_symmetric W) (adjacencyOperator_symmetric (E.model 1)) u τ s
    have hden0 : ⟪adjacencyOperator (E.model t) (Variation.vertexWeight (s • u)),
        Variation.vertexWeight (s • u)⟫ = ⟪T₀ one, one⟫ := by
      rw [adjacencyOperator_affine]
      change ⟪(T₀ + τ • (T₁ - T₀)) (Variation.vertexWeight (s • u)),
        Variation.vertexWeight (s • u)⟫ = _
      change a * τ + (b + c * τ) * s + (d + e * τ) * s ^ 2 = 0 at hroot
      change _ = a * τ + (b + c * τ) * s + (d + e * τ) * s ^ 2 at hden
      linarith
    have hcomp := weighted_competitor_lipschitz W hW (E.model t) (E.feasible r hW.1 t) (s • u) hnorm
    rw [hden0] at hcomp
    simp only [T₀, one, sub_self, abs_zero, mul_zero] at hcomp
    have hshift : ⟪shiftedOperator W m (Variation.vertexWeight (s • u)),
        Variation.vertexWeight (s • u)⟫ - ⟪shiftedOperator W m one, one⟫ ≤ 0 := by
      have heq : ⟪shiftedOperator (E.model t) m (Variation.vertexWeight (s • u)),
          Variation.vertexWeight (s • u)⟫ - ⟪shiftedOperator W m one, one⟫ =
          (⟪chargeOperator (E.model t) (Variation.vertexWeight (s • u)),
            Variation.vertexWeight (s • u)⟫ - ⟪chargeOperator W one, one⟫) -
          m * (⟪adjacencyOperator (E.model t) (Variation.vertexWeight (s • u)),
            Variation.vertexWeight (s • u)⟫ - ⟪T₀ one, one⟫) := by
        simp only [shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
        dsimp only [T₀]
        ring
      rw [hE t, hden0, sub_self, mul_zero, sub_zero] at heq
      exact heq.le.trans hcomp
    have hcost := Variation.weight_curve_expansion (shiftedOperator W m) hMsym u s
    rw [hfirst, LinearMap.zero_apply, zero_mul, add_zero] at hcost
    change _ = ⟪shiftedOperator W m one, one⟫ + q * s ^ 2 at hcost
    linarith
  change ⟪adjacencyOperator (E.model 1) (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ -
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ = 0 at ha
  rw [adjacency_constant_inner, adjacency_constant_inner] at ha
  linarith
end Erdos1017.CappedModel
end
end
-- CappedStrictSupport
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem shiftedOperator_congr (W V : Model Ω μ) (m : ℝ)
    (hM : ∀ p, shiftedMoment W m p = shiftedMoment V m p) : shiftedOperator W m = shiftedOperator V m := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  simp only [shiftedOperator, KernelOperator.operator_inner]
  apply integral_congr_ae
  filter_upwards with p
  rw [shiftedKernel, shiftedKernel, hM]
def zeroShiftSet (W : Model Ω μ) (m : ℝ) : Set (Ω × Ω) := {p | shiftedMoment W m p = 0}
omit [IsProbabilityMeasure μ] in
theorem measurableSet_zeroShiftSet (W : Model Ω μ) (m : ℝ) : MeasurableSet (zeroShiftSet W m) :=
  measurableSet_eq_fun
    (W.stronglyMeasurable_moment (continuous_shiftedColor m).measurable.stronglyMeasurable).measurable
    measurable_const
omit [IsProbabilityMeasure μ] in
theorem zeroShiftSet_symm (W : Model Ω μ) (m : ℝ) :
    ∀ᵐ p ∂μ.prod μ, p.swap ∈ zeroShiftSet W m ↔ p ∈ zeroShiftSet W m := by
  filter_upwards [shiftedMoment_symm W m] with p hp
  change shiftedMoment W m p.swap = 0 ↔ shiftedMoment W m p = 0
  rw [hp]
theorem shiftedOperator_maskedThin_zero (W : Model Ω μ) (m : ℝ) (t : unitInterval) :
    shiftedOperator (maskedThin W t (zeroShiftSet W m) (measurableSet_zeroShiftSet W m)
      (zeroShiftSet_symm W m)) m = shiftedOperator W m := by
  apply shiftedOperator_congr
  intro p
  rw [shiftedMoment_maskedThin]
  split_ifs with hp
  · change shiftedMoment W m p = 0 at hp
    rw [hp, mul_zero]
  · rfl
theorem adjacency_zero_on_zeroShiftSet (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (u : Variation.WeightDirections μ)
    (hu : 0 < Variation.weightFirstVariation (adjacencyOperator W) u)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u) :
    ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = 0 → W.moment CappedColor.adjacency p = 0 := by
  classical
  let s := zeroShiftSet W m
  have hs := measurableSet_zeroShiftSet W m
  have hsym := zeroShiftSet_symm W m
  have hd := density_eq_of_shift_preserving_edit W hW (maskedThinningEdit W s hs hsym) m
    (shiftedOperator_maskedThin_zero W m) hfirst u hu hq
  change density (maskedThin W 1 s hs hsym) = density W at hd
  have hA : Integrable (W.moment CappedColor.adjacency) (μ.prod μ) :=
    integrable_bounded_moment W _ CappedColor.continuous_adjacency.measurable.stronglyMeasurable
      1 (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2)
  have hpoint (p : Ω × Ω) : (maskedThin W 1 s hs hsym).moment CappedColor.adjacency p =
      W.moment CappedColor.adjacency p - s.indicator (W.moment CappedColor.adjacency) p := by
    rw [moment_maskedThin W 1 s hs hsym p _
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable CappedColor.adjacency_absent
      1 (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2)]
    by_cases hp : p ∈ s <;> simp [hp]
  have hzint : (∫ p, s.indicator (W.moment CappedColor.adjacency) p ∂μ.prod μ) = 0 := by
    unfold density at hd
    simp_rw [hpoint] at hd
    rw [integral_sub hA (hA.indicator hs)] at hd
    linarith
  have hnonneg (p : Ω × Ω) : 0 ≤ s.indicator (W.moment CappedColor.adjacency) p := by
    exact Set.indicator_nonneg (fun p _ => (adjacency_moment_mem W p).1) p
  have hz := (integral_eq_zero_iff_of_nonneg hnonneg (hA.indicator hs)).mp hzint
  filter_upwards [hz] with p hp
  intro hzero
  have hmem : p ∈ s := hzero
  simpa only [Set.indicator_of_mem hmem, Pi.zero_apply] using hp
theorem adjacency_eq_positive_shift_indicator (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (u : Variation.WeightDirections μ)
    (hu : 0 < Variation.weightFirstVariation (adjacencyOperator W) u)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      (if 0 < shiftedMoment W m p then 1 else 0) := by
  classical
  filter_upwards [adjacency_zero_on_zeroShiftSet W hW m hfirst u hu hq, hnonneg, hcomp]
    with p hz hn hc
  by_cases hp : 0 < shiftedMoment W m p
  · rw [ite_eq_left hp]
    have h := (mul_eq_zero.mp hc).resolve_right hp.ne'
    linarith
  · rw [ite_eq_right hp]
    exact hz (le_antisymm (not_lt.mp hp) hn)
theorem shiftedFirstVariation_zero_of_stationary (W : Model Ω μ) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) :
    Variation.weightFirstVariation (shiftedOperator W m) = 0 := by
  apply (Variation.weightFirstVariation_eq_zero_iff _
    (KernelOperator.operator_range_bounded _ _ _ _ (Lp.const 2 μ (1 : ℝ)))).mpr
  exact ⟨ν, KernelOperator.constant_one_eigenvector_of_stationary _ _ _ _ ν hrow⟩
theorem strict_support_of_stationary_positive_direction (W : Model Ω μ) {r : ℕ}
    (hW : IsMaximizer r W) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hpositive : ∃ u : Variation.WeightDirections μ,
      Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 ∧
        0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      (if 0 < shiftedMoment W m p then 1 else 0) := by
  have hfirst := shiftedFirstVariation_zero_of_stationary W m ν hrow
  obtain ⟨u, hu, hq⟩ := hpositive
  rcases lt_or_gt_of_ne hu with hu | hu
  · apply adjacency_eq_positive_shift_indicator W hW m hfirst (-u)
    · simpa only [map_neg] using neg_pos.mpr hu
    · simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hq
    · exact hnonneg
    · exact hcomp
  · exact adjacency_eq_positive_shift_indicator W hW m hfirst u hu hq hnonneg hcomp
end Erdos1017.CappedModel
end
end
-- CappedPositiveDirection
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem firstVariation_identity_of_shifted_zero (W : Model Ω μ) (m : ℝ)
    (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0) :
    Variation.weightFirstVariation (chargeOperator W) =
      m • Variation.weightFirstVariation (adjacencyOperator W) := by
  apply LinearMap.ext
  intro f
  have h := LinearMap.congr_fun hfirst f
  change 2 * ⟪shiftedOperator W m (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 f⟫ = 0 at h
  rw [shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left] at h
  change 2 * ⟪chargeOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 f⟫ =
    m * (2 * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 f⟫)
  linarith
theorem regular_tangent_nonpositive (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (f : Variation.WeightDirections μ)
    (hf : Variation.weightFirstVariation (adjacencyOperator W) f = 0) :
    Variation.weightSecondVariation (shiftedOperator W m) f f ≤ 0 := by
  have hlocal : ∀ g : Variation.WeightDirections μ, ‖g‖ < 1 →
      ⟪adjacencyOperator W (Variation.vertexWeight g), Variation.vertexWeight g⟫ =
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ →
      ⟪chargeOperator W (Variation.vertexWeight g), Variation.vertexWeight g⟫ ≤
        ⟪chargeOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ := by
    intro g hg hd
    have hd' : Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight g) =
        Variation.weightedPairIntegral (adjacencyKernel W) (Lp.const 2 μ (1 : ℝ)) := by
      simpa only [weighted_adjacency_eq] using hd
    have h := weight_local_max W hW g hg hd'
    change Variation.weightedPairIntegral (chargeKernel W) (Variation.vertexWeight g) ≤
      Variation.weightedPairIntegral (chargeKernel W) (Lp.const 2 μ (1 : ℝ)) at h
    simpa only [weighted_charge_eq] using h
  obtain ⟨m', hm', hquad, _⟩ := Variation.exists_multiplier_of_weight_local_max
    (adjacencyOperator W) (chargeOperator W) (adjacencyOperator_symmetric W)
    (chargeOperator_symmetric W) hregular 1 (by norm_num) le_rfl hlocal
  have hm := firstVariation_identity_of_shifted_zero W m hfirst
  have hex : ∃ u : Variation.WeightDirections μ,
      Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 := by
    by_contra h
    push Not at h
    exact hregular (LinearMap.ext h)
  obtain ⟨u, hu⟩ := hex
  have heq := LinearMap.congr_fun (hm'.symm.trans hm) u
  simp only [LinearMap.smul_apply, smul_eq_mul] at heq
  have hscalar : m' = m := (mul_eq_mul_right_iff.mp heq).resolve_right hu
  have h := hquad f hf
  rw [hscalar, ← shiftedOperator_eq] at h
  exact h
theorem positive_direction_transverse (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u) :
    Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 := by
  intro hu
  exact (not_le_of_gt hq) (regular_tangent_nonpositive W hW m hfirst hregular u hu)
theorem exists_positive_direction_of_eigenvector (W : Model Ω μ) (m : ℝ)
    (w : Lp ℝ 2 μ) (hw : w ≠ 0) (hmean : (∫ x, w x ∂μ) = 0)
    (σ : ℝ) (hσ : 0 < σ) (heigen : shiftedOperator W m w = σ • w) :
    ∃ u : Variation.WeightDirections μ,
      0 < Variation.weightSecondVariation (shiftedOperator W m) u u := by
  have hbounded : w ∈ KernelOperator.boundedL2Submodule μ := by
    have hrange : shiftedOperator W m w ∈ KernelOperator.boundedL2Submodule μ :=
      KernelOperator.operator_range_bounded _ _ _ _ w
    have h := (KernelOperator.boundedL2Submodule μ).smul_mem σ⁻¹
      hrange
    rwa [heigen, inv_smul_smul₀ hσ.ne'] at h
  obtain ⟨u, hu⟩ := Variation.exists_direction_of_bounded_mean_zero w hbounded hmean
  refine ⟨u, ?_⟩
  change 0 < ⟪shiftedOperator W m (Variation.directionToL2 u), Variation.directionToL2 u⟫
  rw [hu, heigen, real_inner_smul_left]
  rw [real_inner_self_eq_norm_sq]
  exact mul_pos hσ (sq_pos_of_pos (norm_pos_iff.mpr hw))
theorem strict_support_of_positive_eigenvector (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (w : Lp ℝ 2 μ) (hw : w ≠ 0) (hmean : (∫ x, w x ∂μ) = 0)
    (σ : ℝ) (hσ : 0 < σ) (heigen : shiftedOperator W m w = σ • w)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      (if 0 < shiftedMoment W m p then 1 else 0) := by
  have hfirst := shiftedFirstVariation_zero_of_stationary W m ν hrow
  obtain ⟨u, hq⟩ := exists_positive_direction_of_eigenvector W m w hw hmean σ hσ heigen
  exact strict_support_of_stationary_positive_direction W hW m ν hrow
    ⟨u, positive_direction_transverse W hW m hfirst hregular u hq, hq⟩ hnonneg hcomp
end Erdos1017.CappedModel
end
end
-- CappedUniversalConfiguration
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.CappedModel
variable {n : ℕ}
def zeroChargePresent : CappedColor := CappedColor.present 0 ⟨by norm_num, by norm_num⟩
@[simp] theorem adjacency_zeroChargePresent : CappedColor.adjacency zeroChargePresent = 1 := rfl
@[simp] theorem charge_zeroChargePresent : CappedColor.charge zeroChargePresent = 0 := rfl
def universalConfiguration (b : Fin n → Bool) (c : CliquePair n → CappedColor)
    (p : CliquePair n) : CappedColor :=
  if b p.val.1 = true ∨ b p.val.2 = true then zeroChargePresent else c p
theorem pairColor_universalConfiguration (b : Fin n → Bool) (c : CliquePair n → CappedColor)
    (i j : Fin n) : pairColor (universalConfiguration b c) i j =
      if i = j then CappedColor.absent else
        if b i = true ∨ b j = true then zeroChargePresent else pairColor c i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [pairColor, universalConfiguration, hij, hij.ne]
  · simp
  · simp [pairColor, universalConfiguration, hij, hij.ne', not_lt.mpr hij.le, or_comm]
theorem chargeMatrix_universalConfiguration (b : Fin n → Bool) (c : CliquePair n → CappedColor)
    (i j : Fin n) : chargeMatrix (universalConfiguration b c) i j =
      if b i = false ∧ b j = false then chargeMatrix c i j else 0 := by
  rw [chargeMatrix, pairColor_universalConfiguration]
  by_cases hij : i = j
  · subst j
    simp
  · cases hbi : b i <;> cases hbj : b j <;> simp_all [chargeMatrix]
theorem configurationGraph_eq_top_of_present (c : CliquePair n → CappedColor)
    (hA : ∀ p, CappedColor.adjacency (c p) = 1) : configurationGraph c = ⊤ := by
  ext i j
  constructor
  · intro hij
    exact hij.ne
  · intro hij
    change i ≠ j at hij
    change CappedColor.adjacency (pairColor c i j) = 1
    rcases lt_or_gt_of_ne hij with h | h
    · rw [pairColor_lt c i j h]
      exact hA _
    · rw [pairColor_symm, pairColor_lt c j i h]
      exact hA _
theorem violation_universalConfiguration (b : Fin n → Bool) (c : CliquePair n → CappedColor)
    (htests : ∀ k, 2 ≤ k → k ≤ n → ∀ e : Fin k ↪o Fin n,
      violation (fun p => c (pairEmbedding e p)) = 0) :
    violation (universalConfiguration b c) = 0 := by
  classical
  by_cases hz : ∃ p, CappedColor.adjacency (universalConfiguration b c p) = 0
  · obtain ⟨p, hp⟩ := hz
    have hprod : (∏ q, CappedColor.adjacency (universalConfiguration b c q)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) hp
    simp only [violation, hprod, mul_zero]
  · have hA (p : CliquePair n) : CappedColor.adjacency (universalConfiguration b c p) = 1 :=
      (CappedColor.adjacency_eq_zero_or_one _).resolve_left (fun hp => hz ⟨p, hp⟩)
    have hgraph := configurationGraph_eq_top_of_present (universalConfiguration b c) hA
    let S : Finset (Fin n) := Finset.univ.filter (fun i => b i = false)
    have hS : (configurationGraph c).IsClique (S : Set (Fin n)) := by
      intro i hi j hj hij
      have hbi := (Finset.mem_filter.mp hi).2
      have hbj := (Finset.mem_filter.mp hj).2
      have hnew : (configurationGraph (universalConfiguration b c)).Adj i j := by
        rw [hgraph]
        exact hij
      change CappedColor.adjacency (pairColor (universalConfiguration b c) i j) = 1 at hnew
      rw [pairColor_universalConfiguration] at hnew
      change CappedColor.adjacency (pairColor c i j) = 1
      simpa [hij, hbi, hbj] using hnew
    have hcharge := (configuration_dualFeasible c htests).2.2 S hS
    have hmatrix (i j : Fin n) : chargeMatrix (universalConfiguration b c) i j =
        if i ∈ S ∧ j ∈ S then chargeMatrix c i j else 0 := by
      rw [chargeMatrix_universalConfiguration]
      simp [S]
    have hsum : (∑ p, CappedColor.charge (universalConfiguration b c p)) =
        WeightedGraph.charge (chargeMatrix c) S := by
      rw [← chargeMatrix_objective]
      unfold WeightedGraph.objective WeightedGraph.charge
      simp only [mul_one, hmatrix]
    rw [← hsum] at hcharge
    simp only [violation, max_eq_right (sub_nonpos.mpr hcharge), zero_mul]
end Erdos1017.CappedModel
end
end
-- CappedUniversalVertices
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def universalMeasure (μ : Measure Ω) (t : unitInterval) : Measure (Ω × Bool) :=
  μ.prod (bernoulliMeasure true false t)
instance (t : unitInterval) : IsProbabilityMeasure (universalMeasure μ t) := by
  unfold universalMeasure
  infer_instance
omit [IsProbabilityMeasure μ] in
theorem universal_fst_measurePreserving (t : unitInterval) :
    MeasurePreserving Prod.fst (universalMeasure μ t) μ :=
  measurePreserving_fst
def universalLift (W : Model Ω μ) (t : unitInterval) : Model (Ω × Bool) (universalMeasure μ t) :=
  W.pullback Prod.fst (universal_fst_measurePreserving t)
def universalEdit (z : ((Ω × Bool) × (Ω × Bool)) × CappedColor) : CappedColor :=
  if z.1.1.2 = true ∨ z.1.2.2 = true then zeroChargePresent else z.2
theorem measurable_universalEdit : Measurable (universalEdit (Ω := Ω)) := by
  have hb1 : Measurable (fun z : ((Ω × Bool) × (Ω × Bool)) × CappedColor => z.1.1.2) := by fun_prop
  have hb2 : Measurable (fun z : ((Ω × Bool) × (Ω × Bool)) × CappedColor => z.1.2.2) := by fun_prop
  exact measurable_const.ite
    ((measurableSet_eq_fun hb1 measurable_const).union (measurableSet_eq_fun hb2 measurable_const))
    measurable_snd
def adjoinUniversal (W : Model Ω μ) (t : unitInterval) : Model (Ω × Bool) (universalMeasure μ t) :=
  (universalLift W t).edit universalEdit measurable_universalEdit
    (Filter.Eventually.of_forall (fun _ _ => by simp [universalEdit, or_comm]))
theorem feasible_adjoinUniversal (W : Model Ω μ) {r : ℕ} (hW : Feasible r W) (t : unitInterval) :
    Feasible r (adjoinUniversal W t) := by
  have hbase := feasible_pullback W hW Prod.fst (universal_fst_measurePreserving t)
  intro n hn hnr
  filter_upwards [ae_all_subclique_tests (universalLift W t) hbase n] with x hx
  unfold cliqueLaw adjoinUniversal
  rw [DecoratedKernel.sampleLaw_edit]
  have hm : Measurable (fun c : CliquePair n → CappedColor =>
      fun p => universalEdit ((x p.val.1, x p.val.2), c p)) :=
    measurable_pi_iff.mpr (fun p =>
      measurable_universalEdit.comp (measurable_const.prodMk (measurable_pi_apply p)))
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (continuous_violation n).measurable measurable_const)).2
  filter_upwards [hx] with c hc
  change violation (universalConfiguration (fun i => (x i).2) c) = 0
  exact violation_universalConfiguration _ _ (fun k hk hkn e => hc k hk (hkn.trans hnr) e)
theorem moment_adjoinUniversal (W : Model Ω μ) (t : unitInterval)
    (p : (Ω × Bool) × (Ω × Bool)) (h : CappedColor → ℝ) (hh : StronglyMeasurable h) :
    (adjoinUniversal W t).moment h p =
      if p.1.2 = true ∨ p.2.2 = true then h zeroChargePresent else W.moment h (p.1.1, p.2.1) := by
  change (∫ c, h c ∂(universalLift W t).editKernel universalEdit p) = _
  rw [DecoratedKernel.editKernel_apply _ _ measurable_universalEdit,
    integral_map_of_stronglyMeasurable (φ := fun c => universalEdit (p, c))
      (measurable_universalEdit.comp measurable_prodMk_left) hh]
  by_cases hp : p.1.2 = true ∨ p.2.2 = true
  · simp only [universalEdit, hp, ↓reduceIte]
    simp
  · simp only [universalEdit, hp, ↓reduceIte]
    rfl
theorem adjacency_moment_adjoinUniversal (W : Model Ω μ) (t : unitInterval)
    (p : (Ω × Bool) × (Ω × Bool)) :
    (adjoinUniversal W t).moment CappedColor.adjacency p =
      if p.1.2 = true ∨ p.2.2 = true then 1 else W.moment CappedColor.adjacency (p.1.1, p.2.1) := by
  rw [moment_adjoinUniversal W t p _ CappedColor.continuous_adjacency.measurable.stronglyMeasurable,
    adjacency_zeroChargePresent]
theorem charge_moment_adjoinUniversal (W : Model Ω μ) (t : unitInterval)
    (p : (Ω × Bool) × (Ω × Bool)) :
    (adjoinUniversal W t).moment CappedColor.charge p =
      if p.1.2 = true ∨ p.2.2 = true then 0 else W.moment CappedColor.charge (p.1.1, p.2.1) := by
  rw [moment_adjoinUniversal W t p _ CappedColor.continuous_charge.measurable.stronglyMeasurable,
    charge_zeroChargePresent]
end Erdos1017.CappedModel
end
end
-- CappedUniversalIntegrals
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem universal_pair_shuffle (t : unitInterval) :
    MeasurePreserving
      (fun p : (Ω × Bool) × (Ω × Bool) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((universalMeasure μ t).prod (universalMeasure μ t))
      ((μ.prod μ).prod ((bernoulliMeasure true false t).prod (bernoulliMeasure true false t))) := by
  let η := bernoulliMeasure true false t
  have hstart := (measurePreserving_prodAssoc (μ.prod η) μ η).symm
  have hinner := (measurePreserving_prodAssoc μ μ η).symm.comp
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := η) (ν := μ))).comp
      (measurePreserving_prodAssoc μ η μ))
  have hfinish := (measurePreserving_prodAssoc (μ.prod μ) η η).comp
    ((hinner.prod (MeasurePreserving.id η)).comp hstart)
  exact hfinish
theorem integral_universalCoins (t : unitInterval) (k v : ℝ) :
    (∫ b : Bool × Bool, if b.1 = true ∨ b.2 = true then k else v
      ∂(bernoulliMeasure true false t).prod (bernoulliMeasure true false t)) =
      (2 * (t : ℝ) - (t : ℝ) ^ 2) * k + (1 - (t : ℝ)) ^ 2 * v := by
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_bernoulliMeasure, Bool.false_eq_true, or_self, or_true, true_or,
    ↓reduceIte, smul_eq_mul]
  ring
theorem integral_universal_kernel (t : unitInterval) (K : Ω × Ω → ℝ)
    (hK : StronglyMeasurable K) (B : ℝ) (hB : ∀ p, ‖K p‖ ≤ B) (k : ℝ) :
    (∫ p : (Ω × Bool) × (Ω × Bool),
      if p.1.2 = true ∨ p.2.2 = true then k else K (p.1.1, p.2.1)
      ∂(universalMeasure μ t).prod (universalMeasure μ t)) =
      (2 * (t : ℝ) - (t : ℝ) ^ 2) * k +
        (1 - (t : ℝ)) ^ 2 * ∫ p, K p ∂μ.prod μ := by
  let J : (Ω × Ω) × (Bool × Bool) → ℝ := fun p =>
    if p.2.1 = true ∨ p.2.2 = true then k else K p.1
  have hbool : MeasurableSet {p : (Ω × Ω) × (Bool × Bool) |
      p.2.1 = true ∨ p.2.2 = true} := by
    exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).union
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
  have hJ : StronglyMeasurable J :=
    (measurable_const.ite hbool (hK.measurable.comp measurable_fst)).stronglyMeasurable
  have hint : Integrable J
      ((μ.prod μ).prod ((bernoulliMeasure true false t).prod (bernoulliMeasure true false t))) := by
    apply Integrable.of_bound hJ.aestronglyMeasurable (max ‖k‖ B)
    filter_upwards with p
    dsimp only [J]
    split_ifs
    · exact le_max_left _ _
    · exact (hB p.1).trans (le_max_right _ _)
  have hmap := integral_map_of_stronglyMeasurable
    (μ := (universalMeasure μ t).prod (universalMeasure μ t)) (universal_pair_shuffle (μ := μ) t).measurable hJ
  rw [(universal_pair_shuffle (μ := μ) t).map_eq] at hmap
  change (∫ p, J (((p.1.1, p.2.1), (p.1.2, p.2.2)))
    ∂(universalMeasure μ t).prod (universalMeasure μ t)) = _
  rw [← hmap, integral_prod _ hint]
  change (∫ x : Ω × Ω, ∫ b : Bool × Bool,
    if b.1 = true ∨ b.2 = true then k else K x
      ∂(bernoulliMeasure true false t).prod (bernoulliMeasure true false t) ∂μ.prod μ) = _
  simp_rw [integral_universalCoins]
  have hi : Integrable K (μ.prod μ) :=
    Integrable.of_bound hK.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
  simp [integral_const_mul]
end Erdos1017.CappedModel
end
end
-- CappedUniversalValues
section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem density_adjoinUniversal (W : Model Ω μ) (t : unitInterval) :
    density (adjoinUniversal W t) =
      (1 - (t : ℝ)) ^ 2 * density W + (t : ℝ) - (t : ℝ) ^ 2 / 2 := by
  unfold density
  simp_rw [adjacency_moment_adjoinUniversal]
  rw [integral_universal_kernel t (W.moment CappedColor.adjacency)
    (W.stronglyMeasurable_moment CappedColor.continuous_adjacency.measurable.stronglyMeasurable)
    1 (fun p => by
      have hp := W.moment_mem_Icc CappedColor.continuous_adjacency.measurable.stronglyMeasurable
        CappedColor.adjacency_mem p
      rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
      exact hp.2) 1]
  ring
theorem objective_adjoinUniversal (W : Model Ω μ) (t : unitInterval) :
    objective (adjoinUniversal W t) = (1 - (t : ℝ)) ^ 2 * objective W := by
  unfold objective
  simp_rw [charge_moment_adjoinUniversal]
  rw [integral_universal_kernel t (W.moment CappedColor.charge)
    (W.stronglyMeasurable_moment CappedColor.continuous_charge.measurable.stronglyMeasurable)
    3 (fun p => by
      have h := norm_integral_le_of_norm_le_const (μ := W.kernel p) (C := 3)
        (Filter.Eventually.of_forall (fun c : CappedColor => by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
            (CappedColor.charge_mem c).2.trans (by norm_num : (1 : ℝ) ≤ 3)⟩))
      simpa only [DecoratedKernel.moment, probReal_univ, mul_one] using h) 0]
  ring
def universalFraction (u : ℝ) (hu : 0 ≤ u) : unitInterval :=
  ⟨u / (1 + u), div_nonneg hu (by linarith),
    (div_le_one (by linarith : (0 : ℝ) < 1 + u)).mpr (by linarith)⟩
theorem density_adjoinUniversal_mass (W : Model Ω μ) (u : ℝ) (hu : 0 ≤ u) :
    density (adjoinUniversal W (universalFraction u hu)) =
      (density W + u + u ^ 2 / 2) / (1 + u) ^ 2 := by
  rw [density_adjoinUniversal]
  change (1 - u / (1 + u)) ^ 2 * density W + u / (1 + u) - (u / (1 + u)) ^ 2 / 2 = _
  field_simp
  ring
theorem objective_adjoinUniversal_mass (W : Model Ω μ) (u : ℝ) (hu : 0 ≤ u) :
    objective (adjoinUniversal W (universalFraction u hu)) = objective W / (1 + u) ^ 2 := by
  rw [objective_adjoinUniversal]
  change (1 - u / (1 + u)) ^ 2 * objective W = _
  field_simp
  ring
theorem exists_canonical_adjoinUniversal [StandardBorelSpace Ω] [NullSingletonClass μ]
    {ν : Measure Ω} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (W : Model Ω ν) {r : ℕ} (hW : Feasible r W) (t : unitInterval) :
    ∃ V : Model Ω μ, Feasible r V ∧
      density V = (1 - (t : ℝ)) ^ 2 * density W + (t : ℝ) - (t : ℝ) ^ 2 / 2 ∧
      objective V = (1 - (t : ℝ)) ^ 2 * objective W := by
  have : NullSingletonClass (universalMeasure ν t) := by unfold universalMeasure; infer_instance
  obtain ⟨h, hh⟩ := exists_measurePreserving (Ω := Ω) (Λ := Ω × Bool)
    (μ := μ) (ν := universalMeasure ν t)
  refine ⟨(adjoinUniversal W t).pullback h hh,
    feasible_pullback _ (feasible_adjoinUniversal W hW t) h hh, ?_, ?_⟩
  · rw [density_pullback, density_adjoinUniversal]
  · rw [objective_pullback, objective_adjoinUniversal]
end Erdos1017.CappedModel
end
end
-- QuadraticUniversalCorrection
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
def universalCorrectionFactor (a b d t : ℝ) : ℝ :=
  correctionFactor (a * (1 + t ^ 2 / 2)) b 0 d t
set_option maxHeartbeats 1600000 in
theorem universalCorrectionFactor_continuousAt_zero (a b d : ℝ) (hb : 0 < b) :
    ContinuousAt (universalCorrectionFactor a b d) 0 := by
  let a' := fun t : ℝ => a * (1 + t ^ 2 / 2)
  let z := fun t : ℝ => b + 2 * 0 * t + Real.sqrt ((b+2*0*t)^2 - 4*d*a' t * t^2)
  have hc : ContinuousAt z 0 := by unfold z a'; fun_prop
  have hn : z 0 ≠ 0 := by
    simp only [z,mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_sq hb.le]
    linarith
  have ht : ContinuousAt (fun t : ℝ => -2*a' t) 0 := by unfold a'; fun_prop
  exact ht.div hc hn
theorem universalCorrectionFactor_solves_eventually (a b d : ℝ) (hb : 0 < b) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      a * (t ^ 2 + t ^ 4 / 2) + b * (t ^ 2 * universalCorrectionFactor a b d t) +
        d * (t ^ 2 * universalCorrectionFactor a b d t) ^ 2 = 0 := by
  have hdisc : Continuous (fun t : ℝ => b ^ 2 - 4 * d * (a * (1 + t ^ 2 / 2)) * t ^ 2) := by fun_prop
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < b ^ 2 - 4 * d * (a * (1 + t ^ 2 / 2)) * t ^ 2 :=
    hdisc.continuousAt.eventually (lt_mem_nhds (by simpa using sq_pos_of_pos hb))
  have hden : Continuous (fun t : ℝ => b + Real.sqrt (b ^ 2 - 4 * d * (a * (1 + t ^ 2 / 2)) * t ^ 2)) := by fun_prop
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), b + Real.sqrt (b ^ 2 - 4 * d * (a * (1 + t ^ 2 / 2)) * t ^ 2) ≠ 0 := by
    apply hden.continuousAt.eventually_ne
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, Real.sqrt_sq hb.le]
    linarith
  filter_upwards [hd, hn] with t ht hne
  have hs := Real.sq_sqrt ht.le
  have hid : a * (t ^ 2 + t ^ 4 / 2) = (a * (1 + t ^ 2 / 2)) * t ^ 2 := by ring
  rw [hid]
  dsimp only [universalCorrectionFactor, correctionFactor]
  simp only [mul_zero, zero_mul, add_zero]
  generalize hr : Real.sqrt (b ^ 2 - 4 * d * (a * (1 + t ^ 2 / 2)) * t ^ 2) = r at hs hne ⊢
  generalize hv : a * (1 + t ^ 2 / 2) = A at hs hne ⊢
  field_simp [hne]
  linear_combination A * t ^ 2 * hs
theorem gamma_pos_of_universal_comparison (a b d q γ : ℝ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ τ s : ℝ, 0 ≤ τ → τ < ε → |s| < ε →
      a * (τ + τ ^ 2 / 2) + b * s + d * s ^ 2 = 0 →
      q * s ^ 2 ≤ 2 * γ * (τ + τ ^ 2 / 2)) : 0 < γ := by
  let k := universalCorrectionFactor a b d
  have hk : ContinuousAt k 0 := universalCorrectionFactor_continuousAt_zero a b d hb
  have hτ : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
  have hs : ContinuousAt (fun t : ℝ => t ^ 2 * k t) 0 := by fun_prop
  have hsmallτ : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 < ε :=
    hτ.eventually (gt_mem_nhds (by simpa using hε))
  have hsmalls : ∀ᶠ t in 𝓝 (0 : ℝ), |t ^ 2 * k t| < ε :=
    hs.abs.eventually (gt_mem_nhds (by simpa using hε))
  have hgood : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ^ 2 < ε ∧ |t ^ 2 * k t| < ε ∧
      a * (t ^ 2 + t ^ 4 / 2) + b * (t ^ 2 * k t) + d * (t ^ 2 * k t) ^ 2 = 0 := by
    filter_upwards [self_mem_nhdsWithin, hsmallτ.filter_mono nhdsWithin_le_nhds,
      hsmalls.filter_mono nhdsWithin_le_nhds,
      (universalCorrectionFactor_solves_eventually a b d hb).filter_mono nhdsWithin_le_nhds]
      with t ht hτ hs hroot
    exact ⟨ht, hτ, hs, hroot⟩
  obtain ⟨t, ht, hτ, hs, hroot⟩ := hgood.exists
  have hstep : 0 < t ^ 2 + t ^ 4 / 2 := by positivity
  have hsne : t ^ 2 * k t ≠ 0 := by
    intro hzero
    rw [hzero] at hroot
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hroot
    exact (mul_pos ha hstep).ne' hroot
  have hcost := hmax (t ^ 2) (t ^ 2 * k t) (sq_nonneg t) hτ hs (by convert hroot using 1; ring)
  have hpos : 0 < q * (t ^ 2 * k t) ^ 2 := mul_pos hq (sq_pos_of_ne_zero hsne)
  by_contra hγ
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
    (not_lt.mp hγ)) (by positivity : 0 ≤ t ^ 2 + (t ^ 2) ^ 2 / 2)
  linarith
end Erdos1017.Variation
end
end
-- FullModelEdits
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem fullFeasible_of_pair_absolutelyContinuous (W V : Model Ω μ) (hW : FullFeasible W)
    (hVW : ∀ p, V.kernel p ≪ W.kernel p) : FullFeasible V :=
  fun r => feasible_of_pair_absolutelyContinuous W V (hW r) hVW
theorem fullFeasible_editEnvelope (W : Model Ω μ) (hW : FullFeasible W) :
    FullFeasible (editEnvelope W) := fun r => feasible_editEnvelope W (hW r)
theorem fullFeasible_editMixture [Fintype ι] (W : Model Ω μ) (V : ι → Model Ω μ)
    (w : ι → NNReal) (hw : ∑ i, w i ≤ 1)
    (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p) (hW : FullFeasible W) :
    FullFeasible (editMixture W V w hw) := fun r => feasible_editMixture W V w hw hV (hW r)
theorem fullFeasible_squaredEditMixture [Fintype ι] (W : Model Ω μ) (V : ι → Model Ω μ)
    (a : ι → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (hmass : τ * ∑ i, (a i) ^ 2 ≤ 1)
    (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p) (hW : FullFeasible W) :
    FullFeasible (squaredEditMixture W V a τ hτ hmass) :=
  fun r => feasible_squaredEditMixture W V a τ hτ hmass hV (hW r)
omit [IsProbabilityMeasure μ] in
theorem fullFeasible_affineEdit (W : Model Ω μ) (hW : FullFeasible W) (E : AffineEdit W)
    (t : unitInterval) : FullFeasible (E.model t) := fun r => E.feasible r (hW r) t
omit [IsProbabilityMeasure μ] in
theorem fullFeasible_averaged (W : Model Ω μ) (hW : FullFeasible W) :
    FullFeasible (averaged W) := fun r => feasible_averaged W (hW r)
theorem fullFeasible_adjoinUniversal (W : Model Ω μ) (hW : FullFeasible W) (t : unitInterval) :
    FullFeasible (adjoinUniversal W t) := fun r => feasible_adjoinUniversal W (hW r) t
omit [IsProbabilityMeasure μ] in
theorem full_objective_le_max_add_three_density (W : Model Ω μ)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν) (hV : FullFeasible V) :
    objective V ≤ objective W + 3 * |density V - density W| := by
  have hbound := fullFeasible_objective_le_densityLimit V hV
  have hlip := FractionalGraph.densityLimit_le_add (density V) (density W)
  rw [← hopt] at hlip
  exact hbound.trans hlip
omit [IsProbabilityMeasure μ] in
theorem full_objective_le_of_density_eq (W : Model Ω μ)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν) (hV : FullFeasible V)
    (hd : density V = density W) : objective V ≤ objective W := by
  have h := full_objective_le_max_add_three_density W hopt ν V hV
  simpa only [hd, sub_self, abs_zero, mul_zero, add_zero] using h
theorem full_weighted_competitor_lipschitz (W : Model Ω μ)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (V : Model Ω μ) (hV : FullFeasible V) (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    ⟪chargeOperator V (Variation.vertexWeight f), Variation.vertexWeight f⟫ -
        ⟪chargeOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ ≤
      3 * |⟪adjacencyOperator V (Variation.vertexWeight f), Variation.vertexWeight f⟫ -
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫| := by
  have := weightedMeasure_probability ((Lp.memLp (Variation.vertexWeight f)).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative f hf) (Variation.vertexWeight_integral f)
  have he := full_objective_le_max_add_three_density W hopt
    (weightedMeasure (μ := μ) (Variation.vertexWeight f)) (reweight V f hf)
    (fullFeasible_reweight V hV f hf)
  have hd := density_reweight V f hf
  have hc := objective_reweight V f hf
  change density (reweight V f hf) =
    Variation.weightedPairIntegral (adjacencyKernel V) (Variation.vertexWeight f) / 2 at hd
  change objective (reweight V f hf) =
    Variation.weightedPairIntegral (chargeKernel V) (Variation.vertexWeight f) / 2 at hc
  rw [weighted_adjacency_eq] at hd
  rw [weighted_charge_eq] at hc
  rw [hd, hc] at he
  have hden : density W = ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ / 2 := by
    rw [adjacency_constant_inner]
    ring
  have hcost : objective W = ⟪chargeOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ / 2 := by
    rw [charge_constant_inner]
    ring
  rw [hden, hcost, ← sub_div, abs_div] at he
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  linarith
end Erdos1017.CappedModel
end
end
-- WeightedGraphLimit
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators Topology
open Filter FractionalGraph
variable {r : ℕ}
theorem continuous_objective (y : Fin r → Fin r → ℝ) : Continuous (fun w => objective w y) := by
  unfold objective
  fun_prop
theorem continuous_density (G : SimpleGraph (Fin r)) : Continuous (density G) :=
  continuous_objective (adjacencyMatrix G)
def approximation (w : Fin r → ℝ) (q : ℕ) (i : Fin r) : ℕ := ⌊w i * (q : ℝ) ^ 2⌋₊
def approximationWeights (w : Fin r → ℝ) (q : ℕ) (i : Fin r) : ℝ :=
  (approximation w q i : ℝ) / ((∑ j, approximation w q j : ℕ) : ℝ)
theorem tendsto_approximation_total (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) :
    Tendsto (fun q : ℕ => ((∑ i, approximation w q i : ℕ) : ℝ) / (q : ℝ) ^ 2)
      atTop (𝓝 1) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => tendsto_floor_density (w i) (hw i))
  simpa only [← Finset.sum_div, ← Nat.cast_sum, hsum, approximation] using h
theorem approximation_total_eventually_pos (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) : ∀ᶠ q : ℕ in atTop, 0 < ∑ i, approximation w q i := by
  filter_upwards [(tendsto_approximation_total w hw hsum).eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q hq
  by_contra h
  have hz : (∑ i, approximation w q i) = 0 := by omega
  simp [hz] at hq
theorem tendsto_approximationWeights (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) : Tendsto (approximationWeights w) atTop (𝓝 w) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (tendsto_floor_density (w i) (hw i)).div
    (tendsto_approximation_total w hw hsum) (by norm_num : (1 : ℝ) ≠ 0)
  apply Tendsto.congr' (show _ =ᶠ[atTop] _ from ?_) (by simpa only [div_one] using h)
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hq))
  exact div_div_div_cancel_right₀ hq' _ _
theorem objective_le_densityLimit (G : SimpleGraph (Fin r)) (w : Fin r → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (y : Fin r → Fin r → ℝ) (hy : DualFeasible G y) :
    objective w y ≤ densityLimit (density G w) := by
  have hweights := tendsto_approximationWeights w hw hsum
  have hobj := (continuous_objective y).continuousAt.tendsto.comp hweights
  have hden := (continuous_density G).continuousAt.tendsto.comp hweights
  have hF := densityLimit_continuous.continuousAt.tendsto.comp hden
  apply le_of_tendsto_of_tendsto hobj hF
  filter_upwards [approximation_total_eventually_pos w hw hsum] with q hq
  exact realization_objective_le_densityLimit G (approximation w q) hq y hy
end Erdos1017.WeightedGraph
end
end
-- FiniteWeightedGraph
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def finiteObjective (w : ι → ℝ) (y : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, y i j * (w i * w j)) / 2
def finiteCharge (y : ι → ι → ℝ) (S : Finset ι) : ℝ := (∑ i ∈ S, ∑ j ∈ S, y i j) / 2
def finiteDensity (G : SimpleGraph ι) (w : ι → ℝ) : ℝ := by
  classical
  exact finiteObjective w (fun i j => if G.Adj i j then 1 else 0)
omit [DecidableEq ι] in
theorem objective_relabel (e : ι ≃ Fin (Fintype.card ι)) (w : ι → ℝ) (y : ι → ι → ℝ) :
    objective (fun i => w (e.symm i)) (fun i j => y (e.symm i) (e.symm j)) = finiteObjective w y := by
  unfold objective finiteObjective
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
theorem finite_objective_le_densityLimit (G : SimpleGraph ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (y : ι → ι → ℝ)
    (hsymm : ∀ i j, y i j = y j i) (hsupport : ∀ i j, ¬G.Adj i j → y i j = 0)
    (hcharge : ∀ S : Finset ι, G.IsClique (S : Set ι) → finiteCharge y S ≤ 1) :
    finiteObjective w y ≤ FractionalGraph.densityLimit (finiteDensity G w) := by
  classical
  let e := Fintype.equivFin ι
  let H := G.comap e.symm
  let z : Fin (Fintype.card ι) → Fin (Fintype.card ι) → ℝ := fun i j => y (e.symm i) (e.symm j)
  have hsum' : (∑ i : Fin (Fintype.card ι), w (e.symm i)) = 1 := by
    rw [← Equiv.sum_comp e]
    simpa only [Equiv.symm_apply_apply] using hsum
  have hz : DualFeasible H z := by
    refine ⟨fun i j => hsymm _ _, fun i j hij => hsupport _ _ hij, ?_⟩
    intro S hS
    have hclique : G.IsClique (S.image e.symm : Set ι) := by
      intro i hi j hj hij
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      exact hS hu hv (fun h => hij (congrArg e.symm h))
    have heq : charge z S = finiteCharge y (S.image e.symm) := by
      rw [charge_eq_sum]
      unfold finiteCharge
      rw [Finset.sum_image (fun _ _ _ _ h => e.symm.injective h)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.sum_image (fun _ _ _ _ h => e.symm.injective h)).symm
    rw [heq]
    exact hcharge _ hclique
  have h := objective_le_densityLimit H (fun i => w (e.symm i)) (fun i => hw _) hsum' z hz
  rw [objective_relabel e w y] at h
  have hden : density H (fun i => w (e.symm i)) = finiteDensity G w := by
    exact objective_relabel e w (fun i j => if G.Adj i j then 1 else 0)
  rwa [hden] at h
end Erdos1017.WeightedGraph
end
end
-- Repeat
section
noncomputable section
namespace Erdos1017.Repeat
def pairs (r : ℕ) : ℝ := (r : ℝ) * ((r : ℝ) - 1) / 2
theorem pairs_nonneg (r : ℕ) : 0 ≤ pairs r := by
  rcases r with _ | r
  · norm_num [pairs]
  · simp only [pairs, Nat.cast_succ, add_sub_cancel_right]
    positivity
theorem rootlessCharge_nonpos (c c₁ c₂ p D : ℝ)
    (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hp : 0 ≤ p) (hD : 0 ≤ D) (r b n : ℕ) :
    -(r : ℝ) * (b : ℝ) * c
      - (n : ℝ) * ((r : ℝ) * c₁ + (b : ℝ) * c₂)
      - p * pairs n - D * pairs r ≤ 0 := by
  have hn := pairs_nonneg n
  have hr := pairs_nonneg r
  have h : 0 ≤ (r : ℝ) * (b : ℝ) * c
      + (n : ℝ) * ((r : ℝ) * c₁ + (b : ℝ) * c₂)
      + p * pairs n + D * pairs r := by positivity
  linarith
theorem discrete_quadratic_bound (j w : ℕ) :
    (w : ℝ) * (2 * (j : ℝ) + 1 - (w : ℝ)) ≤ (j : ℝ) * ((j : ℝ) + 1) := by
  rcases le_or_gt w j with h | h
  · have h' : (w : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
    have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h')
      (show (w : ℝ) - (j : ℝ) - 1 ≤ 0 by linarith)
    nlinarith
  · have h' : (j : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have := mul_nonneg (show 0 ≤ (w : ℝ) - (j : ℝ) by linarith)
      (show 0 ≤ (w : ℝ) - (j : ℝ) - 1 by linarith)
    nlinarith
def denominator (j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) + 1)
def star (j d : ℕ) : ℝ :=
  (d : ℝ) * (2 * (j : ℝ) + 1 - (d : ℝ)) / denominator j
def crossPenalty (j d e : ℕ) : ℝ := 2 * (d : ℝ) * (e : ℝ) / denominator j
def selfPenalty (j d : ℕ) : ℝ := 2 * (d : ℝ) ^ 2 / denominator j
def rootedCharge (j d e r s n : ℕ) : ℝ :=
  (r : ℝ) * star j d + (s : ℝ) * star j e
    - (r : ℝ) * (s : ℝ) * crossPenalty j d e
    + (n : ℝ) * (2 * (j : ℝ) / denominator j
      - (r : ℝ) * (2 * (d : ℝ) / denominator j)
      - (s : ℝ) * (2 * (e : ℝ) / denominator j))
    - (2 / denominator j) * pairs n
    - selfPenalty j d * pairs r - selfPenalty j e * pairs s
theorem rootedCharge_identity (j d e r s n : ℕ) :
    rootedCharge j d e r s n =
      ((r * d + s * e + n : ℕ) : ℝ) *
        (2 * (j : ℝ) + 1 - ((r * d + s * e + n : ℕ) : ℝ)) / denominator j := by
  simp only [rootedCharge, star, crossPenalty, selfPenalty, pairs,
    Nat.cast_add, Nat.cast_mul]
  ring
theorem rootedCharge_le_one (j d e r s n : ℕ) (hj : 0 < j) :
    rootedCharge j d e r s n ≤ 1 := by
  have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hJ : 0 < denominator j := by unfold denominator; positivity
  rw [rootedCharge_identity, div_le_one hJ]
  exact discrete_quadratic_bound j (r * d + s * e + n)
theorem selfPenalty_nonneg (j d : ℕ) : 0 ≤ selfPenalty j d := by
  unfold selfPenalty denominator
  positivity
theorem selfPenalty_le_crossPenalty (j d e : ℕ) (hde : d ≤ e) :
    selfPenalty j d ≤ crossPenalty j d e := by
  have hde' : (d : ℝ) ≤ (e : ℝ) := by exact_mod_cast hde
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  apply div_le_div_of_nonneg_right _ (by unfold denominator; positivity)
  nlinarith
theorem four_double_tight_repeat (j d e : ℕ) (hj : 0 < j) (hde : d ≤ e) :
    ∃ D : ℝ, 0 ≤ D ∧ D ≤ crossPenalty j d e ∧
      ∀ (r b n : ℕ), b ≤ 1 →
        (r : ℝ) * star j d + (b : ℝ) * star j e
          - (r : ℝ) * (b : ℝ) * crossPenalty j d e
          + (n : ℝ) * (2 * (j : ℝ) / denominator j
            - (r : ℝ) * (2 * (d : ℝ) / denominator j)
            - (b : ℝ) * (2 * (e : ℝ) / denominator j))
          - (2 / denominator j) * pairs n - D * pairs r ≤ 1 := by
  refine ⟨selfPenalty j d, selfPenalty_nonneg j d,
    selfPenalty_le_crossPenalty j d e hde, ?_⟩
  intro r b n hb
  have hb' : pairs b = 0 := by
    interval_cases b <;> norm_num [pairs]
  have h := rootedCharge_le_one j d e r b n hj
  simpa only [rootedCharge, hb', mul_zero, sub_zero] using h
theorem repeated_star_bound (t c : ℝ) (ht : (2 : ℝ) / 3 ≤ t)
    (hc : 2 * t - 1 ≤ c) (r : ℕ) (hr : 2 ≤ r) :
    (r : ℝ) * t - c * pairs r ≤ 1 := by
  by_cases hr₂ : r = 2
  · subst r
    norm_num [pairs]
    linarith
  · have hr₃ : 3 ≤ r := by omega
    have hr₃' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₃
    have hrt := mul_le_mul_of_nonneg_left ht
      (show (0 : ℝ) ≤ (r : ℝ) by positivity)
    have hfactor : 0 ≤ (r : ℝ) * t - ((r : ℝ) + 1) / 2 := by linarith
    have hprod := mul_nonneg (show 0 ≤ (r : ℝ) - 2 by linarith) hfactor
    have hpen := mul_nonneg (sub_nonneg.mpr hc) (pairs_nonneg r)
    unfold pairs at hpen ⊢
    nlinarith
theorem repeated_boolean_bound (t₁ t₂ c : ℝ) (ht₂ : t₂ ≤ 1)
    (hc : c = t₁ + t₂ - 1) (hpay : 1 - t₂ ≤ c)
    (r : ℕ) (hr : 2 ≤ r) :
    (r : ℝ) * t₁ + t₂ - (r : ℝ) * c - c * pairs r ≤ 1 := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc₀ : 0 ≤ c := by linarith
  have hmul := mul_nonneg hc₀ (show 0 ≤ (r : ℝ) - 2 by linarith)
  have hfactor : (1 - t₂) - c * (r : ℝ) / 2 ≤ 0 := by nlinarith
  have hprod := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (r : ℝ) - 1 by linarith) hfactor
  unfold pairs
  nlinarith
def oneSidedCharge (t₁ t₂ v c c₁ c₂ p D : ℝ) (r b n : ℕ) : ℝ :=
  (r : ℝ) * t₁ + (b : ℝ) * t₂ - (r : ℝ) * (b : ℝ) * c
    + (n : ℝ) * (v - (r : ℝ) * c₁ - (b : ℝ) * c₂)
    - p * pairs n - D * pairs r
theorem low_slope_repeat (t₁ t₂ v c c₁ c₂ p : ℝ)
    (ht₁ : (2 : ℝ) / 3 ≤ t₁) (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1)
    (hc : c = t₁ + t₂ - 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hp : 0 ≤ p) (hv : v ≤ 2 * c₁)
    (hold : ∀ (a b n : ℕ), a ≤ 1 → b ≤ 1 →
      oneSidedCharge t₁ t₂ v c c₁ c₂ p 0 a b n ≤ 1) :
    ∀ (r b n : ℕ), b ≤ 1 →
      oneSidedCharge t₁ t₂ v c c₁ c₂ p c r b n ≤ 1 := by
  intro r b n hb
  by_cases hr : r ≤ 1
  · have hr' : pairs r = 0 := by interval_cases r <;> norm_num [pairs]
    simpa only [oneSidedCharge, hr', mul_zero] using hold r b n hr hb
  · have hr₂ : 2 ≤ r := by omega
    have hr₂' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₂
    have hrc := mul_nonneg hc₁ (show 0 ≤ (r : ℝ) - 2 by linarith)
    have hbc : 0 ≤ (b : ℝ) * c₂ := by positivity
    have hs : v - (r : ℝ) * c₁ - (b : ℝ) * c₂ ≤ 0 := by nlinarith
    have hdust := mul_nonpos_of_nonneg_of_nonpos
      (show (0 : ℝ) ≤ (n : ℝ) by positivity) hs
    have hpairs := mul_nonneg hp (pairs_nonneg n)
    have hbase : (r : ℝ) * t₁ + (b : ℝ) * t₂
        - (r : ℝ) * (b : ℝ) * c - c * pairs r ≤ 1 := by
      interval_cases b
      · simpa using repeated_star_bound t₁ c ht₁ (by linarith) r hr₂
      · simpa using repeated_boolean_bound t₁ t₂ c ht₂ hc (by linarith) r hr₂
    unfold oneSidedCharge
    linarith
theorem paid_self_repeat (t₁ t₂ v c c₁ c₂ p D : ℝ)
    (ht₂ : t₂ ≤ 1) (hc : c = t₁ + t₂ - 1) (hpay : 1 - t₂ ≤ c)
    (hc₁ : 0 ≤ c₁) (hp : 0 ≤ p) (hv : v - 2 * c₁ - c₂ ≤ 0)
    (hD : D ≤ c)
    (hone : ∀ (r n : ℕ), oneSidedCharge t₁ t₂ v c c₁ c₂ p D r 0 n ≤ 1)
    (hold : ∀ (a b n : ℕ), a ≤ 1 → b ≤ 1 →
      oneSidedCharge t₁ t₂ v c c₁ c₂ p 0 a b n ≤ 1) :
    ∀ (r b n : ℕ), b ≤ 1 →
      oneSidedCharge t₁ t₂ v c c₁ c₂ p c r b n ≤ 1 := by
  intro r b n hb
  interval_cases b
  · have h := hone r n
    have hpen := mul_nonneg (sub_nonneg.mpr hD) (pairs_nonneg r)
    unfold oneSidedCharge at h ⊢
    nlinarith
  · by_cases hr : r ≤ 1
    · have hr' : pairs r = 0 := by interval_cases r <;> norm_num [pairs]
      simpa only [oneSidedCharge, hr', mul_zero] using hold r 1 n hr (by omega)
    · have hr₂ : 2 ≤ r := by omega
      have hr₂' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₂
      have hrc := mul_nonneg hc₁ (show 0 ≤ (r : ℝ) - 2 by linarith)
      have hs : v - (r : ℝ) * c₁ - c₂ ≤ 0 := by nlinarith
      have hdust := mul_nonpos_of_nonneg_of_nonpos
        (show (0 : ℝ) ≤ (n : ℝ) by positivity) hs
      have hpairs := mul_nonneg hp (pairs_nonneg n)
      have hbase := repeated_boolean_bound t₁ t₂ c ht₂ hc hpay r hr₂
      simp only [oneSidedCharge, Nat.cast_one, one_mul, mul_one]
      linarith
theorem one_type_repeat (j d : ℕ) (hj : 0 < j) (t₂ c c₂ : ℝ) (r n : ℕ) :
    oneSidedCharge (star j d) t₂ (2 * (j : ℝ) / denominator j) c
      (2 * (d : ℝ) / denominator j) c₂ (2 / denominator j)
      (selfPenalty j d) r 0 n ≤ 1 := by
  have h := rootedCharge_le_one j d 0 r 0 n hj
  simpa [oneSidedCharge, rootedCharge, pairs] using h
end Erdos1017.Repeat
end
end
-- WeightedGraphSplitDual
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def oneHeadMatrix (A B : ℝ) : Option ι → Option ι → ℝ
  | none, none => 0
  | none, some _ => A
  | some _, none => A
  | some i, some j => if i = j then 0 else B
theorem offDiagonal_sum (w : ι → ℝ) :
    (∑ i, ∑ j, if i = j then 0 else w i * w j) = (∑ i, w i) ^ 2 - ∑ i, w i ^ 2 := by
  have hterm (i j : ι) : (if i = j then 0 else w i * w j) =
      w i * w j - if i = j then w i ^ 2 else 0 := by
    split_ifs with hij
    · subst j; ring
    · simp
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul_sum]
  ring
theorem oneHead_objective (A B : ℝ) (w : Option ι → ℝ) :
    finiteObjective w (oneHeadMatrix A B) =
      A * w none * (∑ i, w (some i)) +
        B * ((∑ i, w (some i)) ^ 2 - ∑ i, w (some i) ^ 2) / 2 := by
  unfold finiteObjective
  simp only [Fintype.sum_option, oneHeadMatrix, zero_mul, zero_add,
    Finset.sum_add_distrib]
  have htail : (∑ i : ι, ∑ j : ι, (if i = j then (0 : ℝ) else B) *
      (w (some i) * w (some j))) =
      B * ((∑ i, w (some i)) ^ 2 - ∑ i, w (some i) ^ 2) := by
    rw [← offDiagonal_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [htail]
  simp_rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  ring
theorem finiteCharge_eq_objective (y : ι → ι → ℝ) (S : Finset ι) :
    finiteCharge y S = finiteObjective (fun i => if i ∈ S then 1 else 0) y := by
  unfold finiteCharge finiteObjective
  have hterm (i j : ι) : y i j * ((if i ∈ S then (1 : ℝ) else 0) *
      (if j ∈ S then (1 : ℝ) else 0)) =
      if i ∈ S then (if j ∈ S then y i j else 0) else 0 := by
    split_ifs <;> ring
  simp only [hterm, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
theorem oneHead_charge (A B : ℝ) (S : Finset (Option ι)) :
    finiteCharge (oneHeadMatrix A B) S =
      A * (if none ∈ S then 1 else 0) *
          ((Finset.univ.filter fun i : ι => some i ∈ S).card : ℝ) +
        B * (((Finset.univ.filter fun i : ι => some i ∈ S).card : ℝ) ^ 2 -
          ((Finset.univ.filter fun i : ι => some i ∈ S).card : ℝ)) / 2 := by
  rw [finiteCharge_eq_objective, oneHead_objective]
  simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_boole]
omit [Fintype ι] in
theorem oneHeadMatrix_symm (A B : ℝ) (i j : Option ι) :
    oneHeadMatrix A B i j = oneHeadMatrix A B j i := by
  cases i <;> cases j <;> simp [oneHeadMatrix, eq_comm]
omit [Fintype ι] in
@[simp] theorem oneHeadMatrix_diag (A B : ℝ) (i : Option ι) : oneHeadMatrix A B i i = 0 := by
  cases i <;> simp [oneHeadMatrix]
theorem split_charge_le_one (j : ℕ) (hj : 0 < j) (S : Finset (Option ι)) :
    finiteCharge (oneHeadMatrix (2 / ((j : ℝ) + 1)) (-2 / ((j : ℝ) * ((j : ℝ) + 1)))) S ≤ 1 := by
  rw [oneHead_charge]
  let k := (Finset.univ.filter fun i : ι => some i ∈ S).card
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hden : 0 < (j : ℝ) * ((j : ℝ) + 1) := by positivity
  by_cases hhead : none ∈ S
  · simp only [ite_eq_left hhead, mul_one]
    have h := Repeat.discrete_quadratic_bound j k
    have heq : 2 / ((j : ℝ) + 1) * (k : ℝ) +
        -2 / ((j : ℝ) * ((j : ℝ) + 1)) * ((k : ℝ) ^ 2 - (k : ℝ)) / 2 =
        ((k : ℝ) * (2 * (j : ℝ) + 1 - (k : ℝ))) / ((j : ℝ) * ((j : ℝ) + 1)) := by
      field_simp
      ring
    change 2 / ((j : ℝ) + 1) * (k : ℝ) +
      -2 / ((j : ℝ) * ((j : ℝ) + 1)) * ((k : ℝ) ^ 2 - (k : ℝ)) / 2 ≤ 1
    rw [heq, div_le_one hden]
    exact h
  · simp only [ite_eq_right hhead, mul_zero, zero_mul, zero_add]
    have hk := Repeat.pairs_nonneg k
    have hpair : 0 ≤ (k : ℝ) ^ 2 - (k : ℝ) := by
      unfold Repeat.pairs at hk
      nlinarith
    have hneg : -2 / ((j : ℝ) * ((j : ℝ) + 1)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
    have h := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hpair)
      (by norm_num : (0 : ℝ) ≤ 2)
    exact h.trans (by norm_num)
theorem split_finite_lower (j : ℕ) (hj : 0 < j) (w : Option ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    2 / ((j : ℝ) + 1) * w none * (∑ i, w (some i)) +
      (-2 / ((j : ℝ) * ((j : ℝ) + 1))) *
        ((∑ i, w (some i)) ^ 2 - ∑ i, w (some i) ^ 2) / 2 ≤
      FractionalGraph.densityLimit (finiteDensity (⊤ : SimpleGraph (Option ι)) w) := by
  have h := finite_objective_le_densityLimit (⊤ : SimpleGraph (Option ι)) w hw hsum
    (oneHeadMatrix (2 / ((j : ℝ) + 1)) (-2 / ((j : ℝ) * ((j : ℝ) + 1))))
    (oneHeadMatrix_symm _ _) (fun i j hij => by
      have heq : i = j := by simpa only [SimpleGraph.top_adj, not_not] using hij
      subst j
      exact oneHeadMatrix_diag _ _ _)
    (fun S _ => split_charge_le_one j hj S)
  rwa [oneHead_objective] at h
end Erdos1017.WeightedGraph
end
end
-- WeightedGraphSplitLower
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators Topology
open Filter FractionalGraph
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem finiteDensity_top (w : ι → ℝ) :
    finiteDensity (⊤ : SimpleGraph ι) w = ((∑ i, w i) ^ 2 - ∑ i, w i ^ 2) / 2 := by
  classical
  unfold finiteDensity finiteObjective
  simp only [SimpleGraph.top_adj, ite_not, ite_mul, zero_mul, one_mul]
  rw [offDiagonal_sum]
def equalTailWeights (a u : ℝ) (N : ℕ) : Option (Fin (N + 1)) → ℝ
  | none => a
  | some _ => u / ((N + 1 : ℕ) : ℝ)
theorem equalTailWeights_tail_sum (a u : ℝ) (N : ℕ) :
    (∑ i, equalTailWeights a u N (some i)) = u := by
  simp only [equalTailWeights, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
theorem equalTailWeights_tail_square_sum (a u : ℝ) (N : ℕ) :
    (∑ i, equalTailWeights a u N (some i) ^ 2) = u ^ 2 / ((N + 1 : ℕ) : ℝ) := by
  simp only [equalTailWeights, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
theorem split_equal_tail_lower (j : ℕ) (hj : 0 < j) (a u : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hsum : a + u = 1) (N : ℕ) :
    2 / ((j : ℝ) + 1) * a * u + (-2 / ((j : ℝ) * ((j : ℝ) + 1))) *
      (u ^ 2 - u ^ 2 / ((N + 1 : ℕ) : ℝ)) / 2 ≤
      densityLimit ((1 - a ^ 2 - u ^ 2 / ((N + 1 : ℕ) : ℝ)) / 2) := by
  have hw (i : Option (Fin (N + 1))) : 0 ≤ equalTailWeights a u N i := by
    cases i
    · exact ha
    · exact div_nonneg hu (Nat.cast_nonneg _)
  have htotal : (∑ i, equalTailWeights a u N i) = 1 := by
    rw [Fintype.sum_option, equalTailWeights_tail_sum]
    exact hsum
  have h := split_finite_lower j hj (equalTailWeights a u N) hw htotal
  rw [equalTailWeights_tail_sum, equalTailWeights_tail_square_sum, finiteDensity_top,
    htotal, Fintype.sum_option, equalTailWeights_tail_square_sum] at h
  simpa only [equalTailWeights, one_pow, sub_add_eq_sub_sub] using h
theorem split_limit_lower (j : ℕ) (hj : 0 < j) (a u : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hsum : a + u = 1) :
    2 / ((j : ℝ) + 1) * a * u + (-2 / ((j : ℝ) * ((j : ℝ) + 1))) * u ^ 2 / 2 ≤
      densityLimit ((1 - a ^ 2) / 2) := by
  have hvanish : Tendsto (fun N : ℕ => u ^ 2 / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (u ^ 2)
  have hconst : Tendsto (fun _ : ℕ => u ^ 2) atTop (𝓝 (u ^ 2)) := tendsto_const_nhds
  have hleft := (((hconst.sub hvanish).const_mul (-2 / ((j : ℝ) * ((j : ℝ) + 1)))).div_const 2).const_add
    (2 / ((j : ℝ) + 1) * a * u)
  have hc : Tendsto (fun _ : ℕ => 1 - a ^ 2) atTop (𝓝 (1 - a ^ 2)) := tendsto_const_nhds
  have hright := densityLimit_continuous.continuousAt.tendsto.comp ((hc.sub hvanish).div_const 2)
  simpa only [sub_zero] using le_of_tendsto_of_tendsto' hleft hright
    (fun N => split_equal_tail_lower j hj a u ha hu hsum N)
theorem splitValue_le_densityLimit (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    Benchmark.splitValue a ≤ densityLimit ((1 - a ^ 2) / 2) := by
  have hj : 0 < Benchmark.splitIndex a := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have h := split_limit_lower (Benchmark.splitIndex a) hj a (1 - a) ha.le
    (sub_nonneg.mpr ha₁) (by ring)
  have hj' : (0 : ℝ) < Benchmark.splitIndex a := by exact_mod_cast hj
  have heq : Benchmark.splitValue a =
      2 / ((Benchmark.splitIndex a : ℝ) + 1) * a * (1 - a) +
        (-2 / ((Benchmark.splitIndex a : ℝ) * ((Benchmark.splitIndex a : ℝ) + 1))) *
          (1 - a) ^ 2 / 2 := by
    simp only [Benchmark.splitValue, ite_eq_right ha.ne']
    field_simp
    ring
  rwa [heq]
theorem split_curve_le_densityLimit (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Benchmark.splitValue (Real.sqrt (2 * ε)) ≤ densityLimit (1 / 2 - ε) := by
  by_cases hz : ε = 0
  · subst ε
    simpa [Benchmark.splitValue] using densityLimit_nonneg (1 / 2)
  · have hpos : 0 < ε := lt_of_le_of_ne hε.1 (Ne.symm hz)
    have ha : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.mpr (by positivity)
    have hsquare := Real.sq_sqrt (show 0 ≤ 2 * ε by positivity)
    have ha₁ : Real.sqrt (2 * ε) ≤ 1 := by nlinarith [hε.2]
    have h := splitValue_le_densityLimit (Real.sqrt (2 * ε)) ha ha₁
    have heq : (1 - Real.sqrt (2 * ε) ^ 2) / 2 = 1 / 2 - ε := by rw [hsquare]; ring
    rwa [heq] at h
end Erdos1017.WeightedGraph
end
end
-- WeightedGraphTwoHeadDual
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def adjoinHeadMatrix (v : ι → ℝ) (y : ι → ι → ℝ) : Option ι → Option ι → ℝ
  | none, none => 0
  | none, some i => v i
  | some i, none => v i
  | some i, some j => y i j
omit [DecidableEq ι] in
theorem adjoinHead_objective (v : ι → ℝ) (y : ι → ι → ℝ) (w : Option ι → ℝ) :
    finiteObjective w (adjoinHeadMatrix v y) =
      w none * (∑ i, v i * w (some i)) + finiteObjective (fun i => w (some i)) y := by
  unfold finiteObjective
  simp only [Fintype.sum_option, adjoinHeadMatrix, zero_mul, zero_add, Finset.sum_add_distrib]
  have h₁ : (∑ i, v i * (w (some i) * w none)) = w none * ∑ i, v i * w (some i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h₂ : (∑ i, v i * (w none * w (some i))) = w none * ∑ i, v i * w (some i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h₁, h₂]
  ring
def twoHeadMatrix (E A B C : ℝ) : Option (Option ι) → Option (Option ι) → ℝ :=
  adjoinHeadMatrix (fun i => match i with | none => E | some _ => A) (oneHeadMatrix B C)
theorem twoHead_objective (E A B C : ℝ) (w : Option (Option ι) → ℝ) :
    finiteObjective w (twoHeadMatrix E A B C) =
      E * w none * w (some none) +
        (A * w none + B * w (some none)) * (∑ i, w (some (some i))) +
        C * ((∑ i, w (some (some i))) ^ 2 - ∑ i, w (some (some i)) ^ 2) / 2 := by
  rw [twoHeadMatrix, adjoinHead_objective, oneHead_objective]
  simp only [Fintype.sum_option, ← Finset.mul_sum]
  ring
theorem twoHead_charge (E A B C : ℝ) (S : Finset (Option (Option ι))) :
    finiteCharge (twoHeadMatrix E A B C) S =
      E * (if none ∈ S then 1 else 0) * (if some none ∈ S then 1 else 0) +
        (A * (if none ∈ S then 1 else 0) + B * (if some none ∈ S then 1 else 0)) *
          ((Finset.univ.filter fun i : ι => some (some i) ∈ S).card : ℝ) +
        C * (((Finset.univ.filter fun i : ι => some (some i) ∈ S).card : ℝ) ^ 2 -
          ((Finset.univ.filter fun i : ι => some (some i) ∈ S).card : ℝ)) / 2 := by
  rw [finiteCharge_eq_objective, twoHead_objective]
  simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_boole]
omit [Fintype ι] in
theorem twoHeadMatrix_symm (E A B C : ℝ) (i j : Option (Option ι)) :
    twoHeadMatrix E A B C i j = twoHeadMatrix E A B C j i := by
  cases i <;> cases j <;> simp [twoHeadMatrix, adjoinHeadMatrix, oneHeadMatrix_symm]
omit [Fintype ι] in
@[simp] theorem twoHeadMatrix_diag (E A B C : ℝ) (i : Option (Option ι)) :
    twoHeadMatrix E A B C i i = 0 := by
  cases i <;> simp [twoHeadMatrix, adjoinHeadMatrix]
theorem complete_twoHead_charge_le_one (S : Finset (Option (Option ι))) :
    finiteCharge (twoHeadMatrix 1 (2 / 3) (-2 / 3) (-1 / 3)) S ≤ 1 := by
  rw [twoHead_charge]
  let k := (Finset.univ.filter fun i : ι => some (some i) ∈ S).card
  have hpair := Repeat.pairs_nonneg k
  have hquad := Repeat.discrete_quadratic_bound 2 k
  norm_num at hquad
  unfold Repeat.pairs at hpair
  simp only [one_mul]
  change (if none ∈ S then (1 : ℝ) else 0) * (if some none ∈ S then 1 else 0) +
    (2 / 3 * (if none ∈ S then 1 else 0) + (-2 / 3) * (if some none ∈ S then 1 else 0)) *
      (k : ℝ) + (-1 / 3) * ((k : ℝ) ^ 2 - (k : ℝ)) / 2 ≤ 1
  split_ifs <;> nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
end Erdos1017.WeightedGraph
end
end
-- WeightedGraphLeafDual
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def leafGraph : SimpleGraph (Option (Option ι)) where
  Adj i j := i ≠ j ∧ (i = none → j = some none) ∧ (j = none → i = some none)
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩
omit [Fintype ι] in
theorem leafMatrix_supported (A B : ℝ) (i j : Option (Option ι))
    (hij : ¬(leafGraph : SimpleGraph (Option (Option ι))).Adj i j) :
    twoHeadMatrix 1 0 A B i j = 0 := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => cases j <;> simp_all [leafGraph, twoHeadMatrix, adjoinHeadMatrix]
  | some i =>
    cases j with
    | none => cases i <;> simp_all [leafGraph, twoHeadMatrix, adjoinHeadMatrix]
    | some j =>
      have heq : i = j := by simpa [leafGraph] using hij
      subst j
      exact twoHeadMatrix_diag _ _ _ _ _
theorem leaf_charge_le_one (j : ℕ) (hj : 0 < j) (S : Finset (Option (Option ι)))
    (hS : (leafGraph : SimpleGraph (Option (Option ι))).IsClique (S : Set _)) :
    finiteCharge (twoHeadMatrix 1 0 (2 / ((j : ℝ) + 1))
      (-2 / ((j : ℝ) * ((j : ℝ) + 1)))) S ≤ 1 := by
  by_cases hhead : none ∈ S
  · have htail (i : ι) : some (some i) ∉ S := by
      intro hi
      have h := hS hhead hi (by simp)
      have heq := h.2.1 rfl
      simp at heq
    rw [twoHead_charge]
    simp only [ite_eq_left hhead, htail, Finset.filter_false, Finset.card_empty,
      Nat.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_self, zero_div, add_zero, one_mul]
    split_ifs <;> norm_num
  · have h := split_charge_le_one j hj
      (Finset.univ.filter fun i : Option ι => some i ∈ S)
    rw [oneHead_charge] at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [twoHead_charge]
    simpa only [ite_eq_right hhead, mul_zero, zero_mul, zero_add] using h
theorem leaf_finite_lower (j : ℕ) (hj : 0 < j) (w : Option (Option ι) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    finiteObjective w (twoHeadMatrix 1 0 (2 / ((j : ℝ) + 1))
      (-2 / ((j : ℝ) * ((j : ℝ) + 1)))) ≤
      FractionalGraph.densityLimit (finiteDensity (leafGraph : SimpleGraph (Option (Option ι))) w) :=
  finite_objective_le_densityLimit leafGraph w hw hsum _ (twoHeadMatrix_symm _ _ _ _)
    (leafMatrix_supported _ _) (leaf_charge_le_one j hj)
end Erdos1017.WeightedGraph
end
end
-- WeightedGraphTwoHeadLower
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators Topology
open Filter FractionalGraph
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def twoHeadWeights (a b u : ℝ) (N : ℕ) : Option (Option (Fin (N + 1))) → ℝ
  | none => a
  | some i => equalTailWeights b u N i
theorem twoHeadWeights_tail_sum (a b u : ℝ) (N : ℕ) :
    (∑ i, twoHeadWeights a b u N (some (some i))) = u := equalTailWeights_tail_sum b u N
theorem twoHeadWeights_tail_square_sum (a b u : ℝ) (N : ℕ) :
    (∑ i, twoHeadWeights a b u N (some (some i)) ^ 2) = u ^ 2 / ((N + 1 : ℕ) : ℝ) :=
  equalTailWeights_tail_square_sum b u N
theorem twoHeadWeights_nonneg (a b u : ℝ) (N : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (i : Option (Option (Fin (N + 1)))) : 0 ≤ twoHeadWeights a b u N i := by
  cases i with
  | none => exact ha
  | some i => cases i with
    | none => exact hb
    | some i => exact div_nonneg hu (Nat.cast_nonneg _)
theorem twoHeadWeights_sum (a b u : ℝ) (N : ℕ) (hsum : a + b + u = 1) :
    (∑ i, twoHeadWeights a b u N i) = 1 := by
  rw [Fintype.sum_option, Fintype.sum_option, twoHeadWeights_tail_sum]
  change a + (b + u) = 1
  linarith
theorem leaf_density (w : Option (Option ι) → ℝ) :
    finiteDensity (leafGraph : SimpleGraph (Option (Option ι))) w =
      w none * w (some none) + w (some none) * (∑ i, w (some (some i))) +
        ((∑ i, w (some (some i))) ^ 2 - ∑ i, w (some (some i)) ^ 2) / 2 := by
  classical
  have hmat (i j : Option (Option ι)) :
      (if (leafGraph : SimpleGraph (Option (Option ι))).Adj i j then (1 : ℝ) else 0) =
        twoHeadMatrix 1 0 1 1 i j := by
    cases i with
    | none =>
      cases j with
      | none => simp [leafGraph, twoHeadMatrix, adjoinHeadMatrix]
      | some j => cases j <;> simp [leafGraph, twoHeadMatrix, adjoinHeadMatrix]
    | some i =>
      cases j with
      | none => cases i <;> simp [leafGraph, twoHeadMatrix, adjoinHeadMatrix]
      | some j =>
        simp only [leafGraph, Option.some.injEq, reduceCtorEq, false_implies, and_true,
          twoHeadMatrix, adjoinHeadMatrix]
        cases i <;> cases j <;> simp [oneHeadMatrix, ite_not]
  unfold finiteDensity
  simp_rw [hmat]
  rw [twoHead_objective]
  ring
theorem complete_twoHead_finite_lower (w : Option (Option ι) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    finiteObjective w (twoHeadMatrix 1 (2 / 3) (-2 / 3) (-1 / 3)) ≤
      densityLimit (finiteDensity (⊤ : SimpleGraph (Option (Option ι))) w) :=
  finite_objective_le_densityLimit ⊤ w hw hsum _ (twoHeadMatrix_symm _ _ _ _)
    (fun i j hij => by
      have heq : i = j := by simpa only [SimpleGraph.top_adj, not_not] using hij
      subst j
      exact twoHeadMatrix_diag _ _ _ _ _) (fun S _ => complete_twoHead_charge_le_one S)
private theorem tail_limit (L d B u : ℝ)
    (h : ∀ N : ℕ, L - B * (u ^ 2 / ((N + 1 : ℕ) : ℝ)) ≤
      densityLimit (d - (u ^ 2 / ((N + 1 : ℕ) : ℝ)) / 2)) : L ≤ densityLimit d := by
  have hvanish : Tendsto (fun N : ℕ => u ^ 2 / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (u ^ 2)
  have hL : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
  have hd : Tendsto (fun _ : ℕ => d) atTop (𝓝 d) := tendsto_const_nhds
  have hleft := hL.sub (hvanish.const_mul B)
  have hright := densityLimit_continuous.continuousAt.tendsto.comp (hd.sub (hvanish.div_const 2))
  simpa only [mul_zero, zero_div, sub_zero] using le_of_tendsto_of_tendsto' hleft hright h
theorem complete_twoHead_limit_lower (a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hsum : a + b + u = 1) :
    a * b + (2 / 3) * (a - b) * u - u ^ 2 / 6 ≤ densityLimit ((1 - a ^ 2 - b ^ 2) / 2) := by
  apply tail_limit _ _ (-1 / 6) u
  intro N
  have h := complete_twoHead_finite_lower (twoHeadWeights a b u N)
    (twoHeadWeights_nonneg a b u N ha hb hu) (twoHeadWeights_sum a b u N hsum)
  rw [twoHead_objective, twoHeadWeights_tail_sum, twoHeadWeights_tail_square_sum,
    finiteDensity_top, twoHeadWeights_sum a b u N hsum, Fintype.sum_option,
    Fintype.sum_option, twoHeadWeights_tail_square_sum] at h
  simp only [twoHeadWeights, equalTailWeights, one_pow, one_mul] at h
  convert h using 1 <;> congr 1 <;> ring
theorem leaf_limit_lower (j : ℕ) (hj : 0 < j) (a b u : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hsum : a + b + u = 1) :
    a * b + 2 / ((j : ℝ) + 1) * b * u - u ^ 2 / ((j : ℝ) * ((j : ℝ) + 1)) ≤
      densityLimit (a * b + b * u + u ^ 2 / 2) := by
  apply tail_limit _ _ (-1 / ((j : ℝ) * ((j : ℝ) + 1))) u
  intro N
  have h := leaf_finite_lower j hj (twoHeadWeights a b u N)
    (twoHeadWeights_nonneg a b u N ha hb hu) (twoHeadWeights_sum a b u N hsum)
  rw [twoHead_objective, leaf_density, twoHeadWeights_tail_sum, twoHeadWeights_tail_square_sum] at h
  simp only [twoHeadWeights, equalTailWeights, one_mul, zero_mul, zero_add] at h
  convert h using 1 <;> congr 1 <;> ring
end Erdos1017.WeightedGraph
end
end
-- WeightedGraphBenchmarkLower
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators
open FractionalGraph Benchmark
theorem mixed_parameter_lower (s : ℝ) (hs : s ∈ Set.Icc sigmaD sigmaZero) :
    mixedValue s ≤ densityLimit (1 / 2 - mixedDensity s) := by
  have hs₁ : 1 ≤ s := sigmaD_spec.1.1.trans hs.1
  have hQ := mixedDenominator_pos (show 0 ≤ s by linarith)
  let a := (-3 * s ^ 2 + 3 * s + 1) / mixedDenominator s
  let b := (4 * s + 1) / mixedDenominator s
  let u := s * (4 * s + 1) / mixedDenominator s
  have hroot : 3 * sigmaZero ^ 2 - 3 * sigmaZero - 1 = 0 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
    unfold sigmaZero
    nlinarith
  have ha : 0 ≤ a := by
    apply div_nonneg _ hQ.le
    have hsigma : 1 ≤ sigmaZero := hs₁.trans hs.2
    have hprod := mul_nonneg (sub_nonneg.mpr hs.2)
      (show 0 ≤ 3 * (sigmaZero + s) - 3 by linarith)
    nlinarith [hprod]
  have hb : 0 ≤ b := div_nonneg (by linarith) hQ.le
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) (by linarith)) hQ.le
  have hsum : a + b + u = 1 := by
    dsimp [a, b, u]
    field_simp
    simp [mixedDenominator]
    ring
  have h := leaf_limit_lower 2 (by decide) a b u ha hb hu hsum
  have hvalue : a * b + 2 / ((2 : ℕ) + 1 : ℝ) * b * u -
      u ^ 2 / ((2 : ℝ) * (2 + 1)) = mixedValue s := by
    dsimp [a, b, u]
    unfold mixedValue
    field_simp
    ring
  have hdensity : a * b + b * u + u ^ 2 / 2 = 1 / 2 - mixedDensity s := by
    dsimp [a, b, u]
    unfold mixedDensity
    field_simp
    simp only [mixedDenominator]
    ring
  norm_num only [Nat.cast_ofNat] at h hvalue
  rw [hvalue, hdensity] at h
  exact h
theorem twoHead_parameter_lower (z : ℝ) (hz : z ∈ Set.Icc (2 / 3 : ℝ) zC) :
    twoHeadValue z ≤ densityLimit (1 / 2 - twoHeadDensity z) := by
  have hz₀ : 0 ≤ z := by linarith [hz.1]
  have hz₁ : z ≤ 1 := by linarith [hz.2, zC_spec.1.2]
  have hη := twoHeadDenominator_pos hz.1
  let a := z * (5 * z - 3) / (4 * twoHeadDenominator z)
  let b := z * (1 - z) / (4 * twoHeadDenominator z)
  let u := (3 * z - 2) / (2 * twoHeadDenominator z)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hz₀ (by linarith [hz.1])) (by positivity)
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hz₀ (sub_nonneg.mpr hz₁)) (by positivity)
  have hu : 0 ≤ u := div_nonneg (by linarith [hz.1]) (by positivity)
  have hsum : a + b + u = 1 := by
    dsimp [a, b, u]
    field_simp
    simp only [twoHeadDenominator]
    ring
  have h := complete_twoHead_limit_lower a b u ha hb hu hsum
  have hvalue : a * b + (2 / 3) * (a - b) * u - u ^ 2 / 6 = twoHeadValue z := by
    dsimp [a, b, u]
    unfold twoHeadValue twoHeadDensity
    field_simp
    ring
  have hdensity : (1 - a ^ 2 - b ^ 2) / 2 = 1 / 2 - twoHeadDensity z := by
    dsimp [a, b, u]
    unfold twoHeadDensity
    field_simp
    simp only [twoHeadDenominator]
    ring
  rw [hvalue, hdensity] at h
  exact h
theorem epsilonD_gt_eighth : (1 / 8 : ℝ) < epsilonD := by
  have hσ : sigmaD ≤ sigmaZero := by linarith [sigmaD_spec.1.2, sigmaZero_bounds.1]
  have h := mixedDensity_strictAntiOn.antitoneOn ⟨le_rfl, hσ⟩
    ⟨sigmaD_spec.1.2, sigmaZero_bounds.1.le⟩ sigmaD_spec.1.2
  have hv : (1 / 8 : ℝ) < mixedDensity (11 / 10) := by
    norm_num [mixedDensity, mixedDenominator]
  exact hv.trans_le h
theorem linear_mixed_lower (ε : ℝ) (hε : ε ∈ Set.Icc (1 / 8 : ℝ) (1 / 4)) :
    ε ≤ densityLimit (1 / 2 - ε) := by
  let u := Real.sqrt (1 / 2 - 2 * ε)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu₂ : u ^ 2 = 1 / 2 - 2 * ε := Real.sq_sqrt (by linarith [hε.2])
  have hu₁ : u ≤ 1 / 2 := by nlinarith [hε.1]
  have h := leaf_limit_lower 1 (by decide) (1 / 2 - u) (1 / 2) u
    (by linarith) (by norm_num) hu (by ring)
  have hleft : (1 / 2 - u) * (1 / 2) + 2 / ((1 : ℕ) + 1 : ℝ) * (1 / 2) * u -
      u ^ 2 / ((1 : ℝ) * (1 + 1)) = ε := by nlinarith
  have hright : (1 / 2 - u) * (1 / 2) + (1 / 2) * u + u ^ 2 / 2 = 1 / 2 - ε := by nlinarith
  norm_num only [Nat.cast_ofNat] at h hleft
  rwa [hleft, hright] at h
theorem mixedCurve_le_densityLimit (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    mixedCurve ε ≤ densityLimit (1 / 2 - ε) := by
  unfold mixedCurve
  split_ifs with hstar hD
  · exact split_curve_le_densityLimit ε ⟨hε.1, by linarith [hε.2]⟩
  · have hspec := mixedInverse_spec (show ε ∈ Set.Icc epsilonStar epsilonD by
      exact ⟨le_of_not_ge hstar, hD⟩)
    have h := mixed_parameter_lower (mixedInverse ε) hspec.1
    rwa [hspec.2] at h
  · exact linear_mixed_lower ε ⟨by linarith [epsilonD_gt_eighth], hε.2⟩
theorem twoHeadCurve_le_densityLimit (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    twoHeadCurve ε ≤ densityLimit (1 / 2 - ε) := by
  unfold twoHeadCurve
  split_ifs with hzero hC
  · exact densityLimit_nonneg _
  · exact split_curve_le_densityLimit ε ⟨hε.1, by linarith [hε.2]⟩
  · have hspec := twoHeadInverse_spec (show ε ∈ Set.Icc epsilonC (1 / 4) by
      exact ⟨le_of_not_ge hC, hε.2⟩)
    have h := twoHead_parameter_lower (twoHeadInverse ε) hspec.1
    rwa [hspec.2] at h
theorem benchmark_le_densityLimit (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Erdos1017.benchmark d ≤ densityLimit d := by
  by_cases hquarter : d ≤ 1 / 4
  · rw [Erdos1017.benchmark_of_le_quarter hquarter, densityLimit_eq_self d ⟨hd.1, hquarter⟩]
  · by_cases hhalf : d < 1 / 2
    · have hε : 1 / 2 - d ∈ Set.Icc (0 : ℝ) (1 / 4) := by constructor <;> linarith
      have hm := mixedCurve_le_densityLimit (1 / 2 - d) hε
      have ht := twoHeadCurve_le_densityLimit (1 / 2 - d) hε
      have heq : 1 / 2 - (1 / 2 - d) = d := by ring
      rw [heq] at hm ht
      simp only [Erdos1017.benchmark, ite_eq_right hquarter, ite_eq_left hhalf]
      exact max_le hm ht
    · simp only [Erdos1017.benchmark, ite_eq_right hquarter, ite_eq_right hhalf]
      exact densityLimit_nonneg d
end Erdos1017.WeightedGraph
end
end
-- GlobalExcessMaximum
section
noncomputable section
namespace Erdos1017
open FractionalGraph
theorem exists_positive_global_excess
    (hfailure : ∃ d ∈ Set.Icc (0 : ℝ) (1 / 2), benchmark d < densityLimit d) :
    ∃ d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      0 < densityLimit d - benchmark d ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        densityLimit x - benchmark x ≤ densityLimit d - benchmark d := by
  obtain ⟨x, hx, hgap⟩ := hfailure
  have hcontinuous : ContinuousOn (fun d => densityLimit d - benchmark d)
      (Set.Icc (0 : ℝ) (1 / 2)) :=
    densityLimit_continuous.continuousOn.sub benchmark_continuousOn
  obtain ⟨d, hd, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hcontinuous
  have hpositive : 0 < densityLimit d - benchmark d :=
    (sub_pos.mpr hgap).trans_le (hmax hx)
  have hquarter : (1 / 4 : ℝ) < d := by
    by_contra h
    have hdq : d ≤ 1 / 4 := le_of_not_gt h
    rw [densityLimit_eq_self d ⟨hd.1, hdq⟩, benchmark_of_le_quarter hdq] at hpositive
    linarith
  have hhalf : d < (1 / 2 : ℝ) := by
    by_contra h
    have heq : d = 1 / 2 := le_antisymm hd.2 (le_of_not_gt h)
    rw [heq, densityLimit_half, benchmark_half] at hpositive
    linarith
  exact ⟨d, ⟨hquarter, hhalf⟩, hpositive, fun x hx => hmax hx⟩
theorem exists_positive_global_excess_of_ne
    (hfailure : ∃ d ∈ Set.Icc (0 : ℝ) (1 / 2), densityLimit d ≠ benchmark d) :
    ∃ d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      0 < densityLimit d - benchmark d ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        densityLimit x - benchmark x ≤ densityLimit d - benchmark d := by
  apply exists_positive_global_excess
  obtain ⟨d, hd, hne⟩ := hfailure
  exact ⟨d, hd, lt_of_le_of_ne (WeightedGraph.benchmark_le_densityLimit d hd) hne.symm⟩
end Erdos1017
end
end
-- FullGlobalExcess
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
theorem exists_full_positive_global_excess
    (hfailure : ∃ d ∈ Set.Icc (0 : ℝ) (1 / 2),
      benchmark d < FractionalGraph.densityLimit d) :
    ∃ W : Model Ω μ, FullFeasible W ∧ density W ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) ∧
      objective W = FractionalGraph.densityLimit (density W) ∧
      0 < objective W - benchmark (density W) ∧
      (∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
        FullFeasible V → objective V - benchmark (density V) ≤
          objective W - benchmark (density W)) ∧
      (∀ p, ∀ᵐ c ∂W.kernel p,
        CappedColor.charge c = conditionalCharge W p * CappedColor.adjacency c) := by
  obtain ⟨d, hd, hpositive, hmax⟩ := Erdos1017.exists_positive_global_excess hfailure
  obtain ⟨U, hU, hdU, hoU⟩ := exists_fullFeasible_at_density (μ := μ) d
    ⟨by linarith [hd.1], hd.2.le⟩
  let W := averaged U
  have hdW : density W = d := (density_averaged U).trans hdU
  have hoW : objective W = FractionalGraph.densityLimit d := (objective_averaged U).trans hoU
  refine ⟨W, fullFeasible_averaged U hU, hdW.symm ▸ hd, ?_, ?_, ?_, ?_⟩
  · rw [hdW, hoW]
  · simpa only [hdW, hoW] using hpositive
  · intro ν _ V hV
    calc
      objective V - benchmark (density V) ≤
          FractionalGraph.densityLimit (density V) - benchmark (density V) :=
        sub_le_sub_right (fullFeasible_objective_le_densityLimit V hV) _
      _ ≤ FractionalGraph.densityLimit d - benchmark d := hmax _ (density_mem V)
      _ = objective W - benchmark (density W) := by rw [hoW, hdW]
  · intro p
    change ∀ᵐ c ∂(averaged U).kernel p,
      CappedColor.charge c = conditionalCharge (averaged U) p * CappedColor.adjacency c
    rw [conditionalCharge_averaged]
    exact averaged_deterministic U p
end Erdos1017.CappedModel
end
end
-- FullSmoothContact
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem density_reweight_smul (W : Model Ω μ) (f : Variation.WeightDirections μ)
    (t : ℝ) (ht : ‖t • f‖ < 1) :
    density (reweight W (t • f) ht) = density W +
      t * (Variation.weightFirstVariation (adjacencyOperator W) f / 2) +
      t ^ 2 * Variation.weightSecondVariation (adjacencyOperator W) f f / 2 := by
  rw [density_reweight]
  change Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight (t • f)) / 2 = _
  rw [weighted_adjacency_eq, Variation.vertexWeight,
    Variation.weighted_quadratic_expansion _ (adjacencyOperator_symmetric W),
    adjacency_constant_inner]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring
theorem objective_reweight_smul (W : Model Ω μ) (f : Variation.WeightDirections μ)
    (t : ℝ) (ht : ‖t • f‖ < 1) :
    objective (reweight W (t • f) ht) = objective W +
      t * (Variation.weightFirstVariation (chargeOperator W) f / 2) +
      t ^ 2 * Variation.weightSecondVariation (chargeOperator W) f f / 2 := by
  rw [objective_reweight]
  change Variation.weightedPairIntegral (chargeKernel W) (Variation.vertexWeight (t • f)) / 2 = _
  rw [weighted_charge_eq, Variation.vertexWeight,
    Variation.weighted_quadratic_expansion _ (chargeOperator_symmetric W),
    charge_constant_inner]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring
theorem full_benchmark_reweight_local_max (W : Model Ω μ) (hW : FullFeasible W)
    (hmax : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (f : Variation.WeightDirections μ) :
    IsLocalMax (fun t : ℝ => objective W +
      t * (Variation.weightFirstVariation (chargeOperator W) f / 2) +
      t ^ 2 * Variation.weightSecondVariation (chargeOperator W) f f / 2 -
      benchmark (density W + t * (Variation.weightFirstVariation (adjacencyOperator W) f / 2) +
        t ^ 2 * Variation.weightSecondVariation (adjacencyOperator W) f f / 2)) 0 := by
  have hcont : ContinuousAt (fun t : ℝ => ‖t • f‖) 0 := by fun_prop
  have hsmall : ∀ᶠ t : ℝ in nhds 0, ‖t • f‖ < 1 :=
    hcont.eventually (eventually_lt_nhds (by simp))
  filter_upwards [hsmall] with t ht
  have : IsProbabilityMeasure
      (weightedMeasure (μ := μ) (Variation.vertexWeight (t • f))) :=
    weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight (t • f))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative (t • f) ht) (Variation.vertexWeight_integral (t • f))
  have h := hmax _ (reweight W (t • f) ht) (fullFeasible_reweight W hW (t • f) ht)
  rw [density_reweight_smul, objective_reweight_smul] at h
  simpa only [zero_mul, zero_pow (by omega : 2 ≠ 0), add_zero, zero_div] using h
theorem full_benchmark_first_variation (W : Model Ω μ) (hW : FullFeasible W)
    (hmax : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    {β : ℝ} (hB : HasDerivAt benchmark β (density W)) :
    Variation.weightFirstVariation (chargeOperator W) =
      β • Variation.weightFirstVariation (adjacencyOperator W) := by
  apply LinearMap.ext
  intro f
  have h := SmoothContact.quadratic_first_variation hB
    (full_benchmark_reweight_local_max W hW hmax f)
  simp only [LinearMap.smul_apply, smul_eq_mul]
  linarith
theorem full_benchmark_curvature (W : Model Ω μ) (hW : FullFeasible W)
    (hmax : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hB : ContDiffAt ℝ 2 benchmark (density W)) (f : Variation.WeightDirections μ) :
    ⟪(chargeOperator W - deriv benchmark (density W) • adjacencyOperator W)
        (Variation.directionToL2 f), Variation.directionToL2 f⟫ ≤
      deriv (deriv benchmark) (density W) *
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 f⟫ ^ 2 := by
  have h := SmoothContact.quadratic_curvature hB (full_benchmark_reweight_local_max W hW hmax f)
  change Variation.weightSecondVariation (chargeOperator W) f f -
    deriv benchmark (density W) * Variation.weightSecondVariation (adjacencyOperator W) f f ≤
      deriv (deriv benchmark) (density W) *
        (Variation.weightFirstVariation (adjacencyOperator W) f / 2) ^ 2 at h
  have hfirst : Variation.weightFirstVariation (adjacencyOperator W) f / 2 =
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 f⟫ := by
    change (2 * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 f⟫) / 2 = _
    ring
  rw [hfirst] at h
  change ⟪chargeOperator W (Variation.directionToL2 f), Variation.directionToL2 f⟫ -
    deriv benchmark (density W) *
      ⟪adjacencyOperator W (Variation.directionToL2 f), Variation.directionToL2 f⟫ ≤ _ at h
  simpa only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left] using h
theorem full_benchmark_curvature_bounded (W : Model Ω μ) (hW : FullFeasible W)
    (hmax : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hB : ContDiffAt ℝ 2 benchmark (density W)) (f : Lp ℝ 2 μ)
    (hf : f ∈ KernelOperator.boundedL2Submodule μ) (hmean : (∫ x, f x ∂μ) = 0) :
    ⟪(chargeOperator W - deriv benchmark (density W) • adjacencyOperator W) f, f⟫ ≤
      deriv (deriv benchmark) (density W) *
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ ^ 2 := by
  obtain ⟨g, hg⟩ := Variation.exists_direction_of_bounded_mean_zero f hf hmean
  simpa only [hg] using full_benchmark_curvature W hW hmax hB g
theorem full_stationary_multiplier_eq_benchmark_deriv (W : Model Ω μ) (hW : FullFeasible W)
    (hmax : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    {β : ℝ} (hB : HasDerivAt benchmark β (density W)) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, (∫ y, adjacencyKernel W x y ∂μ) = c) :
    m = β := by
  have hm := firstVariation_identity_of_shifted_zero W m
    (shiftedFirstVariation_zero_of_stationary W m ν hrow)
  have hβ := full_benchmark_first_variation W hW hmax hB
  have hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0 := by
    intro hz
    apply hnonconstant
    exact (Variation.kernel_weightFirstVariation_eq_zero_iff (adjacencyKernel W)
      (by norm_num) (adjacencyKernel_measurable W) (adjacencyKernel_bound W)).mp hz
  have hex : ∃ f : Variation.WeightDirections μ,
      Variation.weightFirstVariation (adjacencyOperator W) f ≠ 0 := by
    by_contra h
    push Not at h
    exact hregular (LinearMap.ext h)
  obtain ⟨f, hf⟩ := hex
  have h := LinearMap.congr_fun (hm.symm.trans hβ) f
  simp only [LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_right hf
theorem full_stationary_benchmark_curvature (W : Model Ω μ) (hW : FullFeasible W)
    (hmax : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hB : ContDiffAt ℝ 2 benchmark (density W)) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, (∫ y, adjacencyKernel W x y ∂μ) = c)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hmean : (∫ x, f x ∂μ) = 0) :
    ⟪shiftedOperator W m f, f⟫ ≤ deriv (deriv benchmark) (density W) *
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ ^ 2 := by
  have hm := full_stationary_multiplier_eq_benchmark_deriv W hW hmax
    (hB.differentiableAt (by norm_num)).hasDerivAt m ν hrow hnonconstant
  rw [shiftedOperator_eq, hm]
  exact full_benchmark_curvature_bounded W hW hmax hB f hf hmean
theorem exists_full_smooth_contact_multiplier [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hmax : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hB : ContDiffAt ℝ 2 benchmark (density W))
    (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ, (∫ y, adjacencyKernel W x y ∂μ) = c) :
    ∃ m ν : ℝ, m = deriv benchmark (density W) ∧
      Variation.weightFirstVariation (chargeOperator W) =
        m • Variation.weightFirstVariation (adjacencyOperator W) ∧
      (chargeOperator W - m • adjacencyOperator W) (Lp.const 2 μ (1 : ℝ)) =
        ν • Lp.const 2 μ (1 : ℝ) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace
        (chargeOperator W - m • adjacencyOperator W)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace
        (chargeOperator W - m • adjacencyOperator W)) ≤ 2 ∧
      ∀ f : Lp ℝ 2 μ, f ∈ KernelOperator.boundedL2Submodule μ → (∫ x, f x ∂μ) = 0 →
        ⟪(chargeOperator W - m • adjacencyOperator W) f, f⟫ ≤
          deriv (deriv benchmark) (density W) *
            ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ ^ 2 := by
  have hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0 := by
    intro hz
    apply hnonconstant
    exact (Variation.kernel_weightFirstVariation_eq_zero_iff (adjacencyKernel W)
      (by norm_num) (adjacencyKernel_measurable W) (adjacencyKernel_bound W)).mp hz
  obtain ⟨m, ν, hm, hrow, hfinite, hindex⟩ := exists_full_regular_multiplier W hW hopt hregular
  have hβ := full_benchmark_first_variation W hW hmax
    (hB.differentiableAt (by norm_num)).hasDerivAt
  have hex : ∃ f : Variation.WeightDirections μ,
      Variation.weightFirstVariation (adjacencyOperator W) f ≠ 0 := by
    by_contra h
    push Not at h
    exact hregular (LinearMap.ext h)
  obtain ⟨f, hf⟩ := hex
  have h := LinearMap.congr_fun (hm.symm.trans hβ) f
  simp only [LinearMap.smul_apply, smul_eq_mul] at h
  have heq : m = deriv benchmark (density W) :=
    (mul_eq_mul_right_iff.mp h).resolve_right hf
  refine ⟨m, ν, heq, hm, hrow, hfinite, hindex, ?_⟩
  intro f hf hmean
  rw [heq]
  exact full_benchmark_curvature_bounded W hW hmax hB f hf hmean
end Erdos1017.CappedModel
end
end
