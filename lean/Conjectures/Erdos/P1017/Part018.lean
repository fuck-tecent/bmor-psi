import Conjectures.Erdos.P1017.Part017
import Mathlib.MeasureTheory.Function.LpSpace.Basic

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- FullStrictSupport
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem full_density_eq_of_shift_preserving_edit (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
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
    have hcomp := full_weighted_competitor_lipschitz W hopt (E.model t) (fullFeasible_affineEdit W hW E t) (s • u) hnorm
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
theorem full_adjacency_zero_on_zeroShiftSet (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (u : Variation.WeightDirections μ)
    (hu : 0 < Variation.weightFirstVariation (adjacencyOperator W) u)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u) :
    ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = 0 → W.moment CappedColor.adjacency p = 0 := by
  classical
  let s := zeroShiftSet W m
  have hs := measurableSet_zeroShiftSet W m
  have hsym := zeroShiftSet_symm W m
  have hd := full_density_eq_of_shift_preserving_edit W hW hopt (maskedThinningEdit W s hs hsym) m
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
theorem full_adjacency_eq_positive_shift_indicator (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (u : Variation.WeightDirections μ)
    (hu : 0 < Variation.weightFirstVariation (adjacencyOperator W) u)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      (if 0 < shiftedMoment W m p then 1 else 0) := by
  classical
  filter_upwards [full_adjacency_zero_on_zeroShiftSet W hW hopt m hfirst u hu hq, hnonneg, hcomp]
    with p hz hn hc
  by_cases hp : 0 < shiftedMoment W m p
  · rw [ite_eq_left hp]
    have h := (mul_eq_zero.mp hc).resolve_right hp.ne'
    linarith
  · rw [ite_eq_right hp]
    exact hz (le_antisymm (not_lt.mp hp) hn)
theorem full_strict_support_of_stationary_positive_direction (W : Model Ω μ)
    (hW : FullFeasible W) (hopt : objective W = FractionalGraph.densityLimit (density W)) (m ν : ℝ)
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
  · apply full_adjacency_eq_positive_shift_indicator W hW hopt m hfirst (-u)
    · simpa only [map_neg] using neg_pos.mpr hu
    · simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hq
    · exact hnonneg
    · exact hcomp
  · exact full_adjacency_eq_positive_shift_indicator W hW hopt m hfirst u hu hq hnonneg hcomp
end Erdos1017.CappedModel
end
end
-- FullUniversalComparison
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_full_canonical_adjoinUniversal_mass [StandardBorelSpace Ω] [NullSingletonClass μ]
    {ν : Measure Ω} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (W : Model Ω ν) (hW : FullFeasible W) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ V : Model Ω μ, FullFeasible V ∧
      density V = (density W + τ + τ ^ 2 / 2) / (1 + τ) ^ 2 ∧
      objective V = objective W / (1 + τ) ^ 2 := by
  let t := universalFraction τ hτ
  have : NullSingletonClass (universalMeasure ν t) := by unfold universalMeasure; infer_instance
  obtain ⟨h, hh⟩ := exists_measurePreserving (Ω := Ω) (Λ := Ω × Bool)
    (μ := μ) (ν := universalMeasure ν t)
  refine ⟨(adjoinUniversal W t).pullback h hh,
    (fun r => feasible_pullback _ (feasible_adjoinUniversal W (hW r) t) h hh), ?_, ?_⟩
  · rw [density_pullback]
    exact density_adjoinUniversal_mass W τ hτ
  · rw [objective_pullback]
    exact objective_adjoinUniversal_mass W τ hτ
theorem full_universal_reweight_comparison [StandardBorelSpace Ω] [NullSingletonClass μ]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W)) (m : ℝ)
    (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (u : Variation.WeightDirections μ) (τ s : ℝ) (hτ : 0 ≤ τ) (hnorm : ‖s • u‖ < 1)
    (hroot : 2 * (1 - 2 * density W) * (τ + τ ^ 2 / 2) +
      Variation.weightFirstVariation (adjacencyOperator W) u * s +
      Variation.weightSecondVariation (adjacencyOperator W) u u * s ^ 2 = 0) :
    Variation.weightSecondVariation (shiftedOperator W m) u u * s ^ 2 ≤
      2 * (2 * (objective W - m * density W) + m) * (τ + τ ^ 2 / 2) := by
  let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (s • u))
  have : IsProbabilityMeasure ν := weightedMeasure_probability
    ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative (s • u) hnorm) (Variation.vertexWeight_integral (s • u))
  have hν : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have : NullSingletonClass ν := ⟨fun x => hν (measure_singleton x)⟩
  let U := reweight W (s • u) hnorm
  have hU : FullFeasible U := fullFeasible_reweight W hW (s • u) hnorm
  obtain ⟨V, hV, hdV, hcV⟩ := exists_full_canonical_adjoinUniversal_mass (μ := μ) U hU τ hτ
  have hdU : density U = density W +
      (Variation.weightFirstVariation (adjacencyOperator W) u * s +
        Variation.weightSecondVariation (adjacencyOperator W) u u * s ^ 2) / 2 := by
    have h := density_reweight W (s • u) hnorm
    change density U = Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight (s • u)) / 2 at h
    rw [weighted_adjacency_eq, Variation.weight_curve_expansion _ (adjacencyOperator_symmetric W),
      adjacency_constant_inner] at h
    linarith
  have hden : density V = density W := by
    rw [hdV, hdU]
    apply (div_eq_iff (by positivity : (1 + τ) ^ 2 ≠ 0)).mpr
    nlinarith [hroot]
  have hmax := full_objective_le_of_density_eq W hopt μ V hV hden
  rw [hcV] at hmax
  have hcost : objective U ≤ objective W * (1 + τ) ^ 2 :=
    (div_le_iff₀ (by positivity : 0 < (1 + τ) ^ 2)).mp hmax
  have hm := firstVariation_identity_of_shifted_zero W m hfirst
  have hmfirst := LinearMap.congr_fun hm u
  simp only [LinearMap.smul_apply, smul_eq_mul] at hmfirst
  have hsecond : Variation.weightSecondVariation (shiftedOperator W m) u u =
      Variation.weightSecondVariation (chargeOperator W) u u -
        m * Variation.weightSecondVariation (adjacencyOperator W) u u := by
    change ⟪shiftedOperator W m (Variation.directionToL2 u), Variation.directionToL2 u⟫ = _
    rw [shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
    rfl
  have hcU := objective_reweight W (s • u) hnorm
  change objective U = Variation.weightedPairIntegral (chargeKernel W) (Variation.vertexWeight (s • u)) / 2 at hcU
  rw [weighted_charge_eq, Variation.weight_curve_expansion _ (chargeOperator_symmetric W),
    charge_constant_inner] at hcU
  rw [hmfirst] at hcU
  rw [hsecond]
  linear_combination 2 * hcost - 2 * hcU - m * hroot
end Erdos1017.CappedModel
end
end
-- FullPositiveGamma
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem full_gamma_pos_of_positive_direction (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hdhalf : density W < 1 / 2)
    (u : Variation.WeightDirections μ)
    (hu : 0 < Variation.weightFirstVariation (adjacencyOperator W) u)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u) : 0 < ν + m := by
  have hfirst := shiftedFirstVariation_zero_of_stationary W m ν hrow
  have hν := shifted_stationary_value W m ν hrow
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity : ‖u‖ + 1 ≠ 0)
  have hγ : 0 < 2 * (objective W - m * density W) + m := by
    apply Variation.gamma_pos_of_universal_comparison (2 * (1 - 2 * density W))
      (Variation.weightFirstVariation (adjacencyOperator W) u)
      (Variation.weightSecondVariation (adjacencyOperator W) u u)
      (Variation.weightSecondVariation (shiftedOperator W m) u u) _ (by linarith) hu hq ε hε
    intro τ s hτ _ hs hroot
    have hnorm : ‖s • u‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
      nlinarith
    exact full_universal_reweight_comparison W hW hopt m hfirst u τ s hτ hnorm hroot
  rwa [← hν] at hγ
theorem full_gamma_pos_of_stationary_positive_direction (W : Model Ω μ)
    (hW : FullFeasible W) (hopt : objective W = FractionalGraph.densityLimit (density W)) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hdhalf : density W < 1 / 2)
    (hpositive : ∃ u : Variation.WeightDirections μ,
      Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 ∧
        0 < Variation.weightSecondVariation (shiftedOperator W m) u u) : 0 < ν + m := by
  obtain ⟨u, hu, hq⟩ := hpositive
  rcases lt_or_gt_of_ne hu with hu | hu
  · apply full_gamma_pos_of_positive_direction W hW hopt m ν hrow hdhalf (-u)
    · simpa only [map_neg] using neg_pos.mpr hu
    · simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hq
  · exact full_gamma_pos_of_positive_direction W hW hopt m ν hrow hdhalf u hu hq
end Erdos1017.CappedModel
end
end
-- FullPositiveEigenvector
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem full_regular_tangent_nonpositive (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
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
    have h := full_weight_local_max W hW hopt g hg hd'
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
theorem full_positive_direction_transverse (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u) :
    Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 := by
  intro hu
  exact (not_le_of_gt hq) (full_regular_tangent_nonpositive W hW hopt m hfirst hregular u hu)
theorem full_strict_support_of_positive_eigenvector (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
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
  exact full_strict_support_of_stationary_positive_direction W hW hopt m ν hrow
    ⟨u, full_positive_direction_transverse W hW hopt m hfirst hregular u hq, hq⟩ hnonneg hcomp
theorem full_gamma_pos_of_positive_eigenvector [StandardBorelSpace Ω] [NullSingletonClass μ]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (hdhalf : density W < 1 / 2)
    (w : Lp ℝ 2 μ) (hw : w ≠ 0) (hmean : (∫ x, w x ∂μ) = 0)
    (σ : ℝ) (hσ : 0 < σ) (heigen : shiftedOperator W m w = σ • w) : 0 < ν + m := by
  have hfirst := shiftedFirstVariation_zero_of_stationary W m ν hrow
  obtain ⟨u, hq⟩ := exists_positive_direction_of_eigenvector W m w hw hmean σ hσ heigen
  exact full_gamma_pos_of_stationary_positive_direction W hW hopt m ν hrow hdhalf
    ⟨u, full_positive_direction_transverse W hW hopt m hfirst hregular u hq, hq⟩
end Erdos1017.CappedModel
end
end
-- CappedSecondPositiveDirection
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
theorem exists_positive_eigenvector_orthogonal_to_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hcompact : IsCompactOperator T) (hsym : T.toLinearMap.IsSymmetric)
    (v : E) (hv : ‖v‖ = 1) (ν : ℝ) (heigen : T v = ν • v)
    [FiniteDimensional ℝ (positiveSpectralSubspace T)]
    (hindex : 2 ≤ Module.finrank ℝ (positiveSpectralSubspace T)) :
    ∃ (w : E) (σ : ℝ), w ≠ 0 ∧ ⟪v, w⟫ = 0 ∧ 0 < σ ∧ T w = σ • w := by
  classical
  obtain ⟨ι, b, t, i₀, ht, hb₀, _⟩ := exists_eigen_hilbertBasis_containing
    T hcompact hsym v hv ν heigen
  have hex : ∃ i, i ≠ i₀ ∧ 0 < t i := by
    by_contra h
    push Not at h
    have hout (i : ι) (hi : i ∉ ({i₀} : Finset ι)) : t i ≤ 0 := by
      exact h i (by simpa using hi)
    have hsub : positiveSpectralSubspace T ≤
        Submodule.span ℝ (↑(({i₀} : Finset ι).image b) : Set E) := by
      simpa only [Finset.coe_image] using
        positiveSpectralSubspace_le_finite_span T hsym b t ht {i₀} hout
    have hdim := (Submodule.finrank_mono hsub).trans
      ((finrank_span_finset_le_card (R := ℝ) (({i₀} : Finset ι).image b)).trans
        (Finset.card_image_le))
    simp only [Finset.card_singleton] at hdim
    omega
  obtain ⟨i, hi, hpos⟩ := hex
  refine ⟨b i, t i, ?_, ?_, hpos, ht i⟩
  · intro hz
    have hn := b.orthonormal.norm_eq_one i
    rw [hz, norm_zero] at hn
    norm_num at hn
  · rw [← hb₀]
    exact b.orthonormal.inner_eq_zero hi.symm
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem exists_positive_meanzero_eigenvector [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    [FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))]
    (hindex : 2 ≤ Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))) :
    ∃ (w : Lp ℝ 2 μ) (σ : ℝ), w ≠ 0 ∧ (∫ x, w x ∂μ) = 0 ∧ 0 < σ ∧
      shiftedOperator W m w = σ • w := by
  have hsym : (shiftedOperator W m).toLinearMap.IsSymmetric := by
    apply KernelOperator.operator_symmetric _ _ _ _
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have heigen : shiftedOperator W m (Lp.const 2 μ (1 : ℝ)) = ν • Lp.const 2 μ (1 : ℝ) :=
    KernelOperator.constant_one_eigenvector_of_stationary _ _ _ _ ν hrow
  obtain ⟨w, σ, hw, horth, hσ, heig⟩ := KernelOperator.exists_positive_eigenvector_orthogonal_to_unit
    (shiftedOperator W m) (KernelOperator.operator_isCompact _ _ _ _) hsym
    (Lp.const 2 μ (1 : ℝ)) KernelOperator.constant_one_norm ν heigen hindex
  exact ⟨w, σ, hw, by rwa [KernelOperator.inner_constant_one] at horth, hσ, heig⟩
theorem full_gamma_pos_of_positive_index_two [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    [StandardBorelSpace Ω] [NullSingletonClass μ]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (hdhalf : density W < 1 / 2)
    [FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))]
    (hindex : 2 ≤ Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))) :
    0 < ν + m := by
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := exists_positive_meanzero_eigenvector W m ν hrow hindex
  exact full_gamma_pos_of_positive_eigenvector W hW hopt m ν hrow hregular hdhalf w hw hmean σ hσ heigen
theorem full_strict_support_of_positive_index_two [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    [FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))]
    (hindex : 2 ≤ Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      (if 0 < shiftedMoment W m p then 1 else 0) := by
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := exists_positive_meanzero_eigenvector W m ν hrow hindex
  exact full_strict_support_of_positive_eigenvector W hW hopt m ν hrow hregular
    w hw hmean σ hσ heigen hnonneg hcomp
theorem strict_support_of_positive_index_two [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) {r : ℕ} (hW : IsMaximizer r W)
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    [FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))]
    (hindex : 2 ≤ Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      (if 0 < shiftedMoment W m p then 1 else 0) := by
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := exists_positive_meanzero_eigenvector W m ν hrow hindex
  exact strict_support_of_positive_eigenvector W hW m ν hrow hregular
    w hw hmean σ hσ heigen hnonneg hcomp
end Erdos1017.CappedModel
end
end
-- KernelCutConvergence
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem operator_sub_norm_cube_le_cutNorm
    (K L : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 < B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun z : Ω × Ω => L z.1 z.2) (μ.prod μ))
    (hKB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hLB : ∀ᵐ z ∂μ.prod μ, ‖L z.1 z.2‖ ≤ B)
    (hKsym : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (hLsym : ∀ᵐ z ∂μ.prod μ, L z.1 z.2 = L z.2 z.1) :
    ‖operator K hB0.le hK hKB - operator L hB0.le hL hLB‖ ^ 3 ≤
      4 * (B + B) ^ 2 * kernelCutNorm (μ := μ) (fun x y => K x y - L x y) := by
  have hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ,
      K z.1 z.2 - L z.1 z.2 = K z.2 z.1 - L z.2 z.1 := by
    filter_upwards [hKsym, hLsym] with z hKz hLz
    rw [hKz, hLz]
  have h := operator_norm_cube_le_cutNorm (fun x y => K x y - L x y)
    (add_pos hB0 hB0) (hK.sub hL) (kernel_sub_bound hKB hLB) hsym
  rw [operator_sub K L hB0.le hB0.le hK hL hKB hLB] at h
  exact h
theorem tendsto_operator_norm_of_cutNorm
    (K : ℕ → Ω → Ω → ℝ) (L : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 < B)
    (hK : ∀ n, AEStronglyMeasurable (fun z : Ω × Ω => K n z.1 z.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun z : Ω × Ω => L z.1 z.2) (μ.prod μ))
    (hKB : ∀ n, ∀ᵐ z ∂μ.prod μ, ‖K n z.1 z.2‖ ≤ B)
    (hLB : ∀ᵐ z ∂μ.prod μ, ‖L z.1 z.2‖ ≤ B)
    (hKsym : ∀ n, ∀ᵐ z ∂μ.prod μ, K n z.1 z.2 = K n z.2 z.1)
    (hLsym : ∀ᵐ z ∂μ.prod μ, L z.1 z.2 = L z.2 z.1)
    (hcut : Tendsto (fun n => kernelCutNorm (μ := μ) (fun x y => K n x y - L x y)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖operator (K n) hB0.le (hK n) (hKB n) - operator L hB0.le hL hLB‖)
      atTop (𝓝 0) := by
  have hscaled : Tendsto
      (fun n => 4 * (B + B) ^ 2 * kernelCutNorm (μ := μ) (fun x y => K n x y - L x y))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hcut
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => ha.trans_le (norm_nonneg _))
  · intro a ha
    have hevent := hscaled.eventually (eventually_lt_nhds (pow_pos ha 3))
    filter_upwards [hevent] with n hn
    exact lt_of_pow_lt_pow_left₀ 3 ha.le
      ((operator_sub_norm_cube_le_cutNorm (K n) L hB0 (hK n) hL (hKB n) hLB (hKsym n) hLsym).trans_lt hn)
theorem tendsto_operator_of_cutNorm
    (K : ℕ → Ω → Ω → ℝ) (L : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 < B)
    (hK : ∀ n, AEStronglyMeasurable (fun z : Ω × Ω => K n z.1 z.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun z : Ω × Ω => L z.1 z.2) (μ.prod μ))
    (hKB : ∀ n, ∀ᵐ z ∂μ.prod μ, ‖K n z.1 z.2‖ ≤ B)
    (hLB : ∀ᵐ z ∂μ.prod μ, ‖L z.1 z.2‖ ≤ B)
    (hKsym : ∀ n, ∀ᵐ z ∂μ.prod μ, K n z.1 z.2 = K n z.2 z.1)
    (hLsym : ∀ᵐ z ∂μ.prod μ, L z.1 z.2 = L z.2 z.1)
    (hcut : Tendsto (fun n => kernelCutNorm (μ := μ) (fun x y => K n x y - L x y)) atTop (𝓝 0)) :
    Tendsto (fun n => operator (K n) hB0.le (hK n) (hKB n)) atTop
      (𝓝 (operator L hB0.le hL hLB)) := by
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_operator_norm_of_cutNorm K L hB0 hK hL hKB hLB hKsym hLsym hcut)
end Erdos1017.KernelOperator
end
end
-- SpectralTrace
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem integral_basis_sq (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (i : ι) :
    (∫ x, (b i x) ^ 2 ∂μ) = 1 := by
  have hi : ⟪b i, b i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
    norm_num
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, ← pow_two] using hi
theorem feature_absolute_energy (t a : ι → ℝ) (F : lp (fun _ : ι => ℝ) 2)
    (hcoord : ∀ i, F i = Real.sqrt |t i| * a i) :
    Summable (fun i => |t i| * (a i) ^ 2) ∧
      (∑' i, |t i| * (a i) ^ 2) = ‖F‖ ^ 2 := by
  have heq (i : ι) : ⟪F i, F i⟫ = |t i| * (a i) ^ 2 := by
    rw [RCLike.inner_apply]
    simp only [conj_trivial, hcoord]
    calc
      (Real.sqrt |t i| * a i) * (Real.sqrt |t i| * a i) =
          (Real.sqrt |t i|) ^ 2 * (a i) ^ 2 := by ring
      _ = |t i| * (a i) ^ 2 := by rw [Real.sq_sqrt (abs_nonneg _)]
  constructor
  · exact (lp.summable_inner F F).congr heq
  · calc
      (∑' i, |t i| * (a i) ^ 2) = ∑' i, inner ℝ (F i) (F i) :=
        tsum_congr (fun i => (heq i).symm)
      _ = ⟪F, F⟫ := (lp.inner_eq_tsum F F).symm
      _ = ‖F‖ ^ 2 := real_inner_self_eq_norm_sq F
theorem summable_abs_eigenvalues_of_feature
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (F : Ω → lp (fun _ : ι => ℝ) 2) (R : ℝ)
    (hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ R)
    (hcoord : ∀ᵐ x ∂μ, ∀ i, F x i = Real.sqrt |t i| * b i x) :
    Summable (fun i => |t i|) := by
  apply summable_of_sum_le (fun i => abs_nonneg (t i)) (c := R ^ 2)
  intro s
  have hi (i : ι) : Integrable (fun x => (b i x) ^ 2) μ := by
    exact ((Lp.memLp (b i)).integrable_mul (Lp.memLp (b i))).congr
      (Filter.Eventually.of_forall (fun x => by simp only [Pi.mul_apply, pow_two]))
  have hsum : Integrable (fun x => ∑ i ∈ s, |t i| * (b i x) ^ 2) μ :=
    integrable_finsetSum _ (fun i _ => (hi i).const_mul _)
  have hle : ∀ᵐ x ∂μ, (∑ i ∈ s, |t i| * (b i x) ^ 2) ≤ R ^ 2 := by
    filter_upwards [hbound, hcoord] with x hx hc
    obtain ⟨hs, he⟩ := feature_absolute_energy t (fun i => b i x) (F x) hc
    calc
      (∑ i ∈ s, |t i| * (b i x) ^ 2) ≤ ∑' i, |t i| * (b i x) ^ 2 :=
        hs.sum_le_tsum s (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      _ = ‖F x‖ ^ 2 := he
      _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h := integral_mono_ae hsum (integrable_const (R ^ 2)) hle
  simpa only [integral_finsetSum _ (fun i _ => (hi i).const_mul _),
    integral_const_mul, integral_basis_sq, mul_one, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] using h
theorem spectral_trace_bounds [Countable ι]
    (K : Ω → Ω → ℝ) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (F : Ω → lp (fun _ : ι => ℝ) 2) (hF : AEStronglyMeasurable F μ)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ R)
    (hcoord : ∀ᵐ x ∂μ, ∀ i, F x i = Real.sqrt |t i| * b i x)
    (hrepresentation : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = ⟪spectralSign t (F z.1), F z.2⟫)
    (B : ℝ) (hK : ∀ᵐ z ∂μ.prod μ, 0 ≤ K z.1 z.2 ∧ K z.1 z.2 ≤ B) :
    0 ≤ (∑' i, t i) ∧ (∑' i, t i) ≤ B := by
  have habs := summable_abs_eigenvalues_of_feature b t F R hbound hcoord
  have hi (i : ι) : Integrable (fun x => t i * (b i x) ^ 2) μ := by
    exact (show Integrable (fun x => (b i x) ^ 2) μ by
      exact ((Lp.memLp (b i)).integrable_mul (Lp.memLp (b i))).congr
        (Filter.Eventually.of_forall (fun x => by simp only [Pi.mul_apply, pow_two]))).const_mul _
  have hnorm (i : ι) : (∫ x, ‖t i * (b i x) ^ 2‖ ∂μ) = |t i| := by
    simp_rw [norm_mul, Real.norm_eq_abs, abs_sq]
    rw [integral_const_mul, integral_basis_sq, mul_one]
  have htrace : (∑' i, t i) = ∫ x, (∑' i, t i * (b i x) ^ 2) ∂μ := by
    have h := integral_tsum_of_summable_integral_norm hi (by simpa only [hnorm] using habs)
    simpa only [integral_const_mul, integral_basis_sq, mul_one] using h
  have hdiag := spectral_diagonal_bounds K t (fun i => (b i : Ω → ℝ)) F hF
    hcoord hrepresentation B hK
  have hdiagEq : (fun x => ∑' i, t i * (b i x) ^ 2) =ᵐ[μ]
      (fun x => ⟪spectralSign t (F x), F x⟫) := by
    filter_upwards [hcoord] with x hc
    rw [spectralSign_inner_eq_tsum t (fun i => b i x) (fun i => b i x) (F x) (F x) hc hc]
    exact tsum_congr (fun i => by ring)
  have hdi : Integrable (fun x => ⟪spectralSign t (F x), F x⟫) μ := by
    exact (show MemLp (fun x => ⟪spectralSign t (F x), F x⟫) 1 μ from
      MemLp.of_bound (((spectralSign t).continuous.comp_aestronglyMeasurable hF).inner hF)
        (R ^ 2) (by
          filter_upwards [hbound] with x hx
          calc
            ‖⟪spectralSign t (F x), F x⟫‖ ≤ ‖spectralSign t (F x)‖ * ‖F x‖ :=
              norm_inner_le_norm _ _
            _ = ‖F x‖ * ‖F x‖ := by rw [(spectralSign t).norm_map]
            _ ≤ R * R := mul_le_mul hx hx (norm_nonneg _) hR
            _ = R ^ 2 := by ring)).integrable le_rfl
  rw [htrace]
  constructor
  · exact integral_nonneg_of_ae (hdiag.mono (fun _ hx => hx.1))
  · simpa using integral_mono_ae (hdi.congr hdiagEq.symm) (integrable_const B)
      (hdiag.mono (fun _ hx => hx.2))
theorem absolute_sum_le_twice_positive (t : ι → ℝ) (s : Finset ι)
    (hinside : ∀ i ∈ s, 0 ≤ t i) (houtside : ∀ i ∉ s, t i ≤ 0)
    (habs : Summable (fun i => |t i|)) (htrace : 0 ≤ ∑' i, t i) :
    (∑' i, |t i|) ≤ 2 * ∑ i ∈ s, t i := by
  classical
  let p : ι → ℝ := fun i => if i ∈ s then t i else 0
  have hpzero : ∀ i ∉ s, p i = 0 := fun i hi => by simp [p, hi]
  have hp : Summable p := summable_of_ne_finset_zero hpzero
  have ht : Summable t := summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using habs)
  have heq : (fun i => |t i|) = (fun i => 2 * p i - t i) := by
    funext i
    by_cases hi : i ∈ s
    · simp only [p, ite_eq_left hi, abs_of_nonneg (hinside i hi)]
      ring
    · simp [p, hi, abs_of_nonpos (houtside i hi)]
  rw [heq, (hp.mul_left 2).tsum_sub ht, tsum_mul_left, tsum_eq_sum hpzero]
  have hpsum : (∑ i ∈ s, p i) = ∑ i ∈ s, t i := by simp [p]
  rw [hpsum]
  linarith
theorem summable_spectral_abs_and_bound [Countable ι]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (s : Finset ι) (hinside : ∀ i ∈ s, 0 < t i) (houtside : ∀ i ∉ s, t i ≤ 0) :
    Summable (fun i => |t i|) ∧ (∑' i, |t i|) ≤ 2 * s.card * B := by
  obtain ⟨F, hF, hbound, hcoord, hrepresentation⟩ :=
    exists_bounded_spectral_feature K hB0 hK hB hK0 hsym b t heigen s hinside houtside
  have habs := summable_abs_eigenvalues_of_feature b t F _ hbound hcoord
  have htrace := spectral_trace_bounds K b t F hF _ (Real.sqrt_nonneg _) hbound hcoord
    hrepresentation B (by
      filter_upwards [hK0, hB] with z hz hb
      exact ⟨hz, (le_abs_self _).trans hb⟩)
  refine ⟨habs, (absolute_sum_le_twice_positive t s (fun i hi => (hinside i hi).le)
    houtside habs htrace.1).trans ?_⟩
  have ht (i : ι) : t i ≤ B := by
    have h := onL2_norm_le K hB0 hK hB (b i)
    change ‖operator K hB0 hK hB (b i)‖ ≤ B * ‖b i‖ at h
    rw [heigen i, norm_smul, b.orthonormal.norm_eq_one, mul_one, mul_one,
      Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hsum : (∑ i ∈ s, t i) ≤ s.card * B := by
    simpa using Finset.sum_le_sum (s := s) (fun i _ => ht i)
  nlinarith
end Erdos1017.KernelOperator
end
end
-- SpectralKernelPairing
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem integral_norm_rank_one_le_one (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (i : ι) :
    (∫ z : Ω × Ω, ‖b i z.1‖ * ‖b i z.2‖ ∂μ.prod μ) ≤ 1 := by
  rw [integral_prod_mul (μ := μ) (ν := μ) (fun x => ‖b i x‖) (fun x => ‖b i x‖)]
  have h := integral_norm_le_L2 (b i)
  rw [b.orthonormal.norm_eq_one] at h
  have hn : 0 ≤ ∫ x, ‖b i x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  nlinarith
theorem integral_norm_spectral_term_le
    (H : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hH : AEStronglyMeasurable (fun z : Ω × Ω => H z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖H z.1 z.2‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ) (i : ι) :
    (∫ z : Ω × Ω, ‖H z.1 z.2 * (t i * b i z.1 * b i z.2)‖ ∂μ.prod μ) ≤
      B * |t i| := by
  have hbi := (Lp.memLp (b i)).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hi : Integrable (fun z : Ω × Ω => H z.1 z.2 * (t i * b i z.1 * b i z.2))
      (μ.prod μ) := by
    convert (integrable_bilinear hH hB (b i) (b i)).const_mul (t i) using 1
    funext z
    ring
  have hm : Integrable (fun z : Ω × Ω => (B * |t i|) * (‖b i z.1‖ * ‖b i z.2‖))
      (μ.prod μ) := (hbi.norm.mul_prod hbi.norm).const_mul _
  calc
    (∫ z : Ω × Ω, ‖H z.1 z.2 * (t i * b i z.1 * b i z.2)‖ ∂μ.prod μ) ≤
        ∫ z : Ω × Ω, (B * |t i|) * (‖b i z.1‖ * ‖b i z.2‖) ∂μ.prod μ := by
      apply integral_mono_ae hi.norm hm
      filter_upwards [hB] with z hz
      simp only [norm_mul, Real.norm_eq_abs] at hz ⊢
      calc
        |H z.1 z.2| * (|t i| * |b i z.1| * |b i z.2|) ≤
            B * (|t i| * |b i z.1| * |b i z.2|) :=
          mul_le_mul_of_nonneg_right hz (by positivity)
        _ = B * |t i| * (|b i z.1| * |b i z.2|) := by ring
    _ = (B * |t i|) * ∫ z : Ω × Ω, ‖b i z.1‖ * ‖b i z.2‖ ∂μ.prod μ :=
      integral_const_mul _ _
    _ ≤ B * |t i| := by
      simpa using mul_le_mul_of_nonneg_left (integral_norm_rank_one_le_one b i)
        (mul_nonneg hB0 (abs_nonneg _))
theorem integral_spectral_pairing [Countable ι]
    (H K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hH : AEStronglyMeasurable (fun z : Ω × Ω => H z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖H z.1 z.2‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (ht : Summable (fun i => |t i|))
    (hrepresentation : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = ∑' i, t i * b i z.1 * b i z.2) :
    (∫ z : Ω × Ω, H z.1 z.2 * K z.1 z.2 ∂μ.prod μ) =
      ∑' i, t i * ⟪operator H hB0 hH hB (b i), b i⟫ := by
  have hi (i : ι) : Integrable
      (fun z : Ω × Ω => H z.1 z.2 * (t i * b i z.1 * b i z.2)) (μ.prod μ) := by
    convert (integrable_bilinear hH hB (b i) (b i)).const_mul (t i) using 1
    funext z
    ring
  have hs : Summable (fun i => ∫ z : Ω × Ω,
      ‖H z.1 z.2 * (t i * b i z.1 * b i z.2)‖ ∂μ.prod μ) :=
    (ht.mul_left B).of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
      (integral_norm_spectral_term_le H hB0 hH hB b t)
  calc
    (∫ z : Ω × Ω, H z.1 z.2 * K z.1 z.2 ∂μ.prod μ) =
        ∫ z : Ω × Ω, ∑' i, H z.1 z.2 * (t i * b i z.1 * b i z.2) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hrepresentation] with z hz
      rw [hz, tsum_mul_left]
    _ = ∑' i, ∫ z : Ω × Ω, H z.1 z.2 * (t i * b i z.1 * b i z.2) ∂μ.prod μ :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = ∑' i, t i * ⟪operator H hB0 hH hB (b i), b i⟫ := by
      apply tsum_congr
      intro i
      rw [operator_inner, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by ring)
theorem norm_basis_operator_inner_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E) (T : E →L[ℝ] E) (i : ι) :
    ‖⟪T (b i), b i⟫‖ ≤ ‖T‖ := by
  calc
    ‖⟪T (b i), b i⟫‖ ≤ ‖T (b i)‖ * ‖b i‖ := norm_inner_le_norm _ _
    _ ≤ ‖T‖ := by simpa only [b.orthonormal.norm_eq_one, mul_one] using T.le_opNorm (b i)
theorem norm_integral_spectral_pairing_le [Countable ι]
    (H K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hH : AEStronglyMeasurable (fun z : Ω × Ω => H z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖H z.1 z.2‖ ≤ B)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (ht : Summable (fun i => |t i|))
    (hrepresentation : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = ∑' i, t i * b i z.1 * b i z.2) :
    ‖∫ z : Ω × Ω, H z.1 z.2 * K z.1 z.2 ∂μ.prod μ‖ ≤
      ‖operator H hB0 hH hB‖ * ∑' i, |t i| := by
  let T := operator H hB0 hH hB
  have hle (i : ι) : ‖t i * ⟪T (b i), b i⟫‖ ≤ ‖T‖ * |t i| := by
    rw [norm_mul, Real.norm_eq_abs]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left
      (norm_basis_operator_inner_le b T i) (abs_nonneg (t i))
  have hs : Summable (fun i => ‖t i * ⟪T (b i), b i⟫‖) :=
    (ht.mul_left ‖T‖).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [integral_spectral_pairing H K hB0 hH hB b t ht hrepresentation]
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum hle (ht.mul_left ‖T‖)).trans_eq (tsum_mul_left))
theorem spectral_series_of_feature
    (K : Ω → Ω → ℝ) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (F : Ω → lp (fun _ : ι => ℝ) 2)
    (hcoord : ∀ᵐ x ∂μ, ∀ i, F x i = Real.sqrt |t i| * b i x)
    (hrepresentation : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = ⟪spectralSign t (F z.1), F z.2⟫) :
    ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = ∑' i, t i * b i z.1 * b i z.2 := by
  filter_upwards [hrepresentation, Measure.quasiMeasurePreserving_fst.ae hcoord,
    Measure.quasiMeasurePreserving_snd.ae hcoord] with z hz hx hy
  rw [hz]
  exact spectralSign_inner_eq_tsum t (fun i => b i z.1) (fun i => b i z.2)
    (F z.1) (F z.2) hx hy
end Erdos1017.KernelOperator
end
end
-- HilbertSchmidtControl
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem integrable_kernel_product
    (K L : Ω → Ω → ℝ) {B C : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun z : Ω × Ω => L z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hC : ∀ᵐ z ∂μ.prod μ, ‖L z.1 z.2‖ ≤ C) :
    Integrable (fun z : Ω × Ω => K z.1 z.2 * L z.1 z.2) (μ.prod μ) := by
  apply (show MemLp (fun z : Ω × Ω => K z.1 z.2 * L z.1 z.2) 1 (μ.prod μ) from
    MemLp.of_bound (hK.mul hL) (B * C) ?_).integrable le_rfl
  filter_upwards [hB, hC] with z hb hc
  rw [norm_mul]
  exact mul_le_mul hb hc (norm_nonneg _) hB0
theorem integral_sq_sub_le_operator_mul_spectral_sums [Countable ι] [Countable κ]
    (K L : Ω → Ω → ℝ) {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun z : Ω × Ω => L z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hC : ∀ᵐ z ∂μ.prod μ, ‖L z.1 z.2‖ ≤ C)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (c : HilbertBasis κ ℝ (Lp ℝ 2 μ)) (u : κ → ℝ)
    (ht : Summable (fun i => |t i|)) (hu : Summable (fun i => |u i|))
    (hKseries : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = ∑' i, t i * b i z.1 * b i z.2)
    (hLseries : ∀ᵐ z ∂μ.prod μ, L z.1 z.2 = ∑' i, u i * c i z.1 * c i z.2) :
    (∫ z : Ω × Ω, (K z.1 z.2 - L z.1 z.2) ^ 2 ∂μ.prod μ) ≤
      ‖operator K hB0 hK hB - operator L hC0 hL hC‖ *
        ((∑' i, |t i|) + ∑' i, |u i|) := by
  let H := fun x y => K x y - L x y
  have hH := hK.sub hL
  have hD := kernel_sub_bound hB hC
  have hD0 := add_nonneg hB0 hC0
  have hHK := integrable_kernel_product H K hD0 hH hK hD hB
  have hHL := integrable_kernel_product H L hD0 hH hL hD hC
  have hpk := norm_integral_spectral_pairing_le H K hD0 hH hD b t ht hKseries
  have hpl := norm_integral_spectral_pairing_le H L hD0 hH hD c u hu hLseries
  calc
    (∫ z : Ω × Ω, (K z.1 z.2 - L z.1 z.2) ^ 2 ∂μ.prod μ) =
        (∫ z : Ω × Ω, H z.1 z.2 * K z.1 z.2 ∂μ.prod μ) -
          ∫ z : Ω × Ω, H z.1 z.2 * L z.1 z.2 ∂μ.prod μ := by
      rw [← integral_sub hHK hHL]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by dsimp [H]; ring)
    _ ≤ ‖∫ z : Ω × Ω, H z.1 z.2 * K z.1 z.2 ∂μ.prod μ‖ +
        ‖∫ z : Ω × Ω, H z.1 z.2 * L z.1 z.2 ∂μ.prod μ‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [le_abs_self (∫ z : Ω × Ω, H z.1 z.2 * K z.1 z.2 ∂μ.prod μ),
        neg_le_abs (∫ z : Ω × Ω, H z.1 z.2 * L z.1 z.2 ∂μ.prod μ)]
    _ ≤ ‖operator H hD0 hH hD‖ * (∑' i, |t i|) +
        ‖operator H hD0 hH hD‖ * ∑' i, |u i| := add_le_add hpk hpl
    _ = ‖operator K hB0 hK hB - operator L hC0 hL hC‖ *
        ((∑' i, |t i|) + ∑' i, |u i|) := by
      rw [operator_sub K L hB0 hC0 hK hL hB hC]
      ring
theorem bounded_finite_positive_rank_hilbert_schmidt_control [Countable ι] [Countable κ]
    (K L : Ω → Ω → ℝ) {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun z : Ω × Ω => L z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hC : ∀ᵐ z ∂μ.prod μ, ‖L z.1 z.2‖ ≤ C)
    (hK0 : ∀ᵐ z ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hL0 : ∀ᵐ z ∂μ.prod μ, 0 ≤ L z.1 z.2)
    (hKsym : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (hLsym : ∀ᵐ z ∂μ.prod μ, L z.1 z.2 = L z.2 z.1)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (c : HilbertBasis κ ℝ (Lp ℝ 2 μ)) (u : κ → ℝ)
    (hKeigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (hLeigen : ∀ i, operator L hC0 hL hC (c i) = u i • c i)
    (s : Finset ι) (r : Finset κ)
    (hKinside : ∀ i ∈ s, 0 < t i) (hKoutside : ∀ i ∉ s, t i ≤ 0)
    (hLinside : ∀ i ∈ r, 0 < u i) (hLoutside : ∀ i ∉ r, u i ≤ 0) :
    (∫ z : Ω × Ω, (K z.1 z.2 - L z.1 z.2) ^ 2 ∂μ.prod μ) ≤
      ‖operator K hB0 hK hB - operator L hC0 hL hC‖ *
        ((∑' i, |t i|) + ∑' i, |u i|) := by
  obtain ⟨F, hF, hFR, hFcoord, hFrep⟩ := exists_bounded_spectral_feature
    K hB0 hK hB hK0 hKsym b t hKeigen s hKinside hKoutside
  obtain ⟨G, hG, hGR, hGcoord, hGrep⟩ := exists_bounded_spectral_feature
    L hC0 hL hC hL0 hLsym c u hLeigen r hLinside hLoutside
  exact integral_sq_sub_le_operator_mul_spectral_sums K L hB0 hC0 hK hL hB hC b t c u
    (summable_abs_eigenvalues_of_feature b t F _ hFR hFcoord)
    (summable_abs_eigenvalues_of_feature c u G _ hGR hGcoord)
    (spectral_series_of_feature K b t F hFcoord hFrep)
    (spectral_series_of_feature L c u G hGcoord hGrep)
end Erdos1017.KernelOperator
end
end
-- CappedSelectedTrace
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
theorem positive_basis_card_le_finrank {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E)
    [FiniteDimensional ℝ (positiveSpectralSubspace T)]
    (b : HilbertBasis ι ℝ E) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i)
    (s : Finset ι) (hinside : ∀ i ∈ s, 0 < t i) :
    s.card ≤ Module.finrank ℝ (positiveSpectralSubspace T) := by
  have hmem (i : s) : b i ∈ positiveSpectralSubspace T := by
    have hle : Module.End.eigenspace T.toLinearMap (t i) ≤ positiveSpectralSubspace T :=
      le_iSup_of_le (t i) (le_iSup_of_le (hinside i i.property) le_rfl)
    exact hle (Module.End.mem_eigenspace_iff.mpr (heigen i))
  let v : s → positiveSpectralSubspace T := fun i => ⟨b i, hmem i⟩
  have hv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (positiveSpectralSubspace T).subtype
    exact b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  simpa only [Fintype.card_coe] using hv.fintype_card_le_finrank
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
section
private theorem op_eq_aux (K : Ω → Ω → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (ha : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ A) (hb : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B) :
    KernelOperator.operator K hA hK ha = KernelOperator.operator K hB hK hb :=
  ContinuousLinearMap.ext (fun f => ext_inner_right ℝ (fun g =>
    (KernelOperator.operator_inner K hA hK ha f g).trans
      (KernelOperator.operator_inner K hB hK hb f g).symm))

variable (W : Model Ω μ) (m : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ B)


theorem shiftedOperator_eq_of_bound :
    shiftedOperator W m = KernelOperator.operator (shiftedKernel W m) hB
      (shiftedKernel_measurable W m) hbound :=
  op_eq_aux (shiftedKernel W m) (by positivity) hB
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hbound
end
theorem exists_shifted_spectral_sum [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (m : ℝ)
    (hmem : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4)
    (hfinite : FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)))
    (hindex : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 2) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ),
      (∀ i, shiftedOperator W m (b i) = t i • b i) ∧
      Summable (fun i => |t i|) ∧ (∑' i, |t i|) ≤ 16 := by
  classical
  let := hfinite
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hcompact : IsCompactOperator (shiftedOperator W m) :=
    KernelOperator.operator_isCompact _ _ _ _
  have hsymmetric : (shiftedOperator W m).toLinearMap.IsSymmetric :=
    KernelOperator.operator_symmetric _ _ _ _ hsym
  obtain ⟨ι, hcount, b, t, heigen⟩ := KernelOperator.exists_countable_eigen_hilbertBasis
    (shiftedOperator W m) hcompact hsymmetric
  let := hcount
  have hpositive := KernelOperator.finite_positive_basis_indices (shiftedOperator W m) b t heigen
  let s := hpositive.toFinset
  have hinside (i : ι) (hi : i ∈ s) : 0 < t i := hpositive.mem_toFinset.mp hi
  have houtside (i : ι) (hi : i ∉ s) : t i ≤ 0 :=
    le_of_not_gt (fun hp => hi (hpositive.mem_toFinset.mpr hp))
  have hcard : s.card ≤ 2 :=
    (KernelOperator.positive_basis_card_le_finrank (shiftedOperator W m) b t heigen s hinside).trans hindex
  have hbound : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel W m p.1 p.2‖ ≤ 4 := by
    filter_upwards [hmem] with p hp
    change ‖shiftedMoment W m p‖ ≤ 4
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedKernel W m p.1 p.2 := hmem.mono fun _ hp => hp.1
  have hfour := shiftedOperator_eq_of_bound W m (by norm_num : (0 : ℝ) ≤ 4) hbound
  have heigenFour (i : ι) : KernelOperator.operator (shiftedKernel W m) (by norm_num : (0 : ℝ) ≤ 4)
      (shiftedKernel_measurable W m) hbound (b i) = t i • b i := by
    rw [← hfour]
    exact heigen i
  obtain ⟨habs, hsum⟩ := KernelOperator.summable_spectral_abs_and_bound (shiftedKernel W m)
    (by norm_num : (0 : ℝ) ≤ 4) (shiftedKernel_measurable W m) hbound hnonneg hsym
    b t heigenFour s hinside houtside
  have hcardReal : (s.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  exact ⟨ι, hcount, b, t, heigen, habs, hsum.trans (by nlinarith)⟩
theorem exists_selected_capped_spectral_sum [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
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
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ≤ 2 ∧
      ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ),
        (∀ i, shiftedOperator V m (b i) = t i • b i) ∧
        Summable (fun i => |t i|) ∧ (∑' i, |t i|) ≤ 16 := by
  obtain ⟨V, m, ν, hV, hd, hc, hm, hdet, hmem, hcomp, hrow, hν, hfinite, hindex⟩ :=
    exists_selected_capped_kernel W hW hd0 hdhalf
  exact ⟨V, m, ν, hV, hd, hc, hm, hdet, hmem, hcomp, hrow, hν, hfinite, hindex,
    exists_shifted_spectral_sum V m hmem hfinite hindex⟩
end Erdos1017.CappedModel
end
end
-- KernelSpectralConvergence
section
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem integral_sq_sub_le_of_positive_rank
    (K L : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun z : Ω × Ω => L z.1 z.2) (μ.prod μ))
    (hKB : ∀ᵐ z ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hLB : ∀ᵐ z ∂μ.prod μ, ‖L z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hL0 : ∀ᵐ z ∂μ.prod μ, 0 ≤ L z.1 z.2)
    (hKsym : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (hLsym : ∀ᵐ z ∂μ.prod μ, L z.1 z.2 = L z.2 z.1)
    (hKfinite : FiniteDimensional ℝ (positiveSpectralSubspace (operator K hB0 hK hKB)))
    (hLfinite : FiniteDimensional ℝ (positiveSpectralSubspace (operator L hB0 hL hLB)))
    (r : ℕ)
    (hKrank : Module.finrank ℝ (positiveSpectralSubspace (operator K hB0 hK hKB)) ≤ r)
    (hLrank : Module.finrank ℝ (positiveSpectralSubspace (operator L hB0 hL hLB)) ≤ r) :
    (∫ z : Ω × Ω, (K z.1 z.2 - L z.1 z.2) ^ 2 ∂μ.prod μ) ≤
      ‖operator K hB0 hK hKB - operator L hB0 hL hLB‖ * (4 * (r : ℝ) * B) := by
  classical
  let := hKfinite
  let := hLfinite
  obtain ⟨ι, hι, b, t, hKeigen⟩ := exists_countable_eigen_hilbertBasis (operator K hB0 hK hKB)
    (operator_isCompact K hB0 hK hKB) (operator_symmetric K hB0 hK hKB hKsym)
  obtain ⟨κ, hκ, c, u, hLeigen⟩ := exists_countable_eigen_hilbertBasis (operator L hB0 hL hLB)
    (operator_isCompact L hB0 hL hLB) (operator_symmetric L hB0 hL hLB hLsym)
  let := hι
  let := hκ
  have hpositiveK := finite_positive_basis_indices (operator K hB0 hK hKB) b t hKeigen
  have hpositiveL := finite_positive_basis_indices (operator L hB0 hL hLB) c u hLeigen
  let s := hpositiveK.toFinset
  let q := hpositiveL.toFinset
  have hKinside : ∀ i ∈ s, 0 < t i := fun i hi => hpositiveK.mem_toFinset.mp hi
  have hLinside : ∀ i ∈ q, 0 < u i := fun i hi => hpositiveL.mem_toFinset.mp hi
  have hKoutside : ∀ i ∉ s, t i ≤ 0 :=
    fun i hi => le_of_not_gt (fun h => hi (hpositiveK.mem_toFinset.mpr h))
  have hLoutside : ∀ i ∉ q, u i ≤ 0 :=
    fun i hi => le_of_not_gt (fun h => hi (hpositiveL.mem_toFinset.mpr h))
  have hcardK : s.card ≤ r :=
    (positive_basis_card_le_finrank (operator K hB0 hK hKB) b t hKeigen s hKinside).trans hKrank
  have hcardL : q.card ≤ r :=
    (positive_basis_card_le_finrank (operator L hB0 hL hLB) c u hLeigen q hLinside).trans hLrank
  have hsumK := (summable_spectral_abs_and_bound K hB0 hK hKB hK0 hKsym b t hKeigen s hKinside hKoutside).2
  have hsumL := (summable_spectral_abs_and_bound L hB0 hL hLB hL0 hLsym c u hLeigen q hLinside hLoutside).2
  have hcardK' : (s.card : ℝ) ≤ r := by exact_mod_cast hcardK
  have hcardL' : (q.card : ℝ) ≤ r := by exact_mod_cast hcardL
  have hboundK := mul_le_mul_of_nonneg_right hcardK' (show 0 ≤ 2 * B by positivity)
  have hboundL := mul_le_mul_of_nonneg_right hcardL' (show 0 ≤ 2 * B by positivity)
  have hsum : (∑' i, |t i|) + (∑' i, |u i|) ≤ 4 * (r : ℝ) * B := by
    nlinarith only [hsumK, hsumL, hboundK, hboundL]
  exact (bounded_finite_positive_rank_hilbert_schmidt_control K L hB0 hB0 hK hL hKB hLB
    hK0 hL0 hKsym hLsym b t c u hKeigen hLeigen s q hKinside hKoutside hLinside hLoutside).trans
    (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
theorem tendsto_integral_sq_sub_of_positive_rank
    (K : ℕ → Ω → Ω → ℝ) (L : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : ∀ n, AEStronglyMeasurable (fun z : Ω × Ω => K n z.1 z.2) (μ.prod μ))
    (hL : AEStronglyMeasurable (fun z : Ω × Ω => L z.1 z.2) (μ.prod μ))
    (hKB : ∀ n, ∀ᵐ z ∂μ.prod μ, ‖K n z.1 z.2‖ ≤ B)
    (hLB : ∀ᵐ z ∂μ.prod μ, ‖L z.1 z.2‖ ≤ B)
    (hK0 : ∀ n, ∀ᵐ z ∂μ.prod μ, 0 ≤ K n z.1 z.2)
    (hL0 : ∀ᵐ z ∂μ.prod μ, 0 ≤ L z.1 z.2)
    (hKsym : ∀ n, ∀ᵐ z ∂μ.prod μ, K n z.1 z.2 = K n z.2 z.1)
    (hLsym : ∀ᵐ z ∂μ.prod μ, L z.1 z.2 = L z.2 z.1)
    (hKfinite : ∀ n, FiniteDimensional ℝ (positiveSpectralSubspace (operator (K n) hB0 (hK n) (hKB n))))
    (hLfinite : FiniteDimensional ℝ (positiveSpectralSubspace (operator L hB0 hL hLB)))
    (r : ℕ)
    (hKrank : ∀ n, Module.finrank ℝ (positiveSpectralSubspace (operator (K n) hB0 (hK n) (hKB n))) ≤ r)
    (hLrank : Module.finrank ℝ (positiveSpectralSubspace (operator L hB0 hL hLB)) ≤ r)
    (hop : Tendsto (fun n => ‖operator (K n) hB0 (hK n) (hKB n) - operator L hB0 hL hLB‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z : Ω × Ω, (K n z.1 z.2 - L z.1 z.2) ^ 2 ∂μ.prod μ) atTop (𝓝 0) := by
  have hscaled : Tendsto (fun n =>
      ‖operator (K n) hB0 (hK n) (hKB n) - operator L hB0 hL hLB‖ * (4 * (r : ℝ) * B)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hop.mul_const (4 * (r : ℝ) * B)
  exact squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => integral_sq_sub_le_of_positive_rank (K n) L hB0 (hK n) hL (hKB n) hLB
      (hK0 n) hL0 (hKsym n) hLsym (hKfinite n) hLfinite r (hKrank n) hLrank) hscaled
end Erdos1017.KernelOperator
end
end
-- CappedKernelConvergence
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.DecoratedKernel
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  [TopologicalSpace C] [OpensMeasurableSpace C]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem kernelCutNorm_moment_sub (W V : DecoratedKernel Ω C μ)
    (f : C(C, ℝ)) (hf : ∀ c, f c ∈ Set.Icc 0 1) :
    KernelOperator.kernelCutNorm (μ := μ) (fun x y => W.moment f (x, y) - V.moment f (x, y)) =
      Graphon.cutNormDiff (W.momentGraphon f f.continuous.stronglyMeasurable hf)
        (V.momentGraphon f f.continuous.stronglyMeasurable hf) := by
  have hnorm (U Z : Graphon Ω μ) :
      KernelOperator.kernelCutNorm (μ := μ) (KernelOperator.graphonDifference U Z) =
        Graphon.cutNormDiff U Z := rfl
  have hW := AEEqFun.coeFn_mk (μ := μ.prod μ) (W.moment f)
    (W.stronglyMeasurable_moment f.continuous.stronglyMeasurable).aestronglyMeasurable
  have hV := AEEqFun.coeFn_mk (μ := μ.prod μ) (V.moment f)
    (V.stronglyMeasurable_moment f.continuous.stronglyMeasurable).aestronglyMeasurable
  have heq : ∀ᵐ p : Ω × Ω ∂μ.prod μ,
      W.moment f p - V.moment f p =
        KernelOperator.graphonDifference (W.momentGraphon f f.continuous.stronglyMeasurable hf)
          (V.momentGraphon f f.continuous.stronglyMeasurable hf) p.1 p.2 := by
    filter_upwards [hW, hV] with p hp hq
    exact congrArg₂ (· - ·) hp.symm hq.symm
  exact (KernelOperator.kernelCutNorm_congr heq).trans (hnorm _ _)
theorem momentCutNorm_tendsto (W : ℕ → DecoratedKernel Ω C μ) (V : DecoratedKernel Ω C μ)
    (f : C(C, ℝ)) (hf : ∀ c, f c ∈ Set.Icc 0 1)
    (hcut : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff ((W n).momentGraphon f f.continuous.stronglyMeasurable hf)
        (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε) :
    Tendsto (fun n => KernelOperator.kernelCutNorm (μ := μ)
      (fun x y => (W n).moment f (x, y) - V.moment f (x, y))) atTop (𝓝 0) := by
  simp_rw [fun n => kernelCutNorm_moment_sub (W n) V f hf]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun _ => ha.trans_le (Graphon.cutNormDiff_nonneg _ _))
  · intro a ha
    obtain ⟨N, hN⟩ := hcut a ha
    exact (eventually_ge_atTop N).mono (fun n hn => hN n hn)
end Erdos1017.DecoratedKernel
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def adjacencyCutTest : C(CappedColor, ℝ) :=
  ⟨CappedColor.adjacency, CappedColor.continuous_adjacency⟩
def chargeCutTest : C(CappedColor, ℝ) :=
  ⟨fun c => (CappedColor.charge c + 3) / 4, by unfold CappedColor.charge; fun_prop⟩
theorem adjacencyCutTest_mem (c : CappedColor) : adjacencyCutTest c ∈ Set.Icc 0 1 :=
  CappedColor.adjacency_mem c
theorem chargeCutTest_mem (c : CappedColor) : chargeCutTest c ∈ Set.Icc 0 1 := by
  change (CappedColor.charge c + 3) / 4 ∈ Set.Icc 0 1
  constructor <;> linarith [(CappedColor.charge_mem c).1, (CappedColor.charge_mem c).2]
omit [IsProbabilityMeasure μ] in
theorem chargeKernel_sub_eq_moment_sub (W V : Model Ω μ) (x y : Ω) :
    chargeKernel W x y - chargeKernel V x y =
      4 * (W.moment chargeCutTest (x, y) - V.moment chargeCutTest (x, y)) := by
  have hm (U : Model Ω μ) : U.moment chargeCutTest (x, y) =
      (U.moment CappedColor.charge (x, y) + 3) / 4 := by
    dsimp only [DecoratedKernel.moment, chargeCutTest, ContinuousMap.coe_mk]
    rw [integral_div, integral_add (integrable_color_charge U (x, y)) (integrable_const 3)]
    simp
  rw [hm W, hm V]
  dsimp only [chargeKernel]
  ring
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem adjacencyOperator_tendsto_of_moment_cut
    (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (hcut : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff ((W n).momentGraphon adjacencyCutTest
        adjacencyCutTest.continuous.stronglyMeasurable adjacencyCutTest_mem)
        (V.momentGraphon adjacencyCutTest adjacencyCutTest.continuous.stronglyMeasurable adjacencyCutTest_mem) < ε) :
    Tendsto (fun n => adjacencyOperator (W n)) atTop (𝓝 (adjacencyOperator V)) := by
  have h := DecoratedKernel.momentCutNorm_tendsto W V adjacencyCutTest adjacencyCutTest_mem hcut
  exact KernelOperator.tendsto_operator_of_cutNorm (fun n => adjacencyKernel (W n)) (adjacencyKernel V)
    (by norm_num : (0 : ℝ) < 1) (fun n => adjacencyKernel_measurable (W n)) (adjacencyKernel_measurable V)
    (fun n => adjacencyKernel_bound (W n)) (adjacencyKernel_bound V)
    (fun n => adjacencyKernel_symm (W n)) (adjacencyKernel_symm V) h
theorem chargeOperator_tendsto_of_moment_cut
    (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (hcut : ∀ ε > 0, ∃ N, ∀ n ≥ N,
      Graphon.cutNormDiff ((W n).momentGraphon chargeCutTest
        chargeCutTest.continuous.stronglyMeasurable chargeCutTest_mem)
        (V.momentGraphon chargeCutTest chargeCutTest.continuous.stronglyMeasurable chargeCutTest_mem) < ε) :
    Tendsto (fun n => chargeOperator (W n)) atTop (𝓝 (chargeOperator V)) := by
  have h := DecoratedKernel.momentCutNorm_tendsto W V chargeCutTest chargeCutTest_mem hcut
  have heq (n : ℕ) : KernelOperator.kernelCutNorm (μ := μ)
      (fun x y => chargeKernel (W n) x y - chargeKernel V x y) =
        4 * KernelOperator.kernelCutNorm (μ := μ)
          (fun x y => (W n).moment chargeCutTest (x, y) - V.moment chargeCutTest (x, y)) := by
    simp_rw [chargeKernel_sub_eq_moment_sub]
    exact KernelOperator.kernelCutNorm_const_mul _ 4 (by norm_num)
  have hcharge : Tendsto (fun n => KernelOperator.kernelCutNorm (μ := μ)
      (fun x y => chargeKernel (W n) x y - chargeKernel V x y)) atTop (𝓝 0) := by
    simp_rw [heq]
    simpa only [mul_zero] using tendsto_const_nhds.mul h
  exact KernelOperator.tendsto_operator_of_cutNorm (fun n => chargeKernel (W n)) (chargeKernel V)
    (by norm_num : (0 : ℝ) < 3) (fun n => chargeKernel_measurable (W n)) (chargeKernel_measurable V)
    (fun n => chargeKernel_bound (W n)) (chargeKernel_bound V)
    (fun n => chargeKernel_symm (W n)) (chargeKernel_symm V) hcharge
theorem shiftedOperator_tendsto_of_moment_cut
    (W : ℕ → Model Ω μ) (V : Model Ω μ) (m : ℕ → ℝ) (m₀ : ℝ)
    (hcut : ∀ (f : C(CappedColor, ℝ)) (hf : ∀ c, f c ∈ Set.Icc 0 1) ε,
      0 < ε → ∃ N, ∀ n ≥ N,
        Graphon.cutNormDiff ((W n).momentGraphon f f.continuous.stronglyMeasurable hf)
          (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε)
    (hm : Tendsto m atTop (𝓝 m₀)) :
    Tendsto (fun n => shiftedOperator (W n) (m n)) atTop (𝓝 (shiftedOperator V m₀)) := by
  simp_rw [shiftedOperator_eq]
  exact (chargeOperator_tendsto_of_moment_cut W V (hcut chargeCutTest chargeCutTest_mem)).sub
    (hm.smul (adjacencyOperator_tendsto_of_moment_cut W V (hcut adjacencyCutTest adjacencyCutTest_mem)))
theorem shiftedKernel_sq_tendsto_of_moment_cut
    (W : ℕ → Model Ω μ) (V : Model Ω μ) (m : ℕ → ℝ) (m₀ : ℝ)
    (hcut : ∀ (f : C(CappedColor, ℝ)) (hf : ∀ c, f c ∈ Set.Icc 0 1) ε,
      0 < ε → ∃ N, ∀ n ≥ N,
        Graphon.cutNormDiff ((W n).momentGraphon f f.continuous.stronglyMeasurable hf)
          (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε)
    (hm : Tendsto m atTop (𝓝 m₀))
    (hWmem : ∀ n, ∀ᵐ p ∂μ.prod μ, shiftedMoment (W n) (m n) p ∈ Set.Icc 0 4)
    (hVmem : ∀ᵐ p ∂μ.prod μ, shiftedMoment V m₀ p ∈ Set.Icc 0 4)
    (hWfinite : ∀ n, FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (W n) (m n))))
    (hVfinite : FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator V m₀)))
    (r : ℕ)
    (hWrank : ∀ n, Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (W n) (m n))) ≤ r)
    (hVrank : Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator V m₀)) ≤ r) :
    Tendsto (fun n => ∫ p : Ω × Ω,
      (shiftedKernel (W n) (m n) p.1 p.2 - shiftedKernel V m₀ p.1 p.2) ^ 2 ∂μ.prod μ)
      atTop (𝓝 0) := by
  have hWbound (n : ℕ) : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel (W n) (m n) p.1 p.2‖ ≤ 4 := by
    filter_upwards [hWmem n] with p hp
    change ‖shiftedMoment (W n) (m n) p‖ ≤ 4
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hVbound : ∀ᵐ p ∂μ.prod μ, ‖shiftedKernel V m₀ p.1 p.2‖ ≤ 4 := by
    filter_upwards [hVmem] with p hp
    change ‖shiftedMoment V m₀ p‖ ≤ 4
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have heq (n : ℕ) := shiftedOperator_eq_of_bound (W n) (m n) (by norm_num : (0 : ℝ) ≤ 4) (hWbound n)
  have heqV := shiftedOperator_eq_of_bound V m₀ (by norm_num : (0 : ℝ) ≤ 4) hVbound
  have hop := tendsto_iff_norm_sub_tendsto_zero.mp (shiftedOperator_tendsto_of_moment_cut W V m m₀ hcut hm)
  have hop' : Tendsto (fun n =>
      ‖KernelOperator.operator (shiftedKernel (W n) (m n)) (by norm_num : (0 : ℝ) ≤ 4)
          (shiftedKernel_measurable (W n) (m n)) (hWbound n) -
        KernelOperator.operator (shiftedKernel V m₀) (by norm_num : (0 : ℝ) ≤ 4)
          (shiftedKernel_measurable V m₀) hVbound‖) atTop (𝓝 0) := by
    simpa only [← heq, ← heqV] using hop
  apply KernelOperator.tendsto_integral_sq_sub_of_positive_rank
    (fun n => shiftedKernel (W n) (m n)) (shiftedKernel V m₀) (by norm_num : (0 : ℝ) ≤ 4)
    (fun n => shiftedKernel_measurable (W n) (m n)) (shiftedKernel_measurable V m₀)
    hWbound hVbound
    (fun n => (hWmem n).mono (fun _ hp => hp.1)) (hVmem.mono (fun _ hp => hp.1))
    (fun n => (shiftedMoment_symm (W n) (m n)).mono (fun _ hp => hp.symm))
    ((shiftedMoment_symm V m₀).mono (fun _ hp => hp.symm))
    (fun n => by rw [← heq n]; exact hWfinite n) (by rw [← heqV]; exact hVfinite)
    r (fun n => by rw [← heq n]; exact hWrank n) (by rw [← heqV]; exact hVrank) hop'
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
theorem exists_aligned_operator_limit (W : ℕ → Model Ω μ) :
    ∃ (V : Model Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ),
        let A := fun n => (W (φ n)).pullback (e n) (he n)
        Tendsto (fun n => (A n).jointLaw) atTop (𝓝 V.jointLaw) ∧
        (∀ (f : C(CappedColor, ℝ)) (hf : ∀ c, f c ∈ Set.Icc 0 1) ε,
          0 < ε → ∃ N, ∀ n ≥ N,
            Graphon.cutNormDiff ((A n).momentGraphon f f.continuous.stronglyMeasurable hf)
              (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε) ∧
        Tendsto (fun n => adjacencyOperator (A n)) atTop (𝓝 (adjacencyOperator V)) ∧
        Tendsto (fun n => chargeOperator (A n)) atTop (𝓝 (chargeOperator V)) ∧
        ∀ (m : ℕ → ℝ) (m₀ : ℝ), Tendsto m atTop (𝓝 m₀) →
          Tendsto (fun n => shiftedOperator (A n) (m n)) atTop (𝓝 (shiftedOperator V m₀)) := by
  have : Nonempty CappedColor := ⟨CappedColor.absent⟩
  obtain ⟨V, φ, hφ, e, he, hweak, hcut⟩ := DecoratedKernel.compact_moments W
  let A := fun n => (W (φ n)).pullback (e n) (he n)
  have hcut' : ∀ (f : C(CappedColor, ℝ)) (hf : ∀ c, f c ∈ Set.Icc 0 1) ε,
      0 < ε → ∃ N, ∀ n ≥ N,
        Graphon.cutNormDiff ((A n).momentGraphon f f.continuous.stronglyMeasurable hf)
          (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε := by
    intro f hf ε hε
    simpa only [A, DecoratedKernel.momentGraphon_pullback] using hcut f hf ε hε
  exact ⟨V, φ, hφ, e, he, hweak, hcut',
    adjacencyOperator_tendsto_of_moment_cut A V (hcut' adjacencyCutTest adjacencyCutTest_mem),
    chargeOperator_tendsto_of_moment_cut A V (hcut' chargeCutTest chargeCutTest_mem),
    fun m m₀ hm => shiftedOperator_tendsto_of_moment_cut A V m m₀ hcut' hm⟩
theorem exists_aligned_shifted_operator_limit (W : ℕ → Model Ω μ) (m : ℕ → ℝ)
    (hm : ∀ n, m n ∈ Set.Icc (-3 : ℝ) 1) :
    ∃ (V : Model Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ) (m₀ : ℝ),
        m₀ ∈ Set.Icc (-3 : ℝ) 1 ∧
        let A := fun n => (W (φ n)).pullback (e n) (he n)
        Tendsto (fun n => (A n).jointLaw) atTop (𝓝 V.jointLaw) ∧
        (∀ (f : C(CappedColor, ℝ)) (hf : ∀ c, f c ∈ Set.Icc 0 1) ε,
          0 < ε → ∃ N, ∀ n ≥ N,
            Graphon.cutNormDiff ((A n).momentGraphon f f.continuous.stronglyMeasurable hf)
              (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε) ∧
        Tendsto (fun n => m (φ n)) atTop (𝓝 m₀) ∧
        Tendsto (fun n => shiftedOperator (A n) (m (φ n))) atTop (𝓝 (shiftedOperator V m₀)) := by
  obtain ⟨V, φ, hφ, e, he, hweak, hcut, _, _, _⟩ := exists_aligned_operator_limit W
  obtain ⟨m₀, hm₀, ψ, hψ, hmult⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-3 : ℝ) 1)).tendsto_subseq (fun n => hm (φ n))
  let A := fun n => (W (φ (ψ n))).pullback (e (ψ n)) (he (ψ n))
  have hcut' : ∀ (f : C(CappedColor, ℝ)) (hf : ∀ c, f c ∈ Set.Icc 0 1) ε,
      0 < ε → ∃ N, ∀ n ≥ N,
        Graphon.cutNormDiff ((A n).momentGraphon f f.continuous.stronglyMeasurable hf)
          (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε := by
    intro f hf ε hε
    obtain ⟨N, hN⟩ := hcut f hf ε hε
    exact ⟨N, fun n hn => hN (ψ n) (hn.trans (hψ.id_le n))⟩
  refine ⟨V, φ ∘ ψ, hφ.comp hψ, e ∘ ψ, (fun n => he (ψ n)), m₀, hm₀,
    hweak.comp hψ.tendsto_atTop, hcut', hmult, ?_⟩
  exact shiftedOperator_tendsto_of_moment_cut A V (m ∘ φ ∘ ψ) m₀ hcut' hmult
end Erdos1017.CappedModel
end
end
-- KernelReindexing
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def reindexL2 (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ e he) (by
    intro f
    refine ⟨Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e he) f, ?_⟩
    change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e he) f) = f
    have h := Lp.compMeasurePreserving_comp_apply f (MeasurePreserving.symm e he) he
    simpa only [e.symm_comp_self, Lp.compMeasurePreserving_id_apply] using h.symm)
theorem reindexL2_ae (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, reindexL2 e he f x = f (e x) :=
  Lp.coeFn_compMeasurePreserving f he
variable [IsProbabilityMeasure μ]
def reindexKernel (K : Ω → Ω → ℝ) (e : Ω ≃ᵐ Ω) : Ω → Ω → ℝ :=
  fun x y => K (e x) (e y)
theorem reindexKernel_measurable (K : Ω → Ω → ℝ) (e : Ω ≃ᵐ Ω)
    (he : MeasurePreserving e μ μ)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ)) :
    AEStronglyMeasurable (fun p : Ω × Ω => reindexKernel K e p.1 p.2) (μ.prod μ) :=
  hK.comp_measurePreserving (he.prod he)
theorem reindexKernel_bound (K : Ω → Ω → ℝ) (e : Ω ≃ᵐ Ω)
    (he : MeasurePreserving e μ μ) {B : ℝ}
    (hB : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B) :
    ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖reindexKernel K e p.1 p.2‖ ≤ B :=
  (he.prod he).quasiMeasurePreserving.ae hB
theorem operator_reindex_intertwines
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) (f : Lp ℝ 2 μ) :
    operator (reindexKernel K e) hB0 (reindexKernel_measurable K e he hK)
        (reindexKernel_bound K e he hB) (reindexL2 e he f) =
      reindexL2 e he (operator K hB0 hK hB f) := by
  apply ext_inner_right ℝ
  intro g
  obtain ⟨g, rfl⟩ := (reindexL2 e he).surjective g
  rw [(reindexL2 e he).inner_map_map, operator_inner, operator_inner]
  calc
    _ = ∫ p : Ω × Ω, K (e p.1) (e p.2) * f (e p.2) * g (e p.1) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (reindexL2_ae e he g),
        Measure.quasiMeasurePreserving_snd.ae (reindexL2_ae e he f)] with p hp hq
      rw [hp, hq]
      rfl
    _ = _ := (he.prod he).integral_comp (e.prodCongr e).measurableEmbedding
      (fun p : Ω × Ω => K p.1 p.2 * f p.2 * g p.1)
theorem operator_reindex_conjugate
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) (f : Lp ℝ 2 μ) :
    operator (reindexKernel K e) hB0 (reindexKernel_measurable K e he hK)
        (reindexKernel_bound K e he hB) f =
      reindexL2 e he (operator K hB0 hK hB ((reindexL2 e he).symm f)) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    operator_reindex_intertwines K hB0 hK hB e he ((reindexL2 e he).symm f)
section PositiveSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem eigenspace_map_of_intertwines (S T : E →L[ℝ] E) (e : E ≃ₗ[ℝ] E)
    (h : ∀ x, S (e x) = e (T x)) (a : ℝ) :
    (Module.End.eigenspace T.toLinearMap a).map e.toLinearMap = Module.End.eigenspace S.toLinearMap a := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' : T x = a • x := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    exact (h x).trans ((congrArg e hx').trans (e.map_smul a x))
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hy' : S y = a • y := Module.End.mem_eigenspace_iff.mp hy
    apply Module.End.mem_eigenspace_iff.mpr
    apply e.injective
    exact (h (e.symm y)).symm.trans ((congrArg S (e.apply_symm_apply y)).trans
      (hy'.trans (by rw [map_smul, e.apply_symm_apply])))
theorem positiveSpectralSubspace_map_of_intertwines (S T : E →L[ℝ] E) (e : E ≃ₗ[ℝ] E)
    (h : ∀ x, S (e x) = e (T x)) :
    (positiveSpectralSubspace T).map e.toLinearMap = positiveSpectralSubspace S := by
  simp only [positiveSpectralSubspace, Submodule.map_iSup, eigenspace_map_of_intertwines S T e h]
def positiveSubspaceEquivOfIntertwines (S T : E →L[ℝ] E) (e : E ≃ₗ[ℝ] E)
    (h : ∀ x, S (e x) = e (T x)) : positiveSpectralSubspace T ≃ₗ[ℝ] positiveSpectralSubspace S :=
  e.ofSubmodules _ _ (positiveSpectralSubspace_map_of_intertwines S T e h)
theorem finiteDimensional_positive_of_intertwines (S T : E →L[ℝ] E) (e : E ≃ₗ[ℝ] E)
    (h : ∀ x, S (e x) = e (T x))
    [FiniteDimensional ℝ (positiveSpectralSubspace T)] :
    FiniteDimensional ℝ (positiveSpectralSubspace S) := by
  let f := positiveSubspaceEquivOfIntertwines S T e h
  exact FiniteDimensional.of_injective f.symm.toLinearMap f.symm.injective
theorem finrank_positive_eq_of_intertwines (S T : E →L[ℝ] E) (e : E ≃ₗ[ℝ] E)
    (h : ∀ x, S (e x) = e (T x)) :
    Module.finrank ℝ (positiveSpectralSubspace S) = Module.finrank ℝ (positiveSpectralSubspace T) :=
  (positiveSubspaceEquivOfIntertwines S T e h).finrank_eq.symm
end PositiveSubspace
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem shiftedOperator_pullback_intertwines (W : Model Ω μ) (m : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) (f : Lp ℝ 2 μ) :
    shiftedOperator (W.pullback e he) m (KernelOperator.reindexL2 e he f) =
      KernelOperator.reindexL2 e he (shiftedOperator W m f) := by
  exact KernelOperator.operator_reindex_intertwines (shiftedKernel W m) (by positivity)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) e he f
theorem finiteDimensional_positive_shiftedOperator_pullback (W : Model Ω μ) (m : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ)
    [FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))] :
    FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator (W.pullback e he) m)) :=
  KernelOperator.finiteDimensional_positive_of_intertwines _ _ (KernelOperator.reindexL2 e he).toLinearEquiv
    (shiftedOperator_pullback_intertwines W m e he)
theorem finrank_positive_shiftedOperator_pullback (W : Model Ω μ) (m : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) :
    Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator (W.pullback e he) m)) =
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) :=
  KernelOperator.finrank_positive_eq_of_intertwines _ _ (KernelOperator.reindexL2 e he).toLinearEquiv
    (shiftedOperator_pullback_intertwines W m e he)
theorem shifted_row_pullback (W : Model Ω μ) (m ν : ℝ)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) :
    ∀ᵐ x ∂μ, (∫ y, shiftedKernel (W.pullback e he) m x y ∂μ) = ν := by
  filter_upwards [he.quasiMeasurePreserving.ae hrow] with x hx
  change (∫ y, shiftedKernel W m (e x) (e y) ∂μ) = ν
  rw [he.integral_comp' (fun y => shiftedKernel W m (e x) y)]
  exact hx
end Erdos1017.CappedModel
end
end
-- KernelPositiveIndexStability
section
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem quadratic_sub_abs_le (S T : E →L[ℝ] E) (x : E) :
    |⟪S x, x⟫ - ⟪T x, x⟫| ≤ ‖S - T‖ * ‖x‖ ^ 2 := by
  calc
    _ = ‖⟪(S - T) x, x⟫‖ := by rw [sub_apply, inner_sub_left, Real.norm_eq_abs]
    _ ≤ ‖(S - T) x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (‖S - T‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right ((S - T).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring
theorem positive_quadratic_subspace_coercive (T : E →L[ℝ] E) (W : Submodule ℝ E)
    [FiniteDimensional ℝ W]
    (hpositive : ∀ x ∈ W, x ≠ 0 → 0 < ⟪T x, x⟫) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  rcases subsingleton_or_nontrivial W with htrivial | hnontrivial
  · let := htrivial
    refine ⟨1, by norm_num, ?_⟩
    intro x hx
    have hx0 : x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0)
    simp [hx0]
  · let := hnontrivial
    have hne : (Metric.sphere (0 : W) 1).Nonempty := NormedSpace.sphere_nonempty.mpr (by norm_num)
    have hcont : Continuous (fun x : W => ⟪T (x : E), (x : E)⟫) := by fun_prop
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn hne hcont.continuousOn
    have hunorm : ‖(u : E)‖ = 1 := by
      change ‖u‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using hu
    have hu0 : (u : E) ≠ 0 := by intro hz; rw [hz, norm_zero] at hunorm; norm_num at hunorm
    refine ⟨⟪T (u : E), (u : E)⟫, hpositive u u.property hu0, ?_⟩
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let v : W := ‖x‖⁻¹ • (⟨x, hx⟩ : W)
    have hvnorm : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ hnorm.ne'
    have hv : v ∈ Metric.sphere (0 : W) 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hvnorm
    have h := hmin hv
    change ⟪T (u : E), (u : E)⟫ ≤ ⟪T (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫ at h
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h
    have hscaled := mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖)
    field_simp [hnorm.ne'] at hscaled
    nlinarith
theorem positive_quadratic_subspace_persists (T : E →L[ℝ] E) (W : Submodule ℝ E)
    [FiniteDimensional ℝ W]
    (hpositive : ∀ x ∈ W, x ≠ 0 → 0 < ⟪T x, x⟫) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : E →L[ℝ] E, ‖S - T‖ < c →
      ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ ⟪S x, x⟫ := by
  obtain ⟨c, hc, hcoercive⟩ := positive_quadratic_subspace_coercive T W hpositive
  refine ⟨c / 2, by positivity, ?_⟩
  intro S hS x hx
  have hdiff := (abs_le.mp (quadratic_sub_abs_le S T x)).1
  have hbound := mul_le_mul_of_nonneg_right hS.le (sq_nonneg ‖x‖)
  have hq := hcoercive x hx
  nlinarith
theorem quadratic_nonpos_on_positive_orthogonal [CompleteSpace E]
    (T : E →L[ℝ] E) (hcompact : IsCompactOperator T)
    (hsym : T.toLinearMap.IsSymmetric)
    [FiniteDimensional ℝ (positiveSpectralSubspace T)]
    (x : E) (hx : x ∈ (positiveSpectralSubspace T)ᗮ) : ⟪T x, x⟫ ≤ 0 := by
  classical
  obtain ⟨ι, b, t, heigen⟩ := exists_eigen_hilbertBasis T hcompact hsym
  have hpositive := finite_positive_basis_indices T b t heigen
  let s := hpositive.toFinset
  have houtside (i : ι) (hi : i ∉ s) : t i ≤ 0 :=
    le_of_not_gt (fun hp => hi (hpositive.mem_toFinset.mpr hp))
  have hzero (i : ι) (hi : i ∈ s) : ⟪b i, x⟫ = 0 := by
    have ht : 0 < t i := hpositive.mem_toFinset.mp hi
    have hle : Module.End.eigenspace T.toLinearMap (t i) ≤ positiveSpectralSubspace T :=
      le_iSup_of_le (t i) (le_iSup_of_le ht le_rfl)
    exact (Submodule.mem_orthogonal _ _).mp hx (b i)
      (hle (Module.End.mem_eigenspace_iff.mpr (heigen i)))
  have h := eigen_quadratic_le_finite_sum b T hsym t heigen s houtside x
  have hsum : (∑ i ∈ s, t i * ⟪b i, x⟫ ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hzero i hi]
    ring
  rwa [hsum] at h
theorem positive_subspace_finrank_le_index [CompleteSpace E]
    (T : E →L[ℝ] E) (hcompact : IsCompactOperator T)
    (hsym : T.toLinearMap.IsSymmetric)
    [FiniteDimensional ℝ (positiveSpectralSubspace T)]
    (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hpositive : ∀ x ∈ W, x ≠ 0 → 0 < ⟪T x, x⟫) :
    Module.finrank ℝ W ≤ Module.finrank ℝ (positiveSpectralSubspace T) := by
  let C : W →ₗ[ℝ] positiveSpectralSubspace T :=
    (positiveSpectralSubspace T).orthogonalProjectionOnto.toLinearMap.comp W.subtype
  have hzero (x : W) (hx : C x = 0) : x = 0 := by
    by_contra hx0
    have hxE : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hq := hpositive x x.property hxE
    change (positiveSpectralSubspace T).orthogonalProjectionOnto (x : E) = 0 at hx
    have horth := (Submodule.orthogonalProjectionOnto_eq_zero_iff).mp hx
    have hn := quadratic_nonpos_on_positive_orthogonal T hcompact hsym (x : E) horth
    linarith
  have hinj : Function.Injective C := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hxy, sub_self]
  exact LinearMap.finrank_le_finrank_of_injective hinj
theorem quadratic_pos_on_eigen_span {ι : Type*} [Fintype ι]
    (T : E →L[ℝ] E) (v : ι → E) (hv : Orthonormal ℝ v)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) (heigen : ∀ i, T (v i) = t i • v i)
    (x : E) (hx : x ∈ Submodule.span ℝ (Set.range v)) (hx0 : x ≠ 0) :
    0 < ⟪T x, x⟫ := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hnonzero : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    rw [← hc]
    simp only [h, zero_smul, Finset.sum_const_zero]
  have heq : ⟪T (∑ i, c i • v i), ∑ i, c i • v i⟫ = ∑ i, t i * (c i) ^ 2 := by
    simp only [map_sum, map_smul, heigen, smul_smul]
    rw [hv.inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [conj_trivial]
    ring
  rw [← hc, heq]
  apply Finset.sum_pos' (fun i _ => mul_nonneg (ht i).le (sq_nonneg _))
  obtain ⟨i, hi⟩ := hnonzero
  exact ⟨i, Finset.mem_univ _, mul_pos (ht i) (sq_pos_of_ne_zero hi)⟩
theorem symmetric_of_tendsto {T : E →L[ℝ] E} {S : ℕ → E →L[ℝ] E}
    (hlim : Filter.Tendsto S Filter.atTop (nhds T))
    (hsym : ∀ n, (S n).toLinearMap.IsSymmetric) : T.toLinearMap.IsSymmetric := by
  intro x y
  have hleft : Filter.Tendsto (fun n => ⟪S n x, y⟫) Filter.atTop (nhds ⟪T x, y⟫) :=
    (show Continuous (fun A : E →L[ℝ] E => ⟪A x, y⟫) by fun_prop).continuousAt.tendsto.comp hlim
  have hright : Filter.Tendsto (fun n => ⟪x, S n y⟫) Filter.atTop (nhds ⟪x, T y⟫) :=
    (show Continuous (fun A : E →L[ℝ] E => ⟪x, A y⟫) by fun_prop).continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique hleft (hright.congr' (Filter.Eventually.of_forall (fun n => (hsym n x y).symm)))
theorem positive_index_le_of_tendsto [CompleteSpace E]
    {T : E →L[ℝ] E} {S : ℕ → E →L[ℝ] E}
    (hlim : Filter.Tendsto S Filter.atTop (nhds T))
    (hcompact : ∀ n, IsCompactOperator (S n))
    (hsym : ∀ n, (S n).toLinearMap.IsSymmetric)
    (hfinite : ∀ n, FiniteDimensional ℝ (positiveSpectralSubspace (S n)))
    (k : ℕ) (hindex : ∀ n, Module.finrank ℝ (positiveSpectralSubspace (S n)) ≤ k) :
    FiniteDimensional ℝ (positiveSpectralSubspace T) ∧
      Module.finrank ℝ (positiveSpectralSubspace T) ≤ k := by
  classical
  have hcompactT := isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall hcompact)
  have hsymT := symmetric_of_tendsto hlim hsym
  obtain ⟨ι, b, t, heigen⟩ := exists_eigen_hilbertBasis T hcompactT hsymT
  have hcard (s : Finset ι) (hinside : ∀ i ∈ s, 0 < t i) : s.card ≤ k := by
    let v : s → E := fun i => b i
    have hv : Orthonormal ℝ v := b.orthonormal.comp _ Subtype.val_injective
    let W := Submodule.span ℝ (Set.range v)
    let _ : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range v)
    have hpos : ∀ x ∈ W, x ≠ 0 → 0 < ⟪T x, x⟫ :=
      quadratic_pos_on_eigen_span T v hv (fun i => t i) (fun i => hinside i i.property) (fun i => heigen i)
    obtain ⟨c, hc, hpersist⟩ := positive_quadratic_subspace_persists T W hpos
    have hnear : ∀ᶠ n in Filter.atTop, ‖S n - T‖ < c := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hlim) c hc
    obtain ⟨n, hn⟩ := hnear.exists
    let _ := hfinite n
    have hpositive : ∀ x ∈ W, x ≠ 0 → 0 < ⟪S n x, x⟫ := by
      intro x hx hx0
      exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx0))).trans_le (hpersist (S n) hn x hx)
    have hdim := (positive_subspace_finrank_le_index (S n) (hcompact n) (hsym n) W hpositive).trans (hindex n)
    have hdimW : Module.finrank ℝ W = s.card := by
      simpa only [W, Fintype.card_coe] using finrank_span_eq_card hv.linearIndependent
    rwa [hdimW] at hdim
  have hpositive : {i | 0 < t i}.Finite := by
    by_contra hinfinite
    obtain ⟨s, hs, hsize⟩ := Set.Infinite.exists_subset_card_eq hinfinite (k + 1)
    have hle := hcard s (fun i hi => hs hi)
    omega
  let s := hpositive.toFinset
  have houtside (i : ι) (hi : i ∉ s) : t i ≤ 0 :=
    le_of_not_gt (fun hp => hi (hpositive.mem_toFinset.mpr hp))
  have hsub : positiveSpectralSubspace T ≤ Submodule.span ℝ (↑(s.image b) : Set E) := by
    simpa only [Finset.coe_image] using positiveSpectralSubspace_le_finite_span T hsymT b t heigen s houtside
  have hfiniteT := Submodule.finiteDimensional_of_le hsub
  refine ⟨hfiniteT, ?_⟩
  exact (Submodule.finrank_mono hsub).trans
    ((finrank_span_finset_le_card (R := ℝ) (s.image b)).trans
      ((Finset.card_image_le).trans (hcard s (fun i hi => hpositive.mem_toFinset.mp hi))))
theorem exists_two_dimensional_positive_subspace [CompleteSpace E]
    (T : E →L[ℝ] E) (hcompact : IsCompactOperator T)
    (hsym : T.toLinearMap.IsSymmetric)
    (hindex : ¬(FiniteDimensional ℝ (positiveSpectralSubspace T) ∧
      Module.finrank ℝ (positiveSpectralSubspace T) ≤ 1)) :
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ Module.finrank ℝ W = 2 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ S : E →L[ℝ] E, ‖S - T‖ < c →
        ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ ⟪S x, x⟫ := by
  classical
  obtain ⟨ι, b, t, heigen⟩ := exists_eigen_hilbertBasis T hcompact hsym
  have hexists : ∃ s : Finset ι, s.card = 2 ∧ ∀ i ∈ s, 0 < t i := by
    by_cases hfinite : {i | 0 < t i}.Finite
    · let s := hfinite.toFinset
      have houtside (i : ι) (hi : i ∉ s) : t i ≤ 0 :=
        le_of_not_gt (fun hp => hi (hfinite.mem_toFinset.mpr hp))
      have hsub : positiveSpectralSubspace T ≤ Submodule.span ℝ (↑(s.image b) : Set E) := by
        simpa only [Finset.coe_image] using positiveSpectralSubspace_le_finite_span T hsym b t heigen s houtside
      have hdim : 2 ≤ s.card := by
        by_contra hsmall
        apply hindex
        refine ⟨Submodule.finiteDimensional_of_le hsub, ?_⟩
        exact (Submodule.finrank_mono hsub).trans
          ((finrank_span_finset_le_card (R := ℝ) (s.image b)).trans
            ((Finset.card_image_le).trans (by omega)))
      obtain ⟨u, hus, hucard⟩ := Finset.exists_subset_card_eq hdim
      exact ⟨u, hucard, fun i hi => hfinite.mem_toFinset.mp (hus hi)⟩
    · obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hfinite 2
      exact ⟨s, hcard, fun i hi => hs hi⟩
  obtain ⟨s, hcard, hinside⟩ := hexists
  let v : s → E := fun i => b i
  have hv : Orthonormal ℝ v := b.orthonormal.comp _ Subtype.val_injective
  let W := Submodule.span ℝ (Set.range v)
  let hfiniteW : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  have hdimW : Module.finrank ℝ W = 2 := by
    have h := finrank_span_eq_card hv.linearIndependent
    simpa only [W, Fintype.card_coe, hcard] using h
  have hpos : ∀ x ∈ W, x ≠ 0 → 0 < ⟪T x, x⟫ :=
    quadratic_pos_on_eigen_span T v hv (fun i => t i) (fun i => hinside i i.property) (fun i => heigen i)
  exact ⟨W, hfiniteW, hdimW, positive_quadratic_subspace_persists T W hpos⟩
theorem two_dimensional_positive_subspace_persists [CompleteSpace E]
    {T : E →L[ℝ] E} {S : ℕ → E →L[ℝ] E}
    (hlim : Filter.Tendsto S Filter.atTop (nhds T))
    (hcompact : IsCompactOperator T) (hsym : T.toLinearMap.IsSymmetric)
    (hindex : ¬(FiniteDimensional ℝ (positiveSpectralSubspace T) ∧
      Module.finrank ℝ (positiveSpectralSubspace T) ≤ 1)) :
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ Module.finrank ℝ W = 2 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
        ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ ⟪S n x, x⟫ := by
  obtain ⟨W, hfinite, hdim, c, hc, hpersist⟩ := exists_two_dimensional_positive_subspace T hcompact hsym hindex
  refine ⟨W, hfinite, hdim, c, hc, ?_⟩
  have hnear : ∀ᶠ n in Filter.atTop, ‖S n - T‖ < c := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hlim) c hc
  exact hnear.mono fun n hn => hpersist (S n) hn
end Erdos1017.KernelOperator
end
end
-- CappedShiftedLimit
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def shiftedIntervalViolation (m : ℝ) : C(CappedColor, ℝ) :=
  ⟨fun c => max (-shiftedColor m c) 0 + max (shiftedColor m c - 4) 0,
    ((continuous_shiftedColor m).neg.max continuous_const).add
      (((continuous_shiftedColor m).sub continuous_const).max continuous_const)⟩
theorem shiftedIntervalViolation_nonneg (m : ℝ) (c : CappedColor) :
    0 ≤ shiftedIntervalViolation m c := add_nonneg (le_max_right _ _) (le_max_right _ _)
theorem shiftedIntervalViolation_eq_zero (m : ℝ) (c : CappedColor) :
    shiftedIntervalViolation m c = 0 ↔ shiftedColor m c ∈ Set.Icc 0 4 := by
  change max (-shiftedColor m c) 0 + max (shiftedColor m c - 4) 0 = 0 ↔ _
  constructor
  · intro h
    have h₁ := le_max_left (-shiftedColor m c) 0
    have h₂ := le_max_left (shiftedColor m c - 4) 0
    have h₃ := le_max_right (-shiftedColor m c) 0
    have h₄ := le_max_right (shiftedColor m c - 4) 0
    constructor <;> linarith
  · intro h
    rw [max_eq_right (by linarith [h.1]), max_eq_right (by linarith [h.2])]
    norm_num
theorem shiftedColor_sub_abs_le (m m' : ℝ) (c : CappedColor) :
    |shiftedColor m c - shiftedColor m' c| ≤ |m - m'| := by
  have heq : shiftedColor m c - shiftedColor m' c =
      -(m - m') * CappedColor.adjacency c := by
    unfold shiftedColor
    ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (CappedColor.adjacency_mem c).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (CappedColor.adjacency_mem c).2
theorem shiftedIntervalViolation_le (m m' : ℝ) (c : CappedColor)
    (hc : shiftedColor m' c ∈ Set.Icc 0 4) :
    shiftedIntervalViolation m c ≤ 2 * |m - m'| := by
  have h := abs_le.mp (shiftedColor_sub_abs_le m m' c)
  change max (-shiftedColor m c) 0 + max (shiftedColor m c - 4) 0 ≤ _
  have h₁ : max (-shiftedColor m c) 0 ≤ |m - m'| :=
    max_le (by linarith [hc.1]) (abs_nonneg _)
  have h₂ : max (shiftedColor m c - 4) 0 ≤ |m - m'| :=
    max_le (by linarith [hc.2]) (abs_nonneg _)
  linarith
omit [IsProbabilityMeasure μ] in
theorem shiftedMoment_mem_of_color_mem (W : Model Ω μ) (m : ℝ)
    (hcolor : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c ∈ Set.Icc 0 4) :
    ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4 := by
  filter_upwards [hcolor] with p hp
  have hi : Integrable (shiftedColor m) (W.kernel p) :=
    Integrable.of_bound (continuous_shiftedColor m).aestronglyMeasurable (3 + ‖m‖)
      (Eventually.of_forall (shiftedColor_norm_le m))
  constructor
  · exact integral_nonneg_of_ae (hp.mono fun _ hc => hc.1)
  · change (∫ c, shiftedColor m c ∂W.kernel p) ≤ 4
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono_ae hi (integrable_const (4 : ℝ)) (hp.mono fun _ hc => hc.2)
theorem shifted_row_of_operator_limit (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (m : ℕ → ℝ) (m₀ : ℝ) (ν : ℕ → ℝ) (ν₀ : ℝ)
    (hop : Tendsto (fun n => shiftedOperator (W n) (m n)) atTop (𝓝 (shiftedOperator V m₀)))
    (hν : Tendsto ν atTop (𝓝 ν₀))
    (hrow : ∀ n, ∀ᵐ x ∂μ, (∫ y, shiftedKernel (W n) (m n) x y ∂μ) = ν n) :
    ∀ᵐ x ∂μ, (∫ y, shiftedKernel V m₀ x y ∂μ) = ν₀ := by
  let u := Lp.const 2 μ (1 : ℝ)
  have heigen (n : ℕ) : shiftedOperator (W n) (m n) u = ν n • u :=
    KernelOperator.constant_one_eigenvector_of_stationary _ (by positivity)
      (shiftedKernel_measurable (W n) (m n)) (shiftedKernel_bound (W n) (m n)) (ν n) (hrow n)
  have hleft : Tendsto (fun n => shiftedOperator (W n) (m n) u) atTop
      (𝓝 (shiftedOperator V m₀ u)) :=
    (show Continuous (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => T u) by fun_prop).continuousAt.tendsto.comp hop
  have hright : Tendsto (fun n => ν n • u) atTop (𝓝 (ν₀ • u)) := hν.smul_const u
  have hlim : shiftedOperator V m₀ u = ν₀ • u :=
    tendsto_nhds_unique hleft (by simpa only [heigen] using hright)
  exact KernelOperator.stationary_of_constant_one_eigenvector _ (by positivity)
    (shiftedKernel_measurable V m₀) (shiftedKernel_bound V m₀) ν₀ hlim
theorem positive_shifted_index_of_operator_limit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (m : ℕ → ℝ) (m₀ : ℝ)
    (hop : Tendsto (fun n => shiftedOperator (W n) (m n)) atTop (𝓝 (shiftedOperator V m₀)))
    (hfinite : ∀ n, FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (W n) (m n))))
    (r : ℕ) (hindex : ∀ n, Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (W n) (m n))) ≤ r) :
    FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m₀)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m₀)) ≤ r := by
  apply KernelOperator.positive_index_le_of_tendsto hop _ _ hfinite r hindex
  · intro n
    exact KernelOperator.operator_isCompact _ (by positivity)
      (shiftedKernel_measurable (W n) (m n)) (shiftedKernel_bound (W n) (m n))
  · intro n
    exact KernelOperator.operator_symmetric _ (by positivity)
      (shiftedKernel_measurable (W n) (m n)) (shiftedKernel_bound (W n) (m n))
      ((shiftedMoment_symm (W n) (m n)).mono fun _ hp => hp.symm)
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem shiftedColor_mem_of_jointLaw_limit (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (m : ℕ → ℝ) (m₀ : ℝ)
    (hweak : Tendsto (fun n => (W n).jointLaw) atTop (𝓝 V.jointLaw))
    (hm : Tendsto m atTop (𝓝 m₀))
    (hcolor : ∀ n, ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂(W n).kernel p, shiftedColor (m n) c ∈ Set.Icc 0 4) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂V.kernel p, shiftedColor m₀ c ∈ Set.Icc 0 4 := by
  let f := shiftedIntervalViolation m₀
  have hi (X : Model Ω μ) : Integrable (X.moment f) (μ.prod μ) :=
    integrable_bounded_moment X f f.continuous.stronglyMeasurable ‖f‖ f.norm_coe_le_norm
  have hn (X : Model Ω μ) (p : Ω × Ω) : 0 ≤ X.moment f p :=
    integral_nonneg (shiftedIntervalViolation_nonneg m₀)
  have hbound (n : ℕ) : (∫ p, (W n).moment f p ∂μ.prod μ) ≤ 2 * |m₀ - m n| := by
    have hp : ∀ᵐ p ∂μ.prod μ, (W n).moment f p ≤ 2 * |m₀ - m n| := by
      filter_upwards [hcolor n] with p hp
      have hif : Integrable f ((W n).kernel p) :=
        Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
          (Eventually.of_forall f.norm_coe_le_norm)
      change (∫ c, f c ∂(W n).kernel p) ≤ _
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono_ae hif (integrable_const (2 * |m₀ - m n|))
          (hp.mono fun c hc => shiftedIntervalViolation_le m₀ (m n) c hc)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono_ae (hi (W n)) (integrable_const (2 * |m₀ - m n|)) hp
  have hzlim : Tendsto (fun n => ∫ p, (W n).moment f p ∂μ.prod μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (hn (W n))) hbound
    simpa using (((tendsto_const_nhds : Tendsto (fun _ : ℕ => m₀) atTop (𝓝 m₀)).sub hm).abs.const_mul 2)
  have hz : (∫ p, V.moment f p ∂μ.prod μ) = 0 :=
    tendsto_nhds_unique (DecoratedKernel.integral_moment_tendsto_of_jointLaw W V hweak f) hzlim
  have hpzero := (integral_eq_zero_iff_of_nonneg (hn V) (hi V)).mp hz
  filter_upwards [hpzero] with p hp
  have hif : Integrable f (V.kernel p) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall f.norm_coe_le_norm)
  have hc := (integral_eq_zero_iff_of_nonneg (shiftedIntervalViolation_nonneg m₀) hif).mp hp
  exact hc.mono (fun c hc => (shiftedIntervalViolation_eq_zero m₀ c).mp hc)
end Erdos1017.CappedModel
end
end
-- CappedSelectedLimit
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem exists_selected_cap_limit
    (W : ℕ → Model Ω μ) (r : ℕ → ℕ) (m ν : ℕ → ℝ) (d c : ℝ)
    (hr : Tendsto r atTop atTop) (hW : ∀ n, IsMaximizer (r n) (W n))
    (hm : ∀ n, m n ∈ Set.Icc (-3 : ℝ) 1)
    (hdet : ∀ n, ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂(W n).kernel p,
      shiftedColor (m n) z = shiftedMoment (W n) (m n) p)
    (hmem : ∀ n, ∀ᵐ p ∂μ.prod μ, shiftedMoment (W n) (m n) p ∈ Set.Icc 0 4)
    (hrow : ∀ n, ∀ᵐ x ∂μ, (∫ y, shiftedKernel (W n) (m n) x y ∂μ) = ν n)
    (hfinite : ∀ n, FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (W n) (m n))))
    (hindex : ∀ n, Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (W n) (m n))) ≤ 2)
    (hd : Tendsto (fun n => density (W n)) atTop (𝓝 d))
    (hc : Tendsto (fun n => objective (W n)) atTop (𝓝 c)) :
    ∃ (V : Model Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ) (m₀ : ℝ),
        m₀ ∈ Set.Icc (-3 : ℝ) 1 ∧ FullFeasible V ∧ density V = d ∧ objective V = c ∧
        let A := fun n => (W (φ n)).pullback (e n) (he n)
        Tendsto (fun n => (A n).jointLaw) atTop (𝓝 V.jointLaw) ∧
        (∀ (f : C(CappedColor, ℝ)) (hf : ∀ z, f z ∈ Set.Icc 0 1) ε,
          0 < ε → ∃ N, ∀ n ≥ N,
            Graphon.cutNormDiff ((A n).momentGraphon f f.continuous.stronglyMeasurable hf)
              (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε) ∧
        Tendsto (fun n => m (φ n)) atTop (𝓝 m₀) ∧
        Tendsto (fun n => ν (φ n)) atTop (𝓝 (2 * (objective V - m₀ * density V))) ∧
        Tendsto (fun n => shiftedOperator (A n) (m (φ n))) atTop (𝓝 (shiftedOperator V m₀)) ∧
        (∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂V.kernel p, shiftedColor m₀ z ∈ Set.Icc 0 4) ∧
        (∀ᵐ p ∂μ.prod μ, shiftedMoment V m₀ p ∈ Set.Icc 0 4) ∧
        (∀ᵐ x ∂μ, (∫ y, shiftedKernel V m₀ x y ∂μ) = 2 * (objective V - m₀ * density V)) ∧
        FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m₀)) ∧
        Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m₀)) ≤ 2 ∧
        Tendsto (fun n => ∫ p : Ω × Ω,
          (shiftedKernel (A n) (m (φ n)) p.1 p.2 - shiftedKernel V m₀ p.1 p.2)^2 ∂μ.prod μ)
          atTop (𝓝 0) := by
  obtain ⟨V, φ, hφ, e, he, m₀, hm₀, hweak, hcut, hmult, hop⟩ :=
    exists_aligned_shifted_operator_limit W m hm
  let A := fun n => (W (φ n)).pullback (e n) (he n)
  have hfull : FullFeasible V := by
    intro s
    apply feasible_of_eventual_sampledTest_limit A V s
    · have hs := (hr.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop s)
      filter_upwards [hs] with n hn
      exact feasible_pullback (W (φ n)) (feasible_mono (hW (φ n)).1 hn) (e n) (he n)
    · intro n _ _
      exact continuousTestIntegral_tendsto_of_momentGraphonCut A V hcut n
        ⟨violation, continuous_violation n⟩
  have hdA : Tendsto (fun n => density (A n)) atTop (𝓝 (density V)) :=
    density_tendsto_of_jointLaw A V hweak
  have hcA : Tendsto (fun n => objective (A n)) atTop (𝓝 (objective V)) :=
    objective_tendsto_of_jointLaw A V hweak
  have hdV : density V = d := tendsto_nhds_unique hdA (by
    simpa only [A, density_pullback, Function.comp_def] using hd.comp hφ.tendsto_atTop)
  have hcV : objective V = c := tendsto_nhds_unique hcA (by
    simpa only [A, objective_pullback, Function.comp_def] using hc.comp hφ.tendsto_atTop)
  have hmemA (n : ℕ) : ∀ᵐ p ∂μ.prod μ, shiftedMoment (A n) (m (φ n)) p ∈ Set.Icc 0 4 :=
    ((he n).prod (he n)).quasiMeasurePreserving.ae (hmem (φ n))
  have hcolorA (n : ℕ) : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ z ∂(A n).kernel p, shiftedColor (m (φ n)) z ∈ Set.Icc 0 4 := by
    have h := ((he n).prod (he n)).quasiMeasurePreserving.ae (hdet (φ n))
    filter_upwards [h, hmemA n] with p hp hmp
    exact hp.mono (fun z hz => hz.symm ▸ hmp)
  have hcolorV := shiftedColor_mem_of_jointLaw_limit A V (fun n => m (φ n)) m₀ hweak hmult hcolorA
  have hmemV := shiftedMoment_mem_of_color_mem V m₀ hcolorV
  have hfiniteA (n : ℕ) : FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (A n) (m (φ n)))) := by
    let _ := hfinite (φ n)
    exact finiteDimensional_positive_shiftedOperator_pullback (W (φ n)) (m (φ n)) (e n) (he n)
  have hindexA (n : ℕ) : Module.finrank ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (A n) (m (φ n)))) ≤ 2 := by
    rw [finrank_positive_shiftedOperator_pullback]
    exact hindex (φ n)
  obtain ⟨hfiniteV, hindexV⟩ :=
    positive_shifted_index_of_operator_limit A V (fun n => m (φ n)) m₀ hop hfiniteA 2 hindexA
  have hν (n : ℕ) : ν (φ n) = 2 * (objective (A n) - m (φ n) * density (A n)) := by
    simpa only [A, objective_pullback, density_pullback] using
      shifted_stationary_value (W (φ n)) (m (φ n)) (ν (φ n)) (hrow (φ n))
  have hνlim : Tendsto (fun n => ν (φ n)) atTop
      (𝓝 (2 * (objective V - m₀ * density V))) := by
    simpa only [hν] using (hcA.sub (hmult.mul hdA)).const_mul 2
  have hrowV := shifted_row_of_operator_limit A V (fun n => m (φ n)) m₀
    (fun n => ν (φ n)) (2 * (objective V - m₀ * density V)) hop hνlim
    (fun n => shifted_row_pullback (W (φ n)) (m (φ n)) (ν (φ n)) (hrow (φ n)) (e n) (he n))
  refine ⟨V, φ, hφ, e, he, m₀, hm₀, hfull, hdV, hcV, hweak, hcut, hmult, hνlim, hop,
    hcolorV, hmemV, hrowV, hfiniteV, hindexV, ?_⟩
  exact shiftedKernel_sq_tendsto_of_moment_cut A V (fun n => m (φ n)) m₀ hcut hmult
    hmemA hmemV hfiniteA hfiniteV 2 hindexA hindexV
end Erdos1017.CappedModel
end
end
-- CappedDeterministicLimit
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem integrable_shiftedMoment_sq (W : Model Ω μ) (m : ℝ)
    (hmem : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4) :
    Integrable (fun p => (shiftedMoment W m p)^2) (μ.prod μ) := by
  apply Integrable.of_bound ((shiftedKernel_measurable W m).pow 2) 16
  filter_upwards [hmem] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (shiftedMoment W m p)^2 ≤ 16
  nlinarith [hp.1, hp.2, mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
theorem shiftedMoment_sq_integral_tendsto (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (m : ℕ → ℝ) (m₀ : ℝ)
    (hmem : ∀ n, ∀ᵐ p ∂μ.prod μ, shiftedMoment (W n) (m n) p ∈ Set.Icc 0 4)
    (hVmem : ∀ᵐ p ∂μ.prod μ, shiftedMoment V m₀ p ∈ Set.Icc 0 4)
    (hL2 : Tendsto (fun n => ∫ p, (shiftedMoment (W n) (m n) p - shiftedMoment V m₀ p)^2 ∂μ.prod μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p, (shiftedMoment (W n) (m n) p)^2 ∂μ.prod μ) atTop
      (𝓝 (∫ p, (shiftedMoment V m₀ p)^2 ∂μ.prod μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall := hL2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε^2 / 64))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨N, fun n hn => ?_⟩
  let f := shiftedMoment (W n) (m n)
  let g := shiftedMoment V m₀
  have hfs := integrable_shiftedMoment_sq (W n) (m n) (hmem n)
  have hgs := integrable_shiftedMoment_sq V m₀ hVmem
  have hq : Integrable (fun p => (f p - g p)^2) (μ.prod μ) := by
    apply Integrable.of_bound (((shiftedKernel_measurable (W n) (m n)).sub
      (shiftedKernel_measurable V m₀)).pow 2) 16
    filter_upwards [hmem n, hVmem] with p hp hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (shiftedMoment (W n) (m n) p - shiftedMoment V m₀ p)^2 ≤ 16
    have h₁ : 0 ≤ 4 - (shiftedMoment (W n) (m n) p - shiftedMoment V m₀ p) := by
      linarith [hp.2, hq.1]
    have h₂ : 0 ≤ 4 + (shiftedMoment (W n) (m n) p - shiftedMoment V m₀ p) := by
      linarith [hp.1, hq.2]
    nlinarith [mul_nonneg h₁ h₂]
  have hpoint : ∀ᵐ p ∂μ.prod μ, |f p^2 - g p^2| ≤ ε / 2 + (32 / ε) * (f p - g p)^2 := by
    filter_upwards [hmem n, hVmem] with p hp hq
    change shiftedMoment (W n) (m n) p ∈ Set.Icc 0 4 at hp
    change shiftedMoment V m₀ p ∈ Set.Icc 0 4 at hq
    have hp' : f p ∈ Set.Icc 0 4 := hp
    have hq' : g p ∈ Set.Icc 0 4 := hq
    rcases hp' with ⟨hf0, hf4⟩
    rcases hq' with ⟨hg0, hg4⟩
    have hfac : |f p^2 - g p^2| ≤ 8 * |f p - g p| := by
      rw [show f p^2 - g p^2 = (f p - g p) * (f p + g p) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ f p + g p)]
      nlinarith [abs_nonneg (f p - g p)]
    apply hfac.trans
    rw [show ε / 2 + (32 / ε) * (f p - g p)^2 =
      (ε^2 / 2 + 32 * (f p - g p)^2) / ε by field_simp]
    apply (le_div_iff₀ hε).2
    nlinarith [sq_nonneg (8 * |f p - g p| - ε), sq_abs (f p - g p)]
  have hbound := integral_mono_ae (hfs.sub hgs).abs
    ((integrable_const (ε / 2)).add (hq.const_mul (32 / ε))) hpoint
  change (∫ p, |f p^2 - g p^2| ∂μ.prod μ) ≤
    ∫ p, ε / 2 + (32 / ε) * (f p - g p)^2 ∂μ.prod μ at hbound
  rw [integral_add (integrable_const (ε / 2)) (hq.const_mul (32 / ε)), integral_const_mul] at hbound
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hbound
  rw [Real.dist_eq, ← integral_sub hfs hgs]
  apply lt_of_le_of_lt (le_trans abs_integral_le_integral_abs hbound)
  have hqsmall := hN n hn
  change (∫ p, (f p - g p)^2 ∂μ.prod μ) < ε^2 / 64 at hqsmall
  have hpos : 0 < 32 / ε := div_pos (by norm_num) hε
  have hmul := mul_lt_mul_of_pos_left hqsmall hpos
  have heq : (32 / ε) * (ε^2 / 64) = ε / 2 := by field_simp; ring
  rw [heq] at hmul
  linarith
def shiftedSquareTest (m : ℝ) : C(CappedColor, ℝ) :=
  ⟨fun z => (shiftedColor m z)^2, (continuous_shiftedColor m).pow 2⟩
theorem shiftedColor_sq_sub_abs_le (m m' : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1)
    (z : CappedColor) (hz : shiftedColor m' z ∈ Set.Icc 0 4) :
    |(shiftedColor m z)^2 - (shiftedColor m' z)^2| ≤ 10 * |m - m'| := by
  have hmabs : ‖m‖ ≤ 3 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hm.1, hm.2.trans (by norm_num)⟩
  have hs : |shiftedColor m z| ≤ 6 := by
    simpa only [Real.norm_eq_abs] using (shiftedColor_norm_le m z).trans (by linarith)
  have ht : |shiftedColor m' z| ≤ 4 := by rw [abs_of_nonneg hz.1]; exact hz.2
  have hsum : |shiftedColor m z + shiftedColor m' z| ≤ 10 :=
    (abs_add_le _ _).trans (by linarith)
  rw [show (shiftedColor m z)^2 - (shiftedColor m' z)^2 =
    (shiftedColor m z - shiftedColor m' z) * (shiftedColor m z + shiftedColor m' z) by ring, abs_mul]
  calc
    _ ≤ |shiftedColor m z - shiftedColor m' z| * 10 :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ ≤ _ := by nlinarith [shiftedColor_sub_abs_le m m' z]
omit [IsProbabilityMeasure μ] in
theorem shiftedSquareTest_moment_sub_abs_le (W : Model Ω μ) (m m₀ : ℝ)
    (hm₀ : m₀ ∈ Set.Icc (-3 : ℝ) 1)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p, shiftedColor m z = shiftedMoment W m p)
    (hmem : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4) :
    ∀ᵐ p ∂μ.prod μ, |W.moment (shiftedSquareTest m₀) p - (shiftedMoment W m p)^2| ≤ 10 * |m₀ - m| := by
  filter_upwards [hdet, hmem] with p hp hmp
  let f := shiftedSquareTest m₀
  have hif : Integrable f (W.kernel p) := Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)
  have heq : W.moment f p - (shiftedMoment W m p)^2 =
      ∫ z, f z - (shiftedMoment W m p)^2 ∂W.kernel p := by
    rw [integral_sub hif (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, DecoratedKernel.moment]
  rw [heq]
  have hbound : ∀ᵐ z ∂W.kernel p, ‖f z - (shiftedMoment W m p)^2‖ ≤ 10 * |m₀ - m| := by
    filter_upwards [hp] with z hz
    change |(shiftedColor m₀ z)^2 - (shiftedMoment W m p)^2| ≤ _
    rw [← hz]
    exact shiftedColor_sq_sub_abs_le m₀ m hm₀ z (hz.symm ▸ hmp)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound
omit [IsProbabilityMeasure μ] in
theorem shifted_variance_identity (W : Model Ω μ) (m : ℝ) (p : Ω × Ω) :
    (∫ z, (shiftedColor m z - shiftedMoment W m p)^2 ∂W.kernel p) =
      W.moment (shiftedSquareTest m) p - (shiftedMoment W m p)^2 := by
  let M := shiftedMoment W m p
  let f := shiftedSquareTest m
  have hi : Integrable (shiftedColor m) (W.kernel p) :=
    Integrable.of_bound (continuous_shiftedColor m).aestronglyMeasurable (3 + ‖m‖)
      (Eventually.of_forall (shiftedColor_norm_le m))
  have hisq : Integrable f (W.kernel p) := Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)
  calc
    _ = ∫ z, (f z - (2 * M) * shiftedColor m z) + M^2 ∂W.kernel p := by
      apply integral_congr_ae
      filter_upwards with z
      change (shiftedColor m z - M)^2 = (shiftedColor m z)^2 - (2 * M) * shiftedColor m z + M^2
      ring
    _ = _ := by
      rw [integral_add (f := fun z => f z - (2 * M) * shiftedColor m z) (g := fun _ => M^2)
        (hisq.sub (hi.const_mul (2 * M))) (integrable_const _),
        integral_sub (f := fun z => f z) (g := fun z => (2 * M) * shiftedColor m z)
          hisq (hi.const_mul (2 * M)), integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      change W.moment f p - (2 * M) * M + M^2 = W.moment f p - M^2
      ring
omit [IsProbabilityMeasure μ] in
theorem shifted_complementary_of_deterministic (W : Model Ω μ) (m : ℝ)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p, shiftedColor m z = shiftedMoment W m p) :
    ∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0 := by
  have hcolor (z : CappedColor) : (1 - CappedColor.adjacency z) * shiftedColor m z = 0 := by
    change (1 - z.val.1) * (z.val.2 - m * z.val.1) = 0
    rcases z.property with h | h
    · have h₁ : z.val.1 = 0 := h.1
      have h₂ : z.val.2 = 0 := h.2
      simp [h₁, h₂]
    · have h₁ : z.val.1 = 1 := h.1
      simp [h₁]
  filter_upwards [hdet] with p hp
  calc
    _ = ∫ z, (1 - CappedColor.adjacency z) * shiftedMoment W m p ∂W.kernel p := by
      rw [integral_mul_const, integral_sub (integrable_const _) (integrable_color_adjacency W p)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, DecoratedKernel.moment]
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hp] with z hz
      rw [← hz]
      exact hcolor z
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem shifted_deterministic_of_jointLaw_L2_limit (W : ℕ → Model Ω μ) (V : Model Ω μ)
    (m : ℕ → ℝ) (m₀ : ℝ) (hm₀ : m₀ ∈ Set.Icc (-3 : ℝ) 1)
    (hweak : Tendsto (fun n => (W n).jointLaw) atTop (𝓝 V.jointLaw))
    (hm : Tendsto m atTop (𝓝 m₀))
    (hdet : ∀ n, ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂(W n).kernel p,
      shiftedColor (m n) z = shiftedMoment (W n) (m n) p)
    (hmem : ∀ n, ∀ᵐ p ∂μ.prod μ, shiftedMoment (W n) (m n) p ∈ Set.Icc 0 4)
    (hVmem : ∀ᵐ p ∂μ.prod μ, shiftedMoment V m₀ p ∈ Set.Icc 0 4)
    (hL2 : Tendsto (fun n => ∫ p, (shiftedMoment (W n) (m n) p - shiftedMoment V m₀ p)^2 ∂μ.prod μ)
      atTop (𝓝 0)) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂V.kernel p, shiftedColor m₀ z = shiftedMoment V m₀ p := by
  let f := shiftedSquareTest m₀
  have hif (X : Model Ω μ) : Integrable (X.moment f) (μ.prod μ) :=
    integrable_bounded_moment X f f.continuous.stronglyMeasurable ‖f‖ f.norm_coe_le_norm
  have hisq (n : ℕ) := integrable_shiftedMoment_sq (W n) (m n) (hmem n)
  have hdiffbound (n : ℕ) :
      |(∫ p, (W n).moment f p ∂μ.prod μ) - (∫ p, (shiftedMoment (W n) (m n) p)^2 ∂μ.prod μ)| ≤
        10 * |m₀ - m n| := by
    rw [← integral_sub (hif (W n)) (hisq n)]
    have hb := shiftedSquareTest_moment_sub_abs_le (W n) (m n) m₀ hm₀ (hdet n) (hmem n)
    have hb' : ∀ᵐ p ∂μ.prod μ, ‖(W n).moment f p - (shiftedMoment (W n) (m n) p)^2‖ ≤ 10 * |m₀ - m n| := by
      simpa only [Real.norm_eq_abs] using hb
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb'
  have hdiffzero : Tendsto (fun n => (∫ p, (W n).moment f p ∂μ.prod μ) -
      (∫ p, (shiftedMoment (W n) (m n) p)^2 ∂μ.prod μ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) hdiffbound
    simpa using (((tendsto_const_nhds : Tendsto (fun _ : ℕ => m₀) atTop (𝓝 m₀)).sub hm).abs.const_mul 10)
  have hsecond := DecoratedKernel.integral_moment_tendsto_of_jointLaw W V hweak f
  have hsq := shiftedMoment_sq_integral_tendsto W V m m₀ hmem hVmem hL2
  have heq : (∫ p, V.moment f p ∂μ.prod μ) = ∫ p, (shiftedMoment V m₀ p)^2 ∂μ.prod μ :=
    sub_eq_zero.mp (tendsto_nhds_unique (hsecond.sub hsq) hdiffzero)
  have hiV := integrable_shiftedMoment_sq V m₀ hVmem
  have hvarnonneg (p : Ω × Ω) : 0 ≤ V.moment f p - (shiftedMoment V m₀ p)^2 := by
    rw [← shifted_variance_identity]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hvarzero : (∫ p, V.moment f p - (shiftedMoment V m₀ p)^2 ∂μ.prod μ) = 0 := by
    rw [integral_sub (hif V) hiV, heq, sub_self]
  have hpzero := (integral_eq_zero_iff_of_nonneg hvarnonneg ((hif V).sub hiV)).mp hvarzero
  filter_upwards [hpzero] with p hp
  have hinner : Integrable (fun z => (shiftedColor m₀ z - shiftedMoment V m₀ p)^2) (V.kernel p) := by
    let g : C(CappedColor, ℝ) :=
      ⟨fun z => (shiftedColor m₀ z - shiftedMoment V m₀ p)^2,
        ((continuous_shiftedColor m₀).sub continuous_const).pow 2⟩
    exact Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Eventually.of_forall g.norm_coe_le_norm)
  have hz : (∫ z, (shiftedColor m₀ z - shiftedMoment V m₀ p)^2 ∂V.kernel p) = 0 :=
    (shifted_variance_identity V m₀ p).trans hp
  have hc := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hinner).mp hz
  exact hc.mono (fun _ hc => sub_eq_zero.mp (sq_eq_zero_iff.mp hc))
end Erdos1017.CappedModel
end
end
