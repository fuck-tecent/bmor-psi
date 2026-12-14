import Conjectures.Erdos.P1017.Part018
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- FullStationaryCompactness
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
structure FullStationaryClass (d c : ℝ) (W : Model Ω μ) (m : ℝ) : Prop where
  full : FullFeasible W
  density_eq : density W = d
  objective_eq : objective W = c
  optimal : c = FractionalGraph.densityLimit d
  multiplier_mem : m ∈ Set.Icc (-3 : ℝ) 1
  deterministic : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p, shiftedColor m z = shiftedMoment W m p
  moment_mem : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4
  complementary : ∀ᵐ p ∂μ.prod μ,
    (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0
  stationary : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = 2 * (c - m * d)
  finite_positive : FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))
  index_le_two : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 2
def stationaryEnergy (W : Model Ω μ) (m : ℝ) : ℝ :=
  ∫ p : Ω × Ω, (shiftedMoment W m p) ^ 2 ∂μ.prod μ
theorem FullStationaryClass.energy_mem {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) : stationaryEnergy W m ∈ Set.Icc (0 : ℝ) 16 := by
  have hi := integrable_shiftedMoment_sq W m hW.moment_mem
  constructor
  · exact integral_nonneg (fun _ => sq_nonneg _)
  · have hle : ∀ᵐ p ∂μ.prod μ, (shiftedMoment W m p) ^ 2 ≤ 16 := by
      filter_upwards [hW.moment_mem] with p hp
      nlinarith [hp.1, hp.2, mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
    simpa only [stationaryEnergy, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono_ae hi (integrable_const (16 : ℝ)) hle
theorem FullStationaryClass.pullback {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) :
    FullStationaryClass d c (W.pullback e he) m := by
  have hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂(W.pullback e he).kernel p,
      shiftedColor m z = shiftedMoment (W.pullback e he) m p :=
    (he.prod he).quasiMeasurePreserving.ae hW.deterministic
  refine ⟨fun r => feasible_pullback W (hW.full r) e he, ?_, ?_, hW.optimal,
    hW.multiplier_mem, hdet, ?_, shifted_complementary_of_deterministic _ _ hdet,
    shifted_row_pullback W m _ hW.stationary e he, ?_, ?_⟩
  · rw [density_pullback]
    exact hW.density_eq
  · rw [objective_pullback]
    exact hW.objective_eq
  · exact (he.prod he).quasiMeasurePreserving.ae hW.moment_mem
  · let _ := hW.finite_positive
    exact finiteDimensional_positive_shiftedOperator_pullback W m e he
  · rw [finrank_positive_shiftedOperator_pullback]
    exact hW.index_le_two
theorem stationaryEnergy_pullback (W : Model Ω μ) (m : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) :
    stationaryEnergy (W.pullback e he) m = stationaryEnergy W m := by
  exact (he.prod he).integral_comp (e.prodCongr e).measurableEmbedding
    (fun p : Ω × Ω => (shiftedMoment W m p) ^ 2)
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem fullStationaryClass_nonempty (d : ℝ) (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (W : Model Ω μ) (m : ℝ), FullStationaryClass d (FractionalGraph.densityLimit d) W m := by
  obtain ⟨W, hW, hdW, hcW⟩ := exists_fullFeasible_at_density (μ := μ) d ⟨hd.1.le, hd.2.le⟩
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by rw [hdW, hcW]
  obtain ⟨V, m, ν, hV, _, hdV, hcV, hm, _, hdet, hmem, hcomp, hrow, hν, hfinite, hindex⟩ :=
    exists_selected_full_kernel W hW hopt (hdW.symm ▸ hd.1) (hdW.symm ▸ hd.2)
  have hdensity : density V = d := hdV.trans hdW
  have hobjective : objective V = FractionalGraph.densityLimit d := hcV.trans hcW
  refine ⟨V, m, hV, hdensity, hobjective, rfl, hm, hdet, hmem, hcomp, ?_, hfinite, hindex⟩
  rw [hν, hdensity, hobjective] at hrow
  exact hrow
theorem exists_aligned_fullStationary_limit (d c : ℝ)
    (W : ℕ → Model Ω μ) (m : ℕ → ℝ)
    (hclass : ∀ n, FullStationaryClass d c (W n) (m n)) :
    ∃ (V : Model Ω μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ (e : ℕ → Ω ≃ᵐ Ω) (he : ∀ n, MeasurePreserving (e n) μ μ) (m₀ : ℝ),
        FullStationaryClass d c V m₀ ∧
        let A := fun n => (W (φ n)).pullback (e n) (he n)
        Tendsto (fun n => (A n).jointLaw) atTop (𝓝 V.jointLaw) ∧
        (∀ (f : C(CappedColor, ℝ)) (hf : ∀ z, f z ∈ Set.Icc 0 1) ε,
          0 < ε → ∃ N, ∀ n ≥ N,
            Graphon.cutNormDiff ((A n).momentGraphon f f.continuous.stronglyMeasurable hf)
              (V.momentGraphon f f.continuous.stronglyMeasurable hf) < ε) ∧
        (∀ (k : ℕ) (F : C(CliquePair k → CappedColor, ℝ)),
          Tendsto (fun n => continuousTestIntegral (A n) k F) atTop
            (𝓝 (continuousTestIntegral V k F))) ∧
        Tendsto (fun n => m (φ n)) atTop (𝓝 m₀) ∧
        Tendsto (fun n => shiftedOperator (A n) (m (φ n))) atTop (𝓝 (shiftedOperator V m₀)) ∧
        Tendsto (fun n => ∫ p : Ω × Ω,
          (shiftedMoment (A n) (m (φ n)) p - shiftedMoment V m₀ p) ^ 2 ∂μ.prod μ)
          atTop (𝓝 0) ∧
        Tendsto (fun n => stationaryEnergy (W (φ n)) (m (φ n))) atTop
          (𝓝 (stationaryEnergy V m₀)) := by
  obtain ⟨V, φ, hφ, e, he, m₀, hm₀, hweak, hcut, hmult, hop⟩ :=
    exists_aligned_shifted_operator_limit W m (fun n => (hclass n).multiplier_mem)
  let A := fun n => (W (φ n)).pullback (e n) (he n)
  have hA (n : ℕ) : FullStationaryClass d c (A n) (m (φ n)) :=
    (hclass (φ n)).pullback (e n) (he n)
  have htests (k : ℕ) (F : C(CliquePair k → CappedColor, ℝ)) :
      Tendsto (fun n => continuousTestIntegral (A n) k F) atTop
        (𝓝 (continuousTestIntegral V k F)) :=
    continuousTestIntegral_tendsto_of_momentGraphonCut A V hcut k F
  have hfullV : FullFeasible V := by
    intro r
    apply feasible_of_continuousTestIntegral_tendsto A V r (fun n => (hA n).full r)
    intro k _ _
    exact htests k ⟨violation, continuous_violation k⟩
  have hdA (n : ℕ) : density (A n) = d := (hA n).density_eq
  have hcA (n : ℕ) : objective (A n) = c := (hA n).objective_eq
  have hdV : density V = d := tendsto_nhds_unique
    (density_tendsto_of_jointLaw A V hweak) (by
      simp only [hdA]
      exact tendsto_const_nhds)
  have hcV : objective V = c := tendsto_nhds_unique
    (objective_tendsto_of_jointLaw A V hweak) (by
      simp only [hcA]
      exact tendsto_const_nhds)
  have hcolorA (n : ℕ) : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂(A n).kernel p,
      shiftedColor (m (φ n)) z ∈ Set.Icc 0 4 := by
    filter_upwards [(hA n).deterministic, (hA n).moment_mem] with p hp hmp
    exact hp.mono (fun z hz => hz.symm ▸ hmp)
  have hcolorV := shiftedColor_mem_of_jointLaw_limit A V (fun n => m (φ n)) m₀ hweak hmult hcolorA
  have hmemV := shiftedMoment_mem_of_color_mem V m₀ hcolorV
  obtain ⟨hfiniteV, hindexV⟩ := positive_shifted_index_of_operator_limit A V
    (fun n => m (φ n)) m₀ hop (fun n => (hA n).finite_positive) 2 (fun n => (hA n).index_le_two)
  have hνlim : Tendsto (fun n => 2 * (c - m (φ n) * d)) atTop (𝓝 (2 * (c - m₀ * d))) :=
    (tendsto_const_nhds.sub (hmult.mul_const d)).const_mul 2
  have hrowV := shifted_row_of_operator_limit A V (fun n => m (φ n)) m₀
    (fun n => 2 * (c - m (φ n) * d)) (2 * (c - m₀ * d)) hop hνlim
    (fun n => (hA n).stationary)
  have hL2 : Tendsto (fun n => ∫ p : Ω × Ω,
      (shiftedMoment (A n) (m (φ n)) p - shiftedMoment V m₀ p) ^ 2 ∂μ.prod μ)
      atTop (𝓝 0) :=
    shiftedKernel_sq_tendsto_of_moment_cut A V (fun n => m (φ n)) m₀ hcut hmult
      (fun n => (hA n).moment_mem) hmemV (fun n => (hA n).finite_positive) hfiniteV
      2 (fun n => (hA n).index_le_two) hindexV
  have hdetV := shifted_deterministic_of_jointLaw_L2_limit A V (fun n => m (φ n)) m₀ hm₀
    hweak hmult (fun n => (hA n).deterministic) (fun n => (hA n).moment_mem) hmemV hL2
  have hclassV : FullStationaryClass d c V m₀ :=
    ⟨hfullV, hdV, hcV, (hclass 0).optimal, hm₀, hdetV, hmemV,
      shifted_complementary_of_deterministic V m₀ hdetV, hrowV, hfiniteV, hindexV⟩
  have hJ : Tendsto (fun n => stationaryEnergy (W (φ n)) (m (φ n))) atTop
      (𝓝 (stationaryEnergy V m₀)) := by
    have h := shiftedMoment_sq_integral_tendsto A V (fun n => m (φ n)) m₀
      (fun n => (hA n).moment_mem) hmemV hL2
    change Tendsto (fun n => stationaryEnergy (A n) (m (φ n))) atTop
      (𝓝 (stationaryEnergy V m₀)) at h
    simpa only [A, stationaryEnergy_pullback] using h
  exact ⟨V, φ, hφ, e, he, m₀, hclassV, hweak, hcut, htests, hmult, hop, hL2, hJ⟩
theorem exists_fullStationary_limit_of_scalar_limits (d c : ℝ)
    (W : ℕ → Model Ω μ) (m : ℕ → ℝ)
    (hclass : ∀ n, FullStationaryClass d c (W n) (m n))
    (m₀ J₀ : ℝ) (hm : Tendsto m atTop (𝓝 m₀))
    (hJ : Tendsto (fun n => stationaryEnergy (W n) (m n)) atTop (𝓝 J₀)) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m₀ ∧ stationaryEnergy V m₀ = J₀ := by
  obtain ⟨V, φ, hφ, e, he, m', hV, _, _, _, hmult, _, _, henergy⟩ :=
    exists_aligned_fullStationary_limit d c W m hclass
  have hm' : m' = m₀ := tendsto_nhds_unique hmult (hm.comp hφ.tendsto_atTop)
  have hJ' : stationaryEnergy V m' = J₀ := tendsto_nhds_unique henergy (hJ.comp hφ.tendsto_atTop)
  exact ⟨V, hm' ▸ hV, hm' ▸ hJ'⟩
end Erdos1017.CappedModel
end
end
-- FullStrictGapStructure
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem full_regular_of_strict_benchmark_gap (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < objective W) :
    Variation.weightFirstVariation (adjacencyOperator W) ≠ 0 := by
  intro hsingular
  let V := averaged W
  have hV : FullFeasible V := fullFeasible_averaged W hW
  have hdV : density V = density W := density_averaged W
  have hcV : objective V = objective W := objective_averaged W
  have hoptV : objective V = FractionalGraph.densityLimit (density V) := by
    rw [hcV, hdV]
    exact hopt
  have hdegree := (Variation.kernel_weightFirstVariation_eq_zero_iff (adjacencyKernel W)
    (by norm_num) (adjacencyKernel_measurable W) (adjacencyKernel_bound W)).mp hsingular
  have hadjacency : adjacencyKernel V = adjacencyKernel W := by
    funext x y
    exact adjacency_moment_averaged W (x, y)
  have hsingularV : Variation.weightFirstVariation (adjacencyOperator V) = 0 := by
    apply (Variation.kernel_weightFirstVariation_eq_zero_iff (adjacencyKernel V)
      (by norm_num) (adjacencyKernel_measurable V) (adjacencyKernel_bound V)).mpr
    simpa only [hadjacency] using hdegree
  have hd0V : 0 < density V := by rw [hdV]; linarith [hd.1]
  have hdhalfV : density V < 1 / 2 := hdV ▸ hd.2
  obtain ⟨m, ν, hm, _, _, hmem, hcomp, hrow, _, hfinite, hindex⟩ :=
    exists_full_singular_kernel V hV hoptV hsingularV hd0V hdhalfV
  have hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment V m p :=
    hmem.mono (fun _ h => h.1)
  have hexcess : 1 / 2 - density V < objective V := by
    rw [hdV, hcV]
    exact (Benchmark.benchmark_ge_missing ⟨hd.1.le, hd.2.le⟩).trans_lt hgap
  have hν := full_stationary_value_pos_of_complement_excess V hV m ν hexcess hdhalfV hnonneg hrow
  have hdet : ∀ p, ∀ᵐ c ∂V.kernel p,
      CappedColor.charge c = conditionalCharge V p * CappedColor.adjacency c := by
    intro p
    change ∀ᵐ c ∂(averaged W).kernel p,
      CappedColor.charge c = conditionalCharge (averaged W) p * CappedColor.adjacency c
    rw [conditionalCharge_averaged]
    exact averaged_deterministic W p
  have hbound := full_objective_le_benchmark_of_index_one V hV m ν hm hν hrow hnonneg hcomp
    (shiftedColor_deterministic_of_complementary V m hcomp hdet) hfinite hindex
  rw [hdV, hcV] at hbound
  exact (not_le_of_gt hgap) hbound
structure FullStrictGapStructure (W : Model Ω μ) (m ν : ℝ) : Prop where
  multiplier_neg : m < 0
  stationary_pos : 0 < ν
  index_eq_two : Module.finrank ℝ
    (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) = 2
  regular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0
  nonconstant_degree : ¬∃ a : ℝ, ∀ᵐ x ∂μ, (∫ y, adjacencyKernel W x y ∂μ) = a
  gamma_pos : 0 < ν + m
  strict_support : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
    if 0 < shiftedMoment W m p then 1 else 0
  positive_eigenvector : ∃ (w : Lp ℝ 2 μ) (σ : ℝ), w ≠ 0 ∧ (∫ x, w x ∂μ) = 0 ∧
    0 < σ ∧ shiftedOperator W m w = σ • w
theorem full_strict_gap_structure (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hd : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark (density W) < objective W) (m ν : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p)
    (hfinite : FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)))
    (hindex : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 2) :
    FullStrictGapStructure W m ν := by
  have hregular := full_regular_of_strict_benchmark_gap W hW hopt hd hgap
  have hexcess : 1 / 2 - density W < objective W :=
    (Benchmark.benchmark_ge_missing ⟨hd.1.le, hd.2.le⟩).trans_lt hgap
  have hmneg := full_multiplier_neg_of_complement_excess W hW m hexcess hnonneg
  have hν := full_stationary_value_pos_of_complement_excess W hW m ν hexcess hd.2 hnonneg hrow
  have htwo : 2 ≤ Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) := by
    by_contra hnot
    have hone : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 1 := by
      omega
    exact (not_le_of_gt hgap)
      (full_objective_le_benchmark_of_index_one W hW m ν hm hν hrow hnonneg hcomp hdet hfinite hone)
  have : FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) := hfinite
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := exists_positive_meanzero_eigenvector W m ν hrow htwo
  refine ⟨hmneg, hν, by omega, hregular, ?_, ?_, ?_, w, σ, hw, hmean, hσ, heigen⟩
  · intro hconstant
    exact hregular ((Variation.kernel_weightFirstVariation_eq_zero_iff (adjacencyKernel W)
      (by norm_num) (adjacencyKernel_measurable W) (adjacencyKernel_bound W)).mpr hconstant)
  · exact full_gamma_pos_of_positive_eigenvector W hW hopt m ν hrow hregular hd.2
      w hw hmean σ hσ heigen
  · exact full_strict_support_of_positive_eigenvector W hW hopt m ν hrow hregular
      w hw hmean σ hσ heigen hnonneg hcomp
theorem FullStationaryClass.strict_gap_structure {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) : FullStrictGapStructure W m (2 * (c - m * d)) := by
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hdW : density W ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hW.density_eq ▸ hd
  have hgapW : benchmark (density W) < objective W := by
    rw [hW.density_eq, hW.objective_eq]
    exact hgap
  exact full_strict_gap_structure W hW.full hopt hdW hgapW m _ hW.multiplier_mem hW.stationary
    (hW.moment_mem.mono (fun _ h => h.1)) hW.complementary hW.deterministic
    hW.finite_positive hW.index_le_two
theorem FullStationaryClass.strict_gap_structure_of_density_lt_half
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hdhalf : d < 1 / 2) (hgap : benchmark d < c) :
    FullStrictGapStructure W m (2 * (c - m * d)) := by
  have hquarter : 1 / 4 < d := by
    by_contra hnot
    have hdq : d ≤ 1 / 4 := not_lt.mp hnot
    have hd0 : 0 ≤ d := hW.density_eq ▸ (density_mem W).1
    have hvalue := FractionalGraph.densityLimit_eq_self d ⟨hd0, hdq⟩
    rw [hW.optimal, hvalue, benchmark_of_le_quarter hdq] at hgap
    exact (lt_irrefl d) hgap
  exact hW.strict_gap_structure ⟨hquarter, hdhalf⟩ hgap
end Erdos1017.CappedModel
end
end
-- FullCuspContact
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
namespace Erdos1017.SmoothContact
private theorem quadratic_hasDerivAt_zero (c a q : ℝ) :
    HasDerivAt (fun t : ℝ => c + t * a + t ^ 2 * q / 2) a 0 := by
  convert ((hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id 0).mul_const a)).add
    ((((hasDerivAt_id 0).pow 2).mul_const q).div_const 2) using 1
  · rfl
  · simp
private theorem right_derivative_nonpos {f : ℝ → ℝ} {v : ℝ}
    (hf : HasDerivWithinAt f v (Ici 0) 0) (hmax : IsLocalMax f 0) : v ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
    hf.Ioi_of_Ici
  apply le_of_tendsto ht
  filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t hft ht0
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hft) (by simpa using le_of_lt ht0)
theorem quadratic_one_sided_first_variation {B : ℝ → ℝ}
    {d c a y qA qY bleft bright : ℝ} (ha : 0 < a)
    (hleft : HasDerivWithinAt B bleft (Iic d) d)
    (hright : HasDerivWithinAt B bright (Ici d) d)
    (hmax : IsLocalMax
      (fun t : ℝ => c + t * y + t ^ 2 * qY / 2 - B (d + t * a + t ^ 2 * qA / 2)) 0) :
    bleft * a ≤ y ∧ y ≤ bright * a := by
  let D := fun t : ℝ => d + t * a + t ^ 2 * qA / 2
  let Y := fun t : ℝ => c + t * y + t ^ 2 * qY / 2
  let H := fun t : ℝ => Y t - B (D t)
  have hD0 : D 0 = d := by simp [D]
  have hD : HasDerivAt D a 0 := quadratic_hasDerivAt_zero d a qA
  have hY : HasDerivAt Y y 0 := quadratic_hasDerivAt_zero c y qY
  have hc : ContinuousAt (fun t : ℝ => a + t * qA / 2) 0 := by fun_prop
  have hpositive : ∀ᶠ t : ℝ in nhds 0, 0 < a + t * qA / 2 :=
    hc.eventually (eventually_gt_nhds (by simpa using ha))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpositive
  have hcoefficient (t : ℝ) (ht : t ∈ Icc (-ε / 2) (ε / 2)) :
      0 < a + t * qA / 2 := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hmapsRight : MapsTo D (Icc 0 (ε / 2)) (Ici d) := by
    intro t ht
    have hp := hcoefficient t ⟨by linarith [ht.1], ht.2⟩
    change d ≤ d + t * a + t ^ 2 * qA / 2
    nlinarith [mul_nonneg ht.1 hp.le]
  have hmapsLeft : MapsTo D (Icc (-ε / 2) 0) (Iic d) := by
    intro t ht
    have hp := hcoefficient t ⟨ht.1, by linarith [ht.2]⟩
    change d + t * a + t ^ 2 * qA / 2 ≤ d
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ht.2 hp.le]
  have hcompRight := hright.comp_of_eq 0
    (hD.hasDerivWithinAt (s := Icc 0 (ε / 2))) hmapsRight hD0.symm
  have hcompRight' : HasDerivWithinAt (B ∘ D) (bright * a) (Ici 0) 0 :=
    hcompRight.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
  have hcompLeft := hleft.comp_of_eq 0
    (hD.hasDerivWithinAt (s := Icc (-ε / 2) 0)) hmapsLeft hD0.symm
  have hcompLeft' : HasDerivWithinAt (B ∘ D) (bleft * a) (Iic 0) 0 :=
    hcompLeft.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
  have hHright : HasDerivWithinAt H (y - bright * a) (Ici 0) 0 :=
    hY.hasDerivWithinAt.sub hcompRight'
  have hHleft : HasDerivWithinAt H (y - bleft * a) (Iic 0) 0 :=
    hY.hasDerivWithinAt.sub hcompLeft'
  have hHmax : IsLocalMax H 0 := hmax
  have hrightSign := right_derivative_nonpos hHright hHmax
  have hnegmaps : MapsTo (fun t : ℝ => -t) (Ici 0) (Iic 0) := by
    intro t ht
    exact Set.mem_Iic.mpr (neg_nonpos.mpr (Set.mem_Ici.mp ht))
  have hHneg : HasDerivWithinAt (H ∘ fun t : ℝ => -t)
      ((y - bleft * a) * (-1)) (Ici 0) 0 :=
    hHleft.comp_of_eq 0 (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hnegmaps (by simp)
  have hmaxneg : IsLocalMax (H ∘ fun t : ℝ => -t) 0 := by
    have hneg : Tendsto (fun t : ℝ => -t) (nhds 0) (nhds 0) := by
      simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
    have ht := hneg.eventually (show ∀ᶠ t : ℝ in nhds 0, H t ≤ H 0 from hHmax)
    change ∀ᶠ t : ℝ in nhds 0, H (-t) ≤ H (-0)
    simpa only [neg_zero] using ht
  have hleftSign := right_derivative_nonpos hHneg hmaxneg
  constructor <;> linarith
end Erdos1017.SmoothContact
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem full_stationary_multiplier_mem_slope_interval (W : Model Ω μ) (hW : FullFeasible W)
    (hmax : ∀ (η : Measure Ω) [IsProbabilityMeasure η] (U : Model Ω η),
      FullFeasible U → objective U - benchmark (density U) ≤
        objective W - benchmark (density W))
    {bleft bright : ℝ}
    (hleft : HasDerivWithinAt benchmark bleft (Iic (density W)) (density W))
    (hright : HasDerivWithinAt benchmark bright (Ici (density W)) (density W))
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hnonconstant : ¬ ∃ a : ℝ, ∀ᵐ x ∂μ, (∫ y, adjacencyKernel W x y ∂μ) = a) :
    m ∈ Icc bleft bright := by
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
  obtain ⟨g, hg⟩ := hex
  have hpositive : ∃ f : Variation.WeightDirections μ,
      0 < Variation.weightFirstVariation (adjacencyOperator W) f := by
    rcases lt_or_gt_of_ne hg with hneg | hpos
    · exact ⟨-g, by simpa only [map_neg] using neg_pos.mpr hneg⟩
    · exact ⟨g, hpos⟩
  obtain ⟨f, hf⟩ := hpositive
  have hfirst := firstVariation_identity_of_shifted_zero W m
    (shiftedFirstVariation_zero_of_stationary W m ν hrow)
  have hcharge := LinearMap.congr_fun hfirst f
  simp only [LinearMap.smul_apply, smul_eq_mul] at hcharge
  have ha : 0 < Variation.weightFirstVariation (adjacencyOperator W) f / 2 := by positivity
  have hbracket := SmoothContact.quadratic_one_sided_first_variation ha hleft hright
    (full_benchmark_reweight_local_max W hW hmax f)
  have hy : Variation.weightFirstVariation (chargeOperator W) f / 2 =
      m * (Variation.weightFirstVariation (adjacencyOperator W) f / 2) := by
    rw [hcharge]
    ring
  rw [hy] at hbracket
  exact ⟨(mul_le_mul_iff_of_pos_right ha).mp hbracket.1,
    (mul_le_mul_iff_of_pos_right ha).mp hbracket.2⟩
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.multiplier_mem_one_sided_slopes_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ (η : Measure Ω) [IsProbabilityMeasure η] (U : Model Ω η),
      FullFeasible U → objective U - benchmark (density U) ≤
        objective W - benchmark (density W))
    {bleft bright : ℝ} (hleft : HasDerivWithinAt benchmark bleft (Iic d) d)
    (hright : HasDerivWithinAt benchmark bright (Ici d) d) : m ∈ Icc bleft bright := by
  have hs := hW.strict_gap_structure hd hgap
  apply full_stationary_multiplier_mem_slope_interval W hW.full hmax
    (hW.density_eq ▸ hleft) (hW.density_eq ▸ hright) m _ hW.stationary hs.nonconstant_degree
end Erdos1017.CappedModel
end
end
-- FullOneSidedContact
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem quadratic_density_right {d a q : ℝ} (ha : 0 < a) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Ici 0), d + t * a + t ^ 2 * q / 2 ∈ Ici d := by
  have hc : ContinuousAt (fun t : ℝ => a + t * q / 2) 0 := by fun_prop
  have hpositive : ∀ᶠ t in nhds (0 : ℝ), 0 < a + t * q / 2 :=
    hc.eventually (eventually_gt_nhds (by simpa using ha))
  filter_upwards [hpositive.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht ht0
  change d ≤ d + t * a + t ^ 2 * q / 2
  have ht0 : 0 ≤ t := ht0
  nlinarith [mul_nonneg ht0 ht.le]
private theorem quadratic_density_left {d a q : ℝ} (ha : a < 0) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Ici 0), d + t * a + t ^ 2 * q / 2 ∈ Iic d := by
  have hc : ContinuousAt (fun t : ℝ => a + t * q / 2) 0 := by fun_prop
  have hnegative : ∀ᶠ t in nhds (0 : ℝ), a + t * q / 2 < 0 :=
    hc.eventually (eventually_lt_nhds (by simpa using ha))
  filter_upwards [hnegative.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht ht0
  change d + t * a + t ^ 2 * q / 2 ≤ d
  have ht0 : 0 ≤ t := ht0
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 ht.le]
private theorem full_side_curvature (W : Model Ω μ) (hW : FullFeasible W)
    (hglobal : ∀ (η : Measure Ω) [IsProbabilityMeasure η] (U : Model Ω η),
      FullFeasible U → objective U - benchmark (density U) ≤
        objective W - benchmark (density W))
    (β : ℝ → ℝ) (hβ : ContDiffAt ℝ 2 β (density W)) (s : Set ℝ)
    (hside : β =ᶠ[nhdsWithin (density W) s] benchmark)
    (m ν : ℝ) (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hm : m = deriv β (density W)) (f : Variation.WeightDirections μ)
    (hmaps : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ici 0),
      density W + t * (Variation.weightFirstVariation (adjacencyOperator W) f / 2) +
        t ^ 2 * Variation.weightSecondVariation (adjacencyOperator W) f f / 2 ∈ s) :
    Variation.weightSecondVariation (shiftedOperator W m) f f ≤
      deriv (deriv β) (density W) *
        (Variation.weightFirstVariation (adjacencyOperator W) f / 2) ^ 2 := by
  let D := fun t : ℝ => density W +
    t * (Variation.weightFirstVariation (adjacencyOperator W) f / 2) +
    t ^ 2 * Variation.weightSecondVariation (adjacencyOperator W) f f / 2
  let Y := fun t : ℝ => objective W +
    t * (Variation.weightFirstVariation (chargeOperator W) f / 2) +
    t ^ 2 * Variation.weightSecondVariation (chargeOperator W) f f / 2
  have hD0 : D 0 = density W := by simp [D]
  have hc : ContinuousAt D 0 := by fun_prop
  have hDt : Tendsto D (nhdsWithin (0 : ℝ) (Ici 0)) (nhds (density W)) := by
    simpa only [hD0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hwithin : Tendsto D (nhdsWithin (0 : ℝ) (Ici 0)) (nhdsWithin (density W) s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hDt, hmaps⟩
  have heq : (fun t => Y t - benchmark (D t)) =ᶠ[nhdsWithin (0 : ℝ) (Ici 0)]
      (fun t => Y t - β (D t)) := by
    filter_upwards [hside.comp_tendsto hwithin] with t ht
    change β (D t) = benchmark (D t) at ht
    rw [ht]
  have hraw : IsLocalMaxOn (fun t => Y t - benchmark (D t)) (Ici 0) 0 :=
    (full_benchmark_reweight_local_max W hW hglobal f).filter_mono nhdsWithin_le_nhds
  have hmax := hraw.congr heq (show (0 : ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl)
  have hstationary := LinearMap.congr_fun
    (firstVariation_identity_of_shifted_zero W m
      (shiftedFirstVariation_zero_of_stationary W m ν hrow)) f
  simp only [LinearMap.smul_apply, smul_eq_mul] at hstationary
  have hfirst : Variation.weightFirstVariation (chargeOperator W) f / 2 =
      deriv β (density W) * (Variation.weightFirstVariation (adjacencyOperator W) f / 2) := by
    rw [hstationary, hm]
    ring
  have hcurvature := SmoothContact.quadratic_right_curvature hβ hfirst hmax
  change Variation.weightSecondVariation (chargeOperator W) f f -
    deriv β (density W) * Variation.weightSecondVariation (adjacencyOperator W) f f ≤ _ at hcurvature
  rw [← hm] at hcurvature
  change ⟪shiftedOperator W m (Variation.directionToL2 f), Variation.directionToL2 f⟫ ≤ _
  change ⟪chargeOperator W (Variation.directionToL2 f), Variation.directionToL2 f⟫ -
    m * ⟪adjacencyOperator W (Variation.directionToL2 f), Variation.directionToL2 f⟫ ≤ _ at hcurvature
  simpa only [shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left,
    real_inner_smul_left] using hcurvature
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
private theorem FullStationaryClass.exists_positive_energy_positive_degree
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∃ f : Variation.WeightDirections μ,
      0 < Variation.weightFirstVariation (adjacencyOperator W) f ∧
        0 < Variation.weightSecondVariation (shiftedOperator W m) f f := by
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := hs.positive_eigenvector
  obtain ⟨u, hq⟩ := exists_positive_direction_of_eigenvector W m w hw hmean σ hσ heigen
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hfirst := shiftedFirstVariation_zero_of_stationary W m _ hW.stationary
  have htrans := full_positive_direction_transverse W hW.full hopt m hfirst hs.regular u hq
  rcases lt_or_gt_of_ne htrans with hneg | hpos
  · refine ⟨-u, ?_, ?_⟩
    · simpa only [map_neg] using neg_pos.mpr hneg
    · change 0 < ⟪shiftedOperator W m (Variation.directionToL2 (-u)),
        Variation.directionToL2 (-u)⟫
      change 0 < ⟪shiftedOperator W m (Variation.directionToL2 u),
        Variation.directionToL2 u⟫ at hq
      simpa only [map_neg, inner_neg_left, inner_neg_right, neg_neg] using hq
  · exact ⟨u, hpos, hq⟩
theorem FullStationaryClass.multiplier_ne_right_concave_slope_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hglobal : ∀ (η : Measure Ω) [IsProbabilityMeasure η] (U : Model Ω η),
      FullFeasible U → objective U - benchmark (density U) ≤
        objective W - benchmark (density W))
    (β : ℝ → ℝ) (hβ : ContDiffAt ℝ 2 β d) (hconcave : deriv (deriv β) d ≤ 0)
    (hside : β =ᶠ[nhdsWithin d (Ici d)] benchmark) : m ≠ deriv β d := by
  intro hm
  obtain ⟨f, ha, hq⟩ := hW.exists_positive_energy_positive_degree hd hgap
  have hβW : ContDiffAt ℝ 2 β (density W) := hW.density_eq ▸ hβ
  have hmW : m = deriv β (density W) := by simpa only [hW.density_eq] using hm
  have hsideW : β =ᶠ[nhdsWithin (density W) (Ici (density W))] benchmark :=
    hW.density_eq ▸ hside
  have hcurvature := full_side_curvature W hW.full hglobal β hβW (Ici (density W))
    hsideW m _ hW.stationary hmW f (quadratic_density_right (by positivity))
  have hnonpos : deriv (deriv β) (density W) *
      (Variation.weightFirstVariation (adjacencyOperator W) f / 2) ^ 2 ≤ 0 := by
    rw [hW.density_eq]
    exact mul_nonpos_of_nonpos_of_nonneg hconcave (sq_nonneg _)
  exact (not_le_of_gt hq) (hcurvature.trans hnonpos)
theorem FullStationaryClass.multiplier_ne_left_concave_slope_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hglobal : ∀ (η : Measure Ω) [IsProbabilityMeasure η] (U : Model Ω η),
      FullFeasible U → objective U - benchmark (density U) ≤
        objective W - benchmark (density W))
    (β : ℝ → ℝ) (hβ : ContDiffAt ℝ 2 β d) (hconcave : deriv (deriv β) d ≤ 0)
    (hside : β =ᶠ[nhdsWithin d (Iic d)] benchmark) : m ≠ deriv β d := by
  intro hm
  obtain ⟨f, ha, hq⟩ := hW.exists_positive_energy_positive_degree hd hgap
  have hnegative : Variation.weightFirstVariation (adjacencyOperator W) (-f) < 0 := by
    simpa only [map_neg] using neg_neg_of_pos ha
  have hpositive : 0 < Variation.weightSecondVariation (shiftedOperator W m) (-f) (-f) := by
    change 0 < ⟪shiftedOperator W m (Variation.directionToL2 (-f)),
      Variation.directionToL2 (-f)⟫
    change 0 < ⟪shiftedOperator W m (Variation.directionToL2 f),
      Variation.directionToL2 f⟫ at hq
    simpa only [map_neg, inner_neg_left, inner_neg_right, neg_neg] using hq
  have hβW : ContDiffAt ℝ 2 β (density W) := hW.density_eq ▸ hβ
  have hmW : m = deriv β (density W) := by simpa only [hW.density_eq] using hm
  have hsideW : β =ᶠ[nhdsWithin (density W) (Iic (density W))] benchmark :=
    hW.density_eq ▸ hside
  have hcurvature := full_side_curvature W hW.full hglobal β hβW (Iic (density W))
    hsideW m _ hW.stationary hmW (-f) (quadratic_density_left (by linarith))
  have hnonpos : deriv (deriv β) (density W) *
      (Variation.weightFirstVariation (adjacencyOperator W) (-f) / 2) ^ 2 ≤ 0 := by
    rw [hW.density_eq]
    exact mul_nonpos_of_nonpos_of_nonneg hconcave (sq_nonneg _)
  exact (not_le_of_gt hpositive) (hcurvature.trans hnonpos)
end Erdos1017.CappedModel
end
end
-- FullMixedSplitJunction
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.no_mixed_split_junction_contact
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hd1 : d = 1 / 2 - Benchmark.epsilonStar) : False := by
  subst d
  have hd : 1 / 2 - Benchmark.epsilonStar ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) :=
    ⟨by linarith [Benchmark.epsilonStar_lt_tenth],
      by linarith [Benchmark.epsilonStar_pos]⟩
  have hbracket := hW.multiplier_mem_one_sided_slopes_of_strict_gap hd hgap hglobal
    Benchmark.benchmark_mixed_split_left_hasDerivWithinAt
    Benchmark.benchmark_mixed_split_right_hasDerivWithinAt
  have hm : m = -(Real.sqrt 21 - 1) / 6 := le_antisymm hbracket.2 hbracket.1
  have hne := hW.multiplier_ne_right_concave_slope_of_strict_gap hd hgap hglobal
    (Benchmark.splitDensityExtension 2)
    (Benchmark.splitDensityExtension_contDiffAt 2 hd.2)
    (Benchmark.splitDensityExtension_second_deriv_neg 2 (by omega) hd.2).le
    Benchmark.benchmark_mixed_split_right_eventually.symm
  exact hne (hm.trans Benchmark.splitDensityExtension_two_junction_hasDerivAt.deriv.symm)
end Erdos1017.CappedModel
end
end
-- BenchmarkSplitCellClassification
section
namespace Erdos1017.Benchmark
theorem splitIndex_cell {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    2 ≤ splitIndex r ∧ r ∈ Set.Ico
      (1 / ((splitIndex r : ℝ) + 1)) (1 / (splitIndex r : ℝ)) := by
  have ha : (1 : ℝ) < (1 - r) / r :=
    (lt_div_iff₀ hr.1).mpr (by linarith [hr.2])
  have hk : 2 ≤ ⌈(1 - r) / r⌉₊ := by
    have h := (Nat.lt_ceil (a := (1 - r) / r) (n := 1)).mpr (by simpa using ha)
    omega
  have hj : splitIndex r = ⌈(1 - r) / r⌉₊ := max_eq_right (by omega)
  have hj2 : 2 ≤ splitIndex r := by omega
  have hc := (Nat.ceil_eq_iff (show splitIndex r ≠ 0 by omega)).mp hj.symm
  rw [Nat.cast_sub (by omega : 1 ≤ splitIndex r), Nat.cast_one] at hc
  have hj0 : (0 : ℝ) < splitIndex r := by
    exact_mod_cast (show 0 < splitIndex r by omega)
  refine ⟨hj2, ?_, ?_⟩
  · apply (div_le_iff₀ (by linarith : (0 : ℝ) < (splitIndex r : ℝ) + 1)).mpr
    have hprod := (div_le_iff₀ hr.1).mp hc.2
    nlinarith
  · apply (lt_div_iff₀ hj0).mpr
    have hprod := (lt_div_iff₀ hr.1).mp hc.1
    nlinarith
theorem split_cell_or_reciprocal {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (∃ n : ℕ, r ∈ Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) ∨
      ∃ m : ℕ, 3 ≤ m ∧ r = 1 / (m : ℝ) := by
  obtain ⟨hj, hcell⟩ := splitIndex_cell hr
  rcases eq_or_lt_of_le hcell.1 with heq | hlt
  · right
    refine ⟨splitIndex r + 1, by omega, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one] using heq.symm
  · left
    refine ⟨splitIndex r - 1, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ splitIndex r), Nat.cast_one]
    convert (show r ∈ Set.Ioo
      (1 / ((splitIndex r : ℝ) + 1)) (1 / (splitIndex r : ℝ)) from ⟨hlt, hcell.2⟩)
      using 1
    congr 1 <;> ring
end Erdos1017.Benchmark
end
-- FullPositiveContactCurvature
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.benchmark_second_deriv_pos_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hB : ContDiffAt ℝ 2 benchmark d) : 0 < deriv (deriv benchmark) d := by
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := hs.positive_eigenvector
  obtain ⟨u, hpositive⟩ := exists_positive_direction_of_eigenvector W m
    w hw hmean σ hσ heigen
  have hBW : ContDiffAt ℝ 2 benchmark (density W) := hW.density_eq ▸ hB
  have hm := full_stationary_multiplier_eq_benchmark_deriv W hW.full hglobal
    (hBW.differentiableAt (by norm_num)).hasDerivAt m _ hW.stationary hs.nonconstant_degree
  have hcurvature := full_benchmark_curvature W hW.full hglobal hBW u
  rw [← hm, ← shiftedOperator_eq] at hcurvature
  change 0 < ⟪shiftedOperator W m (Variation.directionToL2 u),
    Variation.directionToL2 u⟫ at hpositive
  have hsecond : 0 < deriv (deriv benchmark) (density W) := by
    by_contra hnot
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnot)
      (sq_nonneg ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 u⟫)
    exact (not_le_of_gt hpositive) (hcurvature.trans hnonpos)
  rwa [hW.density_eq] at hsecond
end Erdos1017.CappedModel
end
end
-- FullSplitContactExclusion
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.no_split_cell_contact
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (n : ℕ)
    (hband : d ∈ Set.Ioo (1 / 2 - Benchmark.epsilonStar) (1 / 2))
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) : False := by
  have hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) :=
    ⟨by linarith [hband.1, Benchmark.epsilonStar_lt_tenth], hband.2⟩
  have hpos := hW.benchmark_second_deriv_pos_of_strict_gap hd hgap hglobal
    (Benchmark.benchmark_contDiffAt_split_cell n hband hcell)
  exact (not_lt_of_gt hpos)
    (Benchmark.benchmark_second_deriv_neg_split_cell n hband hcell)
end Erdos1017.CappedModel
end
end
-- FullSplitContactLocation
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.split_contact_is_reciprocal
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hband : d ∈ Set.Ioo (1 / 2 - Benchmark.epsilonStar) (1 / 2)) :
    ∃ k : ℕ, 3 ≤ k ∧ Real.sqrt (1 - 2 * d) = 1 / (k : ℝ) ∧
      d = (1 - 1 / (k : ℝ) ^ 2) / 2 := by
  have hd0 : 0 < 1 - 2 * d := by linarith [hband.2]
  have hr : Real.sqrt (1 - 2 * d) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨Real.sqrt_pos.mpr hd0, (Real.sqrt_lt' (by norm_num)).mpr ?_⟩
    nlinarith [hband.1, Benchmark.epsilonStar_lt_tenth]
  rcases Benchmark.split_cell_or_reciprocal hr with hcell | hreciprocal
  · obtain ⟨n, hn⟩ := hcell
    exact (hW.no_split_cell_contact hgap hglobal n hband hn).elim
  · obtain ⟨k, hk, hrk⟩ := hreciprocal
    refine ⟨k, hk, hrk, ?_⟩
    have hsq := Real.sq_sqrt hd0.le
    rw [hrk, one_div_pow] at hsq
    linarith
end Erdos1017.CappedModel
end
end
-- FullStationarySelection
section
noncomputable section
open MeasureTheory Filter
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def fullStationaryValues (d c : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ W : Model Ω μ, FullStationaryClass d c W z.1 ∧ stationaryEnergy W z.1 = z.2}
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem isClosed_fullStationaryValues (d c : ℝ) :
    IsClosed (fullStationaryValues (Ω := Ω) (μ := μ) d c) := by
  apply IsSeqClosed.isClosed
  intro z z₀ hz hzlim
  choose W hclass henergy using hz
  have hm : Tendsto (fun n => (z n).1) atTop (nhds z₀.1) :=
    (continuous_fst.tendsto z₀).comp hzlim
  have hsnd : Tendsto (fun n => (z n).2) atTop (nhds z₀.2) :=
    (continuous_snd.tendsto z₀).comp hzlim
  have hJ : Tendsto (fun n => stationaryEnergy (W n) (z n).1) atTop (nhds z₀.2) := by
    simpa only [henergy] using hsnd
  obtain ⟨V, hV, hJV⟩ := exists_fullStationary_limit_of_scalar_limits
    d c W (fun n => (z n).1) hclass z₀.1 z₀.2 hm hJ
  exact ⟨V, hV, hJV⟩
theorem isCompact_fullStationaryValues (d c : ℝ) :
    IsCompact (fullStationaryValues (Ω := Ω) (μ := μ) d c) := by
  have hbox : IsCompact ((Set.Icc (-3 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 16)) :=
    isCompact_Icc.prod isCompact_Icc
  apply hbox.of_isClosed_subset (isClosed_fullStationaryValues d c)
  rintro z ⟨W, hW, hJ⟩
  exact ⟨hW.multiplier_mem, hJ ▸ hW.energy_mem⟩
theorem exists_fullStationary_selection (d c : ℝ)
    (hne : ∃ (W : Model Ω μ) (m : ℝ), FullStationaryClass d c W m) :
    ∃ (W : Model Ω μ) (m : ℝ), FullStationaryClass d c W m ∧
      (∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n) ∧
      ∀ V : Model Ω μ, FullStationaryClass d c V m → stationaryEnergy V m ≤ stationaryEnergy W m := by
  let A := fullStationaryValues (Ω := Ω) (μ := μ) d c
  have hA : IsCompact A := isCompact_fullStationaryValues d c
  have hneA : A.Nonempty := by
    obtain ⟨W, m, hW⟩ := hne
    exact ⟨(m, stationaryEnergy W m), W, hW, rfl⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hA.exists_isMinOn hneA continuous_fst.continuousOn
  have hfiber : IsCompact (A ∩ {z : ℝ × ℝ | z.1 = z₀.1}) :=
    hA.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨z, hz, hmax⟩ := hfiber.exists_isMaxOn ⟨z₀, hz₀, rfl⟩ continuous_snd.continuousOn
  obtain ⟨W, hW, hJ⟩ := hz.1
  refine ⟨W, z.1, hW, ?_, ?_⟩
  · intro V n hV
    rw [hz.2]
    exact hmin (show (n, stationaryEnergy V n) ∈ A from ⟨V, hV, rfl⟩)
  · intro V hV
    have h := hmax (show (z.1, stationaryEnergy V z.1) ∈ A ∩ {z : ℝ × ℝ | z.1 = z₀.1} from
      ⟨⟨V, hV, rfl⟩, hz.2⟩)
    change stationaryEnergy V z.1 ≤ z.2 at h
    rwa [← hJ] at h
theorem exists_selected_fullStationary (d : ℝ) (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (W : Model Ω μ) (m : ℝ), FullStationaryClass d (FractionalGraph.densityLimit d) W m ∧
      (∀ (V : Model Ω μ) (n : ℝ),
        FullStationaryClass d (FractionalGraph.densityLimit d) V n → m ≤ n) ∧
      ∀ V : Model Ω μ, FullStationaryClass d (FractionalGraph.densityLimit d) V m →
        stationaryEnergy V m ≤ stationaryEnergy W m :=
  exists_fullStationary_selection d _ (fullStationaryClass_nonempty d hd)
theorem exists_selected_full_positive_global_excess
    (hfailure : ∃ d ∈ Set.Icc (0 : ℝ) (1 / 2),
      benchmark d < FractionalGraph.densityLimit d) :
    ∃ (d : ℝ) (W : Model Ω μ) (m : ℝ), d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) ∧
      FullStationaryClass d (FractionalGraph.densityLimit d) W m ∧
      0 < objective W - benchmark (density W) ∧
      (∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
        FullFeasible V → objective V - benchmark (density V) ≤
          objective W - benchmark (density W)) ∧
      (∀ (V : Model Ω μ) (n : ℝ),
        FullStationaryClass d (FractionalGraph.densityLimit d) V n → m ≤ n) ∧
      ∀ V : Model Ω μ, FullStationaryClass d (FractionalGraph.densityLimit d) V m →
        stationaryEnergy V m ≤ stationaryEnergy W m := by
  obtain ⟨U, _, hd, hU, hpositive, hglobal, _⟩ := exists_full_positive_global_excess
    (Ω := Ω) (μ := μ) hfailure
  obtain ⟨W, m, hW, hmin, hmax⟩ := exists_selected_fullStationary (Ω := Ω) (μ := μ) (density U)
    ⟨by linarith [hd.1], hd.2⟩
  have hc : objective W = objective U := hW.objective_eq.trans hU.symm
  refine ⟨density U, W, m, hd, hW, ?_, ?_, hmin, hmax⟩
  · rwa [hc, hW.density_eq]
  · intro ν _ V hV
    simpa only [hc, hW.density_eq] using hglobal ν V hV
end Erdos1017.CappedModel
end
end
-- OrderedZeroBipartition
section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Erdos1017.OrderedZeroRelation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def rightNeighborMass (μ : Measure Ω) (Z : Set (Ω × Ω)) (φ : Ω → ℝ) (x : Ω) : ℝ≥0∞ :=
  μ {y | (x, y) ∈ Z ∧ φ x < φ y}
def leftNeighborMass (μ : Measure Ω) (Z : Set (Ω × Ω)) (φ : Ω → ℝ) (y : Ω) : ℝ≥0∞ :=
  μ {x | (x, y) ∈ Z ∧ φ x < φ y}
def leftSide (μ : Measure Ω) (Z : Set (Ω × Ω)) (φ : Ω → ℝ) : Set Ω :=
  {x | 0 < rightNeighborMass μ Z φ x}
def rightSide (μ : Measure Ω) (Z : Set (Ω × Ω)) (φ : Ω → ℝ) : Set Ω :=
  {y | 0 < leftNeighborMass μ Z φ y}
variable [IsFiniteMeasure μ]
theorem measurable_rightNeighborMass (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (φ : Ω → ℝ) (hφ : Measurable φ) : Measurable (rightNeighborMass μ Z φ) := by
  exact measurable_measure_prodMk_left (ν := μ)
    (hZ.inter (measurableSet_lt (hφ.comp measurable_fst) (hφ.comp measurable_snd)))
theorem measurable_leftNeighborMass (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (φ : Ω → ℝ) (hφ : Measurable φ) : Measurable (leftNeighborMass μ Z φ) := by
  exact measurable_measure_prodMk_right (μ := μ)
    (hZ.inter (measurableSet_lt (hφ.comp measurable_fst) (hφ.comp measurable_snd)))
theorem measurableSet_leftSide (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (φ : Ω → ℝ) (hφ : Measurable φ) : MeasurableSet (leftSide μ Z φ) :=
  measurableSet_lt measurable_const (measurable_rightNeighborMass (μ := μ) Z hZ φ hφ)
theorem measurableSet_rightSide (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (φ : Ω → ℝ) (hφ : Measurable φ) : MeasurableSet (rightSide μ Z φ) :=
  measurableSet_lt measurable_const (measurable_leftNeighborMass (μ := μ) Z hZ φ hφ)
private theorem ae_mem_positive_section (T : Set (Ω × Ω)) (hT : MeasurableSet T) :
    ∀ᵐ p ∂μ.prod μ, p ∈ T → 0 < μ (Prod.mk p.1 ⁻¹' T) := by
  let A := {p : Ω × Ω | p ∈ T ∧ μ (Prod.mk p.1 ⁻¹' T) = 0}
  have hmass : Measurable (fun p : Ω × Ω => μ (Prod.mk p.1 ⁻¹' T)) :=
    (measurable_measure_prodMk_left (ν := μ) hT).comp measurable_fst
  have hA : MeasurableSet A := hT.inter (measurableSet_eq_fun hmass measurable_const)
  have hnull : (μ.prod μ) A = 0 := by
    apply Measure.measure_prod_null_of_ae_null hA
    filter_upwards with x
    change μ (Prod.mk x ⁻¹' A) = 0
    by_cases hx : μ (Prod.mk x ⁻¹' T) = 0
    · apply measure_mono_null _ hx
      intro y hy
      exact hy.1
    · have heq : Prod.mk x ⁻¹' A = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ hy => hx hy.2)
      rw [heq, measure_empty]
  have hnot : ∀ᵐ p ∂μ.prod μ, p ∉ A := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hnot] with p hp hpt
  exact pos_iff_ne_zero.mpr (fun hz => hp ⟨hpt, hz⟩)
theorem ae_increasing_pair_crosses (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (φ : Ω → ℝ) (hφ : Measurable φ) :
    ∀ᵐ p ∂μ.prod μ, p ∈ Z → φ p.1 < φ p.2 →
      p.1 ∈ leftSide μ Z φ ∧ p.2 ∈ rightSide μ Z φ := by
  let T := Z ∩ {p : Ω × Ω | φ p.1 < φ p.2}
  have hT : MeasurableSet T :=
    hZ.inter (measurableSet_lt (hφ.comp measurable_fst) (hφ.comp measurable_snd))
  have hout := ae_mem_positive_section (μ := μ) T hT
  have hin := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (ae_mem_positive_section (μ := μ) (Prod.swap ⁻¹' T) (hT.preimage measurable_swap))
  filter_upwards [hout, hin] with p hp hq hpZ horder
  have hpT : p ∈ T := ⟨hpZ, horder⟩
  exact ⟨hp hpT, hq hpT⟩
theorem ae_unequal_pair_crosses (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z)
    (φ : Ω → ℝ) (hφ : Measurable φ)
    (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z) :
    ∀ᵐ p ∂μ.prod μ, p ∈ Z → φ p.1 ≠ φ p.2 →
      (p.1 ∈ leftSide μ Z φ ∧ p.2 ∈ rightSide μ Z φ) ∨
      (p.2 ∈ leftSide μ Z φ ∧ p.1 ∈ rightSide μ Z φ) := by
  have hforward := ae_increasing_pair_crosses (μ := μ) Z hZ φ hφ
  have hreverse := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    hforward
  filter_upwards [hforward, hreverse, hsym] with p hp hq hs hpZ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (hp hpZ hlt)
  · exact Or.inr (hq (hs.mp hpZ) hgt)
omit [IsFiniteMeasure μ] in
theorem side_intersection_null (Z : Set (Ω × Ω)) (φ : Ω → ℝ)
    (hnoMiddle : ∀ᵐ x ∂μ, leftNeighborMass μ Z φ x = 0 ∨ rightNeighborMass μ Z φ x = 0) :
    μ (leftSide μ Z φ ∩ rightSide μ Z φ) = 0 := by
  have hnot : ∀ᵐ x ∂μ, x ∉ leftSide μ Z φ ∩ rightSide μ Z φ := by
    filter_upwards [hnoMiddle] with x hx hmem
    rcases hx with hl | hr
    · exact (ne_of_gt hmem.2) hl
    · exact (ne_of_gt hmem.1) hr
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnot
theorem exists_measurable_cut_of_ae_no_middle {A : Type*}
    (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) (φ : Ω → ℝ) (hφ : Measurable φ)
    (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z)
    (hnoMiddle : ∀ᵐ x ∂μ, leftNeighborMass μ Z φ x = 0 ∨ rightNeighborMass μ Z φ x = 0)
    (ρ : Ω → A) (hequal : ∀ᵐ p ∂μ.prod μ, p ∈ Z → φ p.1 = φ p.2 → ρ p.1 = ρ p.2) :
    ∃ B : Set Ω, MeasurableSet B ∧
      ∀ᵐ p ∂μ.prod μ, p ∈ Z → ρ p.1 ≠ ρ p.2 →
        (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B) := by
  have hnull := side_intersection_null Z φ hnoMiddle
  have hnot : ∀ᵐ x ∂μ, x ∉ leftSide μ Z φ ∩ rightSide μ Z φ := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  refine ⟨leftSide μ Z φ, measurableSet_leftSide Z hZ φ hφ, ?_⟩
  filter_upwards [ae_unequal_pair_crosses Z hZ φ hφ hsym, hequal,
    Measure.quasiMeasurePreserving_fst.ae hnot,
    Measure.quasiMeasurePreserving_snd.ae hnot] with p hp he hx hy hpZ hne
  have hφne : φ p.1 ≠ φ p.2 := fun hφeq => hne (he hpZ hφeq)
  rcases hp hpZ hφne with hforward | hreverse
  · exact Or.inl ⟨hforward.1, fun hmem => hy ⟨hmem, hforward.2⟩⟩
  · exact Or.inr ⟨hreverse.1, fun hmem => hx ⟨hmem, hreverse.2⟩⟩
theorem exists_measurable_cut_zero_free_on {A : Type*}
    (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) (φ : Ω → ℝ) (hφ : Measurable φ)
    (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z)
    (hnoMiddle : ∀ᵐ x ∂μ, leftNeighborMass μ Z φ x = 0 ∨ rightNeighborMass μ Z φ x = 0)
    (ρ : Ω → A) (hequal : ∀ᵐ p ∂μ.prod μ, p ∈ Z → φ p.1 = φ p.2 → ρ p.1 = ρ p.2)
    (D : Set Ω) (hD : MeasurableSet D)
    (hdistinct : ∀ᵐ p ∂μ.prod μ, p ∈ Z → p.1 ∈ D → p.2 ∈ D → ρ p.1 ≠ ρ p.2) :
    ∃ B : Set Ω, MeasurableSet B ∧
      (∀ᵐ p ∂μ.prod μ, p ∈ Z → ρ p.1 ≠ ρ p.2 →
        (p.1 ∈ B ∧ p.2 ∉ B) ∨ (p.2 ∈ B ∧ p.1 ∉ B)) ∧
      (∀ᵐ p ∂(μ.restrict (D ∩ B)).prod (μ.restrict (D ∩ B)), p ∉ Z) ∧
      (∀ᵐ p ∂(μ.restrict (D \ B)).prod (μ.restrict (D \ B)), p ∉ Z) := by
  obtain ⟨B, hB, hcross⟩ := exists_measurable_cut_of_ae_no_middle
    Z hZ φ hφ hsym hnoMiddle ρ hequal
  refine ⟨B, hB, hcross, ?_, ?_⟩
  · rw [Measure.prod_restrict]
    apply (ae_restrict_iff' ((hD.inter hB).prod (hD.inter hB))).mpr
    filter_upwards [hcross, hdistinct] with p hp hd hmem hpZ
    have hrow := hd hpZ hmem.1.1 hmem.2.1
    rcases hp hpZ hrow with hforward | hreverse
    · exact hforward.2 hmem.2.2
    · exact hreverse.2 hmem.1.2
  · rw [Measure.prod_restrict]
    apply (ae_restrict_iff' ((hD.diff hB).prod (hD.diff hB))).mpr
    filter_upwards [hcross, hdistinct] with p hp hd hmem hpZ
    have hrow := hd hpZ hmem.1.1 hmem.2.1
    rcases hp hpZ hrow with hforward | hreverse
    · exact hmem.1.2 hforward.1
    · exact hmem.2.2 hreverse.1
end Erdos1017.OrderedZeroRelation
end
end
-- HighLowRelationClassification
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Erdos1017.OrderedZeroRelation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def highClass (μ : Measure Ω) (Z : Set (Ω × Ω)) (g : Ω → ℝ) : Set Ω :=
  rightSide μ Z g
def lowClass (μ : Measure Ω) (Z : Set (Ω × Ω)) (g : Ω → ℝ) : Set Ω :=
  leftSide μ Z g \ highClass μ Z g
def neutralClass (μ : Measure Ω) (Z : Set (Ω × Ω)) (g : Ω → ℝ) : Set Ω :=
  (highClass μ Z g ∪ lowClass μ Z g)ᶜ
variable [IsFiniteMeasure μ]
theorem measurable_high_low_neutral_partition
    (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) (g : Ω → ℝ) (hg : Measurable g) :
    MeasurableSet (highClass μ Z g) ∧ MeasurableSet (lowClass μ Z g) ∧
      MeasurableSet (neutralClass μ Z g) ∧
      highClass μ Z g ∪ lowClass μ Z g ∪ neutralClass μ Z g = univ ∧
      Disjoint (highClass μ Z g) (lowClass μ Z g) ∧
      Disjoint (highClass μ Z g) (neutralClass μ Z g) ∧
      Disjoint (lowClass μ Z g) (neutralClass μ Z g) := by
  have hH : MeasurableSet (highClass μ Z g) := measurableSet_rightSide Z hZ g hg
  have hL : MeasurableSet (lowClass μ Z g) := (measurableSet_leftSide Z hZ g hg).diff hH
  refine ⟨hH, hL, (hH.union hL).compl, union_compl_self _, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
  · exact Set.disjoint_left.mpr (fun _ hx hy => hy (Or.inl hx))
  · exact Set.disjoint_left.mpr (fun _ hx hy => hy (Or.inr hx))
theorem ae_relation_crosses_high_low
    (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) (g : Ω → ℝ) (hg : Measurable g)
    (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z)
    (hunequal : ∀ᵐ p ∂μ.prod μ, p ∈ Z → g p.1 ≠ g p.2)
    (hnoBoth : ∀ᵐ x ∂μ, leftNeighborMass μ Z g x = 0 ∨ rightNeighborMass μ Z g x = 0) :
    ∀ᵐ p ∂μ.prod μ, p ∈ Z →
      (p.1 ∈ highClass μ Z g ∧ p.2 ∈ lowClass μ Z g ∧ g p.2 < g p.1) ∨
      (p.2 ∈ highClass μ Z g ∧ p.1 ∈ lowClass μ Z g ∧ g p.1 < g p.2) := by
  have hnull := side_intersection_null Z g hnoBoth
  have hnot : ∀ᵐ x ∂μ, x ∉ leftSide μ Z g ∩ rightSide μ Z g := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  have hinc := ae_increasing_pair_crosses (μ := μ) Z hZ g hg
  have hdec := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hinc
  filter_upwards [ae_unequal_pair_crosses Z hZ g hg hsym, hinc, hdec, hsym, hunequal,
    Measure.quasiMeasurePreserving_fst.ae hnot,
    Measure.quasiMeasurePreserving_snd.ae hnot] with p hp hi hd hs hn hx hy hpZ
  have hne := hn hpZ
  rcases hp hpZ hne with hf | hr
  · have hlt : g p.1 < g p.2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exact False.elim (hx ⟨hf.1, (hd (hs.mp hpZ) h).2⟩)
    exact Or.inr ⟨hf.2, ⟨hf.1, fun h => hx ⟨hf.1, h⟩⟩, hlt⟩
  · have hlt : g p.2 < g p.1 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact False.elim (hy ⟨hr.1, (hi hpZ h).2⟩)
      · exact h
    exact Or.inl ⟨hr.2, ⟨hr.1, fun h => hy ⟨hr.1, h⟩⟩, hlt⟩
theorem ae_neutral_section_null
    (Z : Set (Ω × Ω)) (hZ : MeasurableSet Z) (g : Ω → ℝ) (hg : Measurable g)
    (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z)
    (hunequal : ∀ᵐ p ∂μ.prod μ, p ∈ Z → g p.1 ≠ g p.2)
    (hnoBoth : ∀ᵐ x ∂μ, leftNeighborMass μ Z g x = 0 ∨ rightNeighborMass μ Z g x = 0) :
    ∀ᵐ x ∂μ, x ∈ neutralClass μ Z g → μ {y | (x, y) ∈ Z} = 0 := by
  have hsections := Measure.ae_ae_of_ae_prod
    (ae_relation_crosses_high_low Z hZ g hg hsym hunequal hnoBoth)
  filter_upwards [hsections] with x hx hneutral
  have hnone : ∀ᵐ y ∂μ, (x, y) ∉ Z := by
    filter_upwards [hx] with y hy hxy
    rcases hy hxy with h | h
    · exact hneutral (Or.inl h.1)
    · exact hneutral (Or.inr h.2.1)
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnone
theorem ae_one_class_of_homogeneous_sections
    (Z : Set (Ω × Ω)) (g : Ω → ℝ)
    (hsym : ∀ᵐ p ∂μ.prod μ, p ∈ Z ↔ p.swap ∈ Z)
    (I T : Set Ω) (a : ℝ) (hdegree : g =ᵐ[μ.restrict I] fun _ => a)
    (hsections : ∀ᵐ x ∂μ.restrict I, ∀ᵐ y ∂μ, (x, y) ∈ Z ↔ y ∈ T) :
    (∀ᵐ x ∂μ.restrict I, x ∈ highClass μ Z g) ∨
      (∀ᵐ x ∂μ.restrict I, x ∈ lowClass μ Z g) ∨
      (∀ᵐ x ∂μ.restrict I, x ∈ neutralClass μ Z g) := by
  have hmass : ∀ᵐ x ∂μ.restrict I,
      leftNeighborMass μ Z g x = μ (T ∩ {y | g y < a}) ∧
      rightNeighborMass μ Z g x = μ (T ∩ {y | a < g y}) := by
    filter_upwards [hdegree, hsections, ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hsym)]
      with x hx ht hs
    constructor
    · apply measure_congr
      filter_upwards [ht, hs] with y hy hxy

      change ((y, x) ∈ Z ∧ g y < g x) ↔ (y ∈ T ∧ g y < a)
      change (x, y) ∈ Z ↔ (y, x) ∈ Z at hxy
      rw [← hxy, hy, hx]
    · apply measure_congr
      filter_upwards [ht] with y hy

      change ((x, y) ∈ Z ∧ g x < g y) ↔ (y ∈ T ∧ a < g y)
      rw [hy, hx]
  by_cases hl : 0 < μ (T ∩ {y | g y < a})
  · left
    filter_upwards [hmass] with x hx
    change 0 < leftNeighborMass μ Z g x
    rwa [hx.1]
  · by_cases hu : 0 < μ (T ∩ {y | a < g y})
    · right
      left
      filter_upwards [hmass] with x hx
      refine ⟨?_, ?_⟩
      · change 0 < rightNeighborMass μ Z g x
        rwa [hx.2]
      · intro hh
        apply hl
        change 0 < leftNeighborMass μ Z g x at hh
        rwa [hx.1] at hh
    · right
      right
      filter_upwards [hmass] with x hx
      change x ∉ highClass μ Z g ∪ lowClass μ Z g
      rintro (hh | hh)
      · apply hl
        change 0 < leftNeighborMass μ Z g x at hh
        rwa [hx.1] at hh
      · apply hu
        have hp := hh.1
        change 0 < rightNeighborMass μ Z g x at hp
        rwa [hx.2] at hp
end Erdos1017.OrderedZeroRelation
end
end
-- QuadraticNullCorrection
section
noncomputable section
open Filter
open scoped Topology
namespace Erdos1017.Variation
def nullCorrection (l a b c d t : ℝ) : ℝ :=
  -2 * (l * t + a * t ^ 2) /
    (b + 2 * c * t + Real.sqrt ((b + 2 * c * t) ^ 2 - 4 * d * (l * t + a * t ^ 2)))
@[simp] theorem nullCorrection_zero (l a b c d : ℝ) :
    nullCorrection l a b c d 0 = 0 := by
  simp [nullCorrection]
set_option maxHeartbeats 1600000 in
theorem nullCorrection_continuousAt_zero (l a b c d : ℝ) (hb : 0 < b) :
    ContinuousAt (nullCorrection l a b c d) 0 := by
  let z := fun t : ℝ => b+2*c*t + Real.sqrt ((b+2*c*t)^2-4*d*(l*t+a*t^2))
  have hc : ContinuousAt z 0 := by unfold z; fun_prop
  have hn : z 0 ≠ 0 := by
    simp only [z, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero, Real.sqrt_sq hb.le]
    linarith
  have ht : ContinuousAt (fun t : ℝ => -2*(l*t+a*t^2)) 0 := by fun_prop
  exact ht.div hc hn
theorem nullCorrection_solves_eventually (l a b c d : ℝ) (hb : 0 < b) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      l * t + a * t ^ 2 + (b + 2 * c * t) * nullCorrection l a b c d t +
        d * (nullCorrection l a b c d t) ^ 2 = 0 := by
  have hdisc : Continuous (fun t : ℝ =>
      (b + 2 * c * t) ^ 2 - 4 * d * (l * t + a * t ^ 2)) := by fun_prop
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < (b + 2 * c * t) ^ 2 - 4 * d * (l * t + a * t ^ 2) :=
    hdisc.continuousAt.eventually (lt_mem_nhds (by simpa using sq_pos_of_pos hb))
  have hden : Continuous (fun t : ℝ => b + 2 * c * t +
      Real.sqrt ((b + 2 * c * t) ^ 2 - 4 * d * (l * t + a * t ^ 2))) := by fun_prop
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), b + 2 * c * t +
      Real.sqrt ((b + 2 * c * t) ^ 2 - 4 * d * (l * t + a * t ^ 2)) ≠ 0 := by
    apply hden.continuousAt.eventually_ne
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero,
      Real.sqrt_sq hb.le]
    linarith
  filter_upwards [hd, hn] with t ht hne
  have hs := Real.sq_sqrt ht.le
  dsimp only [nullCorrection]
  generalize hr : Real.sqrt ((b + 2 * c * t) ^ 2 - 4 * d * (l * t + a * t ^ 2)) = r
    at hs hne ⊢
  generalize hq : b + 2 * c * t = q at hs hne ⊢
  field_simp [hne]
  linear_combination (l * t + a * t ^ 2) * hs
theorem linear_quadratic_coefficients_eq_zero (l a : ℝ)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), l * t + a * t ^ 2 = 0) : l = 0 ∧ a = 0 := by
  obtain ⟨ε, hε, hpoly⟩ := Metric.eventually_nhds_iff.mp hzero
  have hpd : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hnd : dist (-ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith
  have hp : l * (ε / 2) + a * (ε / 2) ^ 2 = 0 := hpoly hpd
  have hn : l * (-ε / 2) + a * (-ε / 2) ^ 2 = 0 := hpoly hnd
  have ha : a * ε ^ 2 = 0 := by nlinarith
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right (sq_pos_of_pos hε).ne'
  have hl : l * ε = 0 := by rw [ha0] at hp; nlinarith
  exact ⟨(mul_eq_zero.mp hl).resolve_right hε.ne', ha0⟩
theorem null_density_coefficients_eq_zero (l a b c d q : ℝ)
    (hb : 0 < b) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε)
    (hmax : ∀ t s : ℝ, |t| < ε → |s| < ε →
      l * t + a * t ^ 2 + (b + 2 * c * t) * s + d * s ^ 2 = 0 → q * s ^ 2 ≤ 0) :
    l = 0 ∧ a = 0 := by
  apply linear_quadratic_coefficients_eq_zero
  have hs := nullCorrection_continuousAt_zero l a b c d hb
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hs' : ∀ᶠ t in 𝓝 (0 : ℝ), |nullCorrection l a b c d t| < ε :=
    hs.abs.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [ht, hs', nullCorrection_solves_eventually l a b c d hb] with t ht hs hroot
  have hcost := hmax t (nullCorrection l a b c d t) ht hs hroot
  have hsq : (nullCorrection l a b c d t) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hcost hq
  have hs0 : nullCorrection l a b c d t = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  simpa only [hs0, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using hroot
end Erdos1017.Variation
end
end
-- FullNullDirectionRigidity
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.Variation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem vertexWeight_positive (f : WeightDirections μ) (hf : ‖f‖ < 1) :
    ∀ᵐ x ∂μ, 0 < vertexWeight f x := by
  filter_upwards [Lp.coeFn_add (Lp.const 2 μ (1 : ℝ)) (directionToL2 f),
    Lp.coeFn_const 2 μ (1 : ℝ), bounded_ae_norm_le f.val] with x ha hc hb
  change 0 < (Lp.const 2 μ (1 : ℝ) + directionToL2 f) x
  rw [ha]
  change 0 < (Lp.const 2 μ (1 : ℝ)) x + directionToL2 f x
  rw [hc]
  change 0 < 1 + directionToL2 f x
  change ‖directionToL2 f x‖ ≤ ‖f‖ at hb
  rw [Real.norm_eq_abs] at hb
  linarith [neg_abs_le (directionToL2 f x)]
end Erdos1017.Variation
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem shiftedOperator_symmetric (W : Model Ω μ) (m : ℝ) :
    (shiftedOperator W m).toLinearMap.IsSymmetric := by
  apply KernelOperator.operator_symmetric _ _ _ _
  filter_upwards [shiftedMoment_symm W m] with p hp
  exact hp.symm
theorem full_null_direction_density_rigidity_of_transverse
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (u : Variation.WeightDirections μ)
    (hu : 0 < Variation.weightFirstVariation (adjacencyOperator W) u)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (f : Variation.WeightDirections μ)
    (hnull : shiftedOperator W m (Variation.directionToL2 f) = 0) :
    Variation.weightFirstVariation (adjacencyOperator W) f = 0 ∧
      Variation.weightSecondVariation (adjacencyOperator W) f f = 0 := by
  let A := adjacencyOperator W
  let M := shiftedOperator W m
  let one := Lp.const 2 μ (1 : ℝ)
  let ε := 1 / (‖f‖ + ‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεeq : ε * (‖f‖ + ‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity)
  have hMsym := shiftedOperator_symmetric W m
  have hMff : Variation.weightSecondVariation M f f = 0 := by
    change ⟪shiftedOperator W m (Variation.directionToL2 f), Variation.directionToL2 f⟫ = 0
    rw [hnull, inner_zero_left]
  have hMfu : Variation.weightSecondVariation M f u = 0 := by
    change ⟪shiftedOperator W m (Variation.directionToL2 f), Variation.directionToL2 u⟫ = 0
    rw [hnull, inner_zero_left]
  have hMuf : Variation.weightSecondVariation M u f = 0 := by
    rw [Variation.weightSecondVariation_symm M hMsym, hMfu]
  apply Variation.null_density_coefficients_eq_zero
    (Variation.weightFirstVariation A f) (Variation.weightSecondVariation A f f)
    (Variation.weightFirstVariation A u) (Variation.weightSecondVariation A f u)
    (Variation.weightSecondVariation A u u) (Variation.weightSecondVariation M u u)
    hu hq ε hε
  intro t s ht hs hroot
  let v := t • f + s • u
  have hnorm : ‖v‖ < 1 := by
    have hn := norm_add_le (t • f) (s • u)
    simp only [norm_smul, Real.norm_eq_abs] at hn
    have hfbound := mul_le_mul_of_nonneg_right ht.le (norm_nonneg f)
    have hubound := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
    dsimp only [v]
    nlinarith
  have hden : ⟪A (Variation.vertexWeight v), Variation.vertexWeight v⟫ = ⟪A one, one⟫ := by
    rw [Variation.vertexWeight, Variation.weighted_quadratic_expansion A
      (adjacencyOperator_symmetric W)]
    have hquad : Variation.weightFirstVariation A v +
        Variation.weightSecondVariation A v v =
        Variation.weightFirstVariation A f * t + Variation.weightSecondVariation A f f * t ^ 2 +
          (Variation.weightFirstVariation A u + 2 * Variation.weightSecondVariation A f u * t) * s +
            Variation.weightSecondVariation A u u * s ^ 2 := by
      dsimp only [v]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Variation.weightSecondVariation_symm A (adjacencyOperator_symmetric W) u f]
      ring
    rw [add_assoc, hquad, hroot, add_zero]
  have hdenPair : Variation.weightedPairIntegral (adjacencyKernel W) (Variation.vertexWeight v) =
      Variation.weightedPairIntegral (adjacencyKernel W) one := by
    simpa only [weighted_adjacency_eq] using hden
  have hcharge := full_weight_local_max W hW hopt v hnorm hdenPair
  rw [weighted_charge_eq, weighted_charge_eq] at hcharge
  have hshift : ⟪M (Variation.vertexWeight v), Variation.vertexWeight v⟫ - ⟪M one, one⟫ ≤ 0 := by
    dsimp only [M]
    rw [shiftedOperator_eq]
    simp only [sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
    change ⟪chargeOperator W (Variation.vertexWeight v), Variation.vertexWeight v⟫ -
        m * ⟪A (Variation.vertexWeight v), Variation.vertexWeight v⟫ -
        (⟪chargeOperator W one, one⟫ - m * ⟪A one, one⟫) ≤ 0
    rw [hden]
    linarith
  have hcost := Variation.weighted_quadratic_expansion M hMsym v
  change _ = ⟪M one, one⟫ + _ + _ at hcost
  rw [hfirst, LinearMap.zero_apply, add_zero] at hcost
  have hquad : Variation.weightSecondVariation M v v =
      Variation.weightSecondVariation M u u * s ^ 2 := by
    dsimp only [v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hMff, hMfu, hMuf]
    ring
  rw [hquad] at hcost
  change ⟪M (Variation.vertexWeight v), Variation.vertexWeight v⟫ =
    ⟪M one, one⟫ + Variation.weightSecondVariation M u u * s ^ 2 at hcost
  linarith
theorem full_null_direction_density_rigidity
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m : ℝ) (hfirst : Variation.weightFirstVariation (shiftedOperator W m) = 0)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (f : Variation.WeightDirections μ)
    (hnull : shiftedOperator W m (Variation.directionToL2 f) = 0) :
    Variation.weightFirstVariation (adjacencyOperator W) f = 0 ∧
      Variation.weightSecondVariation (adjacencyOperator W) f f = 0 := by
  have hu := full_positive_direction_transverse W hW hopt m hfirst hregular u hq
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · apply full_null_direction_density_rigidity_of_transverse W hW hopt m hfirst (-u)
      (by simpa only [map_neg] using neg_pos.mpr hneg) _ f hnull
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hq
  · exact full_null_direction_density_rigidity_of_transverse W hW hopt m hfirst u hpos hq f hnull
theorem full_null_vector_mean_zero (W : Model Ω μ) (m ν : ℝ) (hν : 0 < ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (f : Lp ℝ 2 μ) (hnull : shiftedOperator W m f = 0) :
    (∫ x, f x ∂μ) = 0 := by
  have hstationary := KernelOperator.constant_one_eigenvector_of_stationary
    (shiftedKernel W m) (by positivity) (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) ν hrow
  have hsym := shiftedOperator_symmetric W m
  have hinner : ν * ⟪Lp.const 2 μ (1 : ℝ), f⟫ = 0 := by
    have heq := hsym (Lp.const 2 μ (1 : ℝ)) f
    change ⟪shiftedOperator W m (Lp.const 2 μ (1 : ℝ)), f⟫ =
      ⟪Lp.const 2 μ (1 : ℝ), shiftedOperator W m f⟫ at heq
    change shiftedOperator W m (Lp.const 2 μ (1 : ℝ)) = _ at hstationary
    rw [hstationary, hnull, real_inner_smul_left, inner_zero_right] at heq
    exact heq
  rw [KernelOperator.inner_constant_one] at hinner
  exact (mul_eq_zero.mp hinner).resolve_left hν.ne'
theorem full_null_vector_density_rigidity
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hν : 0 < ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hnull : shiftedOperator W m f = 0) :
    (∫ x, f x ∂μ) = 0 ∧
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ = 0 ∧
      ⟪adjacencyOperator W f, f⟫ = 0 := by
  have hmean := full_null_vector_mean_zero W m ν hν hrow f hnull
  obtain ⟨g, hg⟩ := Variation.exists_direction_of_bounded_mean_zero f hf hmean
  have hfirst := shiftedFirstVariation_zero_of_stationary W m ν hrow
  have hrigid := full_null_direction_density_rigidity W hW hopt m hfirst hregular u hq g
    (by rwa [hg])
  refine ⟨hmean, ?_, ?_⟩
  · have hlinear := hrigid.1
    change 2 * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 g⟫ = 0
      at hlinear
    rw [hg] at hlinear
    linarith
  · have hquad := hrigid.2
    change ⟪adjacencyOperator W (Variation.directionToL2 g), Variation.directionToL2 g⟫ = 0
      at hquad
    rwa [hg] at hquad
theorem full_null_vector_density_rigidity_of_positive_eigenvector
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (m ν : ℝ) (hν : 0 < ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (w : Lp ℝ 2 μ) (hw : w ≠ 0) (hmean : (∫ x, w x ∂μ) = 0)
    (σ : ℝ) (hσ : 0 < σ) (heigen : shiftedOperator W m w = σ • w)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hnull : shiftedOperator W m f = 0) :
    (∫ x, f x ∂μ) = 0 ∧
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ = 0 ∧
      ⟪adjacencyOperator W f, f⟫ = 0 := by
  obtain ⟨u, hq⟩ := exists_positive_direction_of_eigenvector W m w hw hmean σ hσ heigen
  exact full_null_vector_density_rigidity W hW hopt m ν hν hrow hregular u hq f hf hnull
end Erdos1017.CappedModel
end
end
-- FullReweightRows
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem reweightMeasure_absolutelyContinuous (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    μ ≪ weightedMeasure (μ := μ) (Variation.vertexWeight f) := by
  apply withDensity_absolutelyContinuous' (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
  filter_upwards [Variation.vertexWeight_positive f hf] with x hx
  exact (ENNReal.ofReal_pos.mpr hx).ne'
omit [IsProbabilityMeasure μ] in
theorem integral_weightedMeasure_eq_applyKernel (w : Ω → ℝ) (hw : AEMeasurable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (K : Ω → Ω → ℝ) (x : Ω) :
    (∫ y, K x y ∂weightedMeasure (μ := μ) w) = KernelOperator.applyKernel (μ := μ) K w x := by
  rw [weightedMeasure, integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal]
  · apply integral_congr_ae
    filter_upwards [hw0] with y hy
    simp only [ENNReal.toReal_ofReal hy, smul_eq_mul]
    ring
  · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
theorem adjacency_row_reweight_eq_operator (W : Model Ω μ)
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) :
    ∀ᵐ x ∂μ, (∫ y, adjacencyKernel (reweight W f hf) x y
      ∂weightedMeasure (μ := μ) (Variation.vertexWeight f)) =
        adjacencyOperator W (Variation.vertexWeight f) x := by
  filter_upwards [KernelOperator.onL2_coe (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Variation.vertexWeight f)] with x hx
  change _ = KernelOperator.onL2 (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Variation.vertexWeight f) x
  rw [hx]
  exact integral_weightedMeasure_eq_applyKernel (Variation.vertexWeight f)
    (Lp.aestronglyMeasurable _).aemeasurable (Variation.vertexWeight_nonnegative f hf)
    (adjacencyKernel W) x
theorem shifted_row_reweight_eq_operator (W : Model Ω μ)
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) (m : ℝ) :
    ∀ᵐ x ∂μ, (∫ y, shiftedKernel (reweight W f hf) m x y
      ∂weightedMeasure (μ := μ) (Variation.vertexWeight f)) =
        shiftedOperator W m (Variation.vertexWeight f) x := by
  filter_upwards [KernelOperator.onL2_coe (shiftedKernel W m) (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) (Variation.vertexWeight f)] with x hx
  change _ = KernelOperator.onL2 (shiftedKernel W m) (shiftedKernel_measurable W m)
    (shiftedKernel_bound W m) (Variation.vertexWeight f) x
  rw [hx]
  exact integral_weightedMeasure_eq_applyKernel (Variation.vertexWeight f)
    (Lp.aestronglyMeasurable _).aemeasurable (Variation.vertexWeight_nonnegative f hf)
    (shiftedKernel W m) x
theorem adjacency_reweight_stationary_oldL2 (W : Model Ω μ)
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) (a : ℝ)
    (hrow : ∀ᵐ x ∂weightedMeasure (μ := μ) (Variation.vertexWeight f),
      (∫ y, adjacencyKernel (reweight W f hf) x y
        ∂weightedMeasure (μ := μ) (Variation.vertexWeight f)) = a) :
    adjacencyOperator W (Variation.vertexWeight f) = a • Lp.const 2 μ (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [adjacency_row_reweight_eq_operator W f hf,
    (reweightMeasure_absolutelyContinuous f hf).ae_le hrow,
    Lp.coeFn_smul a (Lp.const 2 μ (1 : ℝ)), Lp.coeFn_const 2 μ (1 : ℝ)] with x hx hr hs hc
  simpa only [hs, Pi.smul_apply, smul_eq_mul, hc, Function.const_apply, mul_one] using
    hx.symm.trans hr
theorem shifted_reweight_stationary_oldL2 (W : Model Ω μ)
    (f : Variation.WeightDirections μ) (hf : ‖f‖ < 1) (m a : ℝ)
    (hrow : ∀ᵐ x ∂weightedMeasure (μ := μ) (Variation.vertexWeight f),
      (∫ y, shiftedKernel (reweight W f hf) m x y
        ∂weightedMeasure (μ := μ) (Variation.vertexWeight f)) = a) :
    shiftedOperator W m (Variation.vertexWeight f) = a • Lp.const 2 μ (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [shifted_row_reweight_eq_operator W f hf m,
    (reweightMeasure_absolutelyContinuous f hf).ae_le hrow,
    Lp.coeFn_smul a (Lp.const 2 μ (1 : ℝ)), Lp.coeFn_const 2 μ (1 : ℝ)] with x hx hr hs hc
  simpa only [hs, Pi.smul_apply, smul_eq_mul, hc, Function.const_apply, mul_one] using
    hx.symm.trans hr
end Erdos1017.CappedModel
end
end
-- FullStationaryReweight
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem conditionalCharge_deterministic_of_shifted (W : Model Ω μ) (m : ℝ)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p,
      shiftedColor m z = shiftedMoment W m p) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z := by
  have hcomp := shifted_complementary_of_deterministic W m hdet
  filter_upwards [hdet, hcomp] with p hp hc
  by_cases hA : W.moment CappedColor.adjacency p = 0
  · filter_upwards [ae_adjacency_zero_of_moment_zero W p hA] with z hz
    have hlo := neg_three_adjacency_le_charge z
    have hhi := charge_le_adjacency z
    rw [hz] at hlo hhi
    have hy : CappedColor.charge z = 0 := by linarith
    rw [hy, hz, mul_zero]
  · by_cases hM : shiftedMoment W m p = 0
    · have hcond : conditionalCharge W p = m := by
        rw [shiftedMoment_eq_conditional] at hM
        exact sub_eq_zero.mp ((mul_eq_zero.mp hM).resolve_left hA)
      filter_upwards [hp] with z hz
      rw [shiftedColor, hM] at hz
      rw [hcond]
      exact sub_eq_zero.mp hz
    · have hAone : W.moment CappedColor.adjacency p = 1 := by
        have := (mul_eq_zero.mp hc).resolve_right hM
        linarith
      filter_upwards [hp, ae_adjacency_one_of_moment_one W p hAone] with z hz ha
      rw [shiftedColor, ha, shiftedMoment_eq, hAone] at hz
      simp only [conditionalCharge, hAone, div_one, ha, mul_one]
      linarith
omit [IsProbabilityMeasure μ] in
private theorem shiftedColor_deterministic_of_complementary_ae (W : Model Ω μ) (m : ℝ)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p,
      shiftedColor m z = shiftedMoment W m p := by
  filter_upwards [hcomp, hdet] with p hp hdetp
  have hM := shiftedMoment_eq_conditional W m p
  by_cases hz : conditionalCharge W p - m = 0
  · have heq : conditionalCharge W p = m := sub_eq_zero.mp hz
    filter_upwards [hdetp] with z hc
    rw [shiftedColor, hc, heq, hM, hz, mul_zero, sub_self]
  · rw [hM] at hp
    have hprod : ((1 - W.moment CappedColor.adjacency p) *
        W.moment CappedColor.adjacency p) * (conditionalCharge W p - m) = 0 := by
      convert hp using 1
      ring
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hz) with hone | hzero
    · have hAone : W.moment CappedColor.adjacency p = 1 := by linarith
      filter_upwards [hdetp, ae_adjacency_one_of_moment_one W p hAone] with z hc ha
      rw [shiftedColor, hc, ha, hM, hAone]
      ring
    · filter_upwards [hdetp, ae_adjacency_zero_of_moment_zero W p hzero] with z hc ha
      rw [shiftedColor, hc, ha, hM, hzero]
      ring
theorem FullStationaryClass.reweight_density_objective {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (h : Variation.WeightDirections μ)
    (hfirst : Variation.weightFirstVariation (adjacencyOperator W) h = 0)
    (hA : Variation.weightSecondVariation (adjacencyOperator W) h h = 0)
    (hM : Variation.weightSecondVariation (shiftedOperator W m) h h = 0)
    (t : ℝ) (ht : ‖t • h‖ < 1) :
    density (reweight W (t • h) ht) = d ∧ objective (reweight W (t • h) ht) = c := by
  have hshift := shiftedFirstVariation_zero_of_stationary W m _ hW.stationary
  have hYfirst := LinearMap.congr_fun (firstVariation_identity_of_shifted_zero W m hshift) h
  simp only [LinearMap.smul_apply, smul_eq_mul, hfirst, mul_zero] at hYfirst
  have hY : Variation.weightSecondVariation (chargeOperator W) h h = 0 := by
    change ⟪shiftedOperator W m (Variation.directionToL2 h), Variation.directionToL2 h⟫ = 0 at hM
    rw [shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left] at hM
    change ⟪adjacencyOperator W (Variation.directionToL2 h), Variation.directionToL2 h⟫ = 0 at hA
    change ⟪chargeOperator W (Variation.directionToL2 h), Variation.directionToL2 h⟫ = 0
    rw [hA, mul_zero, sub_zero] at hM
    exact hM
  constructor
  · rw [density_reweight_smul, hfirst, hA]
    simpa using hW.density_eq
  · rw [objective_reweight_smul, hYfirst, hY]
    simpa using hW.objective_eq
theorem eventually_reweight_degree_nonconstant (W : Model Ω μ)
    (h u : Variation.WeightDirections μ)
    (hu : Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0) :
    ∀ᶠ t : ℝ in nhds 0, ∀ ht : ‖t • h‖ < 1,
      ¬ ∃ a : ℝ, ∀ᵐ x ∂weightedMeasure (μ := μ) (Variation.vertexWeight (t • h)),
        (∫ y, adjacencyKernel (reweight W (t • h) ht) x y
          ∂weightedMeasure (μ := μ) (Variation.vertexWeight (t • h))) = a := by
  let D := fun t : ℝ => ⟪adjacencyOperator W (Variation.vertexWeight (t • h)),
    Variation.directionToL2 u⟫
  have hD : ContinuousAt D 0 := by
    dsimp only [D, Variation.vertexWeight]
    fun_prop
  have hD0 : D 0 ≠ 0 := by
    intro hz
    apply hu
    change 2 * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Variation.directionToL2 u⟫ = 0
    simpa only [D, Variation.vertexWeight, zero_smul, map_zero, add_zero, hz, mul_zero] using
      congrArg (fun a : ℝ => 2 * a) hz
  have hnear : ∀ᶠ t : ℝ in nhds 0, D t ≠ 0 := hD.eventually (eventually_ne_nhds hD0)
  filter_upwards [hnear] with t ht htweight
  rintro ⟨a, hrow⟩
  have hrowold := adjacency_reweight_stationary_oldL2 W (t • h) htweight a hrow
  apply ht
  dsimp only [D]
  rw [hrowold, real_inner_smul_left, KernelOperator.inner_constant_one,
    Variation.direction_integral_zero, mul_zero]
variable [MeasurableSpace.CountablyGenerated Ω]
theorem FullStationaryClass.eventually_reweight {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h u : Variation.WeightDirections μ)
    (hu : Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0)
    (hfirst : Variation.weightFirstVariation (adjacencyOperator W) h = 0)
    (hA : Variation.weightSecondVariation (adjacencyOperator W) h h = 0)
    (hM : Variation.weightSecondVariation (shiftedOperator W m) h h = 0) :
    ∀ᶠ t : ℝ in nhds 0, ∃ ht : ‖t • h‖ < 1,
      letI : IsProbabilityMeasure
          (weightedMeasure (μ := μ) (Variation.vertexWeight (t • h))) :=
        weightedMeasure_probability
          ((Lp.memLp (Variation.vertexWeight (t • h))).integrable (by norm_num))
          (Variation.vertexWeight_nonnegative (t • h) ht)
          (Variation.vertexWeight_integral (t • h))
      ∃ n : ℝ, FullStationaryClass d c (reweight W (t • h) ht) n ∧
        shiftedOperator W n (Variation.vertexWeight (t • h)) =
          (2 * (c - n * d)) • Lp.const 2 μ (1 : ℝ) := by
  have hnorm : ContinuousAt (fun t : ℝ => ‖t • h‖) 0 := by fun_prop
  have hsmall : ∀ᶠ t : ℝ in nhds 0, ‖t • h‖ < 1 :=
    hnorm.eventually (eventually_lt_nhds (by simp))
  have hnonconstant := eventually_reweight_degree_nonconstant W h u hu
  filter_upwards [hsmall, hnonconstant] with t ht hdegree
  refine ⟨ht, ?_⟩
  let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (t • h))
  have hprob : IsProbabilityMeasure ν := weightedMeasure_probability
    ((Lp.memLp (Variation.vertexWeight (t • h))).integrable (by norm_num))
    (Variation.vertexWeight_nonnegative (t • h) ht) (Variation.vertexWeight_integral (t • h))
  have : IsProbabilityMeasure ν := hprob
  have : Fact ((2 : ENNReal) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 ν) := inferInstance
  let U : Model Ω ν := reweight W (t • h) ht
  have hfull : FullFeasible U := fullFeasible_reweight W hW.full (t • h) ht
  obtain ⟨hdU, hcU⟩ := hW.reweight_density_objective h hfirst hA hM t ht
  have hopt : objective U = FractionalGraph.densityLimit (density U) := by
    rw [hcU, hdU]
    exact hW.optimal
  have hregular : Variation.weightFirstVariation (adjacencyOperator U) ≠ 0 := by
    intro hz
    apply hdegree ht
    exact (Variation.kernel_weightFirstVariation_eq_zero_iff (adjacencyKernel U)
      (by norm_num) (adjacencyKernel_measurable U) (adjacencyKernel_bound U)).mp hz
  obtain ⟨n, a, hn, _, _, hmem, hcomp, hrow, ha, hfinite, hindex⟩ :=
    exists_full_regular_kernel U hfull hopt hregular
      (by rw [hdU]; exact hd.1) (by rw [hdU]; exact hd.2)
  have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hconditional : ∀ᵐ p ∂ν.prod ν, ∀ᵐ z ∂U.kernel p,
      CappedColor.charge z = conditionalCharge U p * CappedColor.adjacency z := by
    exact (hac.prod hac).ae_le (conditionalCharge_deterministic_of_shifted W m hW.deterministic)
  have hdet := shiftedColor_deterministic_of_complementary_ae U n hcomp hconditional
  have hrow' : ∀ᵐ x ∂ν, (∫ y, shiftedKernel U n x y ∂ν) = 2 * (c - n * d) := by
    rw [ha, hcU, hdU] at hrow
    exact hrow
  have hclass : FullStationaryClass d c U n :=
    ⟨hfull, hdU, hcU, hW.optimal, hn, hdet, hmem, hcomp, hrow', hfinite, hindex⟩
  exact ⟨n, hclass, shifted_reweight_stationary_oldL2 W (t • h) ht n _ hrow'⟩
end Erdos1017.CappedModel
end
end
-- KernelMeasureTransport
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
def measureTransportL2 (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ ν) :
    Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ e he) (by
    intro f
    refine ⟨Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e he) f, ?_⟩
    change Lp.compMeasurePreserving e he
      (Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e he) f) = f
    have h := Lp.compMeasurePreserving_comp_apply f (MeasurePreserving.symm e he) he
    simpa only [e.symm_comp_self, Lp.compMeasurePreserving_id_apply] using h.symm)
theorem measureTransportL2_ae (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ ν) (f : Lp ℝ 2 ν) :
    ∀ᵐ x ∂μ, measureTransportL2 e he f x = f (e x) :=
  Lp.coeFn_compMeasurePreserving f he
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
omit [IsProbabilityMeasure ν] in
theorem measureTransportKernel_measurable (K : Ω → Ω → ℝ) (e : Ω ≃ᵐ Ω)
    (he : MeasurePreserving e μ ν)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (ν.prod ν)) :
    AEStronglyMeasurable (fun p : Ω × Ω => reindexKernel K e p.1 p.2) (μ.prod μ) :=
  hK.comp_measurePreserving (he.prod he)
omit [IsProbabilityMeasure ν] in
theorem measureTransportKernel_bound (K : Ω → Ω → ℝ) (e : Ω ≃ᵐ Ω)
    (he : MeasurePreserving e μ ν) {B : ℝ}
    (hB : ∀ᵐ p : Ω × Ω ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B) :
    ∀ᵐ p : Ω × Ω ∂μ.prod μ, ‖reindexKernel K e p.1 p.2‖ ≤ B :=
  (he.prod he).quasiMeasurePreserving.ae hB
theorem operator_measureTransport_intertwines
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (ν.prod ν))
    (hB : ∀ᵐ p : Ω × Ω ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ ν) (f : Lp ℝ 2 ν) :
    operator (reindexKernel K e) hB0 (measureTransportKernel_measurable K e he hK)
        (measureTransportKernel_bound K e he hB) (measureTransportL2 e he f) =
      measureTransportL2 e he (operator K hB0 hK hB f) := by
  apply ext_inner_right ℝ
  intro g
  obtain ⟨g, rfl⟩ := (measureTransportL2 e he).surjective g
  rw [(measureTransportL2 e he).inner_map_map, operator_inner, operator_inner]
  calc
    _ = ∫ p : Ω × Ω, K (e p.1) (e p.2) * f (e p.2) * g (e p.1) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (measureTransportL2_ae e he g),
        Measure.quasiMeasurePreserving_snd.ae (measureTransportL2_ae e he f)] with p hp hq
      rw [hp, hq]
      rfl
    _ = _ := (he.prod he).integral_comp (e.prodCongr e).measurableEmbedding
      (fun p : Ω × Ω => K p.1 p.2 * f p.2 * g p.1)
theorem operator_measureTransport_conjugate
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (ν.prod ν))
    (hB : ∀ᵐ p : Ω × Ω ∂ν.prod ν, ‖K p.1 p.2‖ ≤ B)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ ν) (f : Lp ℝ 2 μ) :
    operator (reindexKernel K e) hB0 (measureTransportKernel_measurable K e he hK)
        (measureTransportKernel_bound K e he hB) f =
      measureTransportL2 e he (operator K hB0 hK hB ((measureTransportL2 e he).symm f)) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    operator_measureTransport_intertwines K hB0 hK hB e he ((measureTransportL2 e he).symm f)
section PositiveSubspaces
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem eigenspace_map_of_cross_intertwines (S : F →L[ℝ] F) (T : E →L[ℝ] E)
    (e : E ≃ₗ[ℝ] F) (h : ∀ x, S (e x) = e (T x)) (a : ℝ) :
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
theorem positiveSpectralSubspace_map_of_cross_intertwines
    (S : F →L[ℝ] F) (T : E →L[ℝ] E) (e : E ≃ₗ[ℝ] F)
    (h : ∀ x, S (e x) = e (T x)) :
    (positiveSpectralSubspace T).map e.toLinearMap = positiveSpectralSubspace S := by
  simp only [positiveSpectralSubspace, Submodule.map_iSup,
    eigenspace_map_of_cross_intertwines S T e h]
def positiveSubspaceEquivOfCrossIntertwines
    (S : F →L[ℝ] F) (T : E →L[ℝ] E) (e : E ≃ₗ[ℝ] F)
    (h : ∀ x, S (e x) = e (T x)) : positiveSpectralSubspace T ≃ₗ[ℝ] positiveSpectralSubspace S :=
  e.ofSubmodules _ _ (positiveSpectralSubspace_map_of_cross_intertwines S T e h)
theorem finiteDimensional_positive_of_cross_intertwines
    (S : F →L[ℝ] F) (T : E →L[ℝ] E) (e : E ≃ₗ[ℝ] F)
    (h : ∀ x, S (e x) = e (T x)) [FiniteDimensional ℝ (positiveSpectralSubspace T)] :
    FiniteDimensional ℝ (positiveSpectralSubspace S) := by
  let f := positiveSubspaceEquivOfCrossIntertwines S T e h
  exact FiniteDimensional.of_injective f.symm.toLinearMap f.symm.injective
theorem finrank_positive_eq_of_cross_intertwines
    (S : F →L[ℝ] F) (T : E →L[ℝ] E) (e : E ≃ₗ[ℝ] F) (h : ∀ x, S (e x) = e (T x)) :
    Module.finrank ℝ (positiveSpectralSubspace S) = Module.finrank ℝ (positiveSpectralSubspace T) :=
  (positiveSubspaceEquivOfCrossIntertwines S T e h).finrank_eq.symm
end PositiveSubspaces
end Erdos1017.KernelOperator
end
end
-- FullStationaryTransport
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
theorem shiftedOperator_measureTransport_intertwines (W : Model Ω ν) (m : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ ν) (f : Lp ℝ 2 ν) :
    shiftedOperator (W.pullback e he) m (KernelOperator.measureTransportL2 e he f) =
      KernelOperator.measureTransportL2 e he (shiftedOperator W m f) := by
  exact KernelOperator.operator_measureTransport_intertwines (shiftedKernel W m) (by positivity)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m) e he f
theorem finiteDimensional_positive_shiftedOperator_transport (W : Model Ω ν) (m : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ ν)
    [FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m))] :
    FiniteDimensional ℝ
      (KernelOperator.positiveSpectralSubspace (shiftedOperator (W.pullback e he) m)) :=
  KernelOperator.finiteDimensional_positive_of_cross_intertwines _ _
    (KernelOperator.measureTransportL2 e he).toLinearEquiv
    (shiftedOperator_measureTransport_intertwines W m e he)
theorem finrank_positive_shiftedOperator_transport (W : Model Ω ν) (m : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ ν) :
    Module.finrank ℝ
        (KernelOperator.positiveSpectralSubspace (shiftedOperator (W.pullback e he) m)) =
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) :=
  KernelOperator.finrank_positive_eq_of_cross_intertwines _ _
    (KernelOperator.measureTransportL2 e he).toLinearEquiv
    (shiftedOperator_measureTransport_intertwines W m e he)
theorem FullStationaryClass.transport {d c m : ℝ} {W : Model Ω ν}
    (hW : FullStationaryClass d c W m) (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ ν) :
    FullStationaryClass d c (W.pullback e he) m := by
  have hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂(W.pullback e he).kernel p,
      shiftedColor m z = shiftedMoment (W.pullback e he) m p :=
    (he.prod he).quasiMeasurePreserving.ae hW.deterministic
  have hrow : ∀ᵐ x ∂μ,
      (∫ y, shiftedKernel (W.pullback e he) m x y ∂μ) = 2 * (c - m * d) := by
    filter_upwards [he.quasiMeasurePreserving.ae hW.stationary] with x hx
    change (∫ y, shiftedKernel W m (e x) (e y) ∂μ) = 2 * (c - m * d)
    rw [he.integral_comp' (fun y => shiftedKernel W m (e x) y)]
    exact hx
  refine ⟨fun r => feasible_pullback W (hW.full r) e he, ?_, ?_, hW.optimal,
    hW.multiplier_mem, hdet, ?_, shifted_complementary_of_deterministic _ _ hdet,
    hrow, ?_, ?_⟩
  · rw [density_pullback]
    exact hW.density_eq
  · rw [objective_pullback]
    exact hW.objective_eq
  · exact (he.prod he).quasiMeasurePreserving.ae hW.moment_mem
  · let _ := hW.finite_positive
    exact finiteDimensional_positive_shiftedOperator_transport W m e he
  · rw [finrank_positive_shiftedOperator_transport]
    exact hW.index_le_two
omit [IsProbabilityMeasure ν] in
theorem stationaryEnergy_transport (W : Model Ω ν) (m : ℝ)
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ ν) :
    stationaryEnergy (W.pullback e he) m = stationaryEnergy W m := by
  exact (he.prod he).integral_comp (e.prodCongr e).measurableEmbedding
    (fun p : Ω × Ω => (shiftedMoment W m p) ^ 2)
variable [StandardBorelSpace Ω] [NullSingletonClass μ]
theorem exists_measurePreserving_equiv [NullSingletonClass ν] :
    ∃ e : Ω ≃ᵐ Ω, MeasurePreserving e μ ν := by
  obtain ⟨a⟩ := Graphon.MeasureIso.atomless_standardBorel_mod0MeasureIso_unitInterval Ω μ
  obtain ⟨b⟩ := Graphon.MeasureIso.atomless_standardBorel_mod0MeasureIso_unitInterval Ω ν
  let b' : Graphon.MeasureIso.Mod0MeasureIso ℝ Ω (volume.restrict (Set.Icc 0 1)) ν := {
    toFun := b.invFun
    invFun := b.toFun
    measurable_toFun := b.measurable_invFun
    measurable_invFun := b.measurable_toFun
    map_toFun := b.map_invFun
    map_invFun := b.map_toFun
    left_inv_ae := b.right_inv_ae
    right_inv_ae := b.left_inv_ae }
  obtain ⟨e, he, _, _⟩ := (a.trans b').toMeasurableEquiv
  exact ⟨e, he⟩
theorem exists_fullStationary_transport [NullSingletonClass ν]
    {d c m : ℝ} {W : Model Ω ν} (hW : FullStationaryClass d c W m) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      stationaryEnergy V m = stationaryEnergy W m := by
  obtain ⟨e, he⟩ := exists_measurePreserving_equiv (μ := μ) (ν := ν)
  exact ⟨W.pullback e he, hW.transport e he, stationaryEnergy_transport W m e he⟩
theorem exists_fullStationary_transport_of_ac (hνμ : ν ≪ μ)
    {d c m : ℝ} {W : Model Ω ν} (hW : FullStationaryClass d c W m) :
    ∃ V : Model Ω μ, FullStationaryClass d c V m ∧
      stationaryEnergy V m = stationaryEnergy W m := by
  have : NullSingletonClass ν := ⟨fun x => hνμ (measure_singleton x)⟩
  exact exists_fullStationary_transport hW
end Erdos1017.CappedModel
end
end
-- FullStationaryEnergyVariation
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
private theorem squareKernel_measurable (W : Model Ω μ) (m : ℝ) :
    AEStronglyMeasurable (fun p : Ω × Ω => (shiftedKernel W m p.1 p.2) ^ 2) (μ.prod μ) :=
  (shiftedKernel_measurable W m).pow 2
omit [IsProbabilityMeasure μ] in
private theorem squareKernel_bound (W : Model Ω μ) (m : ℝ) :
    ∀ᵐ p ∂μ.prod μ, ‖(shiftedKernel W m p.1 p.2) ^ 2‖ ≤ (3 + ‖m‖) ^ 2 := by
  filter_upwards [shiftedKernel_bound W m] with p hp
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hp 2
theorem stationaryEnergy_reweight (W : Model Ω μ) (m : ℝ)
    (h : Variation.WeightDirections μ) (hh : ‖h‖ < 1) :
    stationaryEnergy (reweight W h hh) m = Variation.weightedPairIntegral
      (fun x y => (shiftedKernel W m x y) ^ 2) (Variation.vertexWeight h) := by
  simpa only [stationaryEnergy, shiftedKernel, Variation.weightedPairIntegral,
    reweight, DecoratedKernel.changeMeasure, shiftedMoment, DecoratedKernel.moment] using
    integral_weightedMeasure_prod (Variation.vertexWeight h)
      (Lp.aestronglyMeasurable _).aemeasurable (Variation.vertexWeight_nonnegative h hh)
      (fun x y => (shiftedKernel W m x y) ^ 2)
theorem stationaryEnergy_reweight_smul (W : Model Ω μ) (m : ℝ)
    (h : Variation.WeightDirections μ) (t : ℝ) (ht : ‖t • h‖ < 1) :
    stationaryEnergy (reweight W (t • h) ht) m = stationaryEnergy W m +
      2 * t * (∫ p : Ω × Ω, (shiftedKernel W m p.1 p.2) ^ 2 *
        Variation.directionToL2 h p.1 ∂μ.prod μ) +
      t ^ 2 * (∫ p : Ω × Ω, (shiftedKernel W m p.1 p.2) ^ 2 *
        Variation.directionToL2 h p.2 * Variation.directionToL2 h p.1 ∂μ.prod μ) := by
  let K := fun x y => (shiftedKernel W m x y) ^ 2
  let T := KernelOperator.operator K (sq_nonneg _) (squareKernel_measurable W m)
    (squareKernel_bound W m)
  let one := Lp.const 2 μ (1 : ℝ)
  have hsym : T.toLinearMap.IsSymmetric := by
    apply KernelOperator.operator_symmetric
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact congrArg (fun z : ℝ => z ^ 2) hp.symm
  have hone : ⟪T one, one⟫ = stationaryEnergy W m := by
    rw [KernelOperator.operator_inner]
    exact weightedPairIntegral_one K
  have hlinear : ⟪T one, Variation.directionToL2 h⟫ =
      ∫ p : Ω × Ω, K p.1 p.2 * Variation.directionToL2 h p.1 ∂μ.prod μ := by
    rw [KernelOperator.operator_inner]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_const 2 μ (1 : ℝ))]
      with p hp
    simp only [one, hp, Function.const_apply, mul_one]
  have hquad : ⟪T (Variation.directionToL2 h), Variation.directionToL2 h⟫ =
      ∫ p : Ω × Ω, K p.1 p.2 * Variation.directionToL2 h p.2 *
        Variation.directionToL2 h p.1 ∂μ.prod μ := by
    exact KernelOperator.operator_inner K (sq_nonneg _) (squareKernel_measurable W m)
      (squareKernel_bound W m) _ _
  rw [stationaryEnergy_reweight, Variation.weightedPairIntegral_eq K (sq_nonneg _)
    (squareKernel_measurable W m) (squareKernel_bound W m), Variation.vertexWeight,
    Variation.weighted_quadratic_expansion T hsym]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change ⟪T one, one⟫ + t * (2 * ⟪T one, Variation.directionToL2 h⟫) +
    t * (t * ⟪T (Variation.directionToL2 h), Variation.directionToL2 h⟫) = _
  rw [hone, hlinear, hquad]
  ring
variable [MeasurableSpace.CountablyGenerated Ω]
theorem FullStationaryClass.eventually_reweight_null {d c m : ℝ} {W : Model Ω μ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (h : Variation.WeightDirections μ)
    (hnull : shiftedOperator W m (Variation.directionToL2 h) = 0) :
    ∀ᶠ t : ℝ in nhds 0, ∃ ht : ‖t • h‖ < 1,
      letI : IsProbabilityMeasure
          (weightedMeasure (μ := μ) (Variation.vertexWeight (t • h))) :=
        weightedMeasure_probability
          ((Lp.memLp (Variation.vertexWeight (t • h))).integrable (by norm_num))
          (Variation.vertexWeight_nonnegative (t • h) ht)
          (Variation.vertexWeight_integral (t • h))
      FullStationaryClass d c (reweight W (t • h) ht) m := by
  have hopt : objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hfirst := shiftedFirstVariation_zero_of_stationary W m _ hW.stationary
  obtain ⟨hAfirst, hA⟩ := full_null_direction_density_rigidity W hW.full hopt m
    hfirst hregular u hq h hnull
  have hu := full_positive_direction_transverse W hW.full hopt m hfirst hregular u hq
  have hM : Variation.weightSecondVariation (shiftedOperator W m) h h = 0 := by
    change ⟪shiftedOperator W m (Variation.directionToL2 h), Variation.directionToL2 h⟫ = 0
    rw [hnull, inner_zero_left]
  let one := Lp.const 2 μ (1 : ℝ)
  let z := Variation.directionToL2 u
  let D := fun t : ℝ => ⟪adjacencyOperator W (Variation.vertexWeight (t • h)), z⟫
  have hD : ContinuousAt D 0 := by
    dsimp only [D, Variation.vertexWeight]
    fun_prop
  have hD0 : D 0 ≠ 0 := by
    intro hz
    apply hu
    change 2 * ⟪adjacencyOperator W one, z⟫ = 0
    have hz' : ⟪adjacencyOperator W one, z⟫ = 0 := by simpa [D, Variation.vertexWeight] using hz
    rw [hz', mul_zero]
  have hnearD : ∀ᶠ t : ℝ in nhds 0, D t ≠ 0 := hD.eventually_ne hD0
  have hnear := hW.eventually_reweight hd h u hu hAfirst hA hM
  have hold : shiftedOperator W m one = (2 * (c - m * d)) • one :=
    KernelOperator.constant_one_eigenvector_of_stationary (shiftedKernel W m) (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m) _ hW.stationary
  filter_upwards [hnear, hnearD] with t ht hDt
  obtain ⟨htweight, n, hn, hrow⟩ := ht
  refine ⟨htweight, ?_⟩
  have hmrow : shiftedOperator W m (Variation.vertexWeight (t • h)) =
      (2 * (c - m * d)) • one := by
    simp only [Variation.vertexWeight, map_add, map_smul, hnull, smul_zero, add_zero]
    exact hold
  have hnscalar := congrArg (fun f : Lp ℝ 2 μ => ⟪f, z⟫) hrow
  have hmscalar := congrArg (fun f : Lp ℝ 2 μ => ⟪f, z⟫) hmrow
  simp only [one, z, shiftedOperator_eq, sub_apply, smul_apply, inner_sub_left, real_inner_smul_left,
    KernelOperator.inner_constant_one, Variation.direction_integral_zero, mul_zero] at hnscalar hmscalar
  have hprod : (n - m) * D t = 0 := by
    dsimp only [D]
    linarith
  have hnm : n = m := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hDt)
  simpa only [hnm] using hn
variable [StandardBorelSpace Ω] [NullSingletonClass μ]
theorem FullStationaryClass.selected_energy_null_first_variation
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hmax : ∀ V : Model Ω μ, FullStationaryClass d c V m →
      stationaryEnergy V m ≤ stationaryEnergy W m)
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (h : Variation.WeightDirections μ)
    (hnull : shiftedOperator W m (Variation.directionToL2 h) = 0) :
    (∫ p : Ω × Ω, (shiftedKernel W m p.1 p.2) ^ 2 *
      Variation.directionToL2 h p.1 ∂μ.prod μ) = 0 := by
  let L := ∫ p : Ω × Ω, (shiftedKernel W m p.1 p.2) ^ 2 *
    Variation.directionToL2 h p.1 ∂μ.prod μ
  let Q := ∫ p : Ω × Ω, (shiftedKernel W m p.1 p.2) ^ 2 *
    Variation.directionToL2 h p.2 * Variation.directionToL2 h p.1 ∂μ.prod μ
  let J := fun t : ℝ => stationaryEnergy W m + 2 * t * L + t ^ 2 * Q
  have hnear := hW.eventually_reweight_null hd hregular u hq h hnull
  have hlocal : IsLocalMax J 0 := by
    filter_upwards [hnear] with t ht
    obtain ⟨htweight, hclass⟩ := ht
    let ν := weightedMeasure (μ := μ) (Variation.vertexWeight (t • h))
    have : IsProbabilityMeasure ν := weightedMeasure_probability
      ((Lp.memLp (Variation.vertexWeight (t • h))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative (t • h) htweight)
      (Variation.vertexWeight_integral (t • h))
    obtain ⟨V, hV, henergy⟩ := exists_fullStationary_transport_of_ac (μ := μ)
      (show ν ≪ μ from withDensity_absolutelyContinuous _ _) hclass
    have hle := hmax V hV
    rw [henergy, stationaryEnergy_reweight_smul] at hle
    simpa only [J, L, Q, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero] using hle
  have hderiv : HasDerivAt J (2 * L) 0 := by
    have hlinear := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const L).const_add
      (stationaryEnergy W m)
    have hquadratic := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const Q
    convert hlinear.add hquadratic using 1
    · rfl
    · simp
  have hz := hlocal.hasDerivAt_eq_zero hderiv
  linarith
theorem FullStationaryClass.selected_energy_null_vector_first_variation
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hmax : ∀ V : Model Ω μ, FullStationaryClass d c V m →
      stationaryEnergy V m ≤ stationaryEnergy W m)
    (hν : 0 < 2 * (c - m * d))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (u : Variation.WeightDirections μ)
    (hq : 0 < Variation.weightSecondVariation (shiftedOperator W m) u u)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hnull : shiftedOperator W m f = 0) :
    (∫ p : Ω × Ω, (shiftedKernel W m p.1 p.2) ^ 2 * f p.1 ∂μ.prod μ) = 0 := by
  have hmean := full_null_vector_mean_zero W m _ hν hW.stationary f hnull
  obtain ⟨h, hh⟩ := Variation.exists_direction_of_bounded_mean_zero f hf hmean
  simpa only [hh] using hW.selected_energy_null_first_variation hd hmax hregular u hq h
    (by rwa [hh])
variable [MeasurableEq Ω] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.selected_energy_null_vector_first_variation_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ V : Model Ω μ, FullStationaryClass d c V m →
      stationaryEnergy V m ≤ stationaryEnergy W m)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hnull : shiftedOperator W m f = 0) :
    (∫ p : Ω × Ω, (shiftedKernel W m p.1 p.2) ^ 2 * f p.1 ∂μ.prod μ) = 0 := by
  have hstructure := hW.strict_gap_structure hd hgap
  obtain ⟨w, σ, hw, hmean, hσ, heigen⟩ := hstructure.positive_eigenvector
  obtain ⟨u, hq⟩ := exists_positive_direction_of_eigenvector W m w hw hmean σ hσ heigen
  exact hW.selected_energy_null_vector_first_variation ⟨by linarith [hd.1], hd.2⟩ hmax
    hstructure.stationary_pos hstructure.regular u hq f hf hnull
end Erdos1017.CappedModel
end
end
-- AffineKernelRowEnergy
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
private theorem integral_real_sq (P : Lp ℝ 2 μ) :
    (∫ y, (P y) ^ 2 ∂μ) = ‖P‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with y
  simp only [RCLike.inner_apply, conj_trivial]
  ring
private theorem integral_real_mul (P R : Lp ℝ 2 μ) :
    (∫ y, P y * R y ∂μ) = ⟪P, R⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with y
  simp only [RCLike.inner_apply, conj_trivial]
  ring
private theorem affine_row_pairing (K : Ω → Ω → ℝ) (P R g : Lp ℝ 2 μ)
    (φ : Ω → ℝ) (x : Ω)
    (hrow : ∀ᵐ y ∂μ, K x y = P y + φ x * R y) :
    applyKernel (μ := μ) K g x = ⟪P, g⟫ + φ x * ⟪R, g⟫ := by
  have hP := (Lp.memLp P).integrable_mul (Lp.memLp g)
  have hR := (Lp.memLp R).integrable_mul (Lp.memLp g)
  change Integrable (fun y => P y * g y) μ at hP
  change Integrable (fun y => R y * g y) μ at hR
  change (∫ y, K x y * g y ∂μ) = _
  calc
    _ = ∫ y, P y * g y + φ x * (R y * g y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hrow] with y hy
      rw [hy]
      ring
    _ = _ := by
      rw [integral_add hP (hR.const_mul _), integral_const_mul,
        integral_real_mul, integral_real_mul]
private theorem affine_row_sq (K : Ω → Ω → ℝ) (P R : Lp ℝ 2 μ)
    (φ : Ω → ℝ) (x : Ω)
    (hrow : ∀ᵐ y ∂μ, K x y = P y + φ x * R y) :
    (∫ y, (K x y) ^ 2 ∂μ) =
      ‖P‖ ^ 2 + 2 * φ x * ⟪P, R⟫ + (φ x) ^ 2 * ‖R‖ ^ 2 := by
  have hP := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable P)).mp (Lp.memLp P)
  have hR := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable R)).mp (Lp.memLp R)
  have hPR := (Lp.memLp P).integrable_mul (Lp.memLp R)
  change Integrable (fun y => P y * R y) μ at hPR
  have hsum : Integrable (fun y => (P y) ^ 2 + (2 * φ x) * (P y * R y)) μ :=
    hP.add (hPR.const_mul _)
  calc
    _ = ∫ y, ((P y) ^ 2 + (2 * φ x) * (P y * R y)) +
        (φ x) ^ 2 * (R y) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hrow] with y hy
      rw [hy]
      ring
    _ = _ := by
      rw [integral_add hsum (hR.const_mul _),
        integral_add hP (hPR.const_mul _), integral_const_mul, integral_const_mul,
        integral_real_sq, integral_real_sq, integral_real_mul]
variable [IsProbabilityMeasure μ]
theorem affine_rows_operator_null
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K p.2 p.1)
    (E : Set Ω) (P R : Lp ℝ 2 μ) (φ : Ω → ℝ)
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (hφB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C)
    (hrows : ∀ᵐ x ∂μ, x ∈ E → ∀ᵐ y ∂μ, K x y = P y + φ x * R y)
    (f : Lp ℝ 2 μ) (hsupport : ∀ᵐ x ∂μ, x ∉ E → f x = 0)
    (hmean : (∫ x, f x ∂μ) = 0) (hmoment : (∫ x, φ x * f x ∂μ) = 0) :
    operator K hB0 hK hB f = 0 := by
  have hfi := (Lp.memLp f).integrable (by norm_num)
  have hφfi := hfi.bdd_mul hφ hφB
  apply ext_inner_right ℝ
  intro g
  have hs := operator_symmetric K hB0 hK hB hsym f g
  change ⟪operator K hB0 hK hB f, g⟫ = ⟪f, operator K hB0 hK hB g⟫ at hs
  rw [hs, inner_zero_left, L2.inner_def]
  calc
    _ = ∫ x, f x * (⟪P, g⟫ + φ x * ⟪R, g⟫) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hrows, hsupport, onL2_coe K hK hB g] with x hx hs hg
      change inner ℝ (f x) (onL2 K hK hB g x) = _
      rw [hg]
      simp only [RCLike.inner_apply, conj_trivial]
      by_cases he : x ∈ E
      · rw [affine_row_pairing K P R g φ x (hx he)]
        ring
      · rw [hs he]
        ring
    _ = (∫ x, f x ∂μ) * ⟪P, g⟫ + (∫ x, φ x * f x ∂μ) * ⟪R, g⟫ := by
      have heq : (fun x => f x * (⟪P, g⟫ + φ x * ⟪R, g⟫)) =
          (fun x => f x * ⟪P, g⟫ + (φ x * f x) * ⟪R, g⟫) := by
        funext x
        ring
      rw [heq, integral_add (hfi.mul_const _) (hφfi.mul_const _),
        integral_mul_const, integral_mul_const]
    _ = 0 := by rw [hmean, hmoment]; ring
theorem affine_rows_energy_coefficient
    (K : Ω → Ω → ℝ) {B : ℝ}
    (hK : AEStronglyMeasurable (fun p : Ω × Ω => K p.1 p.2) (μ.prod μ))
    (hB : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2‖ ≤ B)
    (E : Set Ω) (P R : Lp ℝ 2 μ) (φ : Ω → ℝ)
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (hφB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C)
    (hrows : ∀ᵐ x ∂μ, x ∈ E → ∀ᵐ y ∂μ, K x y = P y + φ x * R y)
    (f : Lp ℝ 2 μ) (hsupport : ∀ᵐ x ∂μ, x ∉ E → f x = 0)
    (hmean : (∫ x, f x ∂μ) = 0) (hmoment : (∫ x, φ x * f x ∂μ) = 0) :
    (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 * f p.1 ∂μ.prod μ) =
      ‖R‖ ^ 2 * (∫ x, (φ x) ^ 2 * f x ∂μ) := by
  have hfi := (Lp.memLp f).integrable (by norm_num)
  have hφfi := hfi.bdd_mul hφ hφB
  have hφsqB : ∀ᵐ x ∂μ, ‖(φ x) ^ 2‖ ≤ C ^ 2 := by
    filter_upwards [hφB] with x hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hφsqfi := hfi.bdd_mul (hφ.pow 2) hφsqB
  change Integrable (fun x => (φ x) ^ 2 * f x) μ at hφsqfi
  have hKsqB : ∀ᵐ p ∂μ.prod μ, ‖(K p.1 p.2) ^ 2‖ ≤ B ^ 2 := by
    filter_upwards [hB] with p hp
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hi := (hfi.comp_fst μ).bdd_mul (hK.pow 2) hKsqB
  change Integrable (fun p : Ω × Ω => (K p.1 p.2) ^ 2 * f p.1) (μ.prod μ) at hi
  rw [integral_prod _ hi]
  calc
    _ = ∫ x, (‖P‖ ^ 2 + 2 * φ x * ⟪P, R⟫ + (φ x) ^ 2 * ‖R‖ ^ 2) * f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hrows, hsupport] with x hx hs
      rw [integral_mul_const]
      by_cases he : x ∈ E
      · rw [affine_row_sq K P R φ x (hx he)]
      · rw [hs he]
        ring
    _ = ‖P‖ ^ 2 * (∫ x, f x ∂μ) +
        (2 * ⟪P, R⟫) * (∫ x, φ x * f x ∂μ) +
        ‖R‖ ^ 2 * (∫ x, (φ x) ^ 2 * f x ∂μ) := by
      have heq : (fun x => (‖P‖ ^ 2 + 2 * φ x * ⟪P, R⟫ +
          (φ x) ^ 2 * ‖R‖ ^ 2) * f x) =
          (fun x => (‖P‖ ^ 2 * f x + (2 * ⟪P, R⟫) * (φ x * f x)) +
            ‖R‖ ^ 2 * ((φ x) ^ 2 * f x)) := by
        funext x
        ring
      have hsum : Integrable
          (fun x => ‖P‖ ^ 2 * f x + (2 * ⟪P, R⟫) * (φ x * f x)) μ :=
        (hfi.const_mul _).add (hφfi.const_mul _)
      rw [heq, integral_add hsum (hφsqfi.const_mul _),
        integral_add (hfi.const_mul _) (hφfi.const_mul _), integral_const_mul,
        integral_const_mul, integral_const_mul]
    _ = _ := by rw [hmean, hmoment]; ring
end Erdos1017.KernelOperator
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ] [MeasurableEq Ω]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.affine_rows_quadratic_moment_eq_zero_of_strict_gap
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmax : ∀ V : Model Ω μ, FullStationaryClass d c V m →
      stationaryEnergy V m ≤ stationaryEnergy W m)
    (E : Set Ω) (P R : Lp ℝ 2 μ) (hR : R ≠ 0) (φ : Ω → ℝ)
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (hφB : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C)
    (hrows : ∀ᵐ x ∂μ, x ∈ E → ∀ᵐ y ∂μ,
      shiftedKernel W m x y = P y + φ x * R y)
    (f : Lp ℝ 2 μ) (hf : f ∈ KernelOperator.boundedL2Submodule μ)
    (hsupport : ∀ᵐ x ∂μ, x ∉ E → f x = 0)
    (hmean : (∫ x, f x ∂μ) = 0) (hmoment : (∫ x, φ x * f x ∂μ) = 0) :
    (∫ x, (φ x) ^ 2 * f x ∂μ) = 0 := by
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  have hnull : shiftedOperator W m f = 0 :=
    KernelOperator.affine_rows_operator_null (shiftedKernel W m) (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hsym
      E P R φ hφ hφB hrows f hsupport hmean hmoment
  have hzero := hW.selected_energy_null_vector_first_variation_of_strict_gap
    hd hgap hmax f hf hnull
  rw [KernelOperator.affine_rows_energy_coefficient (shiftedKernel W m)
    (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
    E P R φ hφ hφB hrows f hsupport hmean hmoment] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hR))
end Erdos1017.CappedModel
end
end
