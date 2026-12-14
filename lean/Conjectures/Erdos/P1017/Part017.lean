import Conjectures.Erdos.P1017.Part016
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.UniformSpace.HeineCantor

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- MultipartiteModelComparison
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Erdos1017.CappedModel
theorem sampleDensity_mem {n : ℕ} (c : CliquePair n → CappedColor) :
    sampleDensity c ∈ Icc (0 : ℝ) (1 / 2) := by
  have hnonneg : 0 ≤ ∑ e, CappedColor.adjacency (c e) :=
    Finset.sum_nonneg (fun e _ => (CappedColor.adjacency_mem (c e)).1)
  refine ⟨div_nonneg hnonneg (sq_nonneg _), ?_⟩
  by_cases hn : n = 0
  · subst n
    simp [sampleDensity]
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : (∑ e, CappedColor.adjacency (c e)) ≤ (n.choose 2 : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, card_cliquePair, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) (fun e _ => (CappedColor.adjacency_mem (c e)).2))
  have hchoose := Nat.cast_choose_two ℝ n
  unfold sampleDensity
  apply (div_le_iff₀ (sq_pos_of_pos hnreal)).mpr
  nlinarith
theorem continuous_sampleBenchmark (n : ℕ) :
    Continuous (fun c : CliquePair n → CappedColor => benchmark (sampleDensity c)) :=
  benchmark_continuousOn.comp_continuous
    (by unfold sampleDensity CappedColor.adjacency; fun_prop) sampleDensity_mem
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem integrable_sampleBenchmark (W : Model Ω μ) (n : ℕ) :
    Integrable (fun c => benchmark (sampleDensity c))
      (sampledColorLaw W n : Measure (CliquePair n → CappedColor)) := by
  let B : C(CliquePair n → CappedColor, ℝ) := ⟨_, continuous_sampleBenchmark n⟩
  exact Integrable.of_bound B.continuous.aestronglyMeasurable ‖B‖
    (Eventually.of_forall fun c => B.norm_coe_le_norm c)
private theorem benchmark_error_affine_bound {d : ℝ} (hd : d ∈ Icc (0 : ℝ) (1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      |benchmark x - benchmark d| ≤ ε + K * |x - d| := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous benchmark_continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn benchmark_continuousOn
  let C := max 1 (2 * M)
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  refine ⟨C / δ, div_nonneg hC hδ.le, ?_⟩
  intro x hx
  by_cases hxd : |x - d| < δ
  · have hsmall : |benchmark x - benchmark d| < ε := by
      simpa only [Real.dist_eq] using hclose x hx d hd (by simpa only [Real.dist_eq] using hxd)
    exact hsmall.le.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hC hδ.le) (abs_nonneg _)))
  · have hδx : δ ≤ |x - d| := le_of_not_gt hxd
    have hbound : |benchmark x - benchmark d| ≤ C := by
      calc
        _ ≤ |benchmark x| + |benchmark d| := abs_sub _ _
        _ ≤ M + M := add_le_add (by simpa only [Real.norm_eq_abs] using hM x hx)
          (by simpa only [Real.norm_eq_abs] using hM d hd)
        _ ≤ C := by dsimp [C]; linarith [le_max_right (1 : ℝ) (2 * M)]
    have hlinear : C ≤ C / δ * |x - d| := by
      calc
        C = C / δ * δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hδx (div_nonneg hC hδ.le)
    linarith
theorem sampleBenchmark_abs_error_tendsto (W : Model Ω μ) :
    Tendsto (fun n => ∫ c : CliquePair n → CappedColor,
      |benchmark (sampleDensity c) - benchmark (density W)|
        ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK, hpoint⟩ := benchmark_error_affine_bound (density_mem W) (half_pos hε)
  have hlim := (sampleDensity_abs_error_tendsto W).const_mul K
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  let ν := sampledColorLaw W n
  let F : C(CliquePair n → CappedColor, ℝ) :=
    ⟨fun c => |benchmark (sampleDensity c) - benchmark (density W)|,
      (continuous_sampleBenchmark n |>.sub continuous_const).abs⟩
  let E : C(CliquePair n → CappedColor, ℝ) :=
    ⟨fun c => |sampleDensity c - density W|, by unfold sampleDensity CappedColor.adjacency; fun_prop⟩
  have hF : Integrable F (ν : Measure _) := Integrable.of_bound
    F.continuous.aestronglyMeasurable ‖F‖ (Eventually.of_forall fun c => F.norm_coe_le_norm c)
  have hE : Integrable E (ν : Measure _) := Integrable.of_bound
    E.continuous.aestronglyMeasurable ‖E‖ (Eventually.of_forall fun c => E.norm_coe_le_norm c)
  have hupper : (∫ c, F c ∂(ν : Measure _)) ≤ ε / 2 + K * ∫ c, E c ∂(ν : Measure _) := by
    calc
      _ ≤ ∫ c, ε / 2 + K * E c ∂(ν : Measure _) := by
        apply integral_mono hF ((integrable_const _).add (hE.const_mul K))
        exact fun c => hpoint (sampleDensity c) (sampleDensity_mem c)
      _ = _ := by
        rw [integral_add (integrable_const _) (hE.const_mul K), integral_const_mul]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsmall : K * (∫ c, E c ∂(ν : Measure _)) < ε / 2 := by
    have h := hN n hn
    rw [Real.dist_eq, mul_zero, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hnonneg : 0 ≤ ∫ c, F c ∂(ν : Measure _) :=
    integral_nonneg (fun c => abs_nonneg _)
  change |(∫ c, F c ∂(ν : Measure _)) - 0| < ε
  rw [sub_zero, abs_of_nonneg hnonneg]
  linarith
theorem integral_sampleBenchmark_tendsto (W : Model Ω μ) :
    Tendsto (fun n => ∫ c : CliquePair n → CappedColor, benchmark (sampleDensity c)
      ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)))
      atTop (𝓝 (benchmark (density W))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (sampleBenchmark_abs_error_tendsto W) ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hsmall := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))] at hsmall
  rw [Real.dist_eq]
  have hrewrite : (∫ c, benchmark (sampleDensity c)
      ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) - benchmark (density W) =
      ∫ c, benchmark (sampleDensity c) - benchmark (density W)
        ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)) := by
    rw [integral_sub (integrable_sampleBenchmark W n) (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hrewrite]
  exact abs_integral_le_integral_abs.trans_lt hsmall
theorem sampleCharge_le_benchmark {n : ℕ} (c : CliquePair n → CappedColor) (hn : 0 < n)
    (hdual : WeightedGraph.DualFeasible (configurationGraph c) (chargeMatrix c))
    (hMP : (configurationGraph c).IsCompleteMultipartite) :
    sampleCharge c ≤ benchmark (sampleDensity c) := by
  have hweak := WeightedGraph.dual_objective_le_value (configurationGraph c) (chargeMatrix c) hdual
  rw [chargeMatrix_objective] at hweak
  have hfinite := FractionalMultipartite.normalized_value_le_benchmark (configurationGraph c) hn hMP
  rw [← configuration_adjacency_sum c] at hfinite
  exact (div_le_div_of_nonneg_right hweak (sq_nonneg (n : ℝ))).trans hfinite
theorem objective_le_benchmark_of_sampled_multipartite (W : Model Ω μ) (hW : FullFeasible W)
    (hMP : ∀ n : ℕ, ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      (configurationGraph c).IsCompleteMultipartite) :
    objective W ≤ benchmark (density W) := by
  have hbias : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbound : ∀ᶠ n : ℕ in atTop,
      (1 - 1 / (n : ℝ)) * objective W ≤
        ∫ c, benchmark (sampleDensity c)
          ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let C : C(CliquePair n → CappedColor, ℝ) := ⟨sampleCharge, by unfold sampleCharge CappedColor.charge; fun_prop⟩
    have hC : Integrable C (sampledColorLaw W n : Measure _) := Integrable.of_bound
      C.continuous.aestronglyMeasurable ‖C‖ (Eventually.of_forall fun c => C.norm_coe_le_norm c)
    have hsample : ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
        C c ≤ benchmark (sampleDensity c) := by
      filter_upwards [ae_sampled_configuration_dualFeasible W hW n, hMP n] with c hc hmp
      exact sampleCharge_le_benchmark c (by omega) hc hmp
    have h := integral_mono_ae hC (integrable_sampleBenchmark W n) hsample
    change (∫ c, sampleCharge c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor))) ≤ _ at h
    rwa [integral_sampleCharge W n (by omega)] at h
  simpa using le_of_tendsto_of_tendsto (hbias.mul_const (objective W))
    (integral_sampleBenchmark_tendsto W) hbound
theorem configurationGraph_isCompleteMultipartite_of_partMap {n : ℕ}
    (c : CliquePair n → CappedColor) {ι : Type*} (π : Fin n → ι)
    (hpart : ∀ i j, (configurationGraph c).Adj i j ↔ π i ≠ π j) :
    (configurationGraph c).IsCompleteMultipartite := by
  constructor
  intro i j k hij hjk
  simp only [hpart, not_ne_iff] at hij hjk ⊢
  exact hij.trans hjk
theorem measurableSet_configuration_multipartite (n : ℕ) :
    MeasurableSet {c : CliquePair n → CappedColor |
      (configurationGraph c).IsCompleteMultipartite} := by
  have hadj (i j : Fin n) : MeasurableSet {c : CliquePair n → CappedColor |
      (configurationGraph c).Adj i j} := by
    have hcolor : Continuous (fun c : CliquePair n → CappedColor => pairColor c i j) := by
      unfold pairColor
      split_ifs <;> fun_prop
    exact measurableSet_eq_fun (CappedColor.continuous_adjacency.comp hcolor).measurable measurable_const
  simp only [SimpleGraph.IsCompleteMultipartite, isTrans_def, imp_iff_not_or, not_not,
    ofPred_forall, ofPred_or]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun k => (hadj i j).union ((hadj j k).union (hadj i k).compl))))
theorem ae_sampled_multipartite_of_partition_support (W : Model Ω μ) {ι : Type*} (π : Ω → ι)
    (hpart : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p,
      CappedColor.adjacency z = 1 ↔ π p.1 ≠ π p.2) (n : ℕ) :
    ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      (configurationGraph c).IsCompleteMultipartite := by
  have hpairs : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ), ∀ e : CliquePair n,
      ∀ᵐ z ∂W.kernel (x e.val.1, x e.val.2),
        CappedColor.adjacency z = 1 ↔ π (x e.val.1) ≠ π (x e.val.2) := by
    simp only [ae_all_iff]
    intro e
    exact (DecoratedCounting.measurePreserving_pairProjection (μ := μ) e.val.1 e.val.2
      e.property.ne).quasiMeasurePreserving.ae hpart
  apply Measure.ae_comp_of_ae_ae (measurableSet_configuration_multipartite n)
  filter_upwards [hpairs] with x hx
  have hcolors : ∀ᵐ c ∂cliqueLaw W x, ∀ e : CliquePair n,
      CappedColor.adjacency (c e) = 1 ↔ π (x e.val.1) ≠ π (x e.val.2) := by
    simp only [ae_all_iff]
    intro e
    exact (measurePreserving_eval (fun e : CliquePair n =>
      W.kernel (x e.val.1, x e.val.2)) e).quasiMeasurePreserving.ae (hx e)
  filter_upwards [hcolors] with c hc
  apply configurationGraph_isCompleteMultipartite_of_partMap c (π ∘ x)
  intro i j
  change CappedColor.adjacency (pairColor c i j) = 1 ↔ π (x i) ≠ π (x j)
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pairColor_lt c i j hij]
    exact hc ⟨(i, j), hij⟩
  · simp
  · rw [pairColor_symm, pairColor_lt c j i hji]
    exact (hc ⟨(j, i), hji⟩).trans ne_comm
theorem objective_le_benchmark_of_partition_support (W : Model Ω μ) (hW : FullFeasible W)
    {ι : Type*} (π : Ω → ι)
    (hpart : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p,
      CappedColor.adjacency z = 1 ↔ π p.1 ≠ π p.2) :
    objective W ≤ benchmark (density W) :=
  objective_le_benchmark_of_sampled_multipartite W hW
    (ae_sampled_multipartite_of_partition_support W π hpart)
end Erdos1017.CappedModel
end
end
-- CountableClassEditStructure
section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open scoped Classical in
theorem countableClassEdit_kernel (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) (p : Ω × Ω) :
    (countableClassEdit W t ht m hm).kernel p =
      if 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 then
        Measure.dirac (if (t p.1).2 = (t p.2).2 then CappedColor.absent
          else CappedColor.present m hm)
      else W.kernel p := by
  classical
  change W.editKernel (classReplacementColor t m hm) p = _
  rw [DecoratedKernel.editKernel_apply _ _ (measurable_classReplacementColor t ht m hm)]
  by_cases hclass : 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1
  · simp only [classReplacementColor, ite_eq_left hclass]
    by_cases hlabel : (t p.1).2 = (t p.2).2 <;>
      simp [hlabel, Measure.map_const]
  · simp [classReplacementColor, hclass]
open scoped Classical in
theorem countableClassEdit_moment (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) (f : CappedColor → ℝ) (p : Ω × Ω) :
    (countableClassEdit W t ht m hm).moment f p =
      if 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 then
        f (if (t p.1).2 = (t p.2).2 then CappedColor.absent else CappedColor.present m hm)
      else W.moment f p := by
  rw [DecoratedKernel.moment, countableClassEdit_kernel]
  by_cases hclass : 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1
  · simp only [ite_eq_left hclass, integral_dirac]
  · simp only [ite_eq_right hclass, DecoratedKernel.moment]
theorem ae_shiftedMoment_zero_on_same_positive_class (W : Model Ω μ)
    (t : Ω → ℕ × ℕ) (m : ℝ)
    (hzero : ∀ k : ℕ, 0 < k → ∀ᵐ p ∂μ.prod μ,
      (t p.1).1 = k ∧ (t p.2).1 = k → shiftedMoment W m p = 0) :
    ∀ᵐ p ∂μ.prod μ,
      0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 → shiftedMoment W m p = 0 := by
  have hall : ∀ᵐ p ∂μ.prod μ, ∀ k : {k : ℕ // 0 < k},
      (t p.1).1 = k.val ∧ (t p.2).1 = k.val → shiftedMoment W m p = 0 :=
    ae_all_iff.mpr (fun k => hzero k.val k.property)
  filter_upwards [hall] with p hp hclass
  exact hp ⟨(t p.1).1, hclass.1⟩ ⟨rfl, hclass.2.symm⟩
theorem shiftedMoment_countableClassEdit_ae_eq (W : Model Ω μ)
    (t : Ω → ℕ × ℕ) (ht : Measurable t) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 → shiftedMoment W m p = 0) :
    ∀ᵐ p ∂μ.prod μ, shiftedMoment (countableClassEdit W t ht m hm) m p = shiftedMoment W m p := by
  filter_upwards [hzero] with p hp
  change (countableClassEdit W t ht m hm).moment (shiftedColor m) p = _
  rw [countableClassEdit_moment]
  by_cases hclass : 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1
  · rw [ite_eq_left hclass, hp hclass]
    by_cases hlabel : (t p.1).2 = (t p.2).2 <;>
      simp [hlabel, shiftedColor, CappedColor.absent, CappedColor.present,
        CappedColor.charge, CappedColor.adjacency]
  · simp [hclass, shiftedMoment]
theorem countableClassEdit_preserves_shifted_geometry {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t) (F : Ω → H) (ν m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1)
    (hclass : ∀ᵐ p ∂μ.prod μ,
      0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 → shiftedMoment W m p = 0)
    (hrep : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = 0 ↔
      ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) :
    (∀ᵐ p ∂μ.prod μ, shiftedMoment (countableClassEdit W t ht m hm) m p = ν - ⟪F p.1, F p.2⟫) ∧
    (∀ᵐ p ∂μ.prod μ, shiftedMoment (countableClassEdit W t ht m hm) m p = 0 ↔
      ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2) ∧
    (∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment (countableClassEdit W t ht m hm) m p) := by
  have heq := shiftedMoment_countableClassEdit_ae_eq W t ht m hm hclass
  constructor
  · filter_upwards [heq, hrep] with p hp hrepP
    exact hp.trans hrepP
  constructor
  · filter_upwards [heq, hzero] with p hp hzeroP
    rwa [hp]
  · filter_upwards [heq, hnonneg] with p hp hnonnegP
    rwa [hp]
theorem countableClassEdit_complementary (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) :
    ∀ᵐ p ∂μ.prod μ, (1 - (countableClassEdit W t ht m hm).moment CappedColor.adjacency p) *
      shiftedMoment (countableClassEdit W t ht m hm) m p = 0 := by
  classical
  filter_upwards [hcomp] with p hp
  change (1 - (countableClassEdit W t ht m hm).moment CappedColor.adjacency p) *
    (countableClassEdit W t ht m hm).moment (shiftedColor m) p = 0
  rw [countableClassEdit_moment, countableClassEdit_moment]
  by_cases hclass : 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1
  · simp only [ite_eq_left hclass]
    by_cases hlabel : (t p.1).2 = (t p.2).2 <;>
      simp [hlabel, shiftedColor, CappedColor.absent, CappedColor.present,
        CappedColor.charge, CappedColor.adjacency]
  · simpa [hclass, shiftedMoment] using hp
theorem countableClassEdit_shifted_deterministic (W : Model Ω μ)
    (t : Ω → ℕ × ℕ) (ht : Measurable t) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂(countableClassEdit W t ht m hm).kernel p,
      shiftedColor m c = shiftedMoment (countableClassEdit W t ht m hm) m p := by
  classical
  filter_upwards [hdet] with p hp
  rw [countableClassEdit_kernel]
  change ∀ᵐ c ∂(if 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 then
      Measure.dirac (if (t p.1).2 = (t p.2).2 then CappedColor.absent else CappedColor.present m hm)
      else W.kernel p), shiftedColor m c = (countableClassEdit W t ht m hm).moment (shiftedColor m) p
  rw [countableClassEdit_moment]
  by_cases hclass : 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1
  · simp only [ite_eq_left hclass]
    simp
  · simpa only [ite_eq_right hclass, shiftedMoment] using hp
omit [MeasurableSpace Ω] in
theorem same_positive_class_of_truncated (t : Ω → ℕ × ℕ) (N : ℕ) (p : Ω × Ω)
    (hclass : 0 < (truncatedClassLabels t N p.1).1 ∧
      (truncatedClassLabels t N p.1).1 = (truncatedClassLabels t N p.2).1) :
    0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 := by
  by_cases hfirst : (t p.1).1 ≤ N
  · by_cases hsecond : (t p.2).1 ≤ N
    · simpa [truncatedClassLabels, hfirst, hsecond] using hclass
    · simp [truncatedClassLabels, hfirst, hsecond] at hclass
      omega
  · simp [truncatedClassLabels, hfirst] at hclass
theorem shiftedMoment_prefixClassEdit_ae_eq (W : Model Ω μ)
    (t : Ω → ℕ × ℕ) (ht : Measurable t) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 → shiftedMoment W m p = 0) (N : ℕ) :
    ∀ᵐ p ∂μ.prod μ, shiftedMoment (prefixClassEdit W t ht m hm N) m p = shiftedMoment W m p := by
  apply shiftedMoment_countableClassEdit_ae_eq
  filter_upwards [hzero] with p hp hclass
  exact hp (same_positive_class_of_truncated t N p hclass)
theorem prefixClassEdit_preserves_shifted_geometry {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t) (F : Ω → H) (ν m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1)
    (hclass : ∀ᵐ p ∂μ.prod μ,
      0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 → shiftedMoment W m p = 0)
    (hrep : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = 0 ↔
      ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) (N : ℕ) :
    (∀ᵐ p ∂μ.prod μ, shiftedMoment (prefixClassEdit W t ht m hm N) m p = ν - ⟪F p.1, F p.2⟫) ∧
    (∀ᵐ p ∂μ.prod μ, shiftedMoment (prefixClassEdit W t ht m hm N) m p = 0 ↔
      ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2) ∧
    (∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment (prefixClassEdit W t ht m hm N) m p) := by
  apply countableClassEdit_preserves_shifted_geometry W _ _ F ν m hm _ hrep hzero hnonneg
  filter_upwards [hclass] with p hp hpositive
  exact hp (same_positive_class_of_truncated t N p hpositive)
theorem prefixClassEdit_complementary (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) (N : ℕ) :
    ∀ᵐ p ∂μ.prod μ, (1 - (prefixClassEdit W t ht m hm N).moment CappedColor.adjacency p) *
      shiftedMoment (prefixClassEdit W t ht m hm N) m p = 0 :=
  countableClassEdit_complementary W _ _ m hm hcomp
theorem prefixClassEdit_shifted_deterministic (W : Model Ω μ)
    (t : Ω → ℕ × ℕ) (ht : Measurable t) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) (N : ℕ) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂(prefixClassEdit W t ht m hm N).kernel p,
      shiftedColor m c = shiftedMoment (prefixClassEdit W t ht m hm N) m p :=
  countableClassEdit_shifted_deterministic W _ _ m hm hdet
open scoped Classical in
def classPartLabel (t : Ω → ℕ × ℕ) (x : Ω) : (ℕ × ℕ) ⊕ Ω :=
  if 0 < (t x).1 then Sum.inl (t x) else Sum.inr x
omit [MeasurableSpace Ω] in
theorem classPartLabel_ne_iff_of_same_positive_class (t : Ω → ℕ × ℕ) (p : Ω × Ω)
    (hclass : 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1) :
    classPartLabel t p.1 ≠ classPartLabel t p.2 ↔ (t p.1).2 ≠ (t p.2).2 := by
  classical
  have hsecond : 0 < (t p.2).1 := hclass.2 ▸ hclass.1
  simp only [classPartLabel, ite_eq_left hclass.1, ite_eq_left hsecond, ne_eq, Sum.inl.injEq]
  constructor
  · intro hne heq
    exact hne (Prod.ext hclass.2 heq)
  · intro hne heq
    exact hne (congrArg Prod.snd heq)
omit [MeasurableSpace Ω] in
theorem classPartLabel_ne_of_outside (t : Ω → ℕ × ℕ) (p : Ω × Ω) (hne : p.1 ≠ p.2)
    (hclass : ¬(0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1)) :
    classPartLabel t p.1 ≠ classPartLabel t p.2 := by
  classical
  by_cases hfirst : 0 < (t p.1).1
  · by_cases hsecond : 0 < (t p.2).1
    · simp only [classPartLabel, ite_eq_left hfirst, ite_eq_left hsecond, ne_eq, Sum.inl.injEq]
      intro heq
      exact hclass ⟨hfirst, congrArg Prod.fst heq⟩
    · simp [classPartLabel, hfirst, hsecond]
  · by_cases hsecond : 0 < (t p.2).1
    · simp [classPartLabel, hfirst, hsecond]
    · simpa [classPartLabel, hfirst, hsecond] using hne
theorem countableClassEdit_partition_support (W : Model Ω μ)
    (t : Ω → ℕ × ℕ) (ht : Measurable t) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (houtside : ∀ᵐ p ∂μ.prod μ,
      ¬(0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1) → W.moment CappedColor.adjacency p = 1)
    (hdiag : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂(countableClassEdit W t ht m hm).kernel p,
      CappedColor.adjacency c = 1 ↔ classPartLabel t p.1 ≠ classPartLabel t p.2 := by
  classical
  filter_upwards [houtside, hdiag] with p hp hne
  rw [countableClassEdit_kernel]
  by_cases hclass : 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1
  · rw [ite_eq_left hclass]
    have hlabels := classPartLabel_ne_iff_of_same_positive_class t p hclass
    by_cases hlabel : (t p.1).2 = (t p.2).2 <;>
      simp [hlabel, hlabels, CappedColor.absent, CappedColor.present, CappedColor.adjacency]
  · rw [ite_eq_right hclass]
    have hlabels := classPartLabel_ne_of_outside t p hne hclass
    filter_upwards [ae_adjacency_one_of_moment_one W p (hp hclass)] with c hc
    simp [hc, hlabels]
variable [IsProbabilityMeasure μ]
theorem countableClassEdit_partition_support_of_atomless [MeasurableEq Ω] [NullSingletonClass μ]
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (houtside : ∀ᵐ p ∂μ.prod μ,
      ¬(0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1) → W.moment CappedColor.adjacency p = 1) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂(countableClassEdit W t ht m hm).kernel p,
      CappedColor.adjacency c = 1 ↔ classPartLabel t p.1 ≠ classPartLabel t p.2 := by
  apply countableClassEdit_partition_support W t ht m hm houtside
  rw [ae_iff]
  change (μ.prod μ) {p : Ω × Ω | ¬p.1 ≠ p.2} = 0
  simp only [not_ne_iff]
  change (μ.prod μ) (Set.diagonal Ω) = 0
  rw [Measure.prod_apply measurableSet_diagonal]
  have hpre (x : Ω) : Prod.mk x ⁻¹' Set.diagonal Ω = {x} := by
    ext y
    simp [Set.diagonal, eq_comm]
  simp_rw [hpre, measure_singleton]
  simp
theorem countableClassEdit_objective_le_benchmark (W : Model Ω μ)
    (t : Ω → ℕ × ℕ) (ht : Measurable t) (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (houtside : ∀ᵐ p ∂μ.prod μ,
      ¬(0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1) → W.moment CappedColor.adjacency p = 1)
    (hdiag : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2)
    (hfull : FullFeasible (countableClassEdit W t ht m hm)) :
    objective (countableClassEdit W t ht m hm) ≤ benchmark (density (countableClassEdit W t ht m hm)) :=
  objective_le_benchmark_of_partition_support _ hfull (classPartLabel t)
    (countableClassEdit_partition_support W t ht m hm houtside hdiag)
theorem countableClassEdit_objective_le_benchmark_of_atomless [MeasurableEq Ω] [NullSingletonClass μ]
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1)
    (houtside : ∀ᵐ p ∂μ.prod μ,
      ¬(0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1) → W.moment CappedColor.adjacency p = 1)
    (hfull : FullFeasible (countableClassEdit W t ht m hm)) :
    objective (countableClassEdit W t ht m hm) ≤ benchmark (density (countableClassEdit W t ht m hm)) :=
  objective_le_benchmark_of_partition_support _ hfull (classPartLabel t)
    (countableClassEdit_partition_support_of_atomless W t ht m hm houtside)
end Erdos1017.CappedModel
end
end
-- CountableClassPatchStep
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open scoped Classical in
omit [IsProbabilityMeasure μ] in
theorem prefixClassEdit_kernel_ite (W : Model Ω μ)
    (t : Ω → ℕ × ℕ) (ht : Measurable t) (m : ℝ)
    (hm : m ∈ Icc (-3 : ℝ) 1) (N : ℕ) (p : Ω × Ω) :
    (prefixClassEdit W t ht m hm N).kernel p =
      if 0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 ∧ (t p.1).1 ≤ N then
        Measure.dirac (if (t p.1).2 = (t p.2).2 then CappedColor.absent
          else CappedColor.present m hm)
      else W.kernel p := by
  classical
  change (countableClassEdit W (truncatedClassLabels t N)
    (measurable_truncatedClassLabels t ht N) m hm).kernel p = _
  rw [countableClassEdit_kernel]
  by_cases hfirst : (t p.1).1 ≤ N
  · by_cases hsecond : (t p.2).1 ≤ N
    · simp [truncatedClassLabels, hfirst, hsecond]
    · have hne : (t p.1).1 ≠ (t p.2).1 := by omega
      have hcond : ¬(0 < (t p.1).1 ∧ (t p.1).1 = 0) := by omega
      simp [truncatedClassLabels, hfirst, hsecond, hne, hcond]
  · simp [truncatedClassLabels, hfirst]
open scoped Classical in
omit [IsProbabilityMeasure μ] in
theorem prefixClassEdit_succ_kernel_eq_patchZeroClass {k : ℕ}
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) (N : ℕ)
    (L : Ω → Fin k) (hL : Measurable L)
    (hpart : ∀ x : Ω, (t x).1 = N + 1 → (L x).val = (t x).2)
    (p : Ω × Ω) :
    (prefixClassEdit W t ht m hm (N + 1)).kernel p =
      (patchZeroClass (prefixClassEdit W t ht m hm N)
        {x | (t x).1 = N + 1}
        (measurableSet_eq_fun ht.fst measurable_const) m hm L hL).kernel p := by
  classical
  rw [prefixClassEdit_kernel_ite, patchZeroClass_kernel,
    prefixClassEdit_kernel_ite]
  by_cases hnext : (t p.1).1 = N + 1 ∧ (t p.2).1 = N + 1
  · have hnew : 0 < (t p.1).1 ∧
        (t p.1).1 = (t p.2).1 ∧ (t p.1).1 ≤ N + 1 := by
      omega
    have hold : ¬(0 < (t p.1).1 ∧
        (t p.1).1 = (t p.2).1 ∧ (t p.1).1 ≤ N) := by
      omega
    have hlabel : (L p.1 = L p.2) ↔ (t p.1).2 = (t p.2).2 := by
      constructor
      · intro h
        rw [← hpart p.1 hnext.1, ← hpart p.2 hnext.2, h]
      · intro h
        apply Fin.ext
        rw [hpart p.1 hnext.1, hpart p.2 hnext.2, h]
    simp [hnext, hlabel]
  · have hiff :
        (0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 ∧ (t p.1).1 ≤ N + 1) ↔
          (0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 ∧ (t p.1).1 ≤ N) := by
      omega
    simp [hnext, hiff]
end Erdos1017.CappedModel
end
end
-- CountableClassPrefixFacts
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem prefixClassEdit_kernel_eq_of_first_label_gt
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) (N : ℕ)
    (p : Ω × Ω) (hfirst : N < (t p.1).1) :
    (prefixClassEdit W t ht m hm N).kernel p = W.kernel p := by
  rw [prefixClassEdit_kernel_ite]
  have hnot : ¬(0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 ∧
      (t p.1).1 ≤ N) := by
    intro h
    omega
  exact ite_eq_right hnot
omit [IsProbabilityMeasure μ] in
theorem prefixClassEdit_kernel_eq_of_unreached
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) (N i : ℕ) (hNi : N < i)
    (p : Ω × Ω) (hp1 : (t p.1).1 = i) (_hp2 : (t p.2).1 = i) :
    (prefixClassEdit W t ht m hm N).kernel p = W.kernel p := by
  exact prefixClassEdit_kernel_eq_of_first_label_gt W t ht m hm N p
    (hp1.symm ▸ hNi)
omit [IsProbabilityMeasure μ] in
theorem restrictedCliquePresence_prefixClassEdit_eq_of_unreached
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) (N i : ℕ) (hNi : N < i)
    (j : ℕ) :
    restrictedCliquePresence (prefixClassEdit W t ht m hm N)
        {x | (t x).1 = i} j =
      restrictedCliquePresence W {x | (t x).1 = i} j := by
  let s : Set Ω := {x | (t x).1 = i}
  have hs : MeasurableSet s := measurableSet_eq_fun ht.fst measurable_const
  have hpi : MeasurableSet (Set.univ.pi (fun _ : Fin j => s)) :=
    MeasurableSet.pi countable_univ (fun _ _ => hs)
  have hLaw (x : Fin j → Ω) (hx : x ∈ Set.univ.pi (fun _ : Fin j => s)) :
      cliqueLaw (prefixClassEdit W t ht m hm N) x = cliqueLaw W x := by
    unfold cliqueLaw DecoratedKernel.sampleLaw
    congr 1
    funext e
    apply prefixClassEdit_kernel_eq_of_unreached W t ht m hm N i hNi
    · exact Set.mem_pi.mp hx _ (Set.mem_univ _)
    · exact Set.mem_pi.mp hx _ (Set.mem_univ _)
  unfold restrictedCliquePresence
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hpi] with x hx
  rw [hLaw x hx]
omit [IsProbabilityMeasure μ] in
theorem integral_moment_prefixClassEdit_eq_of_unreached
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) (N i : ℕ) (hNi : N < i)
    (f : CappedColor → ℝ) :
    (∫ p in {x | (t x).1 = i} ×ˢ {x | (t x).1 = i},
      (prefixClassEdit W t ht m hm N).moment f p ∂μ.prod μ) =
      ∫ p in {x | (t x).1 = i} ×ˢ {x | (t x).1 = i},
        W.moment f p ∂μ.prod μ := by
  have hs : MeasurableSet {x : Ω | (t x).1 = i} :=
    measurableSet_eq_fun ht.fst measurable_const
  have hsq : MeasurableSet
      ({x | (t x).1 = i} ×ˢ {x | (t x).1 = i}) := hs.prod hs
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hsq] with p hp
  change (∫ c, f c ∂(prefixClassEdit W t ht m hm N).kernel p) =
    ∫ c, f c ∂W.kernel p
  rw [prefixClassEdit_kernel_eq_of_unreached W t ht m hm N i hNi p hp.1 hp.2]
end Erdos1017.CappedModel
end
end
-- DecoratedKernelExtensionality
section
namespace Erdos1017.DecoratedKernel
open MeasureTheory ProbabilityTheory
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C] {μ : Measure Ω}
theorem ext_kernel (W V : DecoratedKernel Ω C μ)
    (h : ∀ p, W.kernel p = V.kernel p) : W = V := by
  have hkernel : W.kernel = V.kernel := Kernel.ext h
  cases W
  cases V
  cases hkernel
  rfl
end Erdos1017.DecoratedKernel
end
-- CountableZeroClassInduction
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem prefixClassEdit_zero_eq (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) : prefixClassEdit W t ht m hm 0 = W := by
  apply DecoratedKernel.ext_kernel
  intro p
  rw [prefixClassEdit_kernel_ite]
  apply ite_eq_right
  omega
omit [IsProbabilityMeasure μ] in
theorem prefixClassEdit_succ_eq_of_missing_label
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Icc (-3 : ℝ) 1) (N : ℕ)
    (hmissing : ∀ x, (t x).1 ≠ N + 1) :
    prefixClassEdit W t ht m hm (N + 1) = prefixClassEdit W t ht m hm N := by
  apply DecoratedKernel.ext_kernel
  intro p
  rw [prefixClassEdit_kernel_ite, prefixClassEdit_kernel_ite]
  have hiff : (0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 ∧ (t p.1).1 ≤ N + 1) ↔
      (0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 ∧ (t p.1).1 ≤ N) := by
    have hp := hmissing p.1
    omega
  simp only [hiff]
theorem prefixClassEdit_fullFeasible_means
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [MeasurableSingletonClass H] [BorelSpace H]
    [OpensMeasurableSpace H] [SecondCountableTopology H]
    (W : Model Ω μ) (hW : FullFeasible W) (F : Ω → H) (hF : Measurable F)
    (ν m : ℝ) (hν : 0 ≤ ν) (hm : m ∈ Icc (-3 : ℝ) 1)
    (v : ι → H) (hv : ∀ i, ‖v i‖ = Real.sqrt ν)
    (hpos : ∀ i, 0 < μ {x | F x = v i}) (k : ι → ℕ)
    (hclique : ∀ i, 0 < restrictedCliquePresence W {x | F x = v i} (k i))
    (L : ∀ i, Ω → Fin (k i)) (hL : ∀ i, Measurable (L i))
    (hmatch : ∀ i, (μ.real {x | F x = v i}) ^ 2 -
      ∑ j, (patchLabelMass (μ := μ) {x | F x = v i} (L i) j) ^ 2 =
        ∫ p in {x | F x = v i} ×ˢ {x | F x = v i},
          W.moment CappedColor.adjacency p ∂μ.prod μ)
    (e : ι ↪ ℕ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (htag : ∀ i x, F x = v i → t x = (e i + 1, (L i x).val))
    (houtside : ∀ x, (∀ i, F x ≠ v i) → t x = (0, 0))
    (hclassZero : ∀ᵐ p ∂μ.prod μ,
      0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 → shiftedMoment W m p = 0)
    (hrep : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = 0 ↔
      ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∀ N, FullFeasible (prefixClassEdit W t ht m hm N) ∧
      density (prefixClassEdit W t ht m hm N) = density W ∧
      objective (prefixClassEdit W t ht m hm N) = objective W := by
  classical
  intro N
  induction N with
  | zero =>
      rw [prefixClassEdit_zero_eq]
      exact ⟨hW, rfl, rfl⟩
  | succ N ih =>
      by_cases hcode : ∃ i, e i = N
      · obtain ⟨i, hi⟩ := hcode
        let V := prefixClassEdit W t ht m hm N
        have hclass : {x : Ω | (t x).1 = N + 1} = {x | F x = v i} := by
          ext x
          change (t x).1 = N + 1 ↔ F x = v i
          simpa only [hi, mem_ofPred_eq] using countableClassLabels_encoding_index_eq_iff
            (fun j => {x | F x = v j}) L e t htag houtside i x
        have hgeometry := prefixClassEdit_preserves_shifted_geometry W t ht F ν m hm
          hclassZero hrep hzero hnonneg N
        have hcliqueV : 0 < restrictedCliquePresence V {x | F x = v i} (k i) := by
          have heq := restrictedCliquePresence_prefixClassEdit_eq_of_unreached
            W t ht m hm N (N + 1) (Nat.lt_succ_self N) (k i)
          rw [hclass] at heq
          exact heq.symm ▸ hclique i
        have hinternal : (∫ p in {x | F x = v i} ×ˢ {x | F x = v i},
            V.moment CappedColor.adjacency p ∂μ.prod μ) =
            ∫ p in {x | F x = v i} ×ˢ {x | F x = v i},
              W.moment CappedColor.adjacency p ∂μ.prod μ := by
          have heq := integral_moment_prefixClassEdit_eq_of_unreached
            W t ht m hm N (N + 1) (Nat.lt_succ_self N) CappedColor.adjacency
          simpa only [hclass] using heq
        have hmatchV := (hmatch i).trans hinternal.symm
        have hs : MeasurableSet {x | F x = v i} := hF (measurableSet_singleton (v i))
        have hzeroClass := ae_shiftedMoment_zero_on_featureFiber V F (v i) ν m hν (hv i) hgeometry.1
        have hcharge : ∀ᵐ p ∂(μ.prod μ).restrict ({x | F x = v i} ×ˢ {x | F x = v i}),
            V.moment CappedColor.charge p = m * V.moment CappedColor.adjacency p := by
          filter_upwards [ae_restrict_mem (hs.prod hs), ae_restrict_of_ae hzeroClass] with p hp hz
          have hM := hz hp
          rw [shiftedMoment_eq] at hM
          linarith
        have hfull := fullFeasible_patchZeroClass_of_positive_clique V ih.1 F hF (v i) ν m
          hν (hv i) (hpos i) hcliqueV hm (L i) (hL i) hgeometry.1 hgeometry.2.1 hgeometry.2.2
          (prefixClassEdit_complementary W t ht m hm hcomp N)
          (prefixClassEdit_shifted_deterministic W t ht m hm hdet N)
        have hmean := density_objective_patchZeroClass_eq V {x | F x = v i} hs m hm
          (L i) (hL i) hmatchV hcharge
        have hpart : ∀ x : Ω, (t x).1 = N + 1 → (L i x).val = (t x).2 := by
          intro x hx
          have hFx : F x = v i := by
            change x ∈ {x | F x = v i}
            rw [← hclass]
            exact hx
          exact (congrArg Prod.snd (htag i x hFx)).symm
        have hstep : prefixClassEdit W t ht m hm (N + 1) =
            patchZeroClass V {x | F x = v i} hs m hm (L i) (hL i) := by
          apply DecoratedKernel.ext_kernel
          intro p
          have heq := prefixClassEdit_succ_kernel_eq_patchZeroClass W t ht m hm N (L i) (hL i) hpart p
          simpa only [hclass] using heq
        rw [hstep]
        exact ⟨hfull, hmean.1.trans ih.2.1, hmean.2.trans ih.2.2⟩
      · have hmissing : ∀ x, (t x).1 ≠ N + 1 := by
          intro x hx
          by_cases hex : ∃ i, F x = v i
          · obtain ⟨i, hFx⟩ := hex
            have htagx := htag i x hFx
            have hei : e i = N := by
              have hfirst := congrArg Prod.fst htagx
              omega
            exact hcode ⟨i, hei⟩
          · have hnot : ∀ i, F x ≠ v i := by
              intro i hi
              exact hex ⟨i, hi⟩
            rw [houtside x hnot] at hx
            omega
        rw [prefixClassEdit_succ_eq_of_missing_label W t ht m hm N hmissing]
        exact ih
end Erdos1017.CappedModel
end
end
-- CountableClassEditMeans
section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem prefixClassEdit_moment_integral_tendsto
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1) (f : C(CappedColor, ℝ)) :
    Tendsto (fun N => ∫ p, (prefixClassEdit W t ht m hm N).moment f p ∂μ.prod μ) atTop
      (𝓝 (∫ p, (countableClassEdit W t ht m hm).moment f p ∂μ.prod μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro N
    exact ((prefixClassEdit W t ht m hm N).stronglyMeasurable_moment
      f.continuous.stronglyMeasurable).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    filter_upwards with p
    have h := norm_integral_le_of_norm_le_const (μ := (prefixClassEdit W t ht m hm N).kernel p)
      (Eventually.of_forall f.norm_coe_le_norm)
    simpa only [DecoratedKernel.moment, probReal_univ, mul_one] using h
  · filter_upwards with p
    have heq : (fun N => (prefixClassEdit W t ht m hm N).moment f p) =ᶠ[atTop]
        (fun _ => (countableClassEdit W t ht m hm).moment f p) := by
      filter_upwards [eventually_ge_atTop (max (t p.1).1 (t p.2).1)] with N hN
      unfold DecoratedKernel.moment
      rw [prefixClassEdit_kernel_eq W t ht m hm N p
        ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)]
    exact (tendsto_congr' heq).mpr tendsto_const_nhds
theorem prefixClassEdit_density_tendsto
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1) :
    Tendsto (fun N => density (prefixClassEdit W t ht m hm N)) atTop
      (𝓝 (density (countableClassEdit W t ht m hm))) :=
  (prefixClassEdit_moment_integral_tendsto W t ht m hm
    ⟨CappedColor.adjacency, CappedColor.continuous_adjacency⟩).div_const 2
theorem prefixClassEdit_objective_tendsto
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1) :
    Tendsto (fun N => objective (prefixClassEdit W t ht m hm N)) atTop
      (𝓝 (objective (countableClassEdit W t ht m hm))) :=
  (prefixClassEdit_moment_integral_tendsto W t ht m hm
    ⟨CappedColor.charge, CappedColor.continuous_charge⟩).div_const 2
theorem countableClassEdit_density_eq_of_prefix
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1) (d : ℝ)
    (hd : ∀ N, density (prefixClassEdit W t ht m hm N) = d) :
    density (countableClassEdit W t ht m hm) = d := by
  apply tendsto_nhds_unique (prefixClassEdit_density_tendsto W t ht m hm)
  simpa only [hd] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => d) atTop (𝓝 d))
theorem countableClassEdit_objective_eq_of_prefix
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1) (c : ℝ)
    (hc : ∀ N, objective (prefixClassEdit W t ht m hm N) = c) :
    objective (countableClassEdit W t ht m hm) = c := by
  apply tendsto_nhds_unique (prefixClassEdit_objective_tendsto W t ht m hm)
  simpa only [hc] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c))
theorem countableClassEdit_means_eq_of_prefix
    (W : Model Ω μ) (t : Ω → ℕ × ℕ) (ht : Measurable t)
    (m : ℝ) (hm : m ∈ Set.Icc (-3 : ℝ) 1)
    (hd : ∀ N, density (prefixClassEdit W t ht m hm N) = density W)
    (hc : ∀ N, objective (prefixClassEdit W t ht m hm N) = objective W) :
    density (countableClassEdit W t ht m hm) = density W ∧
      objective (countableClassEdit W t ht m hm) = objective W :=
  ⟨countableClassEdit_density_eq_of_prefix W t ht m hm (density W) hd,
    countableClassEdit_objective_eq_of_prefix W t ht m hm (objective W) hc⟩
end Erdos1017.CappedModel
end
end
-- AnchoredEigenbasis
section
noncomputable section
open Module
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
universe u
theorem exists_eigen_hilbertBasis_containing
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric)
    (v : E) (hv : ‖v‖ = 1) (ν : ℝ) (heigen : T v = ν • v) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ E) (t : ι → ℝ) (j : ι),
      (∀ i, T (b i) = t i • b i) ∧ b j = v ∧ t j = ν := by
  classical
  let V := fun t : ℝ => End.eigenspace T.toLinearMap t
  let hcomplete (t : ℝ) : CompleteSpace (V t) :=
    (ContinuousLinearMap.isClosed_eigenspace T t).completeSpace_coe
  let S (t : ℝ) : Set (V t) := {x | (x : E) = v}
  have honS (t : ℝ) : Orthonormal ℝ ((↑) : S t → V t) := by
    have : Subsingleton (S t) := ⟨by
      intro x y
      apply Subtype.ext
      apply Subtype.ext
      exact x.property.trans y.property.symm⟩
    apply orthonormal_subsingleton_iff.mpr
    intro x
    change ‖(x.val : E)‖ = 1
    rw [x.property, hv]
  choose I b hsub hb using fun t : ℝ => (honS t).exists_hilbertBasis_extension
  let e : (Σ t, I t) → E := fun i => (b i.1 i.2 : E)
  have hon : Orthonormal ℝ e := by
    constructor
    · intro i
      exact (b i.1).orthonormal.norm_eq_one i.2
    · rintro ⟨t, i⟩ ⟨s, j⟩ hij
      by_cases hts : t = s
      · subst s
        have hij' : i ≠ j := fun h => hij (by cases h; rfl)
        exact (b t).orthonormal.inner_eq_zero hij'
      · exact hs.orthogonalFamily_eigenspaces hts (b t i) (b s j)
  have htotal : (Submodule.span ℝ (Set.range e))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have he (i : Σ t, I t) : ⟪e i, v⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hv (e i) (Submodule.subset_span (Set.mem_range_self i))
    have hrow (t : ℝ) (u : V t) : ⟪(u : E), v⟫ = 0 := by
      let L : V t →L[ℝ] ℝ := (innerSL ℝ v).comp (V t).subtypeL
      have hspan : Submodule.span ℝ (Set.range (b t)) ≤ L.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change ⟪v, (b t i : E)⟫ = 0
        rw [real_inner_comm]
        exact he ⟨t, i⟩
      have htop : (⊤ : Submodule ℝ (V t)) ≤ L.ker := by
        rw [← (b t).dense_span]
        exact (Submodule.span ℝ (Set.range (b t))).topologicalClosure_minimal hspan L.isClosed_ker
      have hz := htop (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ (V t)))
      change ⟪v, (u : E)⟫ = 0 at hz
      rwa [real_inner_comm] at hz
    have hv' : v ∈ (⨆ t : ℝ, V t)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      apply (Submodule.mem_iInf _).mpr
      intro t
      apply (Submodule.mem_orthogonal _ _).mpr
      intro u hu
      exact hrow t ⟨u, hu⟩
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hv'
    exact hv'
  let bfull := HilbertBasis.mkOfOrthogonalEqBot hon htotal
  let j : Σ t, I t := ⟨ν, ⟨⟨v, End.mem_eigenspace_iff.mpr heigen⟩, hsub ν rfl⟩⟩
  refine ⟨Σ t, I t, bfull, Sigma.fst, j, ?_, ?_, rfl⟩
  · intro i
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact End.mem_eigenspace_iff.mp (b i.1 i.2).property
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    change (b ν j.2 : E) = v
    rw [hb]
end Erdos1017.KernelOperator
end
end
-- UniformSpectralFeature
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace BigOperators
namespace Erdos1017.KernelOperator
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem finiteSpectralKernel_bound_of_energy
    (b : ι → Lp ℝ 2 μ) (t : ι → ℝ) (s : Finset ι) (ht : ∀ i ∈ s, 0 ≤ t i)
    {D : ℝ} (hD : 0 ≤ D)
    (henergy : ∀ᵐ x ∂μ, (∑ i ∈ s, t i * (b i x) ^ 2) ≤ D) :
    ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2‖ ≤ D := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae henergy,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae henergy] with z hx hy
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := fun i => t i * (b i z.1) ^ 2) (g := fun i => t i * (b i z.2) ^ 2)
    (r := fun i => t i * b i z.1 * b i z.2)
    (fun i hi => mul_nonneg (ht i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (ht i hi) (sq_nonneg _)) (fun i _ => by ring_nf; rfl)
  have hm : (∑ i ∈ s, t i * (b i z.1) ^ 2) * (∑ i ∈ s, t i * (b i z.2) ^ 2) ≤ D ^ 2 := by
    exact (mul_le_mul hx hy (Finset.sum_nonneg (fun i hi => mul_nonneg (ht i hi)
      (sq_nonneg _))) hD).trans_eq (by ring)
  have hsq : ‖finiteSpectralKernel (μ := μ) b t s z.1 z.2‖ ^ 2 ≤ D ^ 2 := by
    simpa only [finiteSpectralKernel, Real.norm_eq_abs, sq_abs] using hs.trans hm
  exact (sq_le_sq₀ (norm_nonneg _) hD).mp hsq
theorem exists_bounded_spectral_feature_of_energy [Countable ι]
    (K : Ω → Ω → ℝ) {B D : ℝ} (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K hB0 hK hB (b i) = t i • b i)
    (s : Finset ι) (hinside : ∀ i ∈ s, 0 ≤ t i) (houtside : ∀ i ∉ s, t i ≤ 0)
    (hpos : ∀ᵐ x ∂μ, (∑ i ∈ s, t i * (b i x) ^ 2) ≤ D) :
    ∃ F : Ω → lp (fun _ : ι => ℝ) 2, AEStronglyMeasurable F μ ∧
      (∀ᵐ x ∂μ, ‖F x‖ ≤ Real.sqrt (2 * D)) ∧
      ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = ⟪spectralSign t (F z.1), F z.2⟫ := by
  have hP := finiteSpectralKernel_bound_of_energy (μ := μ) b t s hinside hD0 hpos
  have hneg := negative_energy_summable_ae K hB0 hD0 hK hB hK0 hsym b t heigen
    s hinside houtside hP
  have henergy : ∀ᵐ x ∂μ, Summable (fun i => |t i| * (b i x) ^ 2) ∧
      (∑' i, |t i| * (b i x) ^ 2) ≤ 2 * D := by
    filter_upwards [hpos, hneg] with x hp hn
    exact absolute_energy_bound t (fun i => b i x) s hinside houtside D hp hn
  obtain ⟨F, hF, hcoord, hnorm⟩ := exists_weighted_l2Feature
    (fun i x => b i x) (fun i => (Lp.memLp (b i)).aestronglyMeasurable)
    (fun i => |t i|) (fun i => abs_nonneg _) _ henergy
  have hR : ∀ᵐ x ∂μ, ‖F x‖ ≤ Real.sqrt (2 * D) := by
    filter_upwards [hnorm] with x hx
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hx
  exact ⟨F, hF, hR,
    featureKernel_represents K hB0 hK hB b t heigen F hF (Real.sqrt_nonneg _) hR hcoord⟩
theorem exists_bounded_two_positive_feature [Countable ι]
    (K : Ω → Ω → ℝ)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ 4)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (t : ι → ℝ)
    (heigen : ∀ i, operator K (by norm_num) hK hB (b i) = t i • b i)
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (hconstant : ∀ᵐ x ∂μ, b i₀ x = 1)
    (ht₀ : 0 ≤ t i₀ ∧ t i₀ ≤ 4) {s₀ : ℝ} (hs₀ : 0 < s₀) (ht₁ : s₀ ≤ t i₁)
    (houtside : ∀ i, i ≠ i₀ → i ≠ i₁ → t i ≤ 0) :
    ∃ F : Ω → lp (fun _ : ι => ℝ) 2, AEStronglyMeasurable F μ ∧
      (∀ᵐ x ∂μ, ‖F x‖ ≤ Real.sqrt (8 + 32 / s₀)) ∧
      ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = ⟪spectralSign t (F z.1), F z.2⟫ := by
  classical
  have ht : 0 < t i₁ := hs₀.trans_le ht₁
  have hb : ∀ᵐ x ∂μ, ‖b i₁ x‖ ≤ 4 / t i₁ := by
    simpa [b.orthonormal.norm_eq_one i₁, Real.norm_of_nonneg ht.le] using
      eigenfunction_bound K (by norm_num) hK hB (b i₁) (t i₁) ht.ne' (heigen i₁)
  have hpos : ∀ᵐ x ∂μ, (∑ i ∈ ({i₀, i₁} : Finset ι), t i * (b i x) ^ 2) ≤
      4 + 16 / s₀ := by
    filter_upwards [hconstant, hb] with x hc hx
    have hs : (b i₁ x) ^ 2 ≤ (4 / t i₁) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hv : t i₁ * (b i₁ x) ^ 2 ≤ 16 / s₀ := calc
      _ ≤ t i₁ * (4 / t i₁) ^ 2 := mul_le_mul_of_nonneg_left hs ht.le
      _ = 16 / t i₁ := by field_simp; ring
      _ ≤ 16 / s₀ := div_le_div_of_nonneg_left (by norm_num) hs₀ ht₁
    simp only [Finset.sum_pair hne, hc, one_pow, mul_one]
    linarith [ht₀.2]
  have hinside : ∀ i ∈ ({i₀, i₁} : Finset ι), 0 ≤ t i := by
    intro i hi
    rcases (show i = i₀ ∨ i = i₁ by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi) with rfl | rfl
    · exact ht₀.1
    · exact ht.le
  have hout : ∀ i ∉ ({i₀, i₁} : Finset ι), t i ≤ 0 := by
    intro i hi
    exact houtside i (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))
  have heq : 2 * (4 + 16 / s₀) = 8 + 32 / s₀ := by ring
  simpa only [heq] using exists_bounded_spectral_feature_of_energy K (by norm_num)
    (by positivity : 0 ≤ 4 + 16 / s₀) hK hB hK0 hsym b t heigen
    {i₀, i₁} hinside hout hpos
end Erdos1017.KernelOperator
end
end
-- StationaryFeature
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
theorem positive_basis_finset_card_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) [FiniteDimensional ℝ (positiveSpectralSubspace T)]
    (b : HilbertBasis ι ℝ E) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i) (s : Finset ι) (ht : ∀ i ∈ s, 0 < t i) :
    s.card ≤ Module.finrank ℝ (positiveSpectralSubspace T) := by
  have hmem (i : s) : b i ∈ positiveSpectralSubspace T := by
    have hle : Module.End.eigenspace T.toLinearMap (t i) ≤ positiveSpectralSubspace T :=
      le_iSup_of_le (t i) (le_iSup_of_le (ht i i.property) le_rfl)
    exact hle (Module.End.mem_eigenspace_iff.mpr (heigen i))
  let v : s → positiveSpectralSubspace T := fun i => ⟨b i, hmem i⟩
  have hind : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (positiveSpectralSubspace T).subtype
    exact b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  simpa using hind.fintype_card_le_finrank
theorem exists_eigenbasis_index_of_orthogonal_eigenvector
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hsym : T.toLinearMap.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (t : ι → ℝ)
    (heigen : ∀ i, T (b i) = t i • b i) (j : ι)
    (w : E) (hw : w ≠ 0) (horth : ⟪b j, w⟫ = 0) (σ : ℝ) (hweigen : T w = σ • w) :
    ∃ i, i ≠ j ∧ t i = σ := by
  have hcoord : ∃ i, b.repr w i ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    apply b.repr.injective
    apply lp.ext
    funext i
    simpa using h i
  obtain ⟨i, hi⟩ := hcoord
  have hinner : ⟪b i, w⟫ ≠ 0 := by simpa only [b.repr_apply_apply] using hi
  have hne : i ≠ j := by
    rintro rfl
    exact hinner horth
  have heq := hsym (b i) w
  change ⟪T (b i), w⟫ = ⟪b i, T w⟫ at heq
  rw [heigen i, hweigen, real_inner_smul_left, real_inner_smul_right] at heq
  exact ⟨i, hne, (mul_eq_mul_right_iff.mp heq).resolve_right hinner⟩
universe u
theorem exists_uniform_feature_of_stationary_positive_index_two
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ 4)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (ν : ℝ) (hν : 0 < ν) (hstationary : ∀ᵐ x ∂μ, (∫ y, K x y ∂μ) = ν)
    (hfinite : FiniteDimensional ℝ
      (positiveSpectralSubspace (operator K (by norm_num) hK hB)))
    (hindex : Module.finrank ℝ
      (positiveSpectralSubspace (operator K (by norm_num) hK hB)) ≤ 2)
    (w : Lp ℝ 2 μ) (hw : w ≠ 0) (hmean : (∫ x, w x ∂μ) = 0)
    (σ s₀ : ℝ) (hs₀ : 0 < s₀) (hσ : s₀ ≤ σ)
    (hweigen : operator K (by norm_num) hK hB w = σ • w) :
    ∃ (ι : Type u) (_ : Countable ι) (F : Ω → lp (fun _ : ι => ℝ) 2)
      (J : lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ι => ℝ) 2),
      AEStronglyMeasurable F μ ∧ (∀ᵐ x ∂μ, ‖F x‖ ≤ Real.sqrt (8 + 32 / s₀)) ∧
      (∀ f g, ⟪J f, g⟫ = ⟪f, J g⟫) ∧
      ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = ⟪J (F z.1), F z.2⟫ := by
  classical
  let T := operator K (by norm_num) hK hB
  let := hfinite
  have hsymmetric := operator_symmetric K (by norm_num) hK hB hsym
  obtain ⟨ι, b, t, i₀, heigen, hb₀, ht₀⟩ := exists_eigen_hilbertBasis_containing T
    (operator_isCompact K (by norm_num) hK hB) hsymmetric (Lp.const 2 μ (1 : ℝ))
    constant_one_norm ν (constant_one_eigenvector_of_stationary K (by norm_num) hK hB ν hstationary)
  have hcount := orthonormal_countable b.orthonormal
  let := hcount
  have horth : ⟪b i₀, w⟫ = 0 := by rw [hb₀, inner_constant_one, hmean]
  obtain ⟨i₁, hne, ht₁⟩ := exists_eigenbasis_index_of_orthogonal_eigenvector
    T hsymmetric b t heigen i₀ w hw horth σ hweigen
  have hpositive₀ : 0 < t i₀ := ht₀.symm ▸ hν
  have hpositive₁ : 0 < t i₁ := ht₁.symm ▸ hs₀.trans_le hσ
  have hout (i : ι) (hi₀ : i ≠ i₀) (hi₁ : i ≠ i₁) : t i ≤ 0 := by
    by_contra hi
    have hpos : 0 < t i := lt_of_not_ge hi
    have hcard := positive_basis_finset_card_le T b t heigen {i₀, i₁, i} (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact hpositive₀
      · exact hpositive₁
      · exact hpos)
    have hthree : ({i₀, i₁, i} : Finset ι).card = 3 := by
      simp [hne.symm, hi₀.symm, hi₁.symm]
    change Module.finrank ℝ (positiveSpectralSubspace T) ≤ 2 at hindex
    omega
  have hconst : ∀ᵐ x ∂μ, b i₀ x = 1 := by
    rw [hb₀]
    exact Lp.coeFn_const 2 μ (1 : ℝ)
  have hνbound : t i₀ ≤ 4 := by
    rw [ht₀]
    exact (le_abs_self ν).trans (stationary_value_abs_le K (by norm_num) hK hB ν hstationary)
  obtain ⟨F, hF, hbound, hrep⟩ := exists_bounded_two_positive_feature
    K hK hB hK0 hsym b t heigen i₀ i₁ hne.symm hconst ⟨hpositive₀.le, hνbound⟩
    hs₀ (ht₁.symm ▸ hσ) hout
  exact ⟨ι, hcount, F, spectralSign t, hF, hbound, spectralSign_self_adjoint t, hrep⟩
end Erdos1017.KernelOperator
end
end
-- FeatureDiagonal
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
theorem feature_diagonal_bounds
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (F : Ω → E) (hF : AEStronglyMeasurable F μ) (J : E →ₗᵢ[ℝ] E)
    (a b : ℝ)
    (hpair : ∀ᵐ z ∂μ.prod μ,
      a ≤ ⟪J (F z.1), F z.2⟫ ∧ ⟪J (F z.1), F z.2⟫ ≤ b) :
    ∀ᵐ x ∂μ, a ≤ ⟪J (F x), F x⟫ ∧ ⟪J (F x), F x⟫ ≤ b := by
  have hsupport : ∀ᵐ x ∂μ, F x ∈ (μ.map F).support :=
    ae_of_ae_map hF.aemeasurable Measure.support_mem_ae
  filter_upwards [hsupport, Measure.ae_ae_of_ae_prod hpair] with x hx hrow
  have hcontinuous : Continuous (fun v : E => ⟪J (F x), v⟫) :=
    continuous_const.inner continuous_id
  have hc : IsClosed {v : E | a ≤ ⟪J (F x), v⟫ ∧ ⟪J (F x), v⟫ ≤ b} :=
    (isClosed_le continuous_const hcontinuous).inter
      (isClosed_le hcontinuous continuous_const)
  have hmap : {v : E | a ≤ ⟪J (F x), v⟫ ∧ ⟪J (F x), v⟫ ≤ b} ∈ ae (μ.map F) :=
    (ae_map_iff hF.aemeasurable hc.measurableSet).mpr hrow
  exact Measure.support_subset_of_isClosed hc hmap hx
theorem spectral_diagonal_bounds
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] (K : Ω → Ω → ℝ) (t : ι → ℝ) (b : ι → Ω → ℝ)
    (F : Ω → lp (fun _ : ι => ℝ) 2) (hF : AEStronglyMeasurable F μ)
    (hcoord : ∀ᵐ x ∂μ, ∀ i, F x i = Real.sqrt |t i| * b i x)
    (hrepresentation : ∀ᵐ z ∂μ.prod μ, K z.1 z.2 = ⟪spectralSign t (F z.1), F z.2⟫)
    (B : ℝ) (hK : ∀ᵐ z ∂μ.prod μ, 0 ≤ K z.1 z.2 ∧ K z.1 z.2 ≤ B) :
    ∀ᵐ x ∂μ, 0 ≤ (∑' i, t i * (b i x) ^ 2) ∧ (∑' i, t i * (b i x) ^ 2) ≤ B := by
  let e : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hsep := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, e.dense_span, Submodule.top_coe] at hsep
  let := TopologicalSpace.isSeparable_univ_iff.mp hsep
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  have hpair : ∀ᵐ z ∂μ.prod μ,
      0 ≤ ⟪spectralSign t (F z.1), F z.2⟫ ∧ ⟪spectralSign t (F z.1), F z.2⟫ ≤ B := by
    filter_upwards [hrepresentation, hK] with z hz hbound
    rwa [← hz]
  filter_upwards [feature_diagonal_bounds F hF (spectralSign t) 0 B hpair,
    hcoord] with x hx hc
  have heq : ⟪spectralSign t (F x), F x⟫ = ∑' i, t i * (b i x) ^ 2 := by
    rw [spectralSign_inner_eq_tsum t (fun i => b i x) (fun i => b i x) (F x) (F x) hc hc]
    apply tsum_congr
    intro i
    ring
  rwa [heq] at hx
end Erdos1017.KernelOperator
end
end
-- IndexOneKernelGeometry
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
variable {ι : Type*} [DecidableEq ι]
set_option maxHeartbeats 1200000 in
theorem spectralSign_inner_eq_constant_sub
    (t : ι → ℝ) (j : ι) (ν : ℝ) (hν : 0 < ν) (htj : t j = ν)
    (hout : ∀ i, i ≠ j → t i ≤ 0)
    (F G : lp (fun _ : ι => ℝ) 2)
    (hFj : F j = Real.sqrt ν) (hGj : G j = Real.sqrt ν)
    (hFzero : ∀ i, t i = 0 → F i = 0) :
    ⟪spectralSign t F, G⟫ =
      ν - ⟪F - lp.single (E := fun _ : ι => ℝ) 2 j (Real.sqrt ν),
        G - lp.single (E := fun _ : ι => ℝ) 2 j (Real.sqrt ν)⟫ := by
  classical
  let c : lp (fun _ : ι => ℝ) 2 := lp.single 2 j (Real.sqrt ν)
  let V := F - c
  let W := G - c
  have hVj : V j = 0 := by simp [V, c, hFj]
  have hWj : W j = 0 := by simp [W, c, hGj]
  have hSV : spectralSign t V = -V := by
    apply lp.ext
    funext i
    by_cases hij : i = j
    · subst i
      simp [spectralSign, signChange, hVj, htj, hν.not_gt]
    · have hti := hout i hij
      by_cases hi : t i < 0
      · simp [spectralSign, signChange, hi]
      · have hz : t i = 0 := le_antisymm hti (le_of_not_gt hi)
        have hVi : V i = 0 := by simp [V, c, lp.single_apply, hij, hFzero i hz]
        simp [spectralSign, signChange, hi, hVi]
  have hSc : spectralSign t c = c := by
    apply lp.ext
    funext i
    by_cases hij : i = j
    · subst i
      simp [spectralSign, signChange, c, htj, hν.not_gt]
    · simp [spectralSign, signChange, c, lp.single_apply, hij]
  have hVc : ⟪V, c⟫ = 0 := by
    rw [lp.inner_single_right, RCLike.inner_apply, hVj]
    simp
  have hcW : ⟪c, W⟫ = 0 := by
    rw [lp.inner_single_left, RCLike.inner_apply, hWj]
    simp
  have hcc : ⟪c, c⟫ = ν := by
    rw [lp.inner_single_left, RCLike.inner_apply]
    simp only [c, lp.single_apply, Pi.single_eq_same, conj_trivial]
    calc
      Real.sqrt ν * Real.sqrt ν = (Real.sqrt ν) ^ 2 := by ring
      _ = ν := Real.sq_sqrt hν.le
  have hF : F = V + c := by simp [V]
  have hG : G = W + c := by simp [W]
  calc
    ⟪spectralSign t F, G⟫ = ⟪-V + c, W + c⟫ := by rw [hF, hG, map_add, hSV, hSc]
    _ = ν - ⟪V, W⟫ := by
      simp [inner_add_left, inner_add_right, hVc, hcW]
      rw [← real_inner_self_eq_norm_sq, hcc]
      ring
    _ = ν - ⟪F - lp.single 2 j (Real.sqrt ν),
        G - lp.single 2 j (Real.sqrt ν)⟫ := by simp only [V, W, c]
universe u
theorem exists_index_one_feature
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (ν : ℝ) (hν : 0 < ν) (hstationary : ∀ᵐ x ∂μ, (∫ y, K x y ∂μ) = ν)
    (hfinite : FiniteDimensional ℝ (positiveSpectralSubspace (operator K hB0 hK hB)))
    (hindex : Module.finrank ℝ (positiveSpectralSubspace (operator K hB0 hK hB)) ≤ 1) :
    ∃ (ι : Type u) (_ : Countable ι) (V : Ω → lp (fun _ : ι => ℝ) 2),
      StronglyMeasurable V ∧
      (∀ᵐ x ∂μ, ‖V x‖ ≤ Real.sqrt ν) ∧
      (∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = ν - ⟪V z.1, V z.2⟫) ∧
      (∀ᵐ z : Ω × Ω ∂μ.prod μ,
        K z.1 z.2 = 0 ↔ ‖V z.1‖ = Real.sqrt ν ∧ V z.1 = V z.2) := by
  classical
  let T := operator K hB0 hK hB
  let := hfinite
  have hsymmetric := operator_symmetric K hB0 hK hB hsym
  obtain ⟨ι, b, t, j, heigen, hb₀, ht₀⟩ := exists_eigen_hilbertBasis_containing T
    (operator_isCompact K hB0 hK hB) hsymmetric (Lp.const 2 μ (1 : ℝ))
    constant_one_norm ν (constant_one_eigenvector_of_stationary K hB0 hK hB ν hstationary)
  have hcount := orthonormal_countable b.orthonormal
  let := hcount
  have hpositive : 0 < t j := ht₀.symm ▸ hν
  have hout (i : ι) (hi : i ≠ j) : t i ≤ 0 := by
    by_contra hn
    have hp : 0 < t i := lt_of_not_ge hn
    have hcard := positive_basis_finset_card_le T b t heigen {j, i} (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hpositive
      · exact hp)
    have htwo : ({j, i} : Finset ι).card = 2 := by simp [hi.symm]
    change Module.finrank ℝ (positiveSpectralSubspace T) ≤ 1 at hindex
    omega
  have houtside (i : ι) (hi : i ∉ ({j} : Finset ι)) : t i ≤ 0 :=
    hout i (by simpa using hi)
  obtain ⟨F, hF, _, hcoord, hrep⟩ := exists_bounded_spectral_feature
    K hB0 hK hB hK0 hsym b t heigen {j} (by simpa using hpositive) houtside
  have hconstant : ∀ᵐ x ∂μ, b j x = 1 := by
    rw [hb₀]
    exact Lp.coeFn_const 2 μ (1 : ℝ)
  let V₀ : Ω → lp (fun _ : ι => ℝ) 2 :=
    fun x => F x - lp.single 2 j (Real.sqrt ν)
  have hV₀ : AEStronglyMeasurable V₀ μ := hF.sub aestronglyMeasurable_const
  have hrep₀ : ∀ᵐ z : Ω × Ω ∂μ.prod μ,
      K z.1 z.2 = ν - ⟪V₀ z.1, V₀ z.2⟫ := by
    filter_upwards [hrep,
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (hcoord.and hconstant),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (hcoord.and hconstant)]
      with z hz hx hy
    rw [hz]
    have hFj : F z.1 j = Real.sqrt ν := by simp [hx.1 j, hx.2, ht₀, hν.le]
    have hGj : F z.2 j = Real.sqrt ν := by simp [hy.1 j, hy.2, ht₀, hν.le]
    have hFzero (i : ι) (hi : t i = 0) : F z.1 i = 0 := by simp [hx.1 i, hi]
    exact spectralSign_inner_eq_constant_sub t j ν hν ht₀ hout
      (F z.1) (F z.2) hFj hGj hFzero
  let e : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hsep := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, e.dense_span, Submodule.top_coe] at hsep
  let := TopologicalSpace.isSeparable_univ_iff.mp hsep
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  have hpair : ∀ᵐ z : Ω × Ω ∂μ.prod μ,
      ν - B ≤ ⟪V₀ z.1, V₀ z.2⟫ ∧ ⟪V₀ z.1, V₀ z.2⟫ ≤ ν := by
    filter_upwards [hrep₀, hB, hK0] with z hz hb hk
    rw [Real.norm_eq_abs] at hb
    constructor <;> linarith [le_abs_self (K z.1 z.2)]
  have hdiag := feature_diagonal_bounds V₀ hV₀
    (LinearIsometry.id : lp (fun _ : ι => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ι => ℝ) 2)
      (ν - B) ν hpair
  have hbound₀ : ∀ᵐ x ∂μ, ‖V₀ x‖ ≤ Real.sqrt ν := by
    filter_upwards [hdiag] with x hx
    simp only [LinearIsometry.id_apply] at hx
    rw [real_inner_self_eq_norm_sq] at hx
    exact (Real.le_sqrt (norm_nonneg _) hν.le).mpr hx.2
  let V := hV₀.mk V₀
  have hVm : StronglyMeasurable V := hV₀.stronglyMeasurable_mk
  have hVe : V₀ =ᵐ[μ] V := hV₀.ae_eq_mk
  have hbound : ∀ᵐ x ∂μ, ‖V x‖ ≤ Real.sqrt ν := by
    filter_upwards [hbound₀, hVe] with x hx he
    rwa [← he]
  have hrepV : ∀ᵐ z : Ω × Ω ∂μ.prod μ,
      K z.1 z.2 = ν - ⟪V z.1, V z.2⟫ := by
    filter_upwards [hrep₀,
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hVe,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hVe] with z hz hx hy
    simpa [← hx, ← hy] using hz
  refine ⟨ι, hcount, V, hVm, hbound, hrepV, ?_⟩
  filter_upwards [hrepV,
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hbound,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hbound] with z hz hx hy
  constructor
  · intro hzero
    have hinner : ⟪V z.1, V z.2⟫ = ν := by linarith
    have hsqx : ‖V z.1‖ ^ 2 ≤ ν := (Real.le_sqrt (norm_nonneg _) hν.le).mp hx
    have hsqy : ‖V z.2‖ ^ 2 ≤ ν := (Real.le_sqrt (norm_nonneg _) hν.le).mp hy
    have hdiff : ‖V z.1 - V z.2‖ ^ 2 =
        ‖V z.1‖ ^ 2 + ‖V z.2‖ ^ 2 - 2 * ⟪V z.1, V z.2⟫ := by
      rw [norm_sub_sq_real]
      ring
    have heq : V z.1 = V z.2 := by
      have hn : ‖V z.1 - V z.2‖ ^ 2 = 0 := by
        rw [hdiff, hinner]
        nlinarith [sq_nonneg ‖V z.1 - V z.2‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
    refine ⟨?_, heq⟩
    have hne : ‖V z.1‖ ^ 2 = ν := by
      rw [← heq] at hinner
      simpa only [real_inner_self_eq_norm_sq] using hinner
    nlinarith [norm_nonneg (V z.1), Real.sqrt_nonneg ν, Real.sq_sqrt hν.le]
  · rintro ⟨hboundary, heq⟩
    rw [hz, ← heq, real_inner_self_eq_norm_sq, hboundary, Real.sq_sqrt hν.le]
    ring
end Erdos1017.KernelOperator
end
end
-- IndexOneZeroClasses
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.KernelOperator
variable {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
  {μ : Measure Ω} [SFinite μ]
def positiveFiberValues (μ : Measure Ω) (F : Ω → H) : Set H :=
  {v | 0 < μ {x | F x = v}}
theorem positiveFiberValues_countable [MeasurableSingletonClass H]
    (F : Ω → H) (hF : Measurable F) : (positiveFiberValues μ F).Countable :=
  Measure.countable_meas_level_set_pos hF
omit [SFinite μ] in
theorem mem_positiveFiberValues_iff_atom [MeasurableSingletonClass H]
    (F : Ω → H) (hF : Measurable F) (v : H) :
    v ∈ positiveFiberValues μ F ↔ 0 < (μ.map F) {v} := by
  rw [Measure.map_apply hF (measurableSet_singleton v)]
  rfl
section Metric
variable [MetricSpace H] [SecondCountableTopology H] [BorelSpace H]
theorem ae_equal_features_mem_positiveFiberValues (F : Ω → H) (hF : Measurable F) :
    ∀ᵐ p ∂μ.prod μ, F p.1 = F p.2 → F p.1 ∈ positiveFiberValues μ F := by
  have hA : MeasurableSet (positiveFiberValues μ F) :=
    (positiveFiberValues_countable F hF).measurableSet
  have heq : MeasurableSet {p : Ω × Ω | F p.1 = F p.2} :=
    measurableSet_eq_fun (hF.comp measurable_fst) (hF.comp measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae (heq.imp (hF.comp measurable_fst hA))).mpr
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : F x ∈ positiveFiberValues μ F
  · exact Filter.Eventually.of_forall (fun _ _ => hx)
  · have hz : μ {y | F y = F x} = 0 := by
      apply le_antisymm _ zero_le
      exact le_of_not_gt hx
    have hne : ∀ᵐ y ∂μ, F y ≠ F x := by
      simpa only [ae_iff, not_not] using hz
    filter_upwards [hne] with y hy
    exact fun h => (hy h.symm).elim
end Metric
variable [NormedAddCommGroup H] [SecondCountableTopology H] [BorelSpace H]
def boundaryFiberValues (μ : Measure Ω) (F : Ω → H) (R : ℝ) : Set H :=
  {v | v ∈ positiveFiberValues μ F ∧ ‖v‖ = R}
theorem boundaryFiberValues_countable (F : Ω → H) (hF : Measurable F) (R : ℝ) :
    (boundaryFiberValues μ F R).Countable :=
  (positiveFiberValues_countable F hF).mono (fun _ hv => hv.1)
theorem zero_pairs_iff_boundaryFiberValues
    (F : Ω → H) (hF : Measurable F) (K : Ω → Ω → ℝ) (R : ℝ)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      K p.1 p.2 = 0 ↔ ‖F p.1‖ = R ∧ F p.1 = F p.2) :
    ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 ↔
      ∃ v ∈ boundaryFiberValues μ F R, F p.1 = v ∧ F p.2 = v := by
  filter_upwards [hzero, ae_equal_features_mem_positiveFiberValues F hF] with p hp hatom
  constructor
  · intro hK
    obtain ⟨hnorm, heq⟩ := hp.mp hK
    exact ⟨F p.1, ⟨hatom heq, hnorm⟩, rfl, heq.symm⟩
  · rintro ⟨v, hv, hx, hy⟩
    exact hp.mpr ⟨by simpa only [hx] using hv.2, hx.trans hy.symm⟩
theorem exists_countable_boundary_zero_classes
    (F : Ω → H) (hF : Measurable F) (K : Ω → Ω → ℝ) (R : ℝ)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      K p.1 p.2 = 0 ↔ ‖F p.1‖ = R ∧ F p.1 = F p.2) :
    ∃ A : Set H, A.Countable ∧
      (∀ v ∈ A, MeasurableSet {x | F x = v} ∧
        0 < μ {x | F x = v} ∧ 0 < (μ.map F) {v} ∧ ‖v‖ = R) ∧
      A.Pairwise (fun v w => Disjoint {x | F x = v} {x | F x = w}) ∧
      (∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 ↔
        ∃ v ∈ A, F p.1 = v ∧ F p.2 = v) := by
  refine ⟨boundaryFiberValues μ F R, boundaryFiberValues_countable F hF R, ?_, ?_,
    zero_pairs_iff_boundaryFiberValues F hF K R hzero⟩
  · intro v hv
    exact ⟨hF (measurableSet_singleton v), hv.1,
      (mem_positiveFiberValues_iff_atom F hF v).mp hv.1, hv.2⟩
  · intro v _ w _ hne
    exact Set.disjoint_left.mpr (fun x hx hy => hne (hx.symm.trans hy))
end Erdos1017.KernelOperator
end
end
-- IndexOneKernelClasses
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.KernelOperator
universe u
theorem exists_index_one_feature_zero_classes
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hK : AEStronglyMeasurable (fun z : Ω × Ω => K z.1 z.2) (μ.prod μ))
    (hB : ∀ᵐ z : Ω × Ω ∂μ.prod μ, ‖K z.1 z.2‖ ≤ B)
    (hK0 : ∀ᵐ z : Ω × Ω ∂μ.prod μ, 0 ≤ K z.1 z.2)
    (hsym : ∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = K z.2 z.1)
    (ν : ℝ) (hν : 0 < ν) (hstationary : ∀ᵐ x ∂μ, (∫ y, K x y ∂μ) = ν)
    (hfinite : FiniteDimensional ℝ (positiveSpectralSubspace (operator K hB0 hK hB)))
    (hindex : Module.finrank ℝ (positiveSpectralSubspace (operator K hB0 hK hB)) ≤ 1) :
    ∃ (ι : Type u) (_ : Countable ι) (V : Ω → lp (fun _ : ι => ℝ) 2)
      (A : Set (lp (fun _ : ι => ℝ) 2)),
      StronglyMeasurable V ∧
      (∀ᵐ x ∂μ, ‖V x‖ ≤ Real.sqrt ν) ∧
      (∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = ν - ⟪V z.1, V z.2⟫) ∧
      (∀ᵐ z : Ω × Ω ∂μ.prod μ,
        K z.1 z.2 = 0 ↔ ‖V z.1‖ = Real.sqrt ν ∧ V z.1 = V z.2) ∧
      A.Countable ∧
      (∀ v ∈ A, MeasurableSet {x | V x = v} ∧
        0 < μ {x | V x = v} ∧ ‖v‖ = Real.sqrt ν) ∧
      A.Pairwise (fun v w => Disjoint {x | V x = v} {x | V x = w}) ∧
      (∀ᵐ z : Ω × Ω ∂μ.prod μ, K z.1 z.2 = 0 ↔
        ∃ v ∈ A, V z.1 = v ∧ V z.2 = v) ∧
      (∀ᵐ z : Ω × Ω ∂μ.prod μ,
        (¬∃ v ∈ A, V z.1 = v ∧ V z.2 = v) → 0 < K z.1 z.2) := by
  obtain ⟨ι, hcount, V, hVm, hbound, hrep, hzero⟩ :=
    exists_index_one_feature K hB0 hK hB hK0 hsym ν hν hstationary hfinite hindex
  let := hcount
  let e : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hsep := ((Set.countable_range e).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, e.dense_span, Submodule.top_coe] at hsep
  let := TopologicalSpace.isSeparable_univ_iff.mp hsep
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  let : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  obtain ⟨A, hA, hclass, hdisjoint, hclasses⟩ :=
    exists_countable_boundary_zero_classes V hVm.measurable K (Real.sqrt ν) hzero
  refine ⟨ι, hcount, V, A, hVm, hbound, hrep, hzero, hA, ?_, hdisjoint, hclasses, ?_⟩
  · intro v hv
    exact ⟨(hclass v hv).1, (hclass v hv).2.1, (hclass v hv).2.2.2⟩
  · filter_upwards [hK0, hclasses] with z hz hclasses
    intro hout
    exact lt_of_le_of_ne hz (Ne.symm (fun h => hout (hclasses.mp h)))
end Erdos1017.KernelOperator
end
end
-- ZeroClassInfiniteOrder
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1017.MultipartiteDensityRealization
theorem exists_finite_part_masses_of_lt_one (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : Fin k → ℝ,
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
        (∑ i, (a i) ^ 2) = 1 - q ∧ (0 < q → ∀ i, 0 < a i) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hq1)
  have hk : 0 < n + 1 := Nat.succ_pos n
  have hsmall : 1 / ((n + 1 : ℕ) : ℝ) < 1 - q := by
    simpa only [Nat.cast_add, Nat.cast_one] using hn
  have hqk : q ≤ 1 - 1 / ((n + 1 : ℕ) : ℝ) := by linarith
  exact ⟨n + 1, hk, exists_part_masses (n + 1) hk q hq0 hqk⟩
end Erdos1017.MultipartiteDensityRealization
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem adjacency_ae_one_of_unhalved_density_one (W : Model Ω μ)
    (hq : 2 * density W = 1) :
    ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p = 1 := by
  have ha : Integrable (fun p => W.moment CappedColor.adjacency p) (μ.prod μ) :=
    integrable_bounded_moment W CappedColor.adjacency
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2)
  have hsub : Integrable (fun p => 1 - W.moment CappedColor.adjacency p) (μ.prod μ) :=
    (integrable_const 1).sub ha
  have hnonneg (p : Ω × Ω) : 0 ≤ 1 - W.moment CappedColor.adjacency p := by
    linarith [(adjacency_moment_mem W p).2]
  have hz : (∫ p, 1 - W.moment CappedColor.adjacency p ∂μ.prod μ) = 0 := by
    rw [integral_sub (integrable_const 1) ha, integral_const, probReal_univ]
    simp only [smul_eq_mul, one_mul]
    unfold density at hq
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hsub).mp hz
  filter_upwards [hae] with p hp
  simp only [Pi.zero_apply] at hp
  linarith
theorem ae_present_of_unhalved_density_one (W : Model Ω μ)
    (hq : 2 * density W = 1) (m : ℝ) (hm : m ∈ Icc (-3) 1)
    (hcharge : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p,
      CappedColor.charge c = m * CappedColor.adjacency c) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p,
      c = CappedColor.present m hm := by
  filter_upwards [adjacency_ae_one_of_unhalved_density_one W hq, hcharge] with p hp hc
  filter_upwards [ae_adjacency_one_of_moment_one W p hp, hc] with c ha hy
  apply Subtype.ext
  apply Prod.ext
  · exact ha
  · change c.val.2 = m
    change c.val.2 = m * c.val.1 at hy
    change c.val.1 = 1 at ha
    simpa only [ha, mul_one] using hy
end Erdos1017.CappedModel
end
end
-- IndexOneActiveClasses
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def internalFiberDensity (W : Model Ω μ) (F : Ω → H) (v : H) : ℝ :=
  (∫ p in {x | F x = v} ×ˢ {x | F x = v}, W.moment CappedColor.adjacency p ∂μ.prod μ) /
    (μ.real {x | F x = v}) ^ 2
def activeBoundaryClasses (W : Model Ω μ) (F : Ω → H) (A : Set H) : Set H :=
  {v | v ∈ A ∧ internalFiberDensity W F v < 1}
theorem internalFiberDensity_eq_conditionOn (W : Model Ω μ) (F : Ω → H) (v : H)
    (hpos : 0 < μ {x | F x = v}) :
    internalFiberDensity W F v = 2 * density (conditionOn W {x | F x = v} hpos) := by
  rw [density_conditionOn]
  unfold internalFiberDensity
  ring
theorem internalFiberDensity_mem (W : Model Ω μ) (F : Ω → H) (v : H)
    (hpos : 0 < μ {x | F x = v}) : internalFiberDensity W F v ∈ Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ {x | F x = v}) :=
    conditioned_probability _ hpos
  rw [internalFiberDensity_eq_conditionOn W F v hpos]
  have h := density_mem (conditionOn W {x | F x = v} hpos)
  constructor <;> linarith [h.1, h.2]
theorem exists_active_fiber_clique_order (W : Model Ω μ) (F : Ω → H) (v : H)
    (hpos : 0 < μ {x | F x = v}) (hq : internalFiberDensity W F v < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < restrictedCliquePresence W {x | F x = v} k ∧
      internalFiberDensity W F v ≤ 1 - 1 / (k : ℝ) := by
  rcases restrictedCliquePresence_order_dichotomy W {x | F x = v} hpos with hinfinite | hfinite
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hq)
    refine ⟨n + 1, by omega, hinfinite (n + 1) (by omega), ?_⟩
    have hsmall : 1 / ((n + 1 : ℕ) : ℝ) < 1 - internalFiberDensity W F v := by
      simpa only [Nat.cast_add, Nat.cast_one] using hn
    linarith
  · obtain ⟨k, hk, hpositive, hzero⟩ := hfinite
    exact ⟨k, hk, hpositive,
      internal_density_le_turan_of_zero_restricted_clique W _ hpos k (by omega) hzero⟩
theorem ae_adjacency_one_on_unit_fiber (W : Model Ω μ) (F : Ω → H) (v : H)
    (hs : MeasurableSet {x | F x = v}) (hpos : 0 < μ {x | F x = v})
    (hq : internalFiberDensity W F v = 1) :
    ∀ᵐ p ∂μ.prod μ, F p.1 = v ∧ F p.2 = v → W.moment CappedColor.adjacency p = 1 := by
  let s := {x | F x = v}
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ s) := conditioned_probability s hpos
  have hunit : 2 * density (conditionOn W s hpos) = 1 := by
    rw [← internalFiberDensity_eq_conditionOn W F v hpos]
    exact hq
  have hcond := adjacency_ae_one_of_unhalved_density_one (conditionOn W s hpos) hunit
  have hac : μ.restrict s ≪ ProbabilityTheory.cond μ s := by
    rw [ProbabilityTheory.cond]
    exact Measure.absolutelyContinuous_smul (by simp [measure_ne_top])
  have hprod : (μ.prod μ).restrict (s ×ˢ s) ≪
      (ProbabilityTheory.cond μ s).prod (ProbabilityTheory.cond μ s) := by
    rw [← Measure.prod_restrict]
    exact hac.prod hac
  have hraw := hprod.ae_le hcond
  exact (ae_restrict_iff' (hs.prod hs)).mp hraw
variable [NormedAddCommGroup H]
structure ActiveBoundaryData (W : Model Ω μ) (F : Ω → H) (C : Set H) (R m : ℝ) : Prop where
  countable : C.Countable
  fiber : ∀ v ∈ C, MeasurableSet {x | F x = v} ∧ 0 < μ {x | F x = v} ∧ ‖v‖ = R ∧
    internalFiberDensity W F v ∈ Ico (0 : ℝ) 1 ∧
    ∃ k : ℕ, 1 ≤ k ∧ 0 < restrictedCliquePresence W {x | F x = v} k ∧
      internalFiberDensity W F v ≤ 1 - 1 / (k : ℝ)
  disjoint : C.Pairwise (fun v w => Disjoint {x | F x = v} {x | F x = w})
  zero : ∀ᵐ p ∂μ.prod μ,
    (∃ v ∈ C, F p.1 = v ∧ F p.2 = v) → shiftedMoment W m p = 0
  outside : ∀ᵐ p ∂μ.prod μ,
    (¬∃ v ∈ C, F p.1 = v ∧ F p.2 = v) → W.moment CappedColor.adjacency p = 1
theorem activeBoundaryClasses_data (W : Model Ω μ) (F : Ω → H) (A : Set H) (R m : ℝ)
    (hA : A.Countable)
    (hclass : ∀ v ∈ A, MeasurableSet {x | F x = v} ∧ 0 < μ {x | F x = v} ∧ ‖v‖ = R)
    (hzero : ∀ᵐ p ∂μ.prod μ,
      shiftedMoment W m p = 0 ↔ ∃ v ∈ A, F p.1 = v ∧ F p.2 = v)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) :
    ActiveBoundaryData W F (activeBoundaryClasses W F A) R m := by
  let C := activeBoundaryClasses W F A
  let : Countable A := hA.to_subtype
  have hinactive (v : A) : ∀ᵐ p ∂μ.prod μ, v.val ∉ C →
      F p.1 = v.val ∧ F p.2 = v.val → W.moment CappedColor.adjacency p = 1 := by
    by_cases hv : v.val ∈ C
    · filter_upwards with p hout
      exact (hout hv).elim
    · have hq : internalFiberDensity W F v.val = 1 := by
        have hupper := (internalFiberDensity_mem W F v.val (hclass v.val v.property).2.1).2
        have hlower : 1 ≤ internalFiberDensity W F v.val :=
          le_of_not_gt (fun hlt => hv ⟨v.property, hlt⟩)
        exact le_antisymm hupper hlower
      filter_upwards [ae_adjacency_one_on_unit_fiber W F v.val
        (hclass v.val v.property).1 (hclass v.val v.property).2.1 hq] with p hp _
      exact hp
  have hall : ∀ᵐ p ∂μ.prod μ, ∀ v : A, v.val ∉ C →
      F p.1 = v.val ∧ F p.2 = v.val → W.moment CappedColor.adjacency p = 1 :=
    ae_all_iff.mpr hinactive
  refine ⟨hA.mono (fun _ hv => hv.1), ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hvA : v ∈ A := hv.1
    exact ⟨(hclass v hvA).1, (hclass v hvA).2.1, (hclass v hvA).2.2,
      ⟨(internalFiberDensity_mem W F v (hclass v hvA).2.1).1, hv.2⟩,
      exists_active_fiber_clique_order W F v (hclass v hvA).2.1 hv.2⟩
  · intro v _ w _ hne
    exact disjoint_left.mpr (fun x hx hy => hne (hx.symm.trans hy))
  · filter_upwards [hzero] with p hp hactive
    obtain ⟨v, hv, hx, hy⟩ := hactive
    exact hp.mpr ⟨v, hv.1, hx, hy⟩
  · filter_upwards [hzero, hcomp, hall] with p hz hc hi hout
    by_cases hM : shiftedMoment W m p = 0
    · obtain ⟨v, hv, hx, hy⟩ := hz.mp hM
      have hvnot : v ∉ C := fun hactive => hout ⟨v, hactive, hx, hy⟩
      exact hi ⟨v, hv⟩ hvnot ⟨hx, hy⟩
    · have hAone : 1 - W.moment CappedColor.adjacency p = 0 :=
        (mul_eq_zero.mp hc).resolve_right hM
      linarith
end Erdos1017.CappedModel
namespace Erdos1017.CappedModel
universe u
theorem exists_index_one_active_classes
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (m ν : ℝ) (hν : 0 < ν)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hstationary : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hfinite : FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)))
    (hindex : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 1) :
    ∃ (ι : Type u) (_ : Countable ι) (F : Ω → lp (fun _ : ι => ℝ) 2)
      (C : Set (lp (fun _ : ι => ℝ) 2)),
      StronglyMeasurable F ∧
      (∀ᵐ x ∂μ, ‖F x‖ ≤ Real.sqrt ν) ∧
      (∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫) ∧
      (∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = 0 ↔
        ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2) ∧
      ActiveBoundaryData W F C (Real.sqrt ν) m := by
  have hsym : ∀ᵐ p ∂μ.prod μ, shiftedKernel W m p.1 p.2 = shiftedKernel W m p.2 p.1 := by
    filter_upwards [shiftedMoment_symm W m] with p hp
    exact hp.symm
  obtain ⟨ι, hcount, F, A, hF, hbound, hrep, hzero, hA, hclass, _, hclasses, _⟩ :=
    KernelOperator.exists_index_one_feature_zero_classes (shiftedKernel W m) (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m) hnonneg hsym
      ν hν hstationary hfinite hindex
  exact ⟨ι, hcount, F, activeBoundaryClasses W F A, hF, hbound, hrep, hzero,
    activeBoundaryClasses_data W F A (Real.sqrt ν) m hA hclass hclasses hcomp⟩
end Erdos1017.CappedModel
end
end
-- CountableZeroClassReplacement
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    [MeasurableSingletonClass H] [BorelSpace H] [OpensMeasurableSpace H]
    [SecondCountableTopology H]
theorem exists_multipartite_replacement_of_active_boundary_data
    (W : Model Ω μ) (hW : FullFeasible W) (F : Ω → H) (hF : Measurable F)
    (C : Set H) (ν m : ℝ) (hν : 0 ≤ ν) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hdata : ActiveBoundaryData W F C (Real.sqrt ν) m)
    (hrep : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = 0 ↔
      ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    ∃ (V : Model Ω μ) (π : Ω → (ℕ × ℕ) ⊕ Ω), FullFeasible V ∧
      density V = density W ∧ objective V = objective W ∧
      (∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂V.kernel p,
        CappedColor.adjacency c = 1 ↔ π p.1 ≠ π p.2) := by
  classical
  let ι := C
  let : Countable ι := hdata.countable.to_subtype
  let v : ι → H := fun i => i.val
  let s : ι → Set Ω := fun i => {x | F x = v i}
  have hs (i : ι) : MeasurableSet (s i) := (hdata.fiber i.val i.property).1
  have hpos (i : ι) : 0 < μ (s i) := (hdata.fiber i.val i.property).2.1
  have hv (i : ι) : ‖v i‖ = Real.sqrt ν := (hdata.fiber i.val i.property).2.2.1
  have horders (i : ι) : ∃ k : ℕ, 1 ≤ k ∧ 0 < restrictedCliquePresence W (s i) k ∧
      internalFiberDensity W F (v i) ≤ 1 - 1 / (k : ℝ) :=
    (hdata.fiber i.val i.property).2.2.2.2
  choose k hk hclique hcapacity using horders
  have hlabels (i : ι) : ∃ (L : Ω → Fin (k i)) (hL : Measurable L),
      (μ.real (s i)) ^ 2 - ∑ j, (patchLabelMass (μ := μ) (s i) L j) ^ 2 =
        ∫ p in s i ×ˢ s i, W.moment CappedColor.adjacency p ∂μ.prod μ := by
    obtain ⟨a, ha, hsum, L, hL, _, _, hmatch, _, _, _⟩ :=
      exists_atomless_zeroClass_patch_of_density_bound W hW F hF (v i) ν m hν (hv i)
        hm (k i) (by have := hk i; omega) (hpos i) (hclique i) (hcapacity i)
        hrep hzero hnonneg hcomp hdet
    exact ⟨L, hL, hmatch⟩
  choose L hL hmatch using hlabels
  have hdisj : Pairwise (fun i j : ι => Disjoint (s i) (s j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    exact hij (Subtype.ext (hx.symm.trans hy))
  obtain ⟨e, t, ht, htag, hout⟩ := exists_measurable_countableClassLabels_encoding s hs hdisj k L hL
  have hclasses (p : Ω × Ω) :
      (0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1) ↔
        ∃ w ∈ C, F p.1 = w ∧ F p.2 = w := by
    constructor
    · rintro ⟨hpositive, hequal⟩
      have hex : ∃ i : ι, p.1 ∈ s i := by
        by_contra hnone
        have hnot : ∀ i, p.1 ∉ s i := fun i hi => hnone ⟨i, hi⟩
        rw [hout p.1 hnot] at hpositive
        exact (Nat.lt_irrefl 0 hpositive)
      obtain ⟨i, hi⟩ := hex
      have hsecond : p.2 ∈ s i :=
        (countableClassLabels_encoding_index_eq_iff s L e t htag hout i p.2).mp (by
          rw [← hequal, htag i p.1 hi])
      exact ⟨i.val, i.property, hi, hsecond⟩
    · rintro ⟨w, hw, hx, hy⟩
      let i : ι := ⟨w, hw⟩
      rw [htag i p.1 hx, htag i p.2 hy]
      exact ⟨Nat.zero_lt_succ _, rfl⟩
  have hclassZero : ∀ᵐ p ∂μ.prod μ,
      0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1 → shiftedMoment W m p = 0 :=
    hdata.zero.mono (fun p hp hclass => hp ((hclasses p).mp hclass))
  have houtside : ∀ᵐ p ∂μ.prod μ,
      ¬(0 < (t p.1).1 ∧ (t p.1).1 = (t p.2).1) → W.moment CappedColor.adjacency p = 1 :=
    hdata.outside.mono (fun p hp hnot => hp (fun hclass => hnot ((hclasses p).mpr hclass)))
  have hprefix := prefixClassEdit_fullFeasible_means W hW F hF ν m hν hm v hv hpos k
    hclique L hL hmatch e t ht htag hout hclassZero hrep hzero hnonneg hcomp hdet
  have hfull := fullFeasible_countableClassEdit W t ht m hm (fun N => (hprefix N).1)
  have hmeans := countableClassEdit_means_eq_of_prefix W t ht m hm
    (fun N => (hprefix N).2.1) (fun N => (hprefix N).2.2)
  exact ⟨countableClassEdit W t ht m hm, classPartLabel t, hfull, hmeans.1, hmeans.2,
    countableClassEdit_partition_support_of_atomless W t ht m hm houtside⟩
theorem objective_le_benchmark_of_active_boundary_data
    (W : Model Ω μ) (hW : FullFeasible W) (F : Ω → H) (hF : Measurable F)
    (C : Set H) (ν m : ℝ) (hν : 0 ≤ ν) (hm : m ∈ Icc (-3 : ℝ) 1)
    (hdata : ActiveBoundaryData W F C (Real.sqrt ν) m)
    (hrep : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = ν - ⟪F p.1, F p.2⟫)
    (hzero : ∀ᵐ p ∂μ.prod μ, shiftedMoment W m p = 0 ↔
      ‖F p.1‖ = Real.sqrt ν ∧ F p.1 = F p.2)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p) :
    objective W ≤ benchmark (density W) := by
  obtain ⟨V, π, hV, hdV, hcV, hsupport⟩ :=
    exists_multipartite_replacement_of_active_boundary_data W hW F hF C ν m hν hm
      hdata hrep hzero hnonneg hcomp hdet
  have h := objective_le_benchmark_of_partition_support V hV π hsupport
  simpa only [hdV, hcV] using h
end Erdos1017.CappedModel
end
end
-- FullIndexOneComparison
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
universe u
theorem full_objective_le_benchmark_of_index_one
    {Ω : Type u} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (hW : FullFeasible W) (m ν : ℝ)
    (hm : m ∈ Set.Icc (-3 : ℝ) 1) (hν : 0 < ν)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν)
    (hnonneg : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hcomp : ∀ᵐ p ∂μ.prod μ,
      (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0)
    (hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂W.kernel p, shiftedColor m c = shiftedMoment W m p)
    (hfinite : FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)))
    (hindex : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 1) :
    objective W ≤ benchmark (density W) := by
  obtain ⟨ι, hcount, F, C, hF, _, hrep, hzero, hdata⟩ :=
    exists_index_one_active_classes W m ν hν hnonneg hrow hcomp hfinite hindex
  have : Countable ι := hcount
  let b : HilbertBasis ι ℝ (lp (fun _ : ι => ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hsep := ((Set.countable_range b).isSeparable.span (R := ℝ)).closure
  rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] at hsep
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ι => ℝ) 2) :=
    TopologicalSpace.isSeparable_univ_iff.mp hsep
  let : MeasurableSpace (lp (fun _ : ι => ℝ) 2) := borel _
  have : BorelSpace (lp (fun _ : ι => ℝ) 2) := ⟨rfl⟩
  exact objective_le_benchmark_of_active_boundary_data W hW F hF.measurable C ν m hν.le hm
    hdata hrep hzero hnonneg hcomp hdet
end Erdos1017.CappedModel
end
end
-- FullEditComparison
section
noncomputable section
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace Erdos1017.CappedModel
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem full_affine_edit_sign (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (E : AffineEdit W) (m : ℝ)
    (hm : Variation.weightFirstVariation (chargeOperator W) =
      m • Variation.weightFirstVariation (adjacencyOperator W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0) :
    objective (E.model 1) - objective W - m * (density (E.model 1) - density W) ≤ 0 := by
  have hex : ∃ u, 0 < Variation.weightFirstVariation (adjacencyOperator W) u := by
    have hn : ∃ u, Variation.weightFirstVariation (adjacencyOperator W) u ≠ 0 := by
      by_contra h
      push Not at h
      exact hregular (LinearMap.ext h)
    obtain ⟨u, hu⟩ := hn
    rcases lt_or_gt_of_ne hu with hu | hu
    · exact ⟨-u, by simpa using neg_pos.mpr hu⟩
    · exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hex
  let T₀ := adjacencyOperator W
  let T₁ := adjacencyOperator (E.model 1)
  let S₀ := chargeOperator W
  let S₁ := chargeOperator (E.model 1)
  let one := Lp.const 2 μ (1 : ℝ)
  let a := ⟪T₁ one, one⟫ - ⟪T₀ one, one⟫
  let b := Variation.weightFirstVariation T₀ u
  let c := Variation.weightFirstVariation T₁ u - Variation.weightFirstVariation T₀ u
  let d := Variation.weightSecondVariation T₀ u u
  let e := Variation.weightSecondVariation T₁ u u - Variation.weightSecondVariation T₀ u u
  let A := ⟪S₁ one, one⟫ - ⟪S₀ one, one⟫
  let B := Variation.weightFirstVariation S₀ u
  let C := Variation.weightFirstVariation S₁ u - Variation.weightFirstVariation S₀ u
  let D := Variation.weightSecondVariation S₀ u u
  let F := Variation.weightSecondVariation S₁ u u - Variation.weightSecondVariation S₀ u u
  let ε := 1 / (‖u‖ + 1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hεone : ε ≤ 1 := (div_le_one (by positivity : 0 < ‖u‖ + 1)).mpr (by linarith [norm_nonneg u])
  have hεeq : ε * (‖u‖ + 1) = 1 := div_mul_cancel₀ _ (by positivity : ‖u‖ + 1 ≠ 0)
  have hB : B = m * b := by
    have h := LinearMap.congr_fun hm u
    simpa only [LinearMap.smul_apply, smul_eq_mul] using h
  have hsign : A - m * a ≤ 0 := by
    apply Variation.edit_sign_of_local_max a b c d e A B C D F m hu hB ε hε
    intro τ s hτ hτε hs hroot
    let t : unitInterval := ⟨τ, hτ, (hτε.trans_le hεone).le⟩
    have hnorm : ‖s • u‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_right hs.le (norm_nonneg u)
      have hpos := mul_pos hε (by norm_num : (0 : ℝ) < 1)
      nlinarith
    have hden := Variation.affine_weight_curve_expansion T₀ T₁
      (adjacencyOperator_symmetric W) (adjacencyOperator_symmetric (E.model 1)) u τ s
    have hcost := Variation.affine_weight_curve_expansion S₀ S₁
      (chargeOperator_symmetric W) (chargeOperator_symmetric (E.model 1)) u τ s
    have hden0 : ⟪adjacencyOperator (E.model t) (Variation.vertexWeight (s • u)),
        Variation.vertexWeight (s • u)⟫ = ⟪T₀ one, one⟫ := by
      rw [adjacencyOperator_affine]
      change ⟪(T₀ + τ • (T₁ - T₀)) (Variation.vertexWeight (s • u)),
        Variation.vertexWeight (s • u)⟫ = _
      change a * τ + (b + c * τ) * s + (d + e * τ) * s ^ 2 = 0 at hroot
      change _ = a * τ + (b + c * τ) * s + (d + e * τ) * s ^ 2 at hden
      linarith
    have := weightedMeasure_probability ((Lp.memLp (Variation.vertexWeight (s • u))).integrable (by norm_num))
      (Variation.vertexWeight_nonnegative (s • u) hnorm) (Variation.vertexWeight_integral (s • u))
    have hfeas := fullFeasible_reweight (E.model t)
      (fullFeasible_affineEdit W hW E t) (s • u) hnorm
    have hd : density (reweight (E.model t) (s • u) hnorm) = density W := by
      have h := density_reweight (E.model t) (s • u) hnorm
      change density (reweight (E.model t) (s • u) hnorm) =
        Variation.weightedPairIntegral (adjacencyKernel (E.model t)) (Variation.vertexWeight (s • u)) / 2 at h
      rw [weighted_adjacency_eq, hden0] at h
      change _ = ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ / 2 at h
      rw [adjacency_constant_inner] at h
      linarith
    have hmax := full_objective_le_of_density_eq W hopt
      (weightedMeasure (μ := μ) (Variation.vertexWeight (s • u)))
      (reweight (E.model t) (s • u) hnorm) hfeas hd
    have hc := objective_reweight (E.model t) (s • u) hnorm
    change objective (reweight (E.model t) (s • u) hnorm) =
      Variation.weightedPairIntegral (chargeKernel (E.model t)) (Variation.vertexWeight (s • u)) / 2 at hc
    rw [weighted_charge_eq, chargeOperator_affine] at hc
    change _ = ⟪(S₀ + τ • (S₁ - S₀)) (Variation.vertexWeight (s • u)),
      Variation.vertexWeight (s • u)⟫ / 2 at hc
    have hbase : ⟪S₀ one, one⟫ = 2 * objective W := charge_constant_inner W
    change _ = A * τ + (B + C * τ) * s + (D + F * τ) * s ^ 2 at hcost
    linarith
  change (⟪chargeOperator (E.model 1) (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ -
    ⟪chargeOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫) -
      m * (⟪adjacencyOperator (E.model 1) (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ -
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫) ≤ 0 at hsign
  rw [charge_constant_inner, charge_constant_inner, adjacency_constant_inner, adjacency_constant_inner] at hsign
  nlinarith
variable [Fintype ι]
theorem full_singular_finite_edit_bound (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0)
    (V : ι → Model Ω μ) (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p)
    (f : Variation.WeightDirections μ) (a : ι → ℝ) :
    Variation.weightSecondVariation (chargeOperator W) f f +
        ∑ i, (a i) ^ 2 * (2 * (objective (V i) - objective W)) ≤
      3 * |Variation.weightSecondVariation (adjacencyOperator W) f f +
        ∑ i, (a i) ^ 2 * (2 * (density (V i) - density W))| := by
  let TA := adjacencyOperator W
  let TY := chargeOperator W
  let A := fun i => adjacencyOperator (V i)
  let Y := fun i => chargeOperator (V i)
  let D := Variation.mixtureCurveQuotient TA A f a
  let C := Variation.mixtureCurveQuotient TY Y f a
  have hyzero : Variation.weightFirstVariation (chargeOperator W) = 0 := by
    have hdegree := (Variation.kernel_weightFirstVariation_eq_zero_iff
      (adjacencyKernel W) (by norm_num) (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W)).mp hsingular
    exact full_singular_charge_firstVariation_zero W hW hopt hdegree
  have hD := Variation.mixtureCurveQuotient_continuous TA A f a
  have hC := Variation.mixtureCurveQuotient_continuous TY Y f a
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • f‖ < 1 := by
    have hc : ContinuousAt (fun t : ℝ => ‖t • f‖) 0 := by fun_prop
    exact hc.eventually (gt_mem_nhds (by norm_num))
  have hmass : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 * ∑ i, (a i) ^ 2 < 1 := by
    have hc : ContinuousAt (fun t : ℝ => t ^ 2 * ∑ i, (a i) ^ 2) 0 := by fun_prop
    exact hc.eventually (gt_mem_nhds (by norm_num))
  have hlim : Tendsto (fun t => C t - 3 * |D t|) (𝓝[>] (0 : ℝ)) (𝓝 (C 0 - 3 * |D 0|)) :=
    (hC.continuousAt.sub (continuousAt_const.mul hD.continuousAt.abs)).tendsto.mono_left nhdsWithin_le_nhds
  have hle : C 0 - 3 * |D 0| ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds,
      hmass.filter_mono nhdsWithin_le_nhds] with t ht hnorm hmass
    let E := squaredEditMixture W V a (t ^ 2) (sq_nonneg t) hmass.le
    have hfeas := fullFeasible_squaredEditMixture W V a (t ^ 2)
      (sq_nonneg t) hmass.le hV hW
    have hcomp := full_weighted_competitor_lipschitz W hopt E hfeas (t • f) hnorm
    have hc (i : ι) : (editAmplitudeWeights a (t ^ 2) (sq_nonneg t) i : ℝ) = t ^ 2 * (a i) ^ 2 := rfl
    have hAop : adjacencyOperator E =
        (1 - ∑ i, t ^ 2 * (a i) ^ 2) • TA + ∑ i, (t ^ 2 * (a i) ^ 2) • A i := by
      rw [show E = editMixture W V _ _ from rfl, adjacencyOperator_editMixture]
      simp only [hc]
      rfl
    have hYop : chargeOperator E =
        (1 - ∑ i, t ^ 2 * (a i) ^ 2) • TY + ∑ i, (t ^ 2 * (a i) ^ 2) • Y i := by
      rw [show E = editMixture W V _ _ from rfl, chargeOperator_editMixture]
      simp only [hc]
      rfl
    rw [hAop, hYop,
      Variation.mixture_weight_curve_expansion TY Y (chargeOperator_symmetric W)
        (fun i => chargeOperator_symmetric (V i)) hyzero,
      Variation.mixture_weight_curve_expansion TA A (adjacencyOperator_symmetric W)
        (fun i => adjacencyOperator_symmetric (V i)) hsingular] at hcomp
    change t ^ 2 * C t ≤ 3 * |t ^ 2 * D t| at hcomp
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at hcomp
    have hcancel : C t ≤ 3 * |D t| := (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp (by
      nlinarith [hcomp] : t ^ 2 * C t ≤ t ^ 2 * (3 * |D t|))
    linarith
  dsimp only [C, D, Variation.mixtureCurveQuotient, TA, TY, A, Y] at hle
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    charge_constant_inner, adjacency_constant_inner] at hle
  simpa only [← mul_sub] using sub_nonpos.mp hle
omit [Fintype ι] in
theorem full_singular_finsupp_edit_bound (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0)
    (V : ι → Model Ω μ) (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p)
    (f : Variation.WeightDirections μ) (a : ι →₀ ℝ) :
    Variation.weightSecondVariation (chargeOperator W) f f +
        a.sum (fun i t => (2 * (objective (V i) - objective W)) * t ^ 2) ≤
      3 * |Variation.weightSecondVariation (adjacencyOperator W) f f +
        a.sum (fun i t => (2 * (density (V i) - density W)) * t ^ 2)| := by
  classical
  have h := full_singular_finite_edit_bound W hW hopt hsingular
    (fun i : a.support => V i) (fun i => hV i) f (fun i : a.support => a i)
  rw [Finset.sum_coe_sort a.support (fun i => (a i) ^ 2 * (2 * (objective (V i) - objective W))),
    Finset.sum_coe_sort a.support (fun i => (a i) ^ 2 * (2 * (density (V i) - density W)))] at h
  simpa only [Finsupp.sum, mul_comm] using h
omit [Fintype ι] in
theorem exists_full_singular_multiplier_with_edits (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0)
    (V : ι → Model Ω μ) (hV : ∀ i p, (V i).kernel p ≪ (editEnvelope W).kernel p) :
    ∃ m : ℝ, -3 ≤ m ∧ m ≤ 3 ∧
      (∀ f : Variation.WeightDirections μ,
        Variation.weightSecondVariation (chargeOperator W) f f -
          m * Variation.weightSecondVariation (adjacencyOperator W) f f ≤ 0) ∧
      (∀ i, objective (V i) - objective W - m * (density (V i) - density W) ≤ 0) := by
  obtain ⟨ell, hlo, hhi, hweight, hedit⟩ := Variation.exists_multiplier_with_edits
    (Variation.weightSecondVariation (adjacencyOperator W))
    (Variation.weightSecondVariation (chargeOperator W))
    (fun i => 2 * (density (V i) - density W))
    (fun i => 2 * (objective (V i) - objective W)) 3 (by norm_num)
    (full_singular_finsupp_edit_bound W hW hopt hsingular V hV)
  refine ⟨-ell, by linarith, by linarith, ?_, ?_⟩
  · intro f
    have h := hweight f
    nlinarith
  · intro i
    have h := hedit i
    nlinarith
end Erdos1017.CappedModel
end
end
-- FullKernelSelection
section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def fullEndpointWeight (t : unitInterval) : NNReal := ⟨(t : ℝ), t.property.1⟩
@[simp] theorem fullEndpointWeight_coe (t : unitInterval) :
    (fullEndpointWeight t : ℝ) = (t : ℝ) := rfl
def fullEndpointMixture (W V : Model Ω μ) (t : unitInterval) : Model Ω μ :=
  editMixture W (fun _ : Fin 1 => V) (fun _ => fullEndpointWeight t) (by
    have hw : fullEndpointWeight t ≤ 1 := NNReal.coe_le_coe.mpr t.property.2
    simpa only [Fin.sum_univ_one] using hw)
omit [IsProbabilityMeasure μ] in
theorem fullEndpointMixture_moment (W V : Model Ω μ) (t : unitInterval)
    (h : CappedColor → ℝ) (hh : StronglyMeasurable h) (B : ℝ)
    (hB : ∀ c, ‖h c‖ ≤ B) (p : Ω × Ω) :
    (fullEndpointMixture W V t).moment h p =
      W.moment h p + (t : ℝ) * (V.moment h p - W.moment h p) := by
  rw [fullEndpointMixture, moment_editMixture W (fun _ : Fin 1 => V)
    (fun _ => fullEndpointWeight t) _ p h hh B hB]
  simp only [Fin.sum_univ_one, fullEndpointWeight_coe]
  ring
def fullEndpointAffineEdit (W V : Model Ω μ)
    (hV : ∀ p, V.kernel p ≪ (editEnvelope W).kernel p) : AffineEdit W where
  model := fullEndpointMixture W V
  feasible := by
    intro r hW t
    exact feasible_editMixture W (fun _ : Fin 1 => V)
      (fun _ => fullEndpointWeight t) _ (fun _ p => hV p) hW
  adjacency := by
    intro t p
    have ht := fullEndpointMixture_moment W V t CappedColor.adjacency
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2) p
    have h1 := fullEndpointMixture_moment W V 1 CappedColor.adjacency
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2) p
    norm_num at h1
    rw [ht, h1]
  charge := by
    intro t p
    have hbound (c : CappedColor) : ‖CappedColor.charge c‖ ≤ 3 := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
        (CappedColor.charge_mem c).2.trans (by norm_num)⟩
    have ht := fullEndpointMixture_moment W V t CappedColor.charge
      CappedColor.continuous_charge.measurable.stronglyMeasurable 3 hbound p
    have h1 := fullEndpointMixture_moment W V 1 CappedColor.charge
      CappedColor.continuous_charge.measurable.stronglyMeasurable 3 hbound p
    norm_num at h1
    rw [ht, h1]
theorem full_regular_edit_signs (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W)) (m : ℝ)
    (hm : Variation.weightFirstVariation (chargeOperator W) =
      m • Variation.weightFirstVariation (adjacencyOperator W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0) :
    HasEditSigns W m := by
  intro V hV
  let E := fullEndpointAffineEdit W V hV
  have hsign := full_affine_edit_sign W hW hopt E m hm hregular
  have hA (p : Ω × Ω) : (E.model 1).moment CappedColor.adjacency p =
      V.moment CappedColor.adjacency p := by
    change (fullEndpointMixture W V 1).moment CappedColor.adjacency p = _
    have h := fullEndpointMixture_moment W V 1 CappedColor.adjacency
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
        exact (CappedColor.adjacency_mem c).2) p
    norm_num at h
    exact h
  have hY (p : Ω × Ω) : (E.model 1).moment CappedColor.charge p =
      V.moment CappedColor.charge p := by
    change (fullEndpointMixture W V 1).moment CappedColor.charge p = _
    have h := fullEndpointMixture_moment W V 1 CappedColor.charge
      CappedColor.continuous_charge.measurable.stronglyMeasurable 3 (fun c => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(CappedColor.charge_mem c).1,
          (CappedColor.charge_mem c).2.trans (by norm_num)⟩) p
    norm_num at h
    exact h
  have hAfn : (fun p => (E.model 1).moment CappedColor.adjacency p) =
      (fun p => V.moment CappedColor.adjacency p) := funext hA
  have hYfn : (fun p => (E.model 1).moment CappedColor.charge p) =
      (fun p => V.moment CappedColor.charge p) := funext hY
  have hd : density (E.model 1) = density V := by simp only [density, hAfn]
  have hc : objective (E.model 1) = objective V := by simp only [objective, hYfn]
  rwa [hd, hc] at hsign
theorem exists_full_regular_kernel [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hregular : Variation.weightFirstVariation (adjacencyOperator W) ≠ 0)
    (hd0 : 0 < density W) (hdhalf : density W < 1 / 2) :
    ∃ m ν : ℝ, m ∈ Set.Icc (-3) 1 ∧ HasEditSigns W m ∧
      Variation.weightFirstVariation (chargeOperator W) =
        m • Variation.weightFirstVariation (adjacencyOperator W) ∧
      (∀ᵐ p ∂μ.prod μ, shiftedMoment W m p ∈ Set.Icc 0 4) ∧
      (∀ᵐ p ∂μ.prod μ, (1 - W.moment CappedColor.adjacency p) * shiftedMoment W m p = 0) ∧
      (∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) ∧
      ν = 2 * (objective W - m * density W) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 2 := by
  obtain ⟨m, ν, hm, heigen, hfinite, hindex⟩ :=
    exists_full_regular_multiplier W hW hopt hregular
  have hsigns := full_regular_edit_signs W hW hopt m hm hregular
  have hbounds := multiplier_bounds_of_editSigns W m hsigns hd0 hdhalf
  have hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν := by
    apply KernelOperator.stationary_of_constant_one_eigenvector _ (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m) ν
    change shiftedOperator W m (Lp.const 2 μ (1 : ℝ)) = _
    rwa [shiftedOperator_eq]
  refine ⟨m, ν, hbounds, hsigns, hm, ?_,
    shiftedMoment_complementary_of_editSigns W m hsigns,
    hrow, shifted_stationary_value W m ν hrow, ?_, ?_⟩
  · filter_upwards [shiftedMoment_nonnegative_of_editSigns W m hsigns] with p hp
    refine ⟨hp, ?_⟩
    rw [shiftedMoment_eq]
    have ha := adjacency_moment_mem W p
    have hy := charge_moment_le_adjacency W p
    have hprod := mul_nonneg (by linarith [hbounds.1] : 0 ≤ m + 3) ha.1
    nlinarith [ha.2]
  · rwa [shiftedOperator_eq]
  · rwa [shiftedOperator_eq]
theorem exists_full_singular_common_multiplier (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0) :
    ∃ m : ℝ, -3 ≤ m ∧ m ≤ 3 ∧
      (∀ f : Variation.WeightDirections μ,
        Variation.weightSecondVariation (chargeOperator W) f f -
          m * Variation.weightSecondVariation (adjacencyOperator W) f f ≤ 0) ∧
      HasEditSigns W m := by
  let endpoints := {V : Model Ω μ // ∀ p, V.kernel p ≪ (editEnvelope W).kernel p}
  obtain ⟨m, hlo, hhi, hweight, hedit⟩ := exists_full_singular_multiplier_with_edits W hW hopt hsingular
    (fun V : endpoints => V.val) (fun V => V.property)
  refine ⟨m, hlo, hhi, hweight, ?_⟩
  intro V hV
  exact hedit ⟨V, hV⟩
theorem full_singular_stationary_index_of_multiplier [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hsingular : Variation.weightFirstVariation (adjacencyOperator W) = 0) (m : ℝ)
    (hweight : ∀ f : Variation.WeightDirections μ,
      Variation.weightSecondVariation (chargeOperator W) f f -
        m * Variation.weightSecondVariation (adjacencyOperator W) f f ≤ 0) :
    ∃ ν : ℝ, (∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator W m)) ≤ 1 := by
  let one := Lp.const 2 μ (1 : ℝ)
  have hyzero : Variation.weightFirstVariation (chargeOperator W) = 0 := by
    have hdegree := (Variation.kernel_weightFirstVariation_eq_zero_iff
      (adjacencyKernel W) (by norm_num) (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W)).mp hsingular
    exact full_singular_charge_firstVariation_zero W hW hopt hdegree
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
theorem exists_full_singular_kernel [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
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
  obtain ⟨m, _, _, hweight, hsigns⟩ := exists_full_singular_common_multiplier W hW hopt hsingular
  obtain ⟨ν, hrow, hfinite, hindex⟩ := full_singular_stationary_index_of_multiplier W hW hopt hsingular m hweight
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
theorem exists_selected_full_kernel [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (W : Model Ω μ) (hW : FullFeasible W)
    (hopt : objective W = FractionalGraph.densityLimit (density W))
    (hd0 : 0 < density W) (hdhalf : density W < 1 / 2) :
    ∃ (V : Model Ω μ) (m ν : ℝ), FullFeasible V ∧
      objective V = FractionalGraph.densityLimit (density V) ∧
      density V = density W ∧ objective V = objective W ∧
      m ∈ Set.Icc (-3) 1 ∧ HasEditSigns V m ∧
      (∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂V.kernel p, shiftedColor m c = shiftedMoment V m p) ∧
      (∀ᵐ p ∂μ.prod μ, shiftedMoment V m p ∈ Set.Icc 0 4) ∧
      (∀ᵐ p ∂μ.prod μ, (1 - V.moment CappedColor.adjacency p) * shiftedMoment V m p = 0) ∧
      (∀ᵐ x ∂μ, (∫ y, shiftedKernel V m x y ∂μ) = ν) ∧
      ν = 2 * (objective V - m * density V) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ≤ 2 := by
  let V := averaged W
  have hV : FullFeasible V := fullFeasible_averaged W hW
  have hdV : density V = density W := density_averaged W
  have hcV : objective V = objective W := objective_averaged W
  have hoptV : objective V = FractionalGraph.densityLimit (density V) := by
    rw [hcV, hdV]
    exact hopt
  have hdet (p : Ω × Ω) : ∀ᵐ c ∂V.kernel p,
      CappedColor.charge c = conditionalCharge V p * CappedColor.adjacency c := by
    change ∀ᵐ c ∂(averaged W).kernel p,
      CappedColor.charge c = conditionalCharge (averaged W) p * CappedColor.adjacency c
    rw [conditionalCharge_averaged]
    exact averaged_deterministic W p
  have hex : ∃ m ν : ℝ, m ∈ Set.Icc (-3) 1 ∧ HasEditSigns V m ∧
      (∀ᵐ p ∂μ.prod μ, shiftedMoment V m p ∈ Set.Icc 0 4) ∧
      (∀ᵐ p ∂μ.prod μ, (1 - V.moment CappedColor.adjacency p) * shiftedMoment V m p = 0) ∧
      (∀ᵐ x ∂μ, (∫ y, shiftedKernel V m x y ∂μ) = ν) ∧
      ν = 2 * (objective V - m * density V) ∧
      FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ∧
      Module.finrank ℝ (KernelOperator.positiveSpectralSubspace (shiftedOperator V m)) ≤ 2 := by
    by_cases hs : Variation.weightFirstVariation (adjacencyOperator V) = 0
    · obtain ⟨m, ν, hm, hsigns, _, hmem, hcomp, hrow, hν, hfinite, hindex⟩ :=
        exists_full_singular_kernel V hV hoptV hs (hdV.symm ▸ hd0) (hdV.symm ▸ hdhalf)
      exact ⟨m, ν, hm, hsigns, hmem, hcomp, hrow, hν, hfinite, hindex.trans (by norm_num)⟩
    · obtain ⟨m, ν, hm, hsigns, _, hmem, hcomp, hrow, hν, hfinite, hindex⟩ :=
        exists_full_regular_kernel V hV hoptV hs (hdV.symm ▸ hd0) (hdV.symm ▸ hdhalf)
      exact ⟨m, ν, hm, hsigns, hmem, hcomp, hrow, hν, hfinite, hindex⟩
  obtain ⟨m, ν, hm, hsigns, hmem, hcomp, hrow, hν, hfinite, hindex⟩ := hex
  exact ⟨V, m, ν, hV, hoptV, hdV, hcV, hm, hsigns,
    shiftedColor_deterministic_of_complementary V m hcomp hdet,
    hmem, hcomp, hrow, hν, hfinite, hindex⟩
end Erdos1017.CappedModel
end
end
-- FullMultiplierSigns
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem charge_moment_nonnegative_of_nonnegative_multiplier (W : Model Ω μ) (m : ℝ)
    (hm : 0 ≤ m) (hM : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ W.moment CappedColor.charge p := by
  filter_upwards [hM] with p hp
  rw [shiftedMoment_eq] at hp
  have hprod := mul_nonneg hm (adjacency_moment_mem W p).1
  linarith
theorem full_multiplier_neg_of_complement_excess (W : Model Ω μ) (hW : FullFeasible W)
    (m : ℝ) (hexcess : 1 / 2 - density W < objective W)
    (hM : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) : m < 0 := by
  by_contra hm
  have hY := charge_moment_nonnegative_of_nonnegative_multiplier W m (not_lt.mp hm) hM
  have hbound := full_moment_nonnegative_objective_add_density_le_half W hW hY
  linarith
theorem full_stationary_value_pos_of_complement_excess (W : Model Ω μ) (hW : FullFeasible W)
    (m ν : ℝ) (hexcess : 1 / 2 - density W < objective W)
    (hdhalf : density W < 1 / 2)
    (hM : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p)
    (hrow : ∀ᵐ x ∂μ, (∫ y, shiftedKernel W m x y ∂μ) = ν) : 0 < ν := by
  have hm := full_multiplier_neg_of_complement_excess W hW m hexcess hM
  have hc : 0 < objective W := by linarith
  have hprod := mul_nonpos_of_nonpos_of_nonneg hm.le (density_mem W).1
  rw [shifted_stationary_value W m ν hrow]
  linarith
theorem full_source_multiplier_positive_of_complement_excess (W : Model Ω μ) (hW : FullFeasible W)
    (m : ℝ) (hexcess : 1 / 2 - density W < objective W)
    (hM : ∀ᵐ p ∂μ.prod μ, 0 ≤ shiftedMoment W m p) : 0 < -m :=
  neg_pos.mpr (full_multiplier_neg_of_complement_excess W hW m hexcess hM)
end Erdos1017.CappedModel
end
end
