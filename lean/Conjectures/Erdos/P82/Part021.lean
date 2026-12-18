import Conjectures.Erdos.P82.Part020

section MartonFile27
open Function MeasureTheory Measure Real
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace ProbabilityTheory
variable {Ω S T U T' : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace U]
  {X : Ω → S} {Y : Ω → T} {Z : Ω → U} {μ : Measure Ω}
section entropy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def entropy (X : Ω → S) (μ : Measure Ω := by volume_tac) := (ProbabilityTheory.measureEntropy (μ.map X))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_def (X : Ω → S) (μ : Measure Ω) : entropy X μ = (ProbabilityTheory.measureEntropy (μ.map X)) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_eq_kernel_entropy (X : Ω → S) (μ : Measure Ω) :
    (ProbabilityTheory.entropy X μ) = (ProbabilityTheory.Kernel.entropy (Kernel.const Unit (μ.map X)) (Measure.dirac ())) := by simp [entropy, Kernel.entropy_const]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_zero_measure (X : Ω → S) : (ProbabilityTheory.entropy X ((0 : Measure Ω))) = 0 := by simp [entropy, measureEntropy_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_congr {X X' : Ω → S} (h : X =ᵐ[μ] X') : (ProbabilityTheory.entropy X μ) = (ProbabilityTheory.entropy X' μ) := by
  rw [entropy_def, Measure.map_congr h, entropy_def]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_nonneg (X : Ω → S) (μ : Measure Ω) : 0 ≤ entropy X μ := measureEntropy_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IdentDistrib.entropy_congr {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'} {X' : Ω' → S}
    (h : IdentDistrib X X' μ μ') : (ProbabilityTheory.entropy X μ) = (ProbabilityTheory.entropy X' μ') := by
  simp [entropy_def, h.map_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_le_log_card [Fintype S] [MeasurableSingletonClass S]
    (X : Ω → S) (μ : Measure Ω) : (ProbabilityTheory.entropy X μ) ≤ log (Fintype.card S) :=
  measureEntropy_le_log_card _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_le_log_card_of_mem [DiscreteMeasurableSpace S]
    {A : Finset S} {μ : Measure Ω} {X : Ω → S}
    (hX : Measurable X) (h : ∀ᵐ ω ∂μ, X ω ∈ A) :
    (ProbabilityTheory.entropy X μ) ≤ log A.card :=
  measureEntropy_le_log_card_of_mem _ <| by rwa [Measure.map_apply hX .of_discrete]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_le_log_card_of_mem_finite [DiscreteMeasurableSpace S]
    {A : Set S} {μ : Measure Ω} {X : Ω → S}
    (hA : A.Finite) (hX : Measurable X) (h : ∀ᵐ ω ∂μ, X ω ∈ A) :
    (ProbabilityTheory.entropy X μ) ≤ log (Nat.card A) := by
  lift A to Finset S using hA
  simpa using entropy_le_log_card_of_mem (A := A) hX (μ := μ) (by simpa)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_eq_sum (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    entropy X μ = ∑' x, negMulLog ((μ.map X).real {x}) := by
  have _inst0 := @FiniteRange.neg.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [entropy_def, measureEntropy_of_isProbabilityMeasure]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_eq_sum' (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    entropy X μ = ∑' x, negMulLog ((μ.map X).real {x}) := by
  have _inst0 := @FiniteRange.neg.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  simp only [entropy_def, measureEntropy_of_isProbabilityMeasure, Measure.real]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_eq_sum_finset {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
    {A : Finset S} (hA : (μ.map X) Aᶜ = 0) :
    entropy X μ = ∑ x ∈ A, negMulLog ((μ.map X).real {x}) := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [entropy_eq_sum]
  convert tsum_eq_sum ?_
  · exact SummationFilter.instLeAtTopUnconditional S
  intro s hs
  convert negMulLog_zero
  rw [Measure.real]
  convert ENNReal.toReal_zero
  convert measure_mono_null ?_ hA
  simp [hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_eq_sum_finset' {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
    {A : Finset S} (hA : (μ.map X) Aᶜ = 0) :
    entropy X μ = ∑ x ∈ A, negMulLog ((μ.map X).real {x}) :=
  entropy_eq_sum_finset hA
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_eq_sum_finiteRange [MeasurableSingletonClass S]
    (hX : Measurable X) {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] [FiniteRange X] :
    entropy X μ = ∑ x ∈ FiniteRange.toFinset X, negMulLog ((μ.map X).real {x}) :=
  entropy_eq_sum_finset (A := FiniteRange.toFinset X) (full_measure_of_finiteRange hX)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_eq_sum_finiteRange' [MeasurableSingletonClass S] (hX : Measurable X) {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] [FiniteRange X] :
    entropy X μ = ∑ x ∈ FiniteRange.toFinset X, negMulLog ((μ.map X).real {x}) :=
  entropy_eq_sum_finiteRange hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_cond_eq_sum (μ : Measure Ω) (y : T) :
    (ProbabilityTheory.entropy X ((μ)[|Y ← y])) = ∑' x, negMulLog (((μ[|Y ← y]).map X).real {x}) := by
  have _inst0 := @FiniteRange.neg.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  by_cases hy : μ (Y ⁻¹' {y}) = 0
  · rw [entropy_def, cond_eq_zero_of_meas_eq_zero hy]
    simp [entropy_zero_measure, measureEntropy_zero]
  · rw [entropy_eq_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_cond_eq_sum_finiteRange [MeasurableSingletonClass S]
    (hX : Measurable X) (μ : Measure Ω) (y : T) [FiniteRange X] :
    (ProbabilityTheory.entropy X ((μ)[|Y ← y])) = ∑ x ∈ FiniteRange.toFinset X, negMulLog (((μ[|Y ← y]).map X).real {x}) := by
  have _inst0 := @FiniteRange.neg.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  by_cases hy : μ (Y ⁻¹' {y}) = 0
  · rw [entropy_def, cond_eq_zero_of_meas_eq_zero hy]
    simp [entropy_zero_measure, measureEntropy_zero]
  · rw [entropy_eq_sum_finiteRange hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_comp_of_injective [MeasurableSpace T] [Countable S] [MeasurableSingletonClass S]
    [MeasurableSingletonClass T]
    (μ : Measure Ω) (hX : Measurable X) (f : S → T) (hf : Function.Injective f) :
    (ProbabilityTheory.entropy (f ∘ X) μ) = (ProbabilityTheory.entropy X μ) := by
  have _inst0 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst1 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have hf_m : Measurable f := .of_discrete
  rw [entropy_def, ← Measure.map_map hf_m hX, measureEntropy_map_of_injective _ _ hf_m hf,
    entropy_def]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_const [MeasurableSingletonClass S] [IsZeroOrProbabilityMeasure μ] (c : S) :
    (ProbabilityTheory.entropy (fun _ ↦ c) μ) = 0 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ <;>
  simp [entropy, Measure.map_const, measureEntropy_dirac, measureEntropy_zero]
open Set
open Function
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.entropy_eq [DiscreteMeasurableSpace S] {H : Finset S} {X : Ω → S} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsUniform H X μ) (hX' : Measurable X) :
    (ProbabilityTheory.entropy X μ) = log (Nat.card H) := by
  have _inst0 := @FiniteRange.neg.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have (t : S) : negMulLog ((μ.map X).real {t}) = (μ.map X).real {t} * log (Nat.card H) := by
    by_cases ht : t ∈ H
    · simp [negMulLog, IsUniform.measureReal_preimage_of_mem' hX hX' ht]
    · simp [negMulLog, map_measureReal_apply hX' (.singleton t), hX.measureReal_preimage_of_nmem ht]
  rw [entropy_eq_sum_finset' (A := H), Finset.sum_congr rfl (fun t _ ↦ this t), ← Finset.sum_mul,
    sum_measureReal_singleton]
  · simp [Measure.real, IsUniform.full_measure hX hX']
  rw [Measure.map_apply hX' (by measurability)]
  exact hX.measure_preimage_compl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.entropy_eq' [DiscreteMeasurableSpace S]
    {A : Set S} (hA : A.Finite) {X : Ω → S} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsUniform A X μ) (hX' : Measurable X) : (ProbabilityTheory.entropy X μ) = log A.ncard := by
  have : IsUniform hA.toFinset X μ := by simpa using hX
  simpa using this.entropy_eq hX'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_eq_log_card {X : Ω → S} [Fintype S] [MeasurableSingletonClass S]
    (hX : Measurable X) (μ : Measure Ω) [hμ : NeZero μ]
    [IsFiniteMeasure μ] :
    entropy X μ = log (Fintype.card S) ↔ ∀ s, μ.map X {s} = μ Set.univ / Fintype.card S := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rcases eq_zero_or_neZero (μ.map X) with h | h
  · have := Measure.le_map_apply (@Measurable.aemeasurable Ω S _ _ X μ hX) Set.univ
    simp [h] at this; simp [this] at hμ
  have : IsFiniteMeasure (μ.map X) := by
    apply Measure.isFiniteMeasure_map
  rw [entropy_def, measureEntropy_eq_card_iff_measure_eq, Measure.map_apply hX MeasurableSet.univ]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prob_ge_exp_neg_entropy [MeasurableSingletonClass S] [Nonempty S]
    (X : Ω → S) (μ : Measure Ω)
    (hX : Measurable X) [hX' : FiniteRange X] :
    ∃ s : S, μ Set.univ * (rexp (- (ProbabilityTheory.entropy X μ))).toNNReal ≤ μ.map X {s} := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.neg.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  let μS := μ.map X
  let μs s := μS {s}
  rcases finiteSupport_of_finiteRange (X := X) with ⟨A, hA⟩
  let S_nonzero := A.filter (fun s ↦ μs s ≠ 0)
  set norm := μS A with rw_norm
  have h_norm : norm = μ Set.univ := by
    have := measure_add_measure_compl (μ := μS) (s := A) (Finset.measurableSet _)
    change μS (A : Set S)ᶜ = 0 at hA
    rw [hA, add_zero] at this
    simp [norm, μS, this, Measure.map_apply hX MeasurableSet.univ]
  let pdf_nn s := norm⁻¹ * μs s
  let pdf s := (pdf_nn s).toReal
  let neg_log_pdf s := -log (pdf s)
  rcases Finset.eq_empty_or_nonempty S_nonzero with h_empty | h_nonempty
  · have h_norm_zero : μ Set.univ = 0 := by
      have h : ∀ s ∈ A, μs s ≠ 0 → μs s ≠ 0 := fun _ _ h ↦ h
      rw [← h_norm, rw_norm, ← sum_measure_singleton, ← Finset.sum_filter_of_ne h,
        show Finset.filter _ _ = S_nonzero from rfl, h_empty, show Finset.sum ∅ μs = 0 from rfl]
    use Classical.arbitrary (α := S)
    simp [h_norm_zero]
  rcases exists_or_forall_not (fun s ↦ μ.map X {s} = ∞) with h_infty | h_finite
  · obtain ⟨s, h_s⟩ := h_infty
    use s; rw [h_s] ; exact le_top
  rcases eq_zero_or_neZero μ with h_zero_measure | _
  · use Classical.arbitrary (α := S)
    rw [h_zero_measure, show (0 : Measure Ω) _ = 0 from rfl, zero_mul]
    exact zero_le
  have h_norm_pos : 0 < norm := by
    rw [h_norm, Measure.measure_univ_pos]
    exact NeZero.ne μ
  have h_norm_finite : norm < ∞ := by
    rw [rw_norm, ← sum_measure_singleton]
    exact ENNReal.sum_lt_top.2 (fun s _ ↦ Ne.lt_top (h_finite s))
  have h_invinvnorm_finite : norm⁻¹⁻¹ ≠ ∞ := by
    rw [inv_inv]
    exact LT.lt.ne_top h_norm_finite
  have h_invnorm_ne_zero : norm⁻¹ ≠ 0 := ENNReal.inv_ne_top.mp h_invinvnorm_finite
  have h_invnorm_finite : norm⁻¹ ≠ ∞ := by
    rw [← ENNReal.inv_ne_zero, inv_inv]
    exact h_norm_pos.ne'
  have h_pdf_finite : ∀ s, pdf_nn s ≠ ∞ := fun s ↦ ENNReal.mul_ne_top h_invnorm_finite (h_finite s)
  have h_norm_cancel : norm * norm⁻¹ = 1 := ENNReal.mul_inv_cancel h_norm_pos.ne' h_norm_finite.ne
  have h_pdf1 : (∑ s ∈ A, pdf s) = 1 := by
    rw [← ENNReal.toReal_sum (fun s _ ↦ h_pdf_finite s), ← Finset.mul_sum,
      sum_measure_singleton, mul_comm, h_norm_cancel, ENNReal.toReal_one]
  let ⟨s_max, hs, h_min⟩ := Finset.exists_min_image S_nonzero neg_log_pdf h_nonempty
  have h_pdf_s_max_pos : 0 < pdf s_max := by
    rw [Finset.mem_filter] at hs
    have h_nonzero : pdf s_max ≠ 0 := ENNReal.toReal_ne_zero.mpr
      ⟨mul_ne_zero h_invnorm_ne_zero hs.2, ENNReal.mul_ne_top h_invnorm_finite (h_finite s_max)⟩
    exact LE.le.lt_of_ne ENNReal.toReal_nonneg h_nonzero.symm
  use s_max
  rw [← h_norm, ← one_mul (μ.map X _), ← h_norm_cancel, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt h_norm_pos)
  change ENNReal.ofReal (rexp (-(ProbabilityTheory.entropy X μ))) ≤ pdf_nn s_max
  rw [ENNReal.ofReal_le_iff_le_toReal (h_pdf_finite _),
    show (pdf_nn _).toReal = pdf _ from rfl, ← Real.exp_log h_pdf_s_max_pos]
  apply exp_monotone
  rw [neg_le, ← one_mul (-log _), ← h_pdf1, Finset.sum_mul]
  let g_lhs s := pdf s * neg_log_pdf s_max
  let g_rhs s := -pdf s * log (pdf s)
  suffices ∑ s ∈ A, g_lhs s ≤ ∑ s ∈ A, g_rhs s by
    have hA0 : μ.map X (A : Set S)ᶜ = 0 := ae_iff.mp hA
    convert! this
    rw [entropy_def, measureEntropy_eq_sum hA0]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsmul : (((μ.map X) Set.univ)⁻¹ • μ.map X).real {s} = pdf s := by
      have huniv : (μ.map X) Set.univ = norm := by
        rw [Measure.map_apply hX MeasurableSet.univ]
        exact h_norm.symm
      simp [pdf, pdf_nn, μs, μS, Measure.real, huniv]
    simp [g_rhs, hsmul, negMulLog]
  have h_lhs : ∀ s, μs s = 0 → g_lhs s = 0 := by {intros _ h; simp [g_lhs, pdf, pdf_nn, h]}
  have h_rhs : ∀ s, μs s = 0 → g_rhs s = 0 := by {intros _ h; simp [g_rhs, pdf, pdf_nn, h]}
  rw [← Finset.sum_filter_of_ne (fun s _ ↦ (h_lhs s).mt),
    ← Finset.sum_filter_of_ne (fun s _ ↦ (h_rhs s).mt)]
  apply Finset.sum_le_sum
  intros s h_s
  rw [show g_lhs s = _ * _ from rfl, show g_rhs s = _ * _ from rfl, neg_mul_comm]
  exact mul_le_mul_of_nonneg_left (h_min s h_s) ENNReal.toReal_nonneg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prob_ge_exp_neg_entropy' [MeasurableSingletonClass S]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Ω → S) (hX : Measurable X) [FiniteRange X] :
    ∃ s : S, rexp (- (ProbabilityTheory.entropy X μ)) ≤ μ.real (X ⁻¹' {s}) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have : Nonempty S := (Measure.nonempty_of_neZero μ).map X
  obtain ⟨s, hs⟩ := prob_ge_exp_neg_entropy X μ hX
  use s
  rwa [IsProbabilityMeasure.measure_univ, one_mul,
    (show ENNReal.ofNNReal _ = ENNReal.ofReal _ from rfl),
    ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← Measure.real,
    map_measureReal_apply hX (MeasurableSet.singleton s)] at hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma const_of_nonpos_entropy [MeasurableSingletonClass S]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → S} (hX : Measurable X) [FiniteRange X] (hent : (ProbabilityTheory.entropy X μ) ≤ 0) :
    ∃ s : S, μ.real (X ⁻¹' {s}) = 1 := by
    rcases prob_ge_exp_neg_entropy' (μ := μ) X hX with ⟨ s, hs ⟩
    use s
    apply LE.le.antisymm
    · rw [← probReal_univ (μ := μ)]
      exact measureReal_mono (subset_univ _) (by finiteness)
    refine le_trans ?_ hs
    simp [hent]
variable [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [Countable U] [MeasurableSingletonClass U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_prod_comp (hX : Measurable X) (μ : Measure Ω) (f : S → T) :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (f ∘ X))) μ) = (ProbabilityTheory.entropy X μ) :=
  entropy_comp_of_injective μ hX (fun x ↦ (x, f x)) fun _ _ ab ↦ (Prod.ext_iff.1 ab).1
variable [Countable T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_comm (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (Y) (X))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  change (ProbabilityTheory.entropy (Prod.swap ∘ (Proof82Pair (Y) (X))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (Y) (X))) μ)
  exact entropy_comp_of_injective μ (hY.prodMk hX) Prod.swap Prod.swap_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_assoc (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (X) ((Proof82Pair (Y) (Z))))) μ) = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X) (Y))) (Z))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  change (ProbabilityTheory.entropy (MeasurableEquiv.prodAssoc ∘ (Proof82Pair ((Proof82Pair (X) (Y))) (Z))) μ) = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X) (Y))) (Z))) μ)
  exact entropy_comp_of_injective μ ((hX.prodMk hY).prodMk hZ) _ <| Equiv.injective _
end entropy
section condEntropy
variable [MeasurableSpace T]
variable {X : Ω → S} {Y : Ω → T}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def condEntropy (X : Ω → S) (Y : Ω → T) (μ : Measure Ω := by volume_tac) : ℝ :=
  (μ.map Y)[fun y ↦ (ProbabilityTheory.entropy X ((μ)[|Y ← y]))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_def (X : Ω → S) (Y : Ω → T) (μ : Measure Ω) :
    condEntropy X Y μ = (μ.map Y)[fun y ↦ (ProbabilityTheory.entropy X ((μ)[|Y ← y]))] := rfl
section
variable [MeasurableSingletonClass T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_eq_zero (hY : Measurable Y) (μ : Measure Ω) [IsFiniteMeasure μ] (t : T)
    (ht : (μ.map Y).real {t} = 0) : (ProbabilityTheory.entropy X ((μ)[|Y ← t])) = 0 := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  convert entropy_zero_measure X
  apply cond_eq_zero_of_meas_eq_zero
  rw [map_measureReal_apply hY (.singleton t)] at ht
  rw [← measureReal_eq_zero_iff]
  exact ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_eq_kernel_entropy [Nonempty S] [Countable S] [MeasurableSingletonClass S]
    (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) [IsFiniteMeasure μ] [FiniteRange Y] :
    (ProbabilityTheory.condEntropy X Y μ) = (ProbabilityTheory.Kernel.entropy (condDistrib X Y μ) (μ.map Y)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [condEntropy_def, Kernel.entropy]
  apply integral_congr_finiteSupport
  intro t ht
  rw [Measure.map_apply hY (.singleton _)] at ht
  simp only [entropy_def]
  congr
  ext s hs
  rw [condDistrib_apply' hX hY _ _ ht hs, Measure.map_apply hX hs,
      cond_apply (hY (.singleton _))]
variable [Countable T] [Nonempty T] [Nonempty S] [MeasurableSingletonClass S] [Countable S]
  [Countable U] [MeasurableSingletonClass U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_two_eq_kernel_entropy (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (μ : Measure Ω) [IsProbabilityMeasure μ] [FiniteRange Y] [FiniteRange Z] :
    (ProbabilityTheory.condEntropy X ((Proof82Pair (Y) (Z))) μ) =
      (ProbabilityTheory.Kernel.entropy (Kernel.condKernel (condDistrib (fun a ↦ (Y a, X a)) Z μ)) (Measure.map Z μ ⊗ₘ Kernel.fst (condDistrib (fun a ↦ (Y a, X a)) Z μ))) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  rw [Measure.compProd_congr (condDistrib_fst_ae_eq hY hX hZ μ),
      map_compProd_condDistrib hY hZ,
      Kernel.entropy_congr (condKernel_condDistrib_ae_eq hY hX hZ μ),
      ← Kernel.entropy_congr (swap_condDistrib_ae_eq hY hX hZ μ)]
  have : μ.map (fun ω ↦ (Z ω, Y ω)) = (μ.map (fun ω ↦ (Y ω, Z ω))).comap Prod.swap := by
    rw [map_prod_comap_swap hY hZ]
  rw [this, condEntropy_eq_kernel_entropy hX (hY.prodMk hZ), Kernel.entropy_comap_swap]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_zero_measure (X : Ω → S) (Y : Ω → T) : (ProbabilityTheory.condEntropy X Y ((0 : Measure Ω))) = 0 :=
  by simp [condEntropy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_nonneg (X : Ω → S) (Y : Ω → T) (μ : Measure Ω) : 0 ≤ (ProbabilityTheory.condEntropy X Y μ) :=
  integral_nonneg (fun _ ↦ measureEntropy_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_le_log_card [MeasurableSingletonClass S] [Fintype S]
    (X : Ω → S) (Y : Ω → T) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (ProbabilityTheory.condEntropy X Y μ) ≤ log (Fintype.card S) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  refine (integral_mono_of_nonneg ?_ (integrable_const (log (Fintype.card S))) ?_).trans ?_
  · exact ae_of_all _ (fun _ ↦ entropy_nonneg _ _)
  · exact ae_of_all _ (fun _ ↦ entropy_le_log_card _ _)
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_eq_sum [MeasurableSingletonClass T] (X : Ω → S) (Y : Ω → T) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hY : Measurable Y) [FiniteRange Y] :
    (ProbabilityTheory.condEntropy X Y μ) = ∑ y ∈ FiniteRange.toFinset Y, ((μ.map Y).real {y}) * (ProbabilityTheory.entropy X ((μ)[|Y ← y])) := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [condEntropy_def, integral_eq_setIntegral (ae_mem_of_finiteRange hY),
    setIntegral_finset _ .finset]
  simp_rw [smul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_eq_sum_fintype
    [MeasurableSingletonClass T] (X : Ω → S) (Y : Ω → T) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hY : Measurable Y) [Fintype T] :
    (ProbabilityTheory.condEntropy X Y μ) = ∑ y, μ.real (Y ⁻¹' {y}) * (ProbabilityTheory.entropy X ((μ)[|Y ← y])) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rw [condEntropy_def, integral_fintype .of_finite]
  simp_rw [smul_eq_mul, map_measureReal_apply hY (.singleton _)]
variable [MeasurableSingletonClass T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_prod_eq_sum {X : Ω → S} {Y : Ω → T} {Z : Ω → T'} [MeasurableSpace T']
    [MeasurableSingletonClass T']
    (μ : Measure Ω) (hY : Measurable Y) (hZ : Measurable Z)
    [IsFiniteMeasure μ] [Finite T] [Fintype T'] :
    (ProbabilityTheory.condEntropy X ((Proof82Pair (Y) (Z))) μ) = ∑ z, μ.real (Z ⁻¹' {z}) * (ProbabilityTheory.condEntropy X Y (μ[|Z ⁻¹' {z}])) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  cases nonempty_fintype T
  simp_rw [condEntropy_eq_sum_fintype _ _ _ (hY.prodMk hZ), condEntropy_eq_sum_fintype _ _ _ hY,
    Fintype.sum_prod_type_right, Finset.mul_sum, ← mul_assoc]
  congr with y
  congr with x
  have A : (fun a ↦ (Y a, Z a)) ⁻¹' {(x, y)} = Z ⁻¹' {y} ∩ Y ⁻¹' {x} := by
    ext p; simp [and_comm]
  congr 2
  · rw [cond_real_apply (hZ (.singleton y)), A]
    obtain hy | hy := eq_or_ne (μ.real (Z ⁻¹' {y})) 0
    · have : μ.real (Z ⁻¹' {y} ∩ Y ⁻¹' {x}) = 0 :=
        measureReal_mono_null Set.inter_subset_left hy (by finiteness)
      simp [this, hy]
    · rw [mul_inv_cancel_left₀ hy]
  · rw [A, cond_cond_eq_cond_inter (hZ (.singleton y)) (hY (.singleton x))]
variable [MeasurableSingletonClass S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_eq_sum_sum (hX : Measurable X) {Y : Ω → T} (hY : Measurable Y)
    (μ : Measure Ω) [IsProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.condEntropy X Y μ)
      = ∑ y ∈ FiniteRange.toFinset Y, ∑ x ∈ FiniteRange.toFinset X,
        ((μ.map Y).real {y}) * negMulLog (((μ[|Y ← y]).map X).real {x}) := by
  have _inst0 := @FiniteRange.neg.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [condEntropy_eq_sum _ _ _ hY]
  congr with y
  rw [entropy_cond_eq_sum_finiteRange hX, Finset.mul_sum]
omit [MeasurableSingletonClass S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_eq_sum_sum_fintype {Y : Ω → T} (hY : Measurable Y)
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype S] [Fintype T] :
    (ProbabilityTheory.condEntropy X Y μ) = ∑ y, ∑ x, (μ.map Y).real {y} * negMulLog (((μ[|Y ← y]).map X).real {x}) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.neg.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rw [condEntropy_eq_sum_fintype _ _ _ hY]
  congr with y
  rw [entropy_cond_eq_sum, tsum_fintype, Finset.mul_sum, map_measureReal_apply hY (.singleton _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_eq_sum_prod (hX : Measurable X) {Y : Ω → T}
    (hY : Measurable Y)
    (μ : Measure Ω) [IsProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.condEntropy X Y μ) = ∑ p ∈ (FiniteRange.toFinset X) ×ˢ (FiniteRange.toFinset Y),
      (μ.map Y).real {p.2} * negMulLog (((μ[|Y ⁻¹' {p.2}]).map X).real {p.1}) := by
  have _inst0 := @FiniteRange.neg.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [condEntropy_eq_sum_sum hX hY, Finset.sum_product_right]
variable [Countable S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_of_injective
    [MeasurableSingletonClass U] (μ : Measure Ω) [IsFiniteMeasure μ] (hX : Measurable X)
    (hY : Measurable Y) (f : T → S → U) (hf : ∀ t, Injective (f t)) [FiniteRange Y] :
    (ProbabilityTheory.condEntropy ((fun ω ↦ f (Y ω) (X ω))) Y μ) = (ProbabilityTheory.condEntropy X Y μ) := by
  have _inst0 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst1 := @FiniteRange.ofCompRight.{0,0,0}
  rw [condEntropy_eq_sum _ _ _ hY, condEntropy_eq_sum _ _ _ hY]
  have : ∀ y, (ProbabilityTheory.entropy (fun ω ↦ f (Y ω) (X ω)) ((μ)[|Y ← y])) = (ProbabilityTheory.entropy ((f y ∘ X)) ((μ)[|Y ← y])) := by
    intro y
    refine entropy_congr ?_
    have : ∀ᵐ ω ∂μ[|Y ← y], Y ω = y := by
      rw [ae_iff, cond_apply (hY (.singleton _))]
      have : {a | ¬Y a = y} = (Y ⁻¹' {y})ᶜ := by ext; simp
      rw [this, Set.inter_compl_self, measure_empty, mul_zero]
    filter_upwards [this] with ω hω
    rw [hω]
    simp
  simp_rw [this]
  congr with y
  rw [entropy_comp_of_injective _ hX (f y) (hf y)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_comp_of_injective {Y : Ω → U}
    (μ : Measure Ω) (hX : Measurable X) (f : S → T) (hf : Injective f) :
    (ProbabilityTheory.condEntropy (f ∘ X) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  integral_congr_ae (ae_of_all _ (fun _ ↦ entropy_comp_of_injective _ hX f hf))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_comm [Countable T] {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.condEntropy ((Proof82Pair (X) (Y))) Z μ) = (ProbabilityTheory.condEntropy ((Proof82Pair (Y) (X))) Z μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  change (ProbabilityTheory.condEntropy ((Proof82Pair (X) (Y))) Z μ) = (ProbabilityTheory.condEntropy (Prod.swap ∘ (Proof82Pair (X) (Y))) Z μ)
  exact (condEntropy_comp_of_injective μ (hX.prodMk hY) Prod.swap Prod.swap_injective).symm
end condEntropy
section pair
variable [MeasurableSpace T]
variable [Countable S] [MeasurableSingletonClass S]
  [Countable T] [MeasurableSingletonClass T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma chain_rule' (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy X μ) + (ProbabilityTheory.condEntropy Y X μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [entropy_zero_measure, condEntropy_zero_measure]
  have : Nonempty T := Nonempty.map Y (μ.nonempty_of_neZero)
  have _d := @ProbabilityTheory.finiteSupport_of_dirac.{0}
  rw [entropy_eq_kernel_entropy, Kernel.chain_rule]
  · simp_rw [← Kernel.map_const _ (hX.prodMk hY), Kernel.fst_map_prod _ hY, Kernel.map_const _ hX,
      Kernel.map_const _ (hX.prodMk hY)]
    congr 1
    · rw [Kernel.entropy, integral_dirac]
      rfl
    · simp_rw [condEntropy_eq_kernel_entropy hY hX]
      have : Measure.dirac () ⊗ₘ Kernel.const Unit (μ.map X) = μ.map (fun ω ↦ ((), X ω)) := by
        ext s _
        rw [Measure.dirac_unit_compProd_const, Measure.map_map measurable_prodMk_left hX]
        congr
      rw [this, Kernel.entropy_congr (condDistrib_const_unit hX hY μ)]
      have : μ.map (fun ω ↦ ((), X ω)) = (μ.map X).map (Prod.mk ()) := by
        ext s _
        rw [Measure.map_map measurable_prodMk_left hX]
        rfl
      rw [this, Kernel.entropy_prodMkLeft_unit]
  · apply Kernel.FiniteKernelSupport.aefiniteKernelSupport
    exact Kernel.finiteKernelSupport_of_const _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma chain_rule (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy Y μ) + (ProbabilityTheory.condEntropy X Y μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  rw [entropy_comm hX hY, chain_rule' μ hY hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma chain_rule'' (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.condEntropy X Y μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) - (ProbabilityTheory.entropy Y μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  rw [chain_rule μ hX hY, add_sub_cancel_left]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IdentDistrib.condEntropy_eq {Ω' : Type} [MeasurableSpace Ω'] {X : Ω → S} {Y : Ω → T}
    {μ' : Measure Ω'} {X' : Ω' → S} {Y' : Ω' → T} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) (hX' : Measurable X') (hY' : Measurable Y')
    (h : IdentDistrib ((Proof82Pair (X) (Y))) ((Proof82Pair (X') (Y'))) μ μ') [FiniteRange X] [FiniteRange Y] [FiniteRange X']
    [FiniteRange Y'] :
    (ProbabilityTheory.condEntropy X Y μ) = (ProbabilityTheory.condEntropy X' Y' μ') := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have : IdentDistrib Y Y' μ μ' := h.comp measurable_snd
  rw [chain_rule'' _ hX hY, chain_rule'' _ hX' hY', h.entropy_congr, this.entropy_congr]
variable [Countable U] [MeasurableSingletonClass U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_of_injective' (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] (hX : Measurable X) (hY : Measurable Y) (f : T → U)
    (hf : Injective f)
    (hfY : Measurable (f ∘ Y)) [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.condEntropy X (f ∘ Y) μ) = (ProbabilityTheory.condEntropy X Y μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  rw [chain_rule'' μ hX hY, chain_rule'' μ hX hfY, chain_rule' μ hX hY, chain_rule' μ hX hfY]
  congr 1
  · congr 1
    exact condEntropy_comp_of_injective μ hY f hf
  exact entropy_comp_of_injective μ hY f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_comp_self [IsProbabilityMeasure μ] (hX : Measurable X) {f : S → U}
    (hf : Measurable f) [FiniteRange X] : (ProbabilityTheory.condEntropy X (f ∘ X) μ) = (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.entropy (f ∘ X) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  rw [chain_rule'' μ hX (hf.comp hX), entropy_prod_comp hX _ f]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cond_chain_rule' (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (ProbabilityTheory.condEntropy ((Proof82Pair (X) (Y))) Z μ) = (ProbabilityTheory.condEntropy X Z μ) + (ProbabilityTheory.condEntropy Y ((Proof82Pair (X) (Z))) μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [entropy_zero_measure, condEntropy_zero_measure]
  have : Nonempty S := Nonempty.map X (μ.nonempty_of_neZero)
  have : Nonempty T := Nonempty.map Y (μ.nonempty_of_neZero)
  rw [condEntropy_eq_kernel_entropy (hX.prodMk hY) hZ, Kernel.chain_rule]
  · congr 1
    · rw [condEntropy_eq_kernel_entropy hX hZ]
      refine Kernel.entropy_congr ?_
      exact condDistrib_fst_ae_eq hX hY hZ μ
    · rw [condEntropy_two_eq_kernel_entropy hY hX hZ]
  exact Kernel.aefiniteKernelSupport_condDistrib _ _ μ (by measurability) (by measurability)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cond_chain_rule (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) [FiniteRange X] [FiniteRange Y]
    [FiniteRange Z] :
    (ProbabilityTheory.condEntropy ((Proof82Pair (X) (Y))) Z μ) = (ProbabilityTheory.condEntropy Y Z μ) + (ProbabilityTheory.condEntropy X ((Proof82Pair (Y) (Z))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  rw [condEntropy_comm hX hY, cond_chain_rule' _ hY hX hZ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_comp_le (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (f : S → U) [FiniteRange X] :
    (ProbabilityTheory.entropy (f ∘ X) μ) ≤ (ProbabilityTheory.entropy X μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have hfX : Measurable (f ∘ X) := by fun_prop
  have : (ProbabilityTheory.entropy X μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (f ∘ X))) μ) := by
    refine (entropy_comp_of_injective μ hX (fun x ↦ (x, f x)) ?_).symm
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact hxy.1
  rw [this, chain_rule _ hX hfX]
  simp only [le_add_iff_nonneg_right]
  exact condEntropy_nonneg X (f ∘ X) μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_of_comp_eq_of_comp
    (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] (hX : Measurable X) (hY : Measurable Y)
    (f : S → T) (g : T → S) (h1 : Y = f ∘ X) (h2 : X = g ∘ Y) [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.entropy X μ) = (ProbabilityTheory.entropy Y μ) := by
  have _inst0 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst1 := @FiniteRange.ofCompRight.{0,0,0}
  have h3 : (ProbabilityTheory.entropy X μ) ≤ (ProbabilityTheory.entropy Y μ) := by
    rw [h2]; exact entropy_comp_le μ hY _
  have h4 : (ProbabilityTheory.entropy Y μ) ≤ (ProbabilityTheory.entropy X μ) := by
    rw [h1]; exact entropy_comp_le μ hX _
  linarith
end pair
section mutualInfo
variable [MeasurableSpace T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def mutualInfo (X : Ω → S) (Y : Ω → T) (μ : Measure Ω := by volume_tac) : ℝ :=
  (ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_def (X : Ω → S) (Y : Ω → T) (μ : Measure Ω) :
  (ProbabilityTheory.mutualInfo X Y μ) = (ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_add_entropy_sub_mutualInfo (X : Ω → S) (Y : Ω → T) (μ : Measure Ω) :
    (ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) := sub_sub_self _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IdentDistrib.mutualInfo_eq {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {X' : Ω' → S} {Y' : Ω' → T} (hXY : IdentDistrib ((Proof82Pair (X) (Y))) ((Proof82Pair (X') (Y'))) μ μ') :
      (ProbabilityTheory.mutualInfo X Y μ) = (ProbabilityTheory.mutualInfo X' Y' μ') := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have hX : IdentDistrib X X' μ μ' := hXY.comp measurable_fst
  have hY : IdentDistrib Y Y' μ μ' := hXY.comp measurable_snd
  simp_rw [mutualInfo_def,hX.entropy_congr,hY.entropy_congr,hXY.entropy_congr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def condMutualInfo (X : Ω → S) (Y : Ω → T) (Z : Ω → U) (μ : Measure Ω := by volume_tac) :
    ℝ := (μ.map Z)[fun z ↦ (ProbabilityTheory.entropy X ((μ)[|Z ← z])) + (ProbabilityTheory.entropy Y ((μ)[|Z ← z])) - (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) ((μ)[|Z ← z]))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_def (X : Ω → S) (Y : Ω → T) (Z : Ω → U) (μ : Measure Ω) :
    condMutualInfo X Y Z μ = (μ.map Z)[fun z ↦
      (ProbabilityTheory.entropy X ((μ)[|Z ← z])) + (ProbabilityTheory.entropy Y ((μ)[|Z ← z])) - (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) ((μ)[|Z ← z]))] := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_eq_integral_mutualInfo :
    (ProbabilityTheory.condMutualInfo X Y Z μ) = (μ.map Z)[fun z ↦ (ProbabilityTheory.mutualInfo X Y (μ[| Z ⁻¹' {z}]))] := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_zero_measure : (ProbabilityTheory.condMutualInfo X Y Z 0) = 0 := by
  simp [condMutualInfo]
section
variable [MeasurableSingletonClass S] [MeasurableSingletonClass T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_nonneg (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω)
    [FiniteRange X] [FiniteRange Y] :
    0 ≤ (ProbabilityTheory.mutualInfo X Y μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  simp_rw [mutualInfo_def, entropy_def]
  have h_fst : μ.map X = (μ.map ((Proof82Pair (X) (Y)))).map Prod.fst := by
    rw [Measure.map_map measurable_fst (hX.prodMk hY)]
    congr
  have h_snd : μ.map Y = (μ.map ((Proof82Pair (X) (Y)))).map Prod.snd := by
    rw [Measure.map_map measurable_snd (hX.prodMk hY)]
    congr
  rw [h_fst, h_snd]
  exact measureMutualInfo_nonneg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_pair_le_add (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) [FiniteRange X]
    [FiniteRange Y] : (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) ≤ (ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ) :=
  sub_nonneg.1 <| mutualInfo_nonneg hX hY _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_eq_zero (hX : Measurable X) (hY : Measurable Y) {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.mutualInfo X Y μ) = 0 ↔ IndepFun X Y μ := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  simp_rw [mutualInfo_def, entropy_def]
  have h_fst : μ.map X = (μ.map ((Proof82Pair (X) (Y)))).map Prod.fst := by
    rw [Measure.map_map measurable_fst (hX.prodMk hY)]
    congr
  have h_snd : μ.map Y = (μ.map ((Proof82Pair (X) (Y)))).map Prod.snd := by
    rw [Measure.map_map measurable_snd (hX.prodMk hY)]
    congr
  rw [h_fst, h_snd, ← measureMutualInfo.eq_def, measureMutualInfo_eq_zero_iff]
  simp [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.ext_iff_measureReal_singleton_finiteSupport,
    Measure.map_map measurable_fst (hX.prodMk hY),
    Measure.map_map measurable_snd (hX.prodMk hY), ← measureReal_prod_prod, Function.comp_def]
protected alias ⟨_, IndepFun.mutualInfo_eq_zero⟩ := mutualInfo_eq_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_const (hX : Measurable X) (c : T)
    {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] [FiniteRange X] :
    (ProbabilityTheory.mutualInfo X (fun _ ↦ c) μ) = 0 := by
  have _frConst := @FiniteRange.ofConst
  exact (indepFun_const c).mutualInfo_eq_zero hX measurable_const
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_pair_eq_add (hX : Measurable X) (hY : Measurable Y) {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ) ↔ IndepFun X Y μ := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  rw [eq_comm, ← sub_eq_zero, ← mutualInfo_eq_zero hX hY]; rfl
protected alias ⟨_, IndepFun.entropy_pair_eq_add⟩ := entropy_pair_eq_add
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma iIndepFun.entropy_eq_add {Ω S : Type} [hΩ: MeasureSpace Ω] [IsProbabilityMeasure hΩ.volume]
    {m : ℕ} [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
    {X : Fin m → Ω → S} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X) :
    (ProbabilityTheory.entropy ((fun ω i ↦ X i ω)) (MeasureTheory.volume)) = ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  cases nonempty_fintype S
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    convert entropy_const Fin.elim0 <;> infer_instance
  | succ m hm =>
  calc
    _ = (ProbabilityTheory.entropy ((Proof82Pair ((fun (ω : Ω) (i:Fin m) ↦ X i.castSucc ω)) (X (.last _)))) (MeasureTheory.volume)) := by
      let f : (Fin (m + 1) → S) → (Fin m → S) × S := fun x ↦ (fun i ↦ x i.castSucc, x (.last m))
      convert! (entropy_comp_of_injective _ _ f _).symm
      · fun_prop
      intro x y hxy
      simp only [Prod.mk.injEq, f] at hxy
      ext i; rcases Fin.eq_castSucc_or_eq_last i with h | rfl
      · obtain ⟨j, rfl⟩ := h; replace hxy := hxy.1; exact congr($hxy j)
      tauto
    _ = (ProbabilityTheory.entropy (fun (ω : Ω) (i:Fin m) ↦ X i.castSucc ω) (MeasureTheory.volume)) + (ProbabilityTheory.entropy (X (.last m)) (MeasureTheory.volume)) := by
      apply (entropy_pair_eq_add _ _).mpr _ <;> try fun_prop
      let T : Finset (Fin (m + 1)) := {.last m}ᶜ
      let T' : Finset (Fin (m + 1)) := {.last m}
      let φ : (T → S) → (Fin m → S) := fun f j ↦ f ⟨ j.castSucc, by simp [T] ⟩
      let φ' : (T' → S) → S := fun f ↦ f ⟨ .last m, by simp [T'] ⟩
      exact finsets_comp' (by simp [T', T]) h_indep hX (show Measurable φ by fun_prop)
        (show Measurable φ' by fun_prop)
    _ = ∑ i:Fin m, (ProbabilityTheory.entropy (X i.castSucc) (MeasureTheory.volume)) + (ProbabilityTheory.entropy (X (.last m)) (MeasureTheory.volume)) := by
      congr; apply hm _ _
      · intro i; fun_prop
      let T : Fin m → Finset (Fin (m + 1)) := fun i ↦ {i.castSucc}
      let φ : (i:Fin m) → ((_: T i) → S) → S := fun i x ↦ x ⟨ i.castSucc, by simp [T] ⟩
      convert iIndepFun.finsets_comp T _ h_indep hX φ (by fun_prop)
      rw [Finset.pairwiseDisjoint_iff]; rintro ⟨ _, _ ⟩ _ ⟨ _, _ ⟩ _ ⟨ ⟨ _, _ ⟩, hij ⟩
      simp [T] at hij ⊢
      grind
    _ = _ := by rw [Fin.sum_univ_castSucc]
variable [Countable S] [Countable T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_comm (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.mutualInfo X Y μ) = (ProbabilityTheory.mutualInfo Y X μ) := by simp_rw [mutualInfo, add_comm, entropy_comm hX hY]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_eq_entropy_sub_condEntropy
    (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.mutualInfo X Y μ) = (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.condEntropy X Y μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [mutualInfo_def, chain_rule μ hX hY]
  abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_eq_entropy_sub_condEntropy' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.mutualInfo X Y μ) = (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.condEntropy Y X μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [mutualInfo_comm hX hY, mutualInfo_eq_entropy_sub_condEntropy hY hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_mutualInfo_eq_condEntropy (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.mutualInfo X Y μ) = (ProbabilityTheory.condEntropy X Y μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [mutualInfo_eq_entropy_sub_condEntropy hX hY, sub_sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_mutualInfo_eq_condEntropy' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) = (ProbabilityTheory.condEntropy Y X μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [mutualInfo_eq_entropy_sub_condEntropy' hX hY, sub_sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IndepFun.condEntropy_eq_entropy {μ : Measure Ω} (h : IndepFun X Y μ)
    (hX : Measurable X) (hY : Measurable Y) [IsZeroOrProbabilityMeasure μ]
    [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.condEntropy X Y μ) = (ProbabilityTheory.entropy X μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have := h.mutualInfo_eq_zero hX hY
  rw [mutualInfo_eq_entropy_sub_condEntropy hX hY] at this
  linarith
variable [Countable U] [MeasurableSingletonClass U] [Nonempty S] [Nonempty T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_eq_kernel_mutualInfo
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] [FiniteRange Z] :
    (ProbabilityTheory.condMutualInfo X Y Z μ) = (ProbabilityTheory.Kernel.mutualInfo (condDistrib ((Proof82Pair (X) (Y))) Z μ) (μ.map Z)) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  rcases finiteSupport_of_finiteRange (μ := μ) (X := Z) with ⟨A, hA⟩
  simp_rw [condMutualInfo_def, entropy_def, Kernel.mutualInfo, Kernel.entropy,
    integral_eq_setIntegral hA, setIntegral_finset _ .finset, smul_eq_mul, mul_sub,
    mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr with x
  · have h := condDistrib_fst_ae_eq hX hY hZ μ
    rw [Filter.EventuallyEq, ae_iff_of_countable] at h
    specialize h x
    by_cases hx : (μ.map Z) {x} = 0
    · simp [hx, Measure.real]
    rw [h hx, condDistrib_apply hX hZ]
    rwa [Measure.map_apply hZ (.singleton _)] at hx
  · have h := condDistrib_snd_ae_eq hX hY hZ μ
    rw [Filter.EventuallyEq, ae_iff_of_countable] at h
    specialize h x
    by_cases hx : (μ.map Z) {x} = 0
    · simp [hx, Measure.real]
    rw [h hx, condDistrib_apply hY hZ]
    rwa [Measure.map_apply hZ (.singleton _)] at hx
  · by_cases hx : (μ.map Z) {x} = 0
    · simp [hx, Measure.real]
    rw [condDistrib_apply (hX.prodMk hY) hZ]
    rwa [Measure.map_apply hZ (.singleton _)] at hx
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_eq_sum [MeasurableSingletonClass U] [IsFiniteMeasure μ]
    (hZ : Measurable Z) [FiniteRange Z] :
    (ProbabilityTheory.condMutualInfo X Y Z μ) = ∑ z ∈ FiniteRange.toFinset Z,
      μ.real (Z ⁻¹' {z}) * (ProbabilityTheory.mutualInfo X Y (μ[|Z ← z])) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  rw [condMutualInfo_eq_integral_mutualInfo,
    integral_eq_setIntegral (ae_mem_of_finiteRange hZ),
    setIntegral_finset _ .finset]
  congr 1 with z
  rw [map_measureReal_apply hZ (MeasurableSet.singleton z)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_eq_sum' [MeasurableSingletonClass U] [IsFiniteMeasure μ]
    (hZ : Measurable Z) [Fintype U] :
    (ProbabilityTheory.condMutualInfo X Y Z μ) = ∑ z, μ.real (Z ⁻¹' {z}) * (ProbabilityTheory.mutualInfo X Y ((μ[|Z ← z]))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rw [condMutualInfo_eq_sum hZ]
  apply Finset.sum_subset
  · simp
  intro z _ hz
  have : Z ⁻¹' {z} = ∅ := by
    ext ω
    simp [FiniteRange.mem_iff] at hz
    simp [hz]
  simp [this]
section
variable [MeasurableSingletonClass S] [MeasurableSingletonClass T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_nonneg (hX : Measurable X) (hY : Measurable Y) {Z : Ω → U} {μ : Measure Ω}
    [FiniteRange X] [FiniteRange Y] :
    0 ≤ (ProbabilityTheory.condMutualInfo X Y Z μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  refine integral_nonneg (fun z ↦ ?_)
  exact mutualInfo_nonneg hX hY _
variable [Countable S] [Countable T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_comm
    (hX : Measurable X) (hY : Measurable Y) (Z : Ω → U) (μ : Measure Ω) :
    (ProbabilityTheory.condMutualInfo X Y Z μ) = (ProbabilityTheory.condMutualInfo Y X Z μ) := by
  simp_rw [condMutualInfo_def, add_comm, entropy_comm hX hY]
variable [MeasurableSingletonClass U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_eq [Countable U]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] [FiniteRange Z] :
    (ProbabilityTheory.condMutualInfo X Y Z μ) = (ProbabilityTheory.condEntropy X Z μ) + (ProbabilityTheory.condEntropy Y Z μ) - (ProbabilityTheory.condEntropy ((Proof82Pair (X) (Y))) Z μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [condMutualInfo_zero_measure, condEntropy_zero_measure]
  have : Nonempty S := Nonempty.map X (μ.nonempty_of_neZero)
  have : Nonempty T := Nonempty.map Y (μ.nonempty_of_neZero)
  rw [condMutualInfo_eq_kernel_mutualInfo hX hY hZ, Kernel.mutualInfo,
    Kernel.entropy_congr (condDistrib_fst_ae_eq hX hY hZ _),
    Kernel.entropy_congr (condDistrib_snd_ae_eq hX hY hZ _),
    condEntropy_eq_kernel_entropy hX hZ, condEntropy_eq_kernel_entropy hY hZ,
    condEntropy_eq_kernel_entropy (hX.prodMk hY) hZ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_eq' [Countable U]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (ProbabilityTheory.condMutualInfo X Y Z μ) = (ProbabilityTheory.condEntropy X Z μ) - (ProbabilityTheory.condEntropy X ((Proof82Pair (Y) (Z))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  rw [condMutualInfo_eq hX hY hZ, cond_chain_rule _ hX hY hZ]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_of_inj_map [Countable U] [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    (f : U → S → V) (hf : ∀ t, Function.Injective (f t)) [FiniteRange Z] :
    (ProbabilityTheory.condMutualInfo (fun ω ↦ f (Z ω) (X ω)) Y Z μ) =
    (ProbabilityTheory.condMutualInfo X Y Z μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  have hM : Measurable (Function.uncurry f ∘ (Proof82Pair (Z) (X))) := by fun_prop
  have hM : Measurable fun ω ↦ f (Z ω) (X ω) := hM
  rw [condMutualInfo_eq hM hY hZ, condMutualInfo_eq hX hY hZ]
  let g : U → (S × T) → (V × T) := fun z (x, y) ↦ (f z x, y)
  have hg : ∀ t, Function.Injective (g t) :=
    fun _ _ _ h ↦ Prod.ext_iff.2 ⟨hf _ (Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩
  rw [← condEntropy_of_injective μ (hX.prodMk hY) hZ g hg, ← condEntropy_of_injective μ hX hZ _ hf]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_of_inj [Countable U]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] [FiniteRange Z]
    {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    {f : U → V} (hf : Function.Injective f) :
    (ProbabilityTheory.condMutualInfo X Y (f ∘ Z) μ) = (ProbabilityTheory.condMutualInfo X Y Z μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  have hfZ : Measurable (f ∘ Z) := by fun_prop
  rw [condMutualInfo_eq hX hY hZ, condMutualInfo_eq hX hY hfZ,
    condEntropy_of_injective' _ hX hZ _ hf hfZ, condEntropy_of_injective' _ hY hZ _ hf hfZ,
    condEntropy_of_injective' _ (hX.prodMk hY) hZ _ hf hfZ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_of_inj' {S T U S' T' U' Ω : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    [MeasurableSpace S'] [MeasurableSingletonClass S'] [Countable S']
    [MeasurableSpace T'] [MeasurableSingletonClass T'] [Countable T']
    [MeasurableSpace U'] [MeasurableSingletonClass U'] [Countable U']
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] [FiniteRange Z]
    {f : S → S'} (hf : Function.Injective f)
    {g : T → T'} (hg : Function.Injective g)
    {h : U → U'} (hh : Function.Injective h)
    : (ProbabilityTheory.condMutualInfo (f ∘ X) (g ∘ Y) (h ∘ Z) μ) = (ProbabilityTheory.condMutualInfo X Y Z μ) := by
  have _comp := @FiniteRange.ofCompLeft.{0,0,0}
  calc
    _ = (ProbabilityTheory.condMutualInfo (f ∘ X) (g ∘ Y) Z μ) := by rw [condMutualInfo_of_inj _ _ _ _ hh] <;> try fun_prop
    _ = (ProbabilityTheory.condMutualInfo X (g ∘ Y) Z μ) := condMutualInfo_of_inj_map hX (by fun_prop) hZ (fun _ ↦ f) fun _ ↦ hf
    _ = (ProbabilityTheory.condMutualInfo (g ∘ Y) X Z μ) := by apply condMutualInfo_comm <;> fun_prop
    _ = (ProbabilityTheory.condMutualInfo Y X Z μ) := condMutualInfo_of_inj_map hY (by fun_prop) hZ (fun _ ↦ g) (fun _ ↦ hg)
    _ = _ := by apply condMutualInfo_comm <;> fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_prod_eq_of_indepFun [Finite T] [Finite U] [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) [FiniteRange X]
    (h : IndepFun ((Proof82Pair (X) (Y))) Z μ) :
    (ProbabilityTheory.condEntropy X ((Proof82Pair (Y) (Z))) μ) = (ProbabilityTheory.condEntropy X Y μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  cases nonempty_fintype U
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [entropy_zero_measure, condEntropy_zero_measure]
  rw [condEntropy_prod_eq_sum _ hY hZ]
  have : (ProbabilityTheory.condEntropy X Y μ) = ∑ z, (μ.real (Z ⁻¹' {z})) * (ProbabilityTheory.condEntropy X Y μ) := by
    rw [← Finset.sum_mul, sum_measureReal_preimage_singleton _ fun z _ ↦ hZ <| .singleton z]; simp
  rw [this]
  congr with w
  rcases eq_or_ne (μ (Z ⁻¹' {w})) 0 with hw|hw
  · simp [hw, Measure.real]
  congr 1
  have : IsProbabilityMeasure (μ[|Z ⁻¹' {w}]) := cond_isProbabilityMeasure hw
  apply IdentDistrib.condEntropy_eq hX hY hX hY
  exact (h.identDistrib_cond (MeasurableSet.singleton w) (hX.prodMk hY) hZ hw).symm
end
section IsProbabilityMeasure
variable [MeasurableSingletonClass S] [MeasurableSingletonClass T]
variable [Countable U] [MeasurableSingletonClass U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutualInfo_eq_zero (hX : Measurable X) (hY : Measurable Y)
    [IsZeroOrProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (ProbabilityTheory.condMutualInfo X Y Z μ) = 0 ↔ PFRCondIndepFun X Y Z μ := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [pfrCondIndepFun_iff, condMutualInfo_eq_integral_mutualInfo, integral_eq_zero_iff_of_nonneg]
  · have : (fun x ↦ (ProbabilityTheory.mutualInfo X Y (μ[| Z ⁻¹' {x}]))) =ᵐ[μ.map Z] 0 ↔
      ∀ᵐ z ∂(μ.map Z), (ProbabilityTheory.mutualInfo X Y (μ[| Z ⁻¹' {z}])) = 0 := by rfl
    rw [this]
    apply Filter.eventually_congr
    rw [ae_iff_of_countable]
    intro z _hz
    exact mutualInfo_eq_zero hX hY
  · intro z
    by_cases hz : μ (Z ⁻¹' {z}) = 0
    · simp [cond_eq_zero_of_meas_eq_zero hz, mutualInfo_def, entropy_zero_measure]
    · exact mutualInfo_nonneg hX hY _
  · exact integrable_of_finiteSupport _
variable (μ)
variable [Countable S] [Countable T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_of_cond_indep (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
     (h : PFRCondIndepFun X Y Z μ) [IsZeroOrProbabilityMeasure μ]
     [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
     (ProbabilityTheory.entropy ((Proof82Pair (X) ((Proof82Pair (Y) (Z))))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Z))) μ) + (ProbabilityTheory.entropy ((Proof82Pair (Y) (Z))) μ) - (ProbabilityTheory.entropy Z μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst2 := @pfr_prob0_prod.{0,0}
  have hI : (ProbabilityTheory.condMutualInfo X Y Z μ) = 0 := (condMutualInfo_eq_zero hX hY).mpr h
  rw [condMutualInfo_eq hX hY hZ] at hI
  rw [entropy_assoc hX hY hZ, chain_rule _ (hX.prodMk hY) hZ, chain_rule _ hX hZ,
    chain_rule _ hY hZ]
  linarith [hI]
variable [IsZeroOrProbabilityMeasure μ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_condEntropy (hX : Measurable X) (hY : Measurable Y) [FiniteRange X]
    [FiniteRange Y] : (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.condEntropy X Y μ) = (ProbabilityTheory.mutualInfo X Y μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [mutualInfo_def, chain_rule _ hX hY, add_comm, add_sub_add_left_eq_sub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_le_entropy (hX : Measurable X) (hY : Measurable Y) [FiniteRange X]
    [FiniteRange Y] : (ProbabilityTheory.condEntropy X Y μ) ≤ (ProbabilityTheory.entropy X μ) :=
  sub_nonneg.1 <| by rw [entropy_sub_condEntropy _ hX hY]; exact mutualInfo_nonneg hX hY _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_submodular (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (ProbabilityTheory.condEntropy X ((Proof82Pair (Y) (Z))) μ) ≤ (ProbabilityTheory.condEntropy X Z μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [entropy_zero_measure, condEntropy_zero_measure]
  have : Nonempty S := Nonempty.map X (μ.nonempty_of_neZero)
  have : Nonempty T := Nonempty.map Y (μ.nonempty_of_neZero)
  rw [condEntropy_eq_kernel_entropy hX hZ, condEntropy_two_eq_kernel_entropy hX hY hZ]
  refine (Kernel.entropy_condKernel_le_entropy_snd ?_).trans_eq ?_
  · apply Kernel.aefiniteKernelSupport_condDistrib
    all_goals fun_prop
  exact Kernel.entropy_congr (condDistrib_snd_ae_eq hY hX hZ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_comp_ge
    [FiniteRange X] [FiniteRange Y] (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) (f : S → U) : (ProbabilityTheory.condEntropy Y (f ∘ X) μ) ≥ (ProbabilityTheory.condEntropy Y X μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.sub.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  have h_joint : (ProbabilityTheory.entropy ((Proof82Pair (Y) ((Proof82Pair (X) (f ∘ X))))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (Y) (X))) μ) := by
    let g : T × S → T × S × U := fun (y, x) ↦ (y, (x, f x))
    change (ProbabilityTheory.entropy (g ∘ (Proof82Pair (Y) (X))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (Y) (X))) μ)
    refine entropy_comp_of_injective μ (by exact Measurable.prod hY hX) g (fun _ _ h => ?_)
    repeat rewrite [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have hZ : Measurable (f ∘ X) := by fun_prop
  rewrite [chain_rule'' μ hY hX, ← entropy_prod_comp hX μ f, ← h_joint,
    ← chain_rule'' μ hY (Measurable.prod (by exact hX) (by exact hZ))]
  exact entropy_submodular μ hY hX hZ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_triple_add_entropy_le (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (ProbabilityTheory.entropy ((Proof82Pair (X) ((Proof82Pair (Y) (Z))))) μ) + (ProbabilityTheory.entropy Z μ) ≤ (ProbabilityTheory.entropy ((Proof82Pair (X) (Z))) μ) + (ProbabilityTheory.entropy ((Proof82Pair (Y) (Z))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst3 := @pfr_prob0_prod.{0,0}
  rw [chain_rule _ hX (hY.prodMk hZ), chain_rule _ hX hZ, chain_rule _ hY hZ]
  ring_nf
  exact add_le_add le_rfl (entropy_submodular _ hX hY hZ)
end IsProbabilityMeasure
end mutualInfo
end ProbabilityTheory
section dataProcessing
open Function MeasureTheory Measure Real
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace ProbabilityTheory
variable {Ω : Type} {S : Type} {T : Type} {U : Type} {V : Type} {W : Type}
  [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSpace V] [MeasurableSpace W]
  [Countable S] [Countable T] [Countable V] [Countable W]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T] [MeasurableSingletonClass U]
  [MeasurableSingletonClass V] [MeasurableSingletonClass W]
  {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
  {μ : Measure Ω}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutual_comp_le [Countable U] (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X)
    (hY : Measurable Y) (f : S → U) [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.mutualInfo (f ∘ X) Y μ) ≤ (ProbabilityTheory.mutualInfo X Y μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.sub.{0,0}
  have h_meas : Measurable (f ∘ X) := by fun_prop
  rw [mutualInfo_comm h_meas hY, mutualInfo_comm hX hY,
    mutualInfo_eq_entropy_sub_condEntropy hY h_meas, mutualInfo_eq_entropy_sub_condEntropy hY hX]
  gcongr
  exact condEntropy_comp_ge μ hX hY f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutual_comp_comp_le [Countable U] (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X)
    (hY : Measurable Y) (f : S → U) (g : T → V) (hg : Measurable g)
    [FiniteRange X] [FiniteRange Y] :
    (ProbabilityTheory.mutualInfo (f ∘ X) (g ∘ Y) μ) ≤ (ProbabilityTheory.mutualInfo X Y μ) := by
  have _comp := @FiniteRange.ofCompLeft.{0,0,0}
  calc
    _ ≤ (ProbabilityTheory.mutualInfo X (g ∘ Y) μ) := mutual_comp_le μ hX (Measurable.comp hg hY) f
    _ = (ProbabilityTheory.mutualInfo (g ∘ Y) X μ) := mutualInfo_comm hX (Measurable.comp hg hY) μ
    _ ≤ (ProbabilityTheory.mutualInfo Y X μ) := mutual_comp_le μ hY hX g
    _ = (ProbabilityTheory.mutualInfo X Y μ) := mutualInfo_comm hY hX μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMutual_comp_comp_le (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z) (f : S → V) (g : T → W) (hg : Measurable g)
    [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (ProbabilityTheory.condMutualInfo (f ∘ X) (g ∘ Y) Z μ) ≤ (ProbabilityTheory.condMutualInfo X Y Z μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  rw [condMutualInfo_eq_sum hZ, condMutualInfo_eq_sum hZ]
  apply Finset.sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := (Z ⁻¹' {i}))) with h | h
  · simp [← h]
  · gcongr
    have : IsProbabilityMeasure (μ[|Z ← i]) := by
      apply cond_isProbabilityMeasure_of_finite
      · exact (ENNReal.toReal_ne_zero.mp (ne_of_gt h)).left
      · exact (ENNReal.toReal_ne_zero.mp (ne_of_gt h)).right
    apply mutual_comp_comp_le _ hX hY f g hg
end ProbabilityTheory
end dataProcessing
end MartonFile27
section MartonFile28
open MeasureTheory ProbabilityTheory
variable {Ω Ω' Ω'' Ω''' G T : Type}
  [MeasurableSpace T]
  [MeasurableSpace G] [MeasurableSingletonClass G] [AddGroup G] [Countable G]
  {κ : Kernel T G} {μ : Measure T}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_neg (μ : Measure G) : (ProbabilityTheory.measureEntropy (μ.map (-·))) = (ProbabilityTheory.measureEntropy μ) :=
  measureEntropy_map_of_injective μ _ measurable_neg neg_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_sub_comm (μ : Measure (G × G)) :
    (ProbabilityTheory.measureEntropy (μ.map fun p ↦ p.1 - p.2)) = (ProbabilityTheory.measureEntropy (μ.map fun p ↦ p.2 - p.1)) := by
  have _inst0 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [← measureEntropy_neg, Measure.map_map measurable_neg measurable_sub]
  congr with x
  simp
namespace ProbabilityTheory.Kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_neg (κ : Kernel T G) (μ : Measure T) : (ProbabilityTheory.Kernel.entropy (map κ (-·)) μ) = (ProbabilityTheory.Kernel.entropy κ μ) :=
  entropy_map_of_injective κ μ neg_injective measurable_neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_comm (κ : Kernel T (G × G)) (μ : Measure T) :
    (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 - p.2)) μ)
      = (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 - p.1)) μ) := by
  have _inst0 := @FiniteRange.sub.{0,0}
  have _inst1 := @FiniteRange.neg.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [← entropy_neg, Kernel.map_map _ (by fun_prop) (by fun_prop)]
  congr with x
  simp
variable [Countable T] [MeasurableSingletonClass T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_snd_sub_mutualInfo_le_entropy_map_add
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 + p.2)) μ) :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ add_right_injective hκ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_snd_sub_mutualInfo_le_entropy_map_add'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 + p.1)) μ) :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ add_left_injective hκ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_fst_sub_mutualInfo_le_entropy_map_add
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 + p.2)) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  have h := entropy_snd_sub_mutualInfo_le_entropy_map_add' (swapRight κ) μ hκ.swapRight
  simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
  refine h.trans_eq ?_
  have : (fun p : G × G ↦ p.2 + p.1) ∘ Prod.swap = (fun p ↦ p.1 + p.2) := rfl
  simp_rw [this]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_fst_sub_mutualInfo_le_entropy_map_add'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 + p.1)) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  have h := entropy_snd_sub_mutualInfo_le_entropy_map_add (swapRight κ) μ hκ.swapRight
  simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
  refine h.trans_eq ?_
  have : (fun p : G × G ↦ p.1 + p.2) ∘ Prod.swap = (fun p ↦ p.2 + p.1) := rfl
  simp_rw [this]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_snd_sub_mutualInfo_le_entropy_map_sub
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 - p.2)) μ) :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ (fun _ ↦ sub_right_injective) hκ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_fst_sub_mutualInfo_le_entropy_map_sub
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 - p.2)) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.sub.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst6 := @pfr_prob0_prod.{0,0}
  have h := entropy_snd_sub_mutualInfo_le_entropy_map_sub (swapRight κ) μ hκ.swapRight
  simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
  refine h.trans_eq ?_
  have : (fun p : G × G ↦ p.1 - p.2) ∘ Prod.swap = (fun p ↦ p.2 - p.1) := rfl
  simp_rw [this]
  rw [← entropy_sub_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_sub_mutualInfo_le_entropy_add
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max ((ProbabilityTheory.Kernel.entropy (fst κ) μ)) ((ProbabilityTheory.Kernel.entropy (snd κ) μ)) - (ProbabilityTheory.Kernel.mutualInfo κ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 + p.2)) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.add.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_add _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_add _ _ hκ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_sub_mutualInfo_le_entropy_add'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max ((ProbabilityTheory.Kernel.entropy (fst κ) μ)) ((ProbabilityTheory.Kernel.entropy (snd κ) μ)) - (ProbabilityTheory.Kernel.mutualInfo κ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.2 + p.1)) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.add.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_add' _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_add' _ _ hκ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_sub_mutualInfo_le_entropy_sub
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max ((ProbabilityTheory.Kernel.entropy (fst κ) μ)) ((ProbabilityTheory.Kernel.entropy (snd κ) μ)) - (ProbabilityTheory.Kernel.mutualInfo κ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (map κ (fun p ↦ p.1 - p.2)) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_sub _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_sub _ _ hκ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_le_entropy_add_sum
    (κ : Kernel T G) [IsMarkovKernel κ] (η : Kernel T G) [IsMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 + p.2)) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.add.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  calc max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ))
    = max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) - (ProbabilityTheory.Kernel.mutualInfo (κ ×ₖ η) μ) := by
        rw [mutualInfo_prod _ hκ hη, sub_zero]
  _ ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 + p.2)) μ) := by
        convert max_entropy_sub_mutualInfo_le_entropy_add (κ ×ₖ η) μ (hκ.prod hη)
        · simp
        · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_le_entropy_sub_prod
    (κ : Kernel T G) [IsMarkovKernel κ] (η : Kernel T G) [IsMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 - p.2)) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  calc max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ))
    = max ((ProbabilityTheory.Kernel.entropy κ μ)) ((ProbabilityTheory.Kernel.entropy η μ)) - (ProbabilityTheory.Kernel.mutualInfo (κ ×ₖ η) μ) := by
        rw [mutualInfo_prod _ hκ hη, sub_zero]
  _ ≤ (ProbabilityTheory.Kernel.entropy (map (κ ×ₖ η) (fun p ↦ p.1 - p.2)) μ) := by
        convert max_entropy_sub_mutualInfo_le_entropy_sub (κ ×ₖ η) μ (hκ.prod hη)
        · simp
        · simp
end ProbabilityTheory.Kernel
end MartonFile28
section MartonFile29
open Function MeasureTheory Measure Real
open scoped ENNReal NNReal Topology ProbabilityTheory
variable {Ω : Type} {G : Type} {T : Type} {U : Type} [mΩ : MeasurableSpace Ω]
  [Countable G] [Countable T] [Countable U]
  [hG : MeasurableSpace G] [MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSingletonClass G] [MeasurableSingletonClass T] [MeasurableSingletonClass U]
  [AddGroup G] {X Y : Ω → G} {μ : Measure Ω}
namespace ProbabilityTheory
section entropy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_add_const (hX : Measurable X) (c : G) :
    (ProbabilityTheory.entropy (X + fun _ ↦ c) μ) = (ProbabilityTheory.entropy X μ) := by
  have _inst0 := @FiniteRange.add.{0,0}
  apply entropy_comp_of_injective μ hX _ <| add_left_injective c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_add_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (X + Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.add.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.addLeft ∘ (Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ <| Equiv.injective _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_add_right' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (Y + X))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.add.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.addRight ∘ (Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ <| Equiv.injective _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_add_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (Y + X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) :=
  (entropy_comm (hY.add hX) hY _).trans <| (entropy_add_right hY hX _).trans <| entropy_comm hY hX _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_add_left' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (X + Y) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) :=
  (entropy_comm (hX.add hY) hY _).trans <| (entropy_add_right' hY hX _).trans <|
    entropy_comm hY hX _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_neg_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (-Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.neg.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodCongr (Equiv.neg _) ∘ (Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_neg_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (-X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.neg.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  change (ProbabilityTheory.entropy ((Equiv.neg _).prodCongr (Equiv.refl _) ∘ (Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (X - Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.sub.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.subLeft ∘ (Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_right' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (X) (Y - X))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.sub.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  change (ProbabilityTheory.entropy ((Equiv.refl _).prodShear Equiv.subRight ∘ (Proof82Pair (X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ)
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (Y - X) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) :=
  (entropy_comm (hY.sub hX) hY _).trans <| (entropy_sub_right hY hX _).trans <| entropy_comm hY hX _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_left' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    (ProbabilityTheory.entropy ((Proof82Pair (X - Y) (Y))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) :=
  (entropy_comm (hX.sub hY) hY _).trans <| (entropy_sub_right' hY hX _).trans <|
    entropy_comm hY hX _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_neg (hX : Measurable X) : (ProbabilityTheory.entropy (-X) μ) = (ProbabilityTheory.entropy X μ) :=
  entropy_comp_of_injective μ hX (-·) neg_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_comm {Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy (X - Y) μ) = (ProbabilityTheory.entropy (Y - X) μ) := by rw [← neg_sub]; exact entropy_neg (hY.sub hX)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_condEntropy_sub_condMutualInfo_le_condEntropy_sub [FiniteRange X] [FiniteRange Y]
    {Z : Ω → T} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [IsProbabilityMeasure μ] [FiniteRange Z] :
    (max (ProbabilityTheory.condEntropy X Z μ) (ProbabilityTheory.condEntropy Y Z μ)) - (ProbabilityTheory.condMutualInfo X Y Z μ) ≤ (ProbabilityTheory.condEntropy (X - Y) Z μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  rw [condMutualInfo_comm hX hY, condEntropy_eq_kernel_entropy hX hZ,
    condEntropy_eq_kernel_entropy hY hZ, condMutualInfo_eq_kernel_mutualInfo hY hX hZ,
    condEntropy_eq_kernel_entropy ?_ hZ]
  swap ; · exact hX.sub hY
  rw [Kernel.entropy_congr (condDistrib_snd_ae_eq hY hX hZ μ).symm,
    Kernel.entropy_congr (condDistrib_fst_ae_eq hY hX hZ μ).symm, max_comm]
  refine (Kernel.max_entropy_sub_mutualInfo_le_entropy_sub _ _ ?_).trans_eq ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ (hY.prodMk hX) hZ
  rw [Kernel.entropy_sub_comm]
  have h := condDistrib_comp hZ.aemeasurable (hY.prodMk hX).aemeasurable
    (f := fun x ↦ x.2 - x.1) (by fun_prop) (μ := μ) (mβ := inferInstance)
  rw [Kernel.entropy_congr h.symm]
  rfl
end entropy
section condEntropy
variable [IsFiniteMeasure μ] [FiniteRange Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_add_left (hX : Measurable X) (hY : Measurable Y) :
     (ProbabilityTheory.condEntropy (Y + X) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ y + x) add_right_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_add_right (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.condEntropy (X + Y) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ x + y) add_left_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_sub_left (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.condEntropy (Y - X) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ y - x) fun _ ↦ sub_right_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condEntropy_sub_right (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.condEntropy (X - Y) Y μ) = (ProbabilityTheory.condEntropy X Y μ) :=
  condEntropy_of_injective μ hX hY (fun y x ↦ x - y) fun _ ↦ sub_left_injective
end condEntropy
section mutualInfo
variable [FiniteRange X] [FiniteRange Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_add_right (hX : Measurable X) (hY : Measurable Y) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IndepFun X Y μ) :
    (ProbabilityTheory.mutualInfo X (X + Y) μ) = (ProbabilityTheory.entropy (X + Y) μ) - (ProbabilityTheory.entropy Y μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  rw [mutualInfo_def, entropy_add_right hX hY, h.entropy_pair_eq_add hX hY]
  abel
end mutualInfo
section IsProbabilityMeasure
variable [IsProbabilityMeasure μ] {Y : Ω → G} [FiniteRange X] [FiniteRange Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_mutualInfo_le_entropy_add (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X + Y) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _frXY := FiniteRange.add X Y
  have _inst2 := @FiniteRange.sub.{0,0}
  rw [entropy_sub_mutualInfo_eq_condEntropy hX hY, ← condEntropy_add_right hX hY]
  exact condEntropy_le_entropy _ (hX.add hY) hY
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_mutualInfo_le_entropy_add' (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X + Y) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _frXY := FiniteRange.add X Y
  have _inst2 := @FiniteRange.sub.{0,0}
  rw [entropy_sub_mutualInfo_eq_condEntropy' hX hY, ← condEntropy_add_left hY hX]
  exact condEntropy_le_entropy _ (hX.add hY) hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_mutualInfo_le_entropy_sub (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy X μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X - Y) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [entropy_sub_mutualInfo_eq_condEntropy hX hY, ← condEntropy_sub_right hX hY]
  exact condEntropy_le_entropy _ (hX.sub hY) hY
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_sub_mutualInfo_le_entropy_sub' (hX : Measurable X) (hY : Measurable Y) :
    (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X - Y) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [mutualInfo_comm hX hY, entropy_sub_mutualInfo_eq_condEntropy hY hX,
    ← condEntropy_sub_left hY hX]
  exact condEntropy_le_entropy _ (hX.sub hY) hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_sub_mutualInfo_le_entropy_add (hX : Measurable X) (hY : Measurable Y) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X + Y) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_sub_mutualInfo_le_entropy_add hX hY, entropy_sub_mutualInfo_le_entropy_add' hX hY⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_sub_mutualInfo_le_entropy_sub (hX : Measurable X) (hY : Measurable Y) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) - (ProbabilityTheory.mutualInfo X Y μ) ≤ (ProbabilityTheory.entropy (X - Y) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_sub_mutualInfo_le_entropy_sub hX hY, entropy_sub_mutualInfo_le_entropy_sub' hX hY⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_condEntropy_sub_condMutualInfo_le_condEntropy_add {Z : Ω → T} [FiniteRange Z]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    max (ProbabilityTheory.condEntropy X Z μ) (ProbabilityTheory.condEntropy Y Z μ) - (ProbabilityTheory.condMutualInfo X Y Z μ) ≤ (ProbabilityTheory.condEntropy (X + Y) Z μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  rw [condMutualInfo_comm hX hY, condEntropy_eq_kernel_entropy hX hZ,
    condEntropy_eq_kernel_entropy hY hZ, condMutualInfo_eq_kernel_mutualInfo hY hX hZ,
    condEntropy_eq_kernel_entropy (show Measurable (X + Y) from hX.add hY) hZ]
  rw [Kernel.entropy_congr (condDistrib_snd_ae_eq hY hX hZ μ).symm,
    Kernel.entropy_congr (condDistrib_fst_ae_eq hY hX hZ μ).symm,
    max_comm]
  refine (Kernel.max_entropy_sub_mutualInfo_le_entropy_add' _ _ ?_).trans_eq ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ (hY.prodMk hX) hZ
  have h := condDistrib_comp hZ.aemeasurable (hY.prodMk hX).aemeasurable
    (f := fun x ↦ x.2 + x.1) (by fun_prop) (μ := μ) (mβ := inferInstance)
  rw [Kernel.entropy_congr h.symm]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_le_entropy_add (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) ≤ (ProbabilityTheory.entropy (X + Y) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  simpa [h.mutualInfo_eq_zero hX hY] using max_entropy_sub_mutualInfo_le_entropy_add hX hY (μ := μ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_le_entropy_sub (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) :
    max (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ) ≤ (ProbabilityTheory.entropy (X - Y) μ) := by
  have _inst0 := @FiniteRange.ofPair.{0,0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  simpa [h.mutualInfo_eq_zero hX hY] using max_entropy_sub_mutualInfo_le_entropy_sub hX hY (μ := μ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma max_entropy_le_entropy_sum {G : Type} [Countable G] [hG : MeasurableSpace G]
    [MeasurableSingletonClass G] [AddCommGroup G] [MeasurableAdd₂ G]
    {I : Type} {s : Finset I} {i₀ : I} (hi₀ : i₀ ∈ s) {X : I → Ω → G} [∀ i, FiniteRange (X i)]
    (hX : (i : I) → Measurable (X i)) (h_indep : iIndepFun X μ) :
    (ProbabilityTheory.entropy (X i₀) μ) ≤ (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _frSum := @FiniteRange.finsum.{0,0,0}
  have hs : s.Nonempty := ⟨i₀, hi₀⟩
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp_all
  | cons j s Hnot _ Hind =>
  rw [Finset.sum_cons]
  rcases Finset.mem_cons.mp hi₀ with rfl | hi₀
  · calc
      _ ≤ max (ProbabilityTheory.entropy (X i₀) μ) (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ) := le_max_left _ _
      _ ≤ (ProbabilityTheory.entropy (X i₀ + ∑ i ∈ s, X i) μ) := by
        refine max_entropy_le_entropy_add (hX i₀) (by fun_prop) ?_
        exact iIndepFun.indepFun_finsetSum_of_notMem h_indep hX Hnot |>.symm
  · calc
      _ ≤ (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ) := Hind hi₀
      _ ≤ max (ProbabilityTheory.entropy (X j) μ) (ProbabilityTheory.entropy (∑ i ∈ s, X i) μ) := le_max_right _ _
      _ ≤ (ProbabilityTheory.entropy (X j + ∑ x ∈ s, X x) μ) := by
        refine max_entropy_le_entropy_add (hX j) (by fun_prop) ?_
        exact iIndepFun.indepFun_finsetSum_of_notMem h_indep hX Hnot |>.symm
end IsProbabilityMeasure
end ProbabilityTheory
end MartonFile29
