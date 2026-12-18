import Conjectures.Erdos.P82.Part019

section SourceMartonPureMeasure
section MartonFile22
open MeasureTheory Real Set
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory
variable {Ω S T U : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace S]
  [MeasurableSpace T]
  [MeasurableSpace U]
section measureEntropy
variable {μ : Measure S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def measureEntropy (μ : Measure S := by volume_tac) : ℝ :=
  ∑' s, negMulLog (((μ Set.univ)⁻¹ • μ).real {s})
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
class FiniteSupport (μ : Measure S := by volume_tac) : Prop where
  finite : ∃ A : Finset S, ∀ᵐ x ∂μ, x ∈ A
end measureEntropy
end ProbabilityTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def MeasureTheory.Measure.pfrSupport {S : Type*} [MeasurableSpace S] (μ : Measure S) [hμ : ProbabilityTheory.FiniteSupport μ] : Finset S :=
  hμ.finite.choose.filter (μ {·} ≠ 0)
namespace ProbabilityTheory
variable {Ω S T U : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
section measureEntropy
variable {μ : Measure S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measure_compl_support (μ : Measure S) [hμ : FiniteSupport μ] : μ μ.pfrSupportᶜ = 0 := by
  let A := hμ.finite.choose
  have : (μ.pfrSupport : Set S)ᶜ ⊆ (A : Set S)ᶜ ∪ ⋃ x ∈ A.filter (μ {·} = 0), {x} := by
    intro z hz
    simp only [Measure.pfrSupport, ne_eq, Finset.coe_filter, mem_compl_iff, mem_ofPred_eq, not_and,
      Decidable.not_not] at hz
    by_cases h'z : z ∈ A
    · simp [hz h'z, h'z]
    · simp [h'z]
  apply le_antisymm ?_ bot_le
  calc μ (μ.pfrSupport : Set S)ᶜ ≤ μ ((A : Set S)ᶜ ∪ ⋃ x ∈ A.filter (μ {·} = 0), {x}) :=
    measure_mono this
  _ ≤ μ (Aᶜ) + ∑ x ∈ A.filter (μ {·} = 0), μ {x} := by
    apply (measure_union_le _ _).trans
    gcongr
    apply measure_biUnion_finset_le
  _ ≤ 0 + ∑ x ∈ A.filter (μ {·} = 0), 0 := by
    gcongr with x hx
    · exact hμ.finite.choose_spec.le
    · simp only [Finset.mem_filter] at hx
      exact hx.2.le
  _ = 0 := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ae_mem_support (μ : Measure S) [FiniteSupport μ] : ∀ᵐ x ∂μ, x ∈ μ.pfrSupport :=
  measure_compl_support _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_support {μ : Measure S} [hμ : FiniteSupport μ] {x : S} :
    x ∈ μ.pfrSupport ↔ μ {x} ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [Measure.pfrSupport, ne_eq, Finset.mem_filter] at h
    exact h.2
  · contrapose! h
    exact measure_mono_null (by simpa using h) (measure_compl_support μ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteSupport_zero : FiniteSupport (0 : Measure S) where
  finite := ⟨(∅ : Finset S), by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def FiniteEntropy (μ : Measure S := by volume_tac) : Prop :=
  Summable (fun s ↦ negMulLog (((μ Set.univ)⁻¹ • μ) {s}).toReal) ∧
  ∃ A : Set S, Countable A ∧ μ Aᶜ = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteSupport_of_fintype {μ : Measure S} [Finite S] : FiniteSupport μ := by
  cases nonempty_fintype S
  use Finset.univ
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteSupport_of_mul {μ : Measure S} [FiniteSupport μ] (c : ℝ≥0∞) :
    FiniteSupport (c • μ) := ⟨μ.pfrSupport, Measure.ae_smul_measure (ae_mem_support _) _⟩
section
variable [MeasurableSingletonClass S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteSupport_of_comp
    {μ : Measure Ω} [FiniteSupport μ] {X : Ω → S} (hX : Measurable X) :
    FiniteSupport (μ.map X) := by
  classical
  use Finset.image X μ.pfrSupport
  rw [ae_map_iff hX.aemeasurable (by exact (Finset.finite_toSet _).measurableSet)]
  filter_upwards [ae_mem_support _] using fun _ ↦ Finset.mem_image_of_mem _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteSupport_of_dirac (x : S) : FiniteSupport (Measure.dirac x) := ⟨{x}, by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma full_measure_of_finiteRange {μ : Measure Ω} {X : Ω → S}
    (hX : Measurable X) [hX' : FiniteRange X] :
    (μ.map X) hX'.toFinsetᶜ = 0 := by
  rw [Measure.map_apply hX (MeasurableSet.compl (Finset.measurableSet _))]
  convert measure_empty (μ := μ)
  ext x
  simp [FiniteRange.toFinset]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ae_mem_of_finiteRange {μ : Measure Ω} {X : Ω → S} (hX : Measurable X) [hX' : FiniteRange X] :
    ∀ᵐ x ∂μ.map X, x ∈ hX'.toFinset := full_measure_of_finiteRange hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteSupport_of_finiteRange {μ : Measure Ω} {X : Ω → S} [hX' : FiniteRange X] :
    FiniteSupport (μ.map X) := by
  by_cases hX : AEMeasurable X μ
  · exact ⟨hX'.toFinset, FiniteRange.null_of_compl μ X hX⟩
  obtain rfl | hμ := eq_or_ne μ 0
  · exact ⟨∅, by simp⟩
  have : Nonempty S := by
    contrapose! hX
    exact (measurable_of_empty_codomain X).aemeasurable
  exact ⟨{Classical.ofNonempty}, by
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hX hμ]; simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteSupport_of_prod {μ : Measure S} [FiniteSupport μ] {ν : Measure T} [SigmaFinite ν]
    [FiniteSupport ν] :
    FiniteSupport (μ.prod ν) := by
  use μ.pfrSupport ×ˢ ν.pfrSupport
  exact Measure.prod_of_full_measure_finset (measure_compl_support μ) (measure_compl_support ν)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integrable_of_finiteSupport (μ : Measure S) [FiniteSupport μ]
    {β : Type*} [NormedAddCommGroup β] [IsFiniteMeasure μ] [Countable S]
    {f : S → β} :
    Integrable f μ := by
  let A := μ.pfrSupport
  have hA : μ Aᶜ = 0 := measure_compl_support μ
  by_cases hA' : A = ∅
  · simp only [hA', Finset.coe_empty, compl_empty, Measure.measure_univ_eq_zero] at hA
    rw [hA]
    exact integrable_zero_measure
  have : ∃ s₀, s₀ ∈ A := by
    contrapose! hA'
    ext s
    simpa using hA' s
  rcases this with ⟨s₀, hs₀⟩
  let f' : A → β := fun a ↦ f a
  classical
  let g : S → A := fun s ↦ if h : s ∈ A then ⟨s, h⟩ else ⟨s₀, hs₀⟩
  have : (f' ∘ g) =ᵐ[μ] f := by
    apply Filter.eventuallyEq_of_mem (s := A) hA
    intro a ha
    simp at ha
    simp [f', g, ha]
  apply Integrable.congr _ this
  apply Integrable.comp_measurable .of_finite
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integral_congr_finiteSupport {μ : Measure Ω} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : Ω → G} [FiniteSupport μ]
    (hfg : ∀ x, μ {x} ≠ 0 → f x = g x) : ∫ x, f x ∂μ = ∫ x, g x ∂μ := by
  refine integral_congr_ae <| measure_mono_null ?_ <| measure_compl_support μ
  exact fun x hx hx' ↦ hx <| hfg _ <| mem_support.1 hx'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Measure.ext_iff_singleton_finiteSupport
    {μ1 μ2 : Measure S} [FiniteSupport μ1] [FiniteSupport μ2] :
    μ1 = μ2 ↔ ∀ x, μ1 {x} = μ2 {x} := by
  classical
  constructor
  · rintro rfl
    simp
  · let A1 := μ1.pfrSupport
    have hA1 := measure_compl_support μ1
    let A2 := μ2.pfrSupport
    have hA2 := measure_compl_support μ2
    intro h
    ext s
    have h1 : μ1 s = μ1 (s ∩ (A1 ∪ A2)) := by
      apply (measure_eq_measure_of_null_sdiff _ _).symm
      · simp
      refine measure_mono_null ?_ hA1
      intro x
      simp (config := { contextual := true }) [A1]
    have h2 : μ2 s = μ2 (s ∩ (A1 ∪ A2)) := by
      apply (measure_eq_measure_of_null_sdiff _ _).symm
      · simp
      exact measure_mono_null (fun x ↦ by simp (config := { contextual := true }) [A2]) hA2
    rw [h1, h2]
    have hs : Set.Finite (s ∩ (A1 ∪ A2)) := Set.toFinite (s ∩ (↑A1 ∪ ↑A2))
    rw [← hs.coe_toFinset, ← sum_measure_singleton (μ := μ1), ← sum_measure_singleton (μ := μ2)]
    simp_rw [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Measure.ext_iff_measureReal_singleton_finiteSupport {μ1 μ2 : Measure S}
    [FiniteSupport μ1] [FiniteSupport μ2] [IsFiniteMeasure μ1] [IsFiniteMeasure μ2] :
    μ1 = μ2 ↔ ∀ x, μ1.real {x} = μ2.real {x} := by
  rw [Measure.ext_iff_singleton_finiteSupport]
  congr! with x
  have h1 : μ1 {x} ≠ ⊤ := by finiteness
  have h2 : μ2 {x} ≠ ⊤ := by finiteness
  rw [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff]
  simp [h1, h2]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_eq_sum {μ : Measure S} {A : Finset S} (hA : μ Aᶜ = 0) :
   (ProbabilityTheory.measureEntropy μ) = ∑ s ∈ A, negMulLog (((μ Set.univ)⁻¹ • μ).real {s}) := by
  unfold measureEntropy
  rw [tsum_eq_sum]
  intro s hs
  suffices μ.real {s} = 0 by simp [this]
  rw [Measure.real, measure_mono_null (by simpa) hA]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_zero : (ProbabilityTheory.measureEntropy ((0 : Measure S))) = 0 := by simp [measureEntropy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_dirac [MeasurableSingletonClass S] (x : S) : (ProbabilityTheory.measureEntropy (Measure.dirac x)) = 0 := by
  rw [measureEntropy]
  simp only [MeasurableSet.univ, Measure.dirac_apply', mem_univ, indicator_of_mem, Pi.one_apply,
    inv_one, one_smul]
  rw [tsum_eq_single x]
  · simp only [Measure.real, MeasurableSet.singleton, Measure.dirac_apply', mem_singleton_iff,
    indicator_of_mem, Pi.one_apply, ENNReal.toReal_one, negMulLog_one]
  · simp +contextual [eq_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_of_not_isFiniteMeasure (h : ¬ IsFiniteMeasure μ) : (ProbabilityTheory.measureEntropy μ) = 0 := by
  simp [measureEntropy, not_isFiniteMeasure_iff.mp h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_of_isProbabilityMeasure (μ : Measure S) [IsZeroOrProbabilityMeasure μ] :
    (ProbabilityTheory.measureEntropy μ) = ∑' s, negMulLog (μ.real {s}) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [measureEntropy]
  · simp [measureEntropy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_of_isProbabilityMeasure' (μ : Measure S) [IsZeroOrProbabilityMeasure μ] :
    (ProbabilityTheory.measureEntropy μ) = ∑' s, negMulLog (μ.real {s}) :=
  measureEntropy_of_isProbabilityMeasure μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_of_isProbabilityMeasure_finite {μ : Measure S} {A : Finset S} (hA : μ Aᶜ = 0)
    [IsZeroOrProbabilityMeasure μ] :
    (ProbabilityTheory.measureEntropy μ) = ∑ s ∈ A, negMulLog (μ.real {s}) := by
  rw [measureEntropy_eq_sum hA]
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_of_isProbabilityMeasure_finite' {μ : Measure S} {A : Finset S} (hA : μ Aᶜ = 0)
    [IsZeroOrProbabilityMeasure μ] :
    (ProbabilityTheory.measureEntropy μ) = ∑ s ∈ A, negMulLog (μ.real {s}) :=
  measureEntropy_of_isProbabilityMeasure_finite hA
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_univ_smul : (ProbabilityTheory.measureEntropy ((μ Set.univ)⁻¹ • μ)) = (ProbabilityTheory.measureEntropy μ) := by
  by_cases hμ_fin : IsFiniteMeasure μ
  swap
  · rw [measureEntropy_of_not_isFiniteMeasure hμ_fin]
    rw [not_isFiniteMeasure_iff] at hμ_fin
    simp [measureEntropy_zero, hμ_fin]
  cases eq_zero_or_neZero μ with
  | inl hμ => simp [hμ]
  | inr hμ =>
    haveI : IsFiniteMeasure μ := hμ_fin
    haveI : NeZero μ := hμ
    have hreal : (μ Set.univ).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨NeZero.ne (μ Set.univ), measure_ne_top μ _⟩
    simp [measureEntropy, hreal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_nonneg (μ : Measure S) : 0 ≤ (ProbabilityTheory.measureEntropy μ) := by
  by_cases hμ_fin : IsFiniteMeasure μ
  swap; · rw [measureEntropy_of_not_isFiniteMeasure hμ_fin]
  apply tsum_nonneg
  intro s
  apply negMulLog_nonneg (by positivity)
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  cases eq_zero_or_neZero μ with
  | inl hμ => simp [hμ]
  | inr hμ => exact prob_le_one
variable [MeasurableSingletonClass S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_le_card_aux {μ : Measure S} [IsProbabilityMeasure μ]
    (A : Finset S) (hμ : μ Aᶜ = 0) :
    (ProbabilityTheory.measureEntropy μ) ≤ log A.card := by
  have μA : μ A = 1 := by
    rw [← compl_compl (A : Set S), measure_compl A.measurableSet.compl (measure_ne_top _ _), hμ]
    simp
  let N := A.card
  have N_pos : (0 : ℝ) < N := by
    rcases Finset.eq_empty_or_nonempty A with rfl|hA
    · simp at μA
    · simpa [N] using Finset.card_pos.mpr hA
  simp only [measureEntropy, measure_univ, inv_one, one_smul]
  calc
  ∑' x, negMulLog (μ.real {x})
    = ∑ x ∈ A, negMulLog (μ.real {x}) := by
      apply tsum_eq_sum
      intro i hi
      have : μ {i} = 0 :=
        le_antisymm ((measure_mono (by simpa using hi)).trans (le_of_eq hμ)) bot_le
      simp [Measure.real, this]
  _ = N * ∑ x ∈ A, (N : ℝ)⁻¹ * negMulLog (μ.real {x}) := by
      rw [Finset.mul_sum]
      congr with x
      rw [← mul_assoc, mul_inv_cancel₀, one_mul]
      exact N_pos.ne'
  _ ≤ N * negMulLog (∑ x ∈ A, (N : ℝ)⁻¹ * (μ.real {x})) := by
      gcongr
      exact concaveOn_negMulLog.le_map_sum (by simp) (by simp [mul_inv_cancel₀ N_pos.ne', N])
        (by simp)
  _ = N * negMulLog ((N : ℝ)⁻¹) := by simp [← Finset.mul_sum]; simp [μA, Measure.real]
  _ = log A.card := by simp [negMulLog, ← mul_assoc, mul_inv_cancel₀ N_pos.ne', N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_eq_card_iff_measureReal_eq_aux [Fintype S]
    (μ : Measure S) [IsProbabilityMeasure μ] :
    (ProbabilityTheory.measureEntropy μ) = log (Fintype.card S) ↔ ∀ s, μ.real {s} = (Fintype.card S : ℝ)⁻¹ := by
  cases isEmpty_or_nonempty S
  · simp [measureEntropy_zero, Fintype.card_eq_zero, Subsingleton.elim μ 0]
  set N := Fintype.card S
  have hN : (N:ℝ)⁻¹ ≠ 0 := by positivity
  rw [← mul_right_inj' hN]
  let w (_ : S) := (N:ℝ)⁻¹
  have hw1 : ∀ s ∈ Finset.univ, 0 < w s := by intros; positivity
  have hw2 : ∑ s : S, w s = 1 := by simp [w, Finset.card_univ, N]
  let p (s : S) := μ.real {s}
  have hp : ∀ s ∈ Finset.univ, 0 ≤ p s := by intros; positivity
  rw [measureEntropy, tsum_fintype, eq_comm]
  convert strictConcaveOn_negMulLog.map_sum_eq_iff hw1 hw2 hp using 2
  · simp [w, p, negMulLog, ← Finset.mul_sum]
  · simp [Finset.mul_sum, w, p]
  · simp [p, ← Finset.mul_sum, w, p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_eq_card_iff_measure_eq_aux
    (μ : Measure S) [Fintype S] [IsProbabilityMeasure μ] :
    (ProbabilityTheory.measureEntropy μ) = log (Fintype.card S) ↔ (∀ s : S, μ {s} = (Fintype.card S : ℝ≥0)⁻¹) := by
  rw [measureEntropy_eq_card_iff_measureReal_eq_aux]
  congr! with s
  rw [measureReal_def, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {s}) (by simp)]
  congr!
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_le_log_card_of_mem
    {A : Finset S} (μ : Measure S) (hμA : μ Aᶜ = 0) :
    (ProbabilityTheory.measureEntropy μ) ≤ log A.card := by
  have h_log_card_nonneg : 0 ≤ log (Nat.card A) := log_natCast_nonneg (Nat.card ↑A)
  rcases eq_zero_or_neZero μ with rfl|hμ
  · simp [measureEntropy_zero]
    positivity
  by_cases hμ_fin : IsFiniteMeasure μ
  · rw [← measureEntropy_univ_smul]
    exact measureEntropy_le_card_aux A <| by simp [hμA]
  · rw [measureEntropy_of_not_isFiniteMeasure hμ_fin]
    exact log_natCast_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_le_log_card [Fintype S] (μ : Measure S) : (ProbabilityTheory.measureEntropy μ) ≤ log (Fintype.card S) :=
  measureEntropy_le_log_card_of_mem (A := (Finset.univ : Finset S)) μ (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_eq_card_iff_measureReal_eq [Fintype S] [IsFiniteMeasure μ] [NeZero μ] :
    (ProbabilityTheory.measureEntropy μ) = log (Fintype.card S) ↔ ∀ s : S, μ.real {s} = μ.real Set.univ / Fintype.card S := by
  rw [← measureEntropy_univ_smul]
  convert measureEntropy_eq_card_iff_measureReal_eq_aux ((μ Set.univ)⁻¹ • μ) using 2 with s
  simp only [measureReal_ennreal_smul_apply]
  rw [ENNReal.toReal_inv, inv_mul_eq_iff_eq_mul₀ (by exact measureReal_univ_ne_zero),
    div_eq_mul_inv]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_of_uniformOn (H : Set S) [Nonempty H] [Finite H] :
    measureEntropy (uniformOn H) = log (Nat.card H) := by
  have := uniformOn.instIsProbabilityMeasure (s := H)
  simp only [measureEntropy, measure_univ, inv_one, one_smul, Set.toFinite, uniformOn_real]
  classical
  calc ∑' s, negMulLog ((Nat.card (H ∩ {s} : Set S)) / Nat.card H)
    _ = ∑' s, if s ∈ H then negMulLog (1 / Nat.card H) else 0 := by
      congr with s; by_cases h : s ∈ H <;> simp [h]
    _ = ∑ s ∈ H.toFinite.toFinset, negMulLog (1 / Nat.card H) := by
      convert tsum_eq_sum (s := H.toFinite.toFinset) ?_ using 2 with s hs
      · simp at hs; simp [hs]
      · constructor
        simp
      intro s hs
      simp only [Set.Finite.mem_toFinset] at hs; simp [hs]
    _ = (Nat.card H) * negMulLog (1 / Nat.card H) := by simp [← Set.ncard_coe_finset]
    _ = log (Nat.card H) := by
      simp only [negMulLog, one_div, log_inv, mul_neg, neg_mul, neg_neg, ← mul_assoc]
      rw [mul_inv_cancel₀, one_mul]
      simp only [ne_eq, Nat.cast_eq_zero, Nat.card_ne_zero]
      exact ⟨‹_›, ‹_›⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_eq_card_iff_measure_eq [Fintype S] [IsFiniteMeasure μ] [NeZero μ] :
    (ProbabilityTheory.measureEntropy μ) = log (Fintype.card S) ↔
    (∀ s : S, μ {s} = μ Set.univ / Fintype.card S) := by
  obtain h | h := isEmpty_or_nonempty S
  · have : μ = 0 := Subsingleton.elim _ _
    simp [measureEntropy_zero, Fintype.card_eq_zero, this]
  rw [div_eq_mul_inv, measureEntropy_eq_card_iff_measureReal_eq]
  congr! with s
  rw [measureReal_def, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {s})]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  · finiteness
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_map_of_injective
    (μ : Measure T) (f : T → S) (hf_m : Measurable f) (hf : Function.Injective f) :
    (ProbabilityTheory.measureEntropy (μ.map f)) = (ProbabilityTheory.measureEntropy μ) := by
  have : μ.map f Set.univ = μ Set.univ := by
      rw [Measure.map_apply hf_m MeasurableSet.univ]
      simp
  simp_rw [measureEntropy, Measure.ennreal_smul_real_apply,
    map_measureReal_apply hf_m (.singleton _)]
  rw [this]
  classical
  let F (x : S) : ℝ := negMulLog ((μ Set.univ)⁻¹.toReal • μ.real (f ⁻¹' {x}))
  have : ∑' x : S, F x
      = ∑' x : (f '' Set.univ), F x := by
    apply (tsum_subtype_eq_of_support_subset _).symm
    intro x hx
    contrapose hx
    suffices f ⁻¹' {x} = ∅ by simp [F, this]
    contrapose! hx
    rw [Set.image_univ]
    exact hx
  rw [this, tsum_image _ hf.injOn, tsum_univ fun x ↦ F (f x)]
  congr! with s
  ext s'
  simpa using hf.eq_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_comap (μ : Measure T) (f : S → T) (hf : MeasurableEmbedding f)
    (hf_range : Set.range f =ᵐ[μ] Set.univ) :
    (ProbabilityTheory.measureEntropy (μ.comap f)) = (ProbabilityTheory.measureEntropy μ) := by
  simp_rw [measureEntropy, Measure.ennreal_smul_real_apply,
    Measure.comap_real_apply hf.injective hf.measurableSet_image' _ (.singleton _),
    Measure.comap_apply f hf.injective hf.measurableSet_image' _ MeasurableSet.univ]
  simp only [Set.image_univ, Set.image_singleton, smul_eq_mul]
  classical
  rw [← tsum_range (f := fun x ↦ negMulLog ((μ (Set.range f))⁻¹.toReal * μ.real {x})) (g := f)
    hf.injective, measure_congr hf_range ]
  let F (x : T) : ℝ := negMulLog ((μ .univ)⁻¹.toReal * μ.real {x})
  change ∑' x : (Set.range f), F x = ∑' x : T, F x
  apply tsum_subtype_eq_of_support_subset
  intro x hx
  contrapose hx
  suffices μ {x} = 0 by simp [F, Measure.real, this]
  simp only [ae_eq_univ] at hf_range
  exact measure_mono_null (by simp [*]) hf_range
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_comap_equiv (μ : Measure T) (f : S ≃ᵐ T) : (ProbabilityTheory.measureEntropy (μ.comap f)) = (ProbabilityTheory.measureEntropy μ) := by
  refine measureEntropy_comap μ f f.measurableEmbedding ?_
  simp only [ae_eq_univ]
  have : Set.range f = Set.univ := Equiv.range_eq_univ _
  simp [this]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureEntropy_prod {μ : Measure S} {ν : Measure T} [FiniteSupport μ] [FiniteSupport ν]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [MeasurableSingletonClass T] :
    (ProbabilityTheory.measureEntropy (μ.prod ν)) = (ProbabilityTheory.measureEntropy μ) + (ProbabilityTheory.measureEntropy ν) := by
  let A := μ.pfrSupport
  have hA := measure_compl_support μ
  let B := ν.pfrSupport
  have hB := measure_compl_support ν
  have hC : (μ.prod ν) (A ×ˢ B : Finset (S × T))ᶜ = 0 := by
    have : ((A ×ˢ B : Finset (S × T)) : Set (S × T))ᶜ
      = ((A : Set S)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (B : Set T)ᶜ) := by ext ⟨a, b⟩; simp; tauto
    rw [this]
    simp [hA, hB, A, B]
  have h1 : (ProbabilityTheory.measureEntropy μ) = ∑ p ∈ (A ×ˢ B), (negMulLog (μ.real {p.1})) * (ν.real {p.2}) := by
    rw [measureEntropy_of_isProbabilityMeasure_finite' hA, Finset.sum_product]
    congr with s
    dsimp
    simp only [← Finset.mul_sum, sum_measureReal_singleton]
    suffices ν.real B = ν.real Set.univ by simp at this; simp [this]
    apply measureReal_congr
    simp [hB, B]
  have h2 : (ProbabilityTheory.measureEntropy ν) = ∑ p ∈ (A ×ˢ B), (negMulLog (ν.real {p.2})) * (μ.real {p.1}) := by
    rw [measureEntropy_of_isProbabilityMeasure_finite' hB, Finset.sum_product_right]
    congr with t
    dsimp
    simp only [← Finset.mul_sum, sum_measureReal_singleton]
    suffices μ.real A = μ.real Set.univ by simp at this; simp [this]
    apply measureReal_congr
    simp [hA, A]
  rw [measureEntropy_of_isProbabilityMeasure_finite' hC, h1, h2, ← Finset.sum_add_distrib]
  congr with ⟨s, t⟩
  simp_rw [← Set.singleton_prod_singleton, measureReal_prod_prod, negMulLog_mul]
  ring
end measureEntropy
section measureMutualInfo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def measureMutualInfo (μ : Measure (S × T) := by volume_tac) : ℝ :=
  (ProbabilityTheory.measureEntropy (μ.map Prod.fst)) + (ProbabilityTheory.measureEntropy (μ.map Prod.snd)) - (ProbabilityTheory.measureEntropy μ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureMutualInfo_def (μ : Measure (S × T)) :
    (ProbabilityTheory.measureMutualInfo μ) = (ProbabilityTheory.measureEntropy (μ.map Prod.fst)) + (ProbabilityTheory.measureEntropy (μ.map Prod.snd)) - (ProbabilityTheory.measureEntropy μ) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureMutualInfo_zero_measure : (ProbabilityTheory.measureMutualInfo ((0 : Measure (S × T)))) = 0 := by
  simp [measureMutualInfo, measureEntropy_zero, measureEntropy_prod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureMutualInfo_of_not_isFiniteMeasure {μ : Measure (S × U)} (h : ¬ IsFiniteMeasure μ) :
    (ProbabilityTheory.measureMutualInfo μ) = 0 := by
  rw [measureMutualInfo_def]
  have h1 : ¬ IsFiniteMeasure (μ.map Prod.fst) := by
    rw [not_isFiniteMeasure_iff] at h ⊢
    rw [← h]
    exact Measure.map_apply measurable_fst MeasurableSet.univ
  have h2 : ¬ IsFiniteMeasure (μ.map Prod.snd) := by
    rw [not_isFiniteMeasure_iff] at h ⊢
    rw [← h]
    exact Measure.map_apply measurable_snd MeasurableSet.univ
  rw [measureEntropy_of_not_isFiniteMeasure h, measureEntropy_of_not_isFiniteMeasure h1,
    measureEntropy_of_not_isFiniteMeasure h2]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureMutualInfo_univ_smul (μ : Measure (S × U)) : (ProbabilityTheory.measureMutualInfo ((μ Set.univ)⁻¹ • μ)) = (ProbabilityTheory.measureMutualInfo μ) := by
  by_cases hμ_fin : IsFiniteMeasure μ
  swap
  · rw [measureMutualInfo_of_not_isFiniteMeasure hμ_fin]
    rw [not_isFiniteMeasure_iff] at hμ_fin
    simp [measureMutualInfo_zero_measure, hμ_fin]
  rcases eq_zero_or_neZero μ with hμ | _
  · simp [hμ]
  rw [measureMutualInfo_def, measureMutualInfo_def]
  congr 1
  · congr 1
    · convert measureEntropy_univ_smul
      simp [measurable_fst, Measurable.aemeasurable, Measure.map_smul, Measure.map_apply measurable_fst]
    · convert measureEntropy_univ_smul
      simp [measurable_snd, Measurable.aemeasurable, Measure.map_smul, Measure.map_apply measurable_snd]
  convert measureEntropy_univ_smul
variable [MeasurableSingletonClass S] [MeasurableSingletonClass T] [MeasurableSingletonClass U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureMutualInfo_swap (μ : Measure (S × T)) :
    (ProbabilityTheory.measureMutualInfo (μ.map Prod.swap)) = (ProbabilityTheory.measureMutualInfo μ) := by
  rw [measureMutualInfo_def, add_comm, Measure.map_map measurable_snd measurable_swap,
    Measure.map_map measurable_fst measurable_swap]
  congr 1
  simp_rw [measureEntropy, Measure.map_apply measurable_swap MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.ennreal_smul_real_apply, smul_eq_mul]
  simp_rw [map_measureReal_apply measurable_swap (.singleton _)]
  have : Set.range (Prod.swap : S × T → T × S) = .univ := Set.range_eq_univ.mpr Prod.swap_surjective
  rw [← tsum_univ, ← this,
    tsum_range (fun x ↦ negMulLog <| (μ Set.univ)⁻¹.toReal * μ.real (Prod.swap⁻¹' {x}))
      Prod.swap_injective]
  congr! with ⟨s, t⟩
  simpa using Prod.swap_injective.preimage_image {(s, t)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureMutualInfo_prod {μ : Measure S} {ν : Measure T} [FiniteSupport μ] [FiniteSupport ν]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (ProbabilityTheory.measureMutualInfo (μ.prod ν)) = 0 := by
  rw [measureMutualInfo_def, measureEntropy_prod]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureMutualInfo_nonneg_aux {μ : Measure (S × U)} [FiniteSupport μ]
    [IsZeroOrProbabilityMeasure μ] :
    0 ≤ (ProbabilityTheory.measureMutualInfo μ) ∧
    ((ProbabilityTheory.measureMutualInfo μ) = 0 ↔ ∀ p, μ.real {p} = (μ.map Prod.fst).real {p.1} * (μ.map Prod.snd).real {p.2}) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [measureMutualInfo_zero_measure]
  let E := μ.pfrSupport
  have hE := measure_compl_support μ
  classical
  set E1 : Finset S := Finset.image Prod.fst E
  set E2 : Finset U := Finset.image Prod.snd E
  have hE' : μ (E1 ×ˢ E2 : Finset (S × U))ᶜ = 0 := by
    refine measure_mono_null ?_ hE
    intro ⟨s, u⟩
    contrapose!
    intro h
    simp only [mem_compl_iff, SetLike.mem_coe, mem_support, ne_eq, Decidable.not_not,
      Finset.coe_product, mem_prod, not_and, Classical.not_imp] at h ⊢
    simp only [Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right, E1, E, E2,
      mem_support]
    constructor
    · use u
    · use s
  have hE1 : (μ.map Prod.fst) E1ᶜ = 0 := by
    rw [Measure.map_apply measurable_fst (MeasurableSet.compl (Finset.measurableSet E1))]
    refine measure_mono_null ?_ hE
    intro ⟨s, u⟩
    simp only [preimage_compl, mem_compl_iff, mem_preimage, SetLike.mem_coe, mem_support, ne_eq,
      Decidable.not_not]
    contrapose!
    simp only [Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right, E1, E,
      mem_support]
    intro h; use u
  have hE1' : (μ.map Prod.fst).real E1 = 1 := by
    rw [prob_compl_eq_zero_iff E1.measurableSet] at hE1
    unfold Measure.real
    rw [hE1]
    norm_num
  have hE2 : (μ.map Prod.snd) E2ᶜ = 0 := by
    rw [Measure.map_apply measurable_snd (MeasurableSet.compl (Finset.measurableSet E2))]
    refine measure_mono_null ?_ hE
    intro ⟨s, u⟩
    simp only [preimage_compl, mem_compl_iff, mem_preimage, SetLike.mem_coe, mem_support, ne_eq,
      Decidable.not_not]
    contrapose!
    simp only [Finset.mem_image, Prod.exists, exists_eq_right, E2, E, mem_support]
    intro h; use s
  have hE2' : (μ.map Prod.snd).real E2 = 1 := by
    rw [prob_compl_eq_zero_iff E2.measurableSet] at hE2
    unfold Measure.real
    rw [hE2]
    norm_num
  have h_fst_ne_zero : ∀ p, μ.real {p} ≠ 0 → (μ.map Prod.fst).real {p.1} ≠ 0 := by
    intro p hp
    rw [map_measureReal_apply measurable_fst (.singleton _)]
    refine fun h_eq_zero ↦ hp <| measureReal_mono_null (by simp) h_eq_zero
  have h_snd_ne_zero : ∀ p, μ.real {p} ≠ 0 → (μ.map Prod.snd).real {p.2} ≠ 0 := by
    intro p hp
    rw [map_measureReal_apply measurable_snd (.singleton _)]
    exact fun h_eq_zero ↦ hp <| measureReal_mono_null (by simp) h_eq_zero
  have h1 y : (μ.map Prod.fst).real {y} = ∑ z ∈ E2, μ.real {(y, z)} := by
    rw [map_measureReal_apply measurable_fst (.singleton _), ← measureReal_biUnion_finset]
    · apply measureReal_congr
      rw [MeasureTheory.ae_eq_set]
      constructor
      · refine measure_mono_null ?_ hE
        rintro ⟨s, u⟩ ⟨rfl, h2⟩
        contrapose! h2
        simp only [mem_compl_iff, SetLike.mem_coe, mem_support, ne_eq, Decidable.not_not,
          Finset.mem_image, Prod.exists, exists_eq_right, iUnion_exists, mem_iUnion,
          mem_singleton_iff, Prod.mk.injEq, true_and, exists_prop, exists_and_right,
          exists_eq_right', E2, E] at h2 ⊢
        use s
      · convert measure_empty (μ := μ)
        simp [Set.sdiff_eq_empty]
    · intro s1 _ s2 _ h; simp [h]
    intros; exact .singleton _
  have h2 z : (μ.map Prod.snd).real {z} = ∑ y ∈ E1, μ.real {(y, z)} := by
    rw [map_measureReal_apply measurable_snd (.singleton _), ← measureReal_biUnion_finset]
    · apply measureReal_congr
      rw [MeasureTheory.ae_eq_set]
      constructor
      · refine measure_mono_null ?_ hE
        rintro ⟨s, u⟩ ⟨rfl, h2⟩
        contrapose! h2
        simp only [mem_compl_iff, SetLike.mem_coe, mem_support, ne_eq, Decidable.not_not,
          Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right, iUnion_exists,
          mem_iUnion, mem_singleton_iff, Prod.mk.injEq, and_true, exists_prop, exists_eq_right', E1,
          E] at h2 ⊢
        use u
      · convert measure_empty (μ := μ)
        simp [Set.sdiff_eq_empty]
    · intro s1 _ s2 _ h; simp [h]
    intros; exact .singleton _
  let w (p : S × U) := (μ.map Prod.fst).real {p.1} * (μ.map Prod.snd).real {p.2}
  let f (p : S × U) := ((μ.map Prod.fst).real {p.1} * (μ.map Prod.snd).real {p.2})⁻¹ * μ.real {p}
  have hw1 : ∀ p ∈ (E1 ×ˢ E2), 0 ≤ w p := by intros; positivity
  have hw2 : ∑ p ∈ E1 ×ˢ E2, w p = 1 := by
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, sum_measureReal_singleton, w]
    rw [← Finset.sum_mul]
    rw [show (1 : ℝ) = 1 * 1 by norm_num]
    congr
    convert hE1'
    simp
  have hf : ∀ p ∈ E1 ×ˢ E2, 0 ≤ f p := by intros; positivity
  have H :=
  calc
    ∑ p ∈ E1 ×ˢ E2, w p * f p
        = ∑ p ∈ E1 ×ˢ E2, μ.real {p} := by
          congr with p
          by_cases hp : μ.real {p} = 0
          · simp [f, hp]
          · simp [w, f]
            field_simp [h_fst_ne_zero p hp, h_snd_ne_zero p hp]
      _ = 1 := by
        simp only [sum_measureReal_singleton, Finset.coe_product]
        rw [show 1 = μ.real Set.univ by simp]
        apply measureReal_congr
        simpa using hE'
  have H1 : -measureMutualInfo (μ := μ) = ∑ p ∈ E1 ×ˢ E2, w p * negMulLog (f p) := calc
    _ = ∑ p ∈ E1 ×ˢ E2,
          (-(μ.real {p} * log (μ.real {p}))
          + (μ.real {p} * log ((μ.map Prod.snd).real {p.2})
            + μ.real {p} * log ((μ.map Prod.fst).real {p.1}))) := by
        have H0 : (ProbabilityTheory.measureEntropy μ) = -∑ p ∈ E1 ×ˢ E2, μ.real {p} * log (μ.real {p}) := by
          simp_rw [measureEntropy_of_isProbabilityMeasure_finite hE', negMulLog, neg_mul,
            Finset.sum_neg_distrib]
        have H1 : (ProbabilityTheory.measureEntropy (μ.map Prod.fst)) = -∑ p ∈ E1 ×ˢ E2,
            μ.real {p} * log ((μ.map Prod.fst).real {p.1}) := by
          simp_rw [measureEntropy_of_isProbabilityMeasure_finite hE1, negMulLog, neg_mul,
            Finset.sum_neg_distrib, Finset.sum_product, ← Finset.sum_mul]
          congr! with s _
          exact h1 s
        have H2 : (ProbabilityTheory.measureEntropy (μ.map Prod.snd)) =
            -∑ p ∈ E1 ×ˢ E2, μ.real {p} * log ((μ.map Prod.snd).real {p.2}) := by
          simp_rw [measureEntropy_of_isProbabilityMeasure_finite hE2, negMulLog, neg_mul,
            Finset.sum_neg_distrib, Finset.sum_product_right, ← Finset.sum_mul]
          congr! with s _
          exact h2 s
        simp_rw [measureMutualInfo_def, H0, H1, H2]
        simp [Finset.sum_add_distrib]
    _ = ∑ p ∈ E1 ×ˢ E2, w p * negMulLog (f p) := by
        congr! 1 with p _
        by_cases hp : μ.real {p} = 0
        · simp [f, hp]
        have := h_fst_ne_zero p hp
        have := h_snd_ne_zero p hp
        simp [negMulLog, log_mul, log_inv, h_fst_ne_zero p hp, h_snd_ne_zero p hp, hp, w, f]
        field_simp
        ring
  have H2 : 0 = negMulLog (∑ s ∈ (E1 ×ˢ E2), w s * f s) := by
    rw [H, negMulLog_one]
  constructor
  · rw [← neg_nonpos, H1, H2]
    exact concaveOn_negMulLog.le_map_sum hw1 hw2 hf
  rw [← neg_eq_zero, H1, H2, eq_comm]
  refine (strictConcaveOn_negMulLog.map_sum_eq_iff' hw1 hw2 hf).trans ?_
  have w0 (p : S × U) (hp: w p = 0) : μ.real {p} = 0 := by
    simp only [mul_eq_zero, w] at hp
    rcases hp with hp | hp
    · contrapose! hp; exact (h_fst_ne_zero p) hp
    · contrapose! hp; exact (h_snd_ne_zero p) hp
  constructor
  · intro hyp p
    by_cases hp1 : p.1 ∈ E1
    · by_cases hp2 : p.2 ∈ E2
      · have hp : p ∈ E1 ×ˢ E2 := Finset.mem_product.mpr ⟨hp1, hp2⟩
        by_cases hw : w p = 0
        · rw [w0 p hw]
          exact hw.symm
        replace hyp := hyp p hp hw
        simp_rw [smul_eq_mul, H] at hyp
        have := eq_of_inv_mul_eq_one hyp
        convert this.symm
      have : {p.2} ⊆ (E2 : Set U)ᶜ := by
        simp only [Set.singleton_subset_iff, Set.mem_compl_iff, Finset.mem_coe]; convert hp2
      replace : (Measure.map Prod.snd μ).real {p.2} = 0 := by
        rw [measureReal_eq_zero_iff]; exact measure_mono_null this hE2
      have hp : μ.real {p} = 0 := by contrapose! this; exact (h_snd_ne_zero p) this
      simp [hp, this]
    have : {p.1} ⊆ (E1 : Set S)ᶜ := by
      simp only [Set.singleton_subset_iff, Set.mem_compl_iff, Finset.mem_coe]; convert hp1
    replace : (Measure.map Prod.fst μ).real {p.1} = 0 := by
      rw [measureReal_eq_zero_iff]; exact measure_mono_null this hE1
    have hp : μ.real {p} = 0 := by contrapose! this; exact (h_fst_ne_zero p) this
    simp [hp, this]
  intro hyp ⟨s, u⟩ _ hw
  simp_rw [smul_eq_mul, H]
  change (w (s,u))⁻¹ * (μ.real {(s,u)}) = 1
  have : w (s,u) ≠ 0 := by exact hw
  field_simp [this]
  rw [hyp (s,u)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureMutualInfo_nonneg {μ : Measure (S × U)} [FiniteSupport μ] :
    0 ≤ (ProbabilityTheory.measureMutualInfo μ) := by
  by_cases hμ_fin : IsFiniteMeasure μ
  · rw [← measureMutualInfo_univ_smul μ]
    have := finiteSupport_of_mul (μ := μ) (μ Set.univ)⁻¹
    apply measureMutualInfo_nonneg_aux.1
  rw [measureMutualInfo_of_not_isFiniteMeasure hμ_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma measureMutualInfo_eq_zero_iff {μ : Measure (S × U)} [FiniteSupport μ]
    [IsZeroOrProbabilityMeasure μ] :
    (ProbabilityTheory.measureMutualInfo μ) = 0 ↔ ∀ p, μ.real {p} = (μ.map Prod.fst).real {p.1} * (μ.map Prod.snd).real {p.2} :=
  measureMutualInfo_nonneg_aux.2
end measureMutualInfo
end ProbabilityTheory
end MartonFile22
section MartonFile23
open Real MeasureTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace ProbabilityTheory.Kernel
variable {Ω S T U : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def entropy (κ : Kernel T S) (μ : Measure T) := μ[fun y ↦ (ProbabilityTheory.measureEntropy (κ y))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_zero_measure (κ : Kernel T S) : (ProbabilityTheory.Kernel.entropy κ ((0 : Measure T))) = 0 := by simp [entropy, measureEntropy_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_zero_kernel (μ : Measure T) : (ProbabilityTheory.Kernel.entropy ((0 : Kernel T S)) μ) = 0 := by simp [entropy, measureEntropy_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_congr {μ} {κ η : Kernel T S} (h : κ =ᵐ[μ] η) : (ProbabilityTheory.Kernel.entropy κ μ) = (ProbabilityTheory.Kernel.entropy η μ) := by
  simp_rw [entropy]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_nonneg (κ : Kernel T S) (μ : Measure T) :
    0 ≤ (ProbabilityTheory.Kernel.entropy κ μ) := integral_nonneg (fun _ ↦ measureEntropy_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_const (ν : Measure S) (μ : Measure T) :
    (ProbabilityTheory.Kernel.entropy (Kernel.const T ν) μ) = (μ Set.univ).toReal * (ProbabilityTheory.measureEntropy ν) := by
  simp [entropy, Measure.real]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteKernelSupport_of_const (ν : Measure S) [FiniteSupport ν] :
    FiniteKernelSupport (Kernel.const T ν) := by
  intro t
  use ν.pfrSupport
  simp [measure_compl_support ν]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteSupport_of_compProd' [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    {μ : Measure T} [IsFiniteMeasure μ] {κ : Kernel T S}
    [IsZeroOrMarkovKernel κ] [FiniteSupport μ] (hκ : FiniteKernelSupport κ) :
    FiniteSupport (μ ⊗ₘ κ) := by
  let A := μ.pfrSupport
  have hA := measure_compl_support μ
  rcases (local_support_of_finiteKernelSupport hκ A) with ⟨B, hB⟩
  use A ×ˢ B
  rw [Measure.ae_compProd_iff (by exact (Finset.finite_toSet _).measurableSet)]
  filter_upwards [ae_mem_support μ] with t ht
  filter_upwards [hB t ht] with s hs
  exact Finset.mk_mem_product ht hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteSupport_of_compProd
    [MeasurableSingletonClass S] [Countable T] [MeasurableSingletonClass T]
    {μ : Measure T} [IsFiniteMeasure μ] {κ : Kernel T S}
    [IsZeroOrMarkovKernel κ] [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    FiniteSupport (μ ⊗ₘ κ) := by
  have := hκ.isZeroOrMarkovKernel_mk
  rw [Measure.compProd_congr hκ.ae_eq_mk]
  exact finiteSupport_of_compProd' hκ.finiteKernelSupport_mk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma aefiniteKernelSupport_condDistrib
    [Nonempty S] [Countable S] [MeasurableSingletonClass S]
    [Countable T] [MeasurableSingletonClass T]
    (X : Ω → S) (Y : Ω → T) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) [FiniteRange X] :
    AEFiniteKernelSupport (condDistrib X Y μ) (μ.map Y) := by
  filter_upwards [condDistrib_ae_eq hX hY μ] with a ha
  rw [ha]
  exact finiteSupport_of_finiteRange.finite
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_le_log_card
   [MeasurableSingletonClass S]
   (κ : Kernel T S) (μ : Measure T) [Fintype S] [IsProbabilityMeasure μ] :
    (ProbabilityTheory.Kernel.entropy κ μ) ≤ log (Fintype.card S) := by
  refine (integral_mono_of_nonneg ?_ (integrable_const (log (Fintype.card S))) ?_).trans ?_
  · exact ae_of_all _ (fun _ ↦ measureEntropy_nonneg _)
  · exact ae_of_all _ (fun _ ↦ measureEntropy_le_log_card _)
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_eq_integral_sum (κ : Kernel T S) [IsZeroOrMarkovKernel κ] (μ : Measure T) :
    (ProbabilityTheory.Kernel.entropy κ μ) = μ[fun y ↦ ∑' x, negMulLog ((κ y).real {x})] := by
  simp_rw [entropy, measureEntropy_of_isProbabilityMeasure]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_snd_compProd_deterministic_of_injective [MeasurableSingletonClass U]
    (κ : Kernel T S) [IsMarkovKernel κ]
    (μ : Measure T) {f : T × S → U}
    (hf : ∀ t, Function.Injective (fun x ↦ f (t, x))) (hmes : Measurable f) :
    (ProbabilityTheory.Kernel.entropy (snd (κ ⊗ₖ deterministic f hmes)) μ) = (ProbabilityTheory.Kernel.entropy κ μ) := by
  have : ∀ t, snd (κ ⊗ₖ deterministic f hmes) t
      = map κ (fun x ↦ f (t, x)) t := by
    intro t
    ext s hs
    rw [snd_apply' _ _ hs, compProd_deterministic_apply, map_apply' _ (by fun_prop) _ hs]
    · rfl
    · exact measurable_snd hs
  simp_rw [entropy]
  congr with y
  convert measureEntropy_map_of_injective (κ y) _ (hmes.comp measurable_prodMk_left) (hf y)
  rw [this y, map_apply _ (by fun_prop)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_map_of_injective [MeasurableSingletonClass U]
    (κ : Kernel T S) (μ : Measure T) {f : S → U} (hf : Function.Injective f) (hmes : Measurable f) :
    (ProbabilityTheory.Kernel.entropy (map κ f) μ) = (ProbabilityTheory.Kernel.entropy κ μ) := by
  simp_rw [entropy, map_apply _ hmes, measureEntropy_map_of_injective _ _ hmes hf]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_map_swap [MeasurableSingletonClass S] [MeasurableSingletonClass U]
    (κ : Kernel T (S × U)) (μ : Measure T) :
    (ProbabilityTheory.Kernel.entropy (map κ Prod.swap) μ) = (ProbabilityTheory.Kernel.entropy κ μ) :=
  entropy_map_of_injective κ μ Prod.swap_injective measurable_swap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_swapRight [MeasurableSingletonClass S] [MeasurableSingletonClass U]
    (κ : Kernel T (S × U)) (μ : Measure T) :
    (ProbabilityTheory.Kernel.entropy (swapRight κ) μ) = (ProbabilityTheory.Kernel.entropy κ μ) := by
  rw [swapRight_eq, entropy_map_swap]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_comap [MeasurableSingletonClass T]
    {T' : Type*} [MeasurableSpace T'] [MeasurableSingletonClass T']
    (κ : Kernel T S) (μ : Measure T) (f : T' → T) (hf : MeasurableEmbedding f)
    (hf_range : Set.range f =ᵐ[μ] Set.univ)
    [IsFiniteMeasure μ] [IsFiniteMeasure (μ.comap f)] (hfμ : FiniteSupport (μ.comap f)) :
    (ProbabilityTheory.Kernel.entropy (comap κ f hf.measurable) (μ.comap f)) = (ProbabilityTheory.Kernel.entropy κ μ) := by
  classical
  rcases hfμ with ⟨A, (hA : ∀ᵐ x ∂μ.comap f, x ∈ A)⟩
  have : ∀ᵐ x ∂μ, x ∈ Finset.image f A := by
    change μ (Finset.image f A : Set T)ᶜ = 0
    simp only [Finset.coe_image, hf.injective.compl_image_eq, measure_union_null_iff]
    constructor
    · rwa [← Measure.comap_apply f hf.injective hf.measurableSet_image']
      exact MeasurableSet.compl (Finset.measurableSet A)
    exact ae_eq_univ.mp hf_range
  simp_rw [entropy]
  simp_rw [integral_eq_setIntegral hA, integral_eq_setIntegral this,
    setIntegral_finset _ .finset,
    Measure.comap_real_apply hf.injective hf.measurableSet_image' _ (.singleton _)]
  simp only [Set.image_singleton, smul_eq_mul]
  simp_rw [comap_apply]
  rw [← Finset.sum_image (f := fun x ↦ μ.real {x} * measureEntropy (κ x)) (g := f)]
  intro x _ y _ hxy
  exact hf.injective hxy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma FiniteSupport.comap_equiv [MeasurableSingletonClass T]
    {T' : Type*} [MeasurableSpace T']
    {μ : Measure T} (f : T' ≃ᵐ T) [FiniteSupport μ] :
    FiniteSupport (μ.comap f) := by
  classical
  let A := μ.pfrSupport
  have hA := measure_compl_support μ
  refine ⟨Finset.image f.symm A, ?_⟩
  change (Measure.comap (⇑f) μ) (A.image f.symm)ᶜ = 0
  rwa [Finset.coe_image, ← Set.image_compl_eq (MeasurableEquiv.bijective f.symm),
    Measure.comap_apply f (MeasurableEquiv.injective f),MeasurableEquiv.image_symm,
    MeasurableEquiv.image_preimage]
  · exact fun _ ↦ (MeasurableEquiv.measurableSet_image f).mpr
  · exact f.symm.measurableSet_image.mpr A.measurableSet.compl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_comap_equiv [MeasurableSingletonClass T]
    {T' : Type*} [MeasurableSpace T'] [MeasurableSingletonClass T']
    (κ : Kernel T S) {μ : Measure T} (f : T' ≃ᵐ T)
    [IsFiniteMeasure μ] [FiniteSupport μ] :
    (ProbabilityTheory.Kernel.entropy (comap κ f f.measurable) (μ.comap f)) = (ProbabilityTheory.Kernel.entropy κ μ) := by
  simp [entropy_comap, f.measurableEmbedding, FiniteSupport.comap_equiv f]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_comap_swap [MeasurableSingletonClass T]
    {T' : Type*} [MeasurableSpace T'] [MeasurableSingletonClass T']
    (κ : Kernel (T' × T) S) {μ : Measure (T' × T)} [IsFiniteMeasure μ] [FiniteSupport μ] :
    (ProbabilityTheory.Kernel.entropy (comap κ Prod.swap measurable_swap) (μ.comap Prod.swap)) = (ProbabilityTheory.Kernel.entropy κ μ) :=
  entropy_comap_equiv κ MeasurableEquiv.prodComm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_prodMkLeft_unit [MeasurableSingletonClass T]
    (κ : Kernel T S) {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ] :
    (ProbabilityTheory.Kernel.entropy (prodMkLeft Unit κ) (μ.map (Prod.mk ()))) = (ProbabilityTheory.Kernel.entropy κ μ) := by
  convert entropy_comap_equiv κ (.punitProd) (μ := μ)
  · rfl
  rw [← MeasurableEquiv.map_symm]
  congr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_compProd_aux [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    [MeasurableSingletonClass U] {μ} [IsFiniteMeasure μ] {κ : Kernel T S} [IsZeroOrMarkovKernel κ]
    {η : Kernel (T × S) U} [IsMarkovKernel η] [FiniteSupport μ] (hκ : FiniteKernelSupport κ)
    (hη : FiniteKernelSupport η) :
    (ProbabilityTheory.Kernel.entropy (κ ⊗ₖ η) μ) = (ProbabilityTheory.Kernel.entropy κ μ)
      + μ[fun t ↦ (ProbabilityTheory.Kernel.entropy (comap η (Prod.mk t) measurable_prodMk_left) ((κ t)))] := by
  rcases eq_zero_or_isMarkovKernel κ with rfl | hκ'
  · simp [entropy_zero_measure, entropy_zero_kernel]
  let A := μ.pfrSupport
  have hsum (F : T → ℝ) : ∫ (t : T), F t ∂μ = ∑ t ∈ A, (μ.real {t}) * (F t) := by
    rw [integral_eq_setIntegral (ae_mem_support μ), setIntegral_finset _ .finset]
    congr with t ht
  simp_rw [entropy, hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← mul_add]
  congr
  obtain ⟨B, hB⟩ := local_support_of_finiteKernelSupport hκ A
  obtain ⟨C, hC⟩ := local_support_of_finiteKernelSupport hη (A ×ˢ B)
  rw [integral_eq_setIntegral (hB t ht)]
  have hκη : ((κ ⊗ₖ η) t) (B ×ˢ C : Finset (S × U))ᶜ = 0 := by
    rw [Kernel.compProd_apply (Finset.measurableSet _).compl,
      lintegral_eq_setLIntegral (ae_iff.1 <| hB t ht), setLIntegral_eq_sum]
    apply Finset.sum_eq_zero
    intro s hs
    simpa using .inr <| measure_mono_null (by simp [*]) (hC (t, s) <| by simp [ht, hs])
  rw [measureEntropy_eq_sum hκη, measureEntropy_eq_sum (hB t ht),
    setIntegral_finset _ .finset,
    ← Finset.sum_add_distrib, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [measure_univ, inv_one, one_smul, coe_comap, Function.comp_apply, smul_eq_mul]
  have hts : (t, s) ∈ A ×ˢ B := by simp [ht, hs]
  rw [measureEntropy_eq_sum (hC (t, s) hts)]
  simp only [measure_univ, inv_one, one_smul]
  have : negMulLog ((κ t).real {s}) = ∑ u ∈ C, negMulLog ((κ t).real {s}) *
      ((comap η (Prod.mk t) measurable_prodMk_left) s).real {u} := by
    rw [← Finset.mul_sum]
    simp only [coe_comap, Function.comp_apply, sum_measureReal_singleton]
    suffices (η (t, s)).real ↑C = (η (t, s)).real Set.univ by simp [this]
    have := hC (t, s) hts
    rw [ae_iff, ← measureReal_eq_zero_iff] at this
    change (η (t, s)).real Cᶜ = 0 at this
    rw [← measureReal_add_measureReal_compl (s := C) _, this, add_zero]
    exact Finset.measurableSet C
  rw [this, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr with u
  have : ((κ ⊗ₖ η) t).real {(s, u)} = (κ t).real {s} * (η (t, s)).real {u} := by
    rw [measureReal_def, compProd_apply (.singleton _),
      lintegral_eq_setLIntegral (ae_iff.1 <| hB t ht), setLIntegral_eq_sum,
      Finset.sum_eq_single_of_mem s hs]
    · simp [measureReal_def, Set.preimage]
    intro b _ hbs
    simp [hbs, Set.preimage]
  rw [this, Kernel.comap_apply, negMulLog_mul, negMulLog, negMulLog]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_compProd' [MeasurableSingletonClass S] [Countable S] [MeasurableSingletonClass T]
    [Countable T] [MeasurableSingletonClass U] {μ}
    [IsFiniteMeasure μ] {κ : Kernel T S} [IsZeroOrMarkovKernel κ]
    {η : Kernel (T × S) U} [IsMarkovKernel η] [FiniteSupport μ]
    (hκ : FiniteKernelSupport κ) (hη : FiniteKernelSupport η) :
    (ProbabilityTheory.Kernel.entropy (κ ⊗ₖ η) μ) = (ProbabilityTheory.Kernel.entropy κ μ) + (ProbabilityTheory.Kernel.entropy η (μ ⊗ₘ κ)) := by
  rw [entropy_compProd_aux hκ hη]
  congr
  rw [entropy, Measure.integral_compProd]
  · simp_rw [entropy]
    congr
  · have := finiteSupport_of_compProd' hκ (μ := μ)
    exact integrable_of_finiteSupport (μ ⊗ₘ κ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_compProd [Countable S] [MeasurableSingletonClass S]
    [Countable T] [MeasurableSingletonClass T] [MeasurableSingletonClass U] {μ}
    [IsFiniteMeasure μ] {κ : Kernel T S} [IsZeroOrMarkovKernel κ]
    {η : Kernel (T × S) U} [IsMarkovKernel η] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η (μ ⊗ₘ κ)) :
    (ProbabilityTheory.Kernel.entropy (κ ⊗ₖ η) μ) = (ProbabilityTheory.Kernel.entropy κ μ) + (ProbabilityTheory.Kernel.entropy η (μ ⊗ₘ κ)) := by
  have := hκ.isZeroOrMarkovKernel_mk
  have := hη.isMarkovKernel_mk
  have h_meas_eq : μ ⊗ₘ hκ.mk = μ ⊗ₘ κ := Measure.compProd_congr hκ.ae_eq_mk.symm
  have h_ent1 : (ProbabilityTheory.Kernel.entropy (hκ.mk ⊗ₖ hη.mk) μ) = (ProbabilityTheory.Kernel.entropy (κ ⊗ₖ η) μ) := by
    refine entropy_congr <| compProd_congr_ae hκ.ae_eq_mk.symm ?_
    convert hη.ae_eq_mk.symm
  have h_ent2 : (ProbabilityTheory.Kernel.entropy (hκ.mk) μ) = (ProbabilityTheory.Kernel.entropy κ μ) := entropy_congr hκ.ae_eq_mk.symm
  have h_ent3 : (ProbabilityTheory.Kernel.entropy (hη.mk) (μ ⊗ₘ hκ.mk)) = (ProbabilityTheory.Kernel.entropy η (μ ⊗ₘ κ)) := by
    rw [h_meas_eq, entropy_congr hη.ae_eq_mk]
  rw [← h_ent1, ← h_ent2, ← h_ent3,
    entropy_compProd' hκ.finiteKernelSupport_mk hη.finiteKernelSupport_mk]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_deterministic [MeasurableSingletonClass S]
    [Countable T] [MeasurableSingletonClass T] (f : T → S) (μ : Measure T) :
    (ProbabilityTheory.Kernel.entropy (deterministic f .of_discrete) μ) = 0 := by
  simp_rw [entropy]
  convert integral_zero T ℝ
  apply measureEntropy_dirac
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_compProd_deterministic [Countable S] [MeasurableSingletonClass S]
    [Countable T] [MeasurableSingletonClass T] [MeasurableSingletonClass U]
    (κ : Kernel T S) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsFiniteMeasure μ] (f : T × S → U)
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (κ ⊗ₖ (deterministic f .of_discrete)) μ) = (ProbabilityTheory.Kernel.entropy κ μ) := by
  simp [entropy_deterministic, entropy_compProd hκ ((FiniteKernelSupport.deterministic f).aefiniteKernelSupport _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonempty_of_isMarkovKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] [Nonempty α] : Nonempty β :=
  (κ <| Classical.arbitrary _).nonempty_of_neZero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonempty_of_isProbabilityMeasure_of_isMarkovKernel
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] : Nonempty β := by
  have : Nonempty α := μ.nonempty_of_neZero
  exact nonempty_of_isMarkovKernel κ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma chain_rule [Countable S] [MeasurableSingletonClass S] [Countable T]
    [MeasurableSingletonClass T] [Countable U] [MeasurableSingletonClass U]
    {κ : Kernel T (S × U)} [IsZeroOrMarkovKernel κ] [hU : Nonempty U]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy κ μ) = (ProbabilityTheory.Kernel.entropy (fst κ) μ) + (ProbabilityTheory.Kernel.entropy (condKernel κ) (μ ⊗ₘ (fst κ))) := by
  conv_lhs => rw [disintegration κ]
  rw [entropy_compProd hκ.fst (aefiniteKernelSupport_of_cond _ hκ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma chain_rule' [Nonempty S] [Countable S] [MeasurableSingletonClass S] [Countable T]
    [MeasurableSingletonClass T] [Countable U] [MeasurableSingletonClass U]
    {κ : Kernel T (S × U)} [IsZeroOrMarkovKernel κ]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy κ μ) = (ProbabilityTheory.Kernel.entropy (snd κ) μ) + (ProbabilityTheory.Kernel.entropy (condKernel (swapRight κ)) (μ ⊗ₘ (snd κ))) := by
  rw [← entropy_swapRight, chain_rule hκ.swapRight]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_prodMkRight [Countable S] [MeasurableSingletonClass S] [Countable T]
    [MeasurableSingletonClass T]
    {κ : Kernel T S} {η : Kernel T U}
    [IsMarkovKernel κ] {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (prodMkRight S η) (μ ⊗ₘ κ)) = (ProbabilityTheory.Kernel.entropy η μ) := by
  have := finiteSupport_of_compProd hκ (μ := μ)
  simp [entropy, Measure.integral_compProd, integrable_of_finiteSupport]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_prodMkRight' [Countable S] [MeasurableSingletonClass S] [Countable T]
    [MeasurableSingletonClass T]
    {η : Kernel T U}
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] {ν : Measure S} [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    (ProbabilityTheory.Kernel.entropy (prodMkRight S η) (μ.prod ν)) = (ProbabilityTheory.Kernel.entropy η μ) := by
  rw [← entropy_prodMkRight (μ := μ) ((finiteKernelSupport_of_const ν).aefiniteKernelSupport _)]
  congr
  ext s hs
  simp_rw [Measure.prod_apply hs, Measure.compProd_apply hs, Kernel.const_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_prodMkLeft [Countable S] [MeasurableSingletonClass S] [Countable T]
    [MeasurableSingletonClass T] {η : Kernel T U}
    {ν : Measure S} [IsProbabilityMeasure ν] {μ : Measure T} [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] [FiniteSupport ν] :
    (ProbabilityTheory.Kernel.entropy (prodMkLeft S η) (ν.prod μ)) = (ProbabilityTheory.Kernel.entropy η μ) := by
  simp_rw [entropy, prodMkLeft_apply]
  have := finiteSupport_of_prod (μ := ν) (ν := μ)
  rw [integral_prod]
  swap; · exact integrable_of_finiteSupport (ν.prod μ)
  simp
variable [Countable S] [MeasurableSingletonClass S] [Countable T]
    [MeasurableSingletonClass T] [Countable U] [MeasurableSingletonClass U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_prod {κ : Kernel T S} {η : Kernel T U} [IsMarkovKernel κ] [IsMarkovKernel η]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    (ProbabilityTheory.Kernel.entropy (κ ×ₖ η) μ) = (ProbabilityTheory.Kernel.entropy κ μ) + (ProbabilityTheory.Kernel.entropy η μ) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [entropy_zero_measure, entropy_zero_kernel]
  have : Nonempty U := nonempty_of_isProbabilityMeasure_of_isMarkovKernel μ η
  rw [chain_rule (hκ.prod hη), fst_prod,
    entropy_congr (condKernel_prod_ae_eq _ _), entropy_prodMkRight hκ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_map_le
    {κ : Kernel T S} [IsZeroOrMarkovKernel κ] {μ : Measure T} [IsZeroOrProbabilityMeasure μ]
    (f : S → U) [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (map κ f) μ) ≤ (ProbabilityTheory.Kernel.entropy κ μ) := by
  rcases eq_zero_or_isMarkovKernel κ with rfl | hκ'
  · simp [entropy_zero_measure, entropy_zero_kernel]
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [entropy_zero_measure, entropy_zero_kernel]
  have : Nonempty S := nonempty_of_isProbabilityMeasure_of_isMarkovKernel μ κ
  have : (ProbabilityTheory.Kernel.entropy κ μ) = (ProbabilityTheory.Kernel.entropy (map κ (fun x ↦ (x, f x))) μ) := by
    refine (entropy_map_of_injective κ μ (f := fun x ↦ (x, f x)) ?_ (by fun_prop)).symm
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact hxy.1
  rw [this, chain_rule' hκ.map]
  simp_rw [snd_map_prod κ measurable_id', le_add_iff_nonneg_right]
  exact entropy_nonneg _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_of_map_eq_of_map {κ : Kernel T S} {η : Kernel T U}
    [IsZeroOrMarkovKernel κ] [IsZeroOrMarkovKernel η]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] (f : S → U) (g : U → S)
    (h1 : η = map κ f) (h2 : κ = map η g)
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    (ProbabilityTheory.Kernel.entropy κ μ) = (ProbabilityTheory.Kernel.entropy η μ) := by
  refine le_antisymm ?_ ?_
  · rw [h2]; exact entropy_map_le g hη
  · rw [h1]; exact entropy_map_le f hκ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_snd_le {κ : Kernel T (S × U)} [IsZeroOrMarkovKernel κ]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) ≤ (ProbabilityTheory.Kernel.entropy κ μ) := by
  rw [snd_eq]
  exact entropy_map_le _ hκ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_fst_le (κ : Kernel T (S × U)) [IsZeroOrMarkovKernel κ]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (fst κ) μ) ≤ (ProbabilityTheory.Kernel.entropy κ μ) := by
  rw [fst_eq]
  exact entropy_map_le _ hκ
end ProbabilityTheory.Kernel
end MartonFile23
section MartonFile24
open Function MeasureTheory Real
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace ProbabilityTheory.Kernel
variable {Ω S T U V : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
  {κ : Kernel T S} {μ : Measure T} {X : Ω → S} {Y : Ω → U}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def mutualInfo (κ : Kernel T (S × U)) (μ : Measure T) : ℝ :=
  (ProbabilityTheory.Kernel.entropy (fst κ) μ) + (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.entropy κ μ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_def (κ : Kernel T (S × U)) (μ : Measure T) :
    (ProbabilityTheory.Kernel.mutualInfo κ μ) = (ProbabilityTheory.Kernel.entropy (fst κ) μ) + (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.entropy κ μ) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_zero_measure (κ : Kernel T (S × U)) : (ProbabilityTheory.Kernel.mutualInfo κ ((0 : Measure T))) = 0 := by
  simp [entropy_zero_measure, entropy_zero_kernel, mutualInfo]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_zero_kernel (μ : Measure T) : (ProbabilityTheory.Kernel.mutualInfo ((0 : Kernel T (S × U))) μ) = 0 := by
  simp [entropy_zero_measure, entropy_zero_kernel, mutualInfo]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_congr {κ η : Kernel T (S × U)} {μ : Measure T} (h : κ =ᵐ[μ] η) :
    (ProbabilityTheory.Kernel.mutualInfo κ μ) = (ProbabilityTheory.Kernel.mutualInfo η μ) := by
  rw [mutualInfo, mutualInfo]
  have h1 : fst κ =ᵐ[μ] fst η := by
    filter_upwards [h] with t ht
    rw [fst_apply, ht, fst_apply]
  have h2 : snd κ =ᵐ[μ] snd η := by
    filter_upwards [h] with t ht
    rw [snd_apply, ht, snd_apply]
  rw [entropy_congr h1, entropy_congr h2, entropy_congr h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma compProd_assoc' (ξ : Kernel T S) [IsSFiniteKernel ξ]
    (κ : Kernel (T × S) U) [IsSFiniteKernel κ] (η : Kernel (T × S × U) V) [IsSFiniteKernel η] :
    map ((ξ ⊗ₖ κ) ⊗ₖ η) MeasurableEquiv.prodAssoc
      = ξ ⊗ₖ (κ ⊗ₖ (comap η MeasurableEquiv.prodAssoc MeasurableEquiv.prodAssoc.measurable)) := by
  ext x s hs
  rw [map_apply' _ (by fun_prop) _ hs,
    compProd_apply (MeasurableEquiv.prodAssoc.measurable hs),
    compProd_apply hs, lintegral_compProd]
  swap; · exact measurable_kernel_prodMk_left' (MeasurableEquiv.prodAssoc.measurable hs) _
  congr with a
  rw [compProd_apply]
  swap; · exact measurable_prodMk_left hs
  congr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Measure.compProd_compProd (μ : Measure T)
    (ξ : Kernel T S) [IsSFiniteKernel ξ] (κ : Kernel (T × S) U) [IsSFiniteKernel κ] :
    μ ⊗ₘ (ξ ⊗ₖ κ) = (μ ⊗ₘ ξ ⊗ₘ κ).map MeasurableEquiv.prodAssoc := by
  by_cases hμ : SFinite μ; swap
  · simp [Measure.compProd_of_not_sfinite _ _ hμ]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply MeasurableEquiv.prodAssoc.measurable hs,
    Measure.compProd_apply (MeasurableEquiv.prodAssoc.measurable hs),
    Measure.lintegral_compProd]
  swap; · exact measurable_kernel_prodMk_left (MeasurableEquiv.prodAssoc.measurable hs)
  congr with a
  rw [compProd_apply (measurable_prodMk_left hs)]
  congr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Measure.compProd_compProd' (μ : Measure T)
    (ξ : Kernel T S) [IsSFiniteKernel ξ] (κ : Kernel (T × S) U) [IsSFiniteKernel κ] :
    μ ⊗ₘ (ξ ⊗ₖ κ) = (μ ⊗ₘ ξ ⊗ₘ κ).comap
      (MeasurableEquiv.prodAssoc.symm : T × S × U ≃ᵐ (T × S) × U) := by
  rw [MeasurableEquiv.comap_symm, Measure.compProd_compProd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Measure.compProd_compProd'' (μ : Measure T)
    (ξ : Kernel T S) [IsSFiniteKernel ξ] (κ : Kernel (T × S) U) [IsSFiniteKernel κ] :
    μ ⊗ₘ ξ ⊗ₘ κ = Measure.comap MeasurableEquiv.prodAssoc (μ ⊗ₘ (ξ ⊗ₖ κ)) := by
  rw [Measure.compProd_compProd, ← MeasurableEquiv.map_symm, Measure.map_map]
  · simp
  · exact MeasurableEquiv.prodAssoc.symm.measurable
  · exact MeasurableEquiv.prodAssoc.measurable
section
variable [MeasurableSingletonClass S] [MeasurableSingletonClass U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_swapRight
    (κ : Kernel T (S × U)) (μ : Measure T) :
    (ProbabilityTheory.Kernel.mutualInfo (swapRight κ) μ) = (ProbabilityTheory.Kernel.mutualInfo κ μ) := by
  rw [mutualInfo, fst_swapRight, snd_swapRight, entropy_swapRight, add_comm]
  rfl
variable [MeasurableSingletonClass T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_nonneg' {κ : Kernel T (S × U)} {μ : Measure T} [IsFiniteMeasure μ]
    [FiniteSupport μ] (hκ : FiniteKernelSupport κ) :
    0 ≤ (ProbabilityTheory.Kernel.mutualInfo κ μ) := by
  simp_rw [mutualInfo, entropy, integral_eq_setIntegral (ae_mem_support μ),
    setIntegral_finset _ .finset, smul_eq_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [← mul_add, ← mul_sub, fst_apply, snd_apply]
  have (x : T) : FiniteSupport (κ x) := ⟨hκ x⟩
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg measureMutualInfo_nonneg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_nonneg [Countable T] {κ : Kernel T (S × U)} {μ : Measure T} [IsFiniteMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    0 ≤ (ProbabilityTheory.Kernel.mutualInfo κ μ) := by
  rw [mutualInfo_congr hκ.ae_eq_mk]
  exact mutualInfo_nonneg' hκ.finiteKernelSupport_mk
variable [Countable S] [Countable T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_compProd
    {κ : Kernel T S} [IsZeroOrMarkovKernel κ]
    {η : Kernel (T × S) U} [IsMarkovKernel η] {μ : Measure T} [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η (μ ⊗ₘ κ)) :
    (ProbabilityTheory.Kernel.mutualInfo (κ ⊗ₖ η) μ) = (ProbabilityTheory.Kernel.entropy κ μ) + (ProbabilityTheory.Kernel.entropy (snd (κ ⊗ₖ η)) μ) - (ProbabilityTheory.Kernel.entropy (κ ⊗ₖ η) μ) := by
  rw [mutualInfo, entropy_compProd hκ hη, fst_compProd]
variable [Countable U]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_eq_fst_sub [Nonempty S] {κ : Kernel T (S × U)} [IsZeroOrMarkovKernel κ]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.mutualInfo κ μ) = (ProbabilityTheory.Kernel.entropy (fst κ) μ) - (ProbabilityTheory.Kernel.entropy (condKernel (swapRight κ)) (μ ⊗ₘ (snd κ))) := by
  rw [mutualInfo, chain_rule' hκ]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_prod {κ : Kernel T S} {η : Kernel T U}
    [IsZeroOrMarkovKernel κ] [IsZeroOrMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    (ProbabilityTheory.Kernel.mutualInfo (κ ×ₖ η) μ) = 0 := by
  rcases eq_zero_or_isMarkovKernel κ with rfl | hκ'
  · simp [mutualInfo_zero_measure, mutualInfo_zero_kernel, entropy_zero_measure, entropy_zero_kernel]
  rcases eq_zero_or_isMarkovKernel η with rfl | hη'
  · simp [mutualInfo_zero_measure, mutualInfo_zero_kernel, entropy_zero_measure, entropy_zero_kernel]
  rw [mutualInfo, snd_prod, fst_prod, entropy_prod hκ hη, sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mutualInfo_eq_snd_sub [Nonempty U]
    {κ : Kernel T (S × U)} [IsZeroOrMarkovKernel κ]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.mutualInfo κ μ) = (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.entropy (condKernel κ) (μ ⊗ₘ (fst κ))) := by
  rw [mutualInfo, chain_rule hκ]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_condKernel_le_entropy_fst [Nonempty S]
    (κ : Kernel T (S × U)) [IsZeroOrMarkovKernel κ]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (condKernel (swapRight κ)) (μ ⊗ₘ (snd κ))) ≤ (ProbabilityTheory.Kernel.entropy (fst κ) μ) := by
  rw [← sub_nonneg, ← mutualInfo_eq_fst_sub hκ]
  exact mutualInfo_nonneg hκ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_condKernel_le_entropy_snd [Nonempty U]
    {κ : Kernel T (S × U)} [IsZeroOrMarkovKernel κ]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (condKernel κ) (μ ⊗ₘ (fst κ))) ≤ (ProbabilityTheory.Kernel.entropy (snd κ) μ) := by
  rw [← sub_nonneg, ← mutualInfo_eq_snd_sub hκ]
  exact mutualInfo_nonneg hκ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_snd_sub_mutualInfo_le_entropy_map_of_injective {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (κ : Kernel T (S × U)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    (f : S × U → V) (hfi : ∀ x, Injective (fun y ↦ f (x, y))) [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (snd κ) μ) - (ProbabilityTheory.Kernel.mutualInfo κ μ) ≤ (ProbabilityTheory.Kernel.entropy (map κ f) μ) := by
  rcases eq_zero_or_isMarkovKernel κ with rfl | hκ'
  · simp [mutualInfo_zero_measure, mutualInfo_zero_kernel, entropy_zero_measure, entropy_zero_kernel]
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ'
  · simp [mutualInfo_zero_measure, mutualInfo_zero_kernel, entropy_zero_measure, entropy_zero_kernel]
  have : Nonempty (S × U) := nonempty_of_isProbabilityMeasure_of_isMarkovKernel μ κ
  inhabit (S × U)
  have : Nonempty U := ⟨(default : S × U).2⟩
  have : Nonempty V := ⟨f default⟩
  rw [mutualInfo_eq_snd_sub hκ]
  have hf : Measurable f := by fun_prop
  ring_nf
  calc
    (ProbabilityTheory.Kernel.entropy (condKernel κ) (μ ⊗ₘ fst κ)) = (ProbabilityTheory.Kernel.entropy (snd ((condKernel κ) ⊗ₖ
        (deterministic (fun x : (T × S) × U ↦ f (x.1.2, x.2))
        .of_discrete))) (μ ⊗ₘ fst κ)) := by
      symm
      apply entropy_snd_compProd_deterministic_of_injective _ _ (fun t ↦ hfi t.2)
    _ = (ProbabilityTheory.Kernel.entropy (condKernel (map κ (fun p ↦ (p.1, f p)))) (μ ⊗ₘ fst κ)) := entropy_congr (condKernel_map_prodMk_left κ μ f).symm
    _ = (ProbabilityTheory.Kernel.entropy (condKernel (map κ (fun p ↦ (p.1, f p)))) (μ ⊗ₘ fst (map κ (fun p ↦ (p.1, f p))))) := by
        congr 2 with x
        rw [fst_map_prod _ hf, fst_apply, map_apply _ measurable_fst]
    _ ≤ (ProbabilityTheory.Kernel.entropy (snd (map κ (fun p ↦ (p.1, f p)))) μ) :=
      entropy_condKernel_le_entropy_snd hκ.map
    _ = (ProbabilityTheory.Kernel.entropy (map κ f) μ) := by rw [snd_map_prod _ measurable_fst]
end
section
variable [Countable S] [MeasurableSingletonClass S]
  [Countable T] [MeasurableSingletonClass T]
  [Countable U] [MeasurableSingletonClass U]
  [Countable V] [MeasurableSingletonClass V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_reverse {κ : Kernel T (S × U × V)} [IsZeroOrMarkovKernel κ]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy (reverse κ) μ) = (ProbabilityTheory.Kernel.entropy κ μ) := by
  refine le_antisymm ?_ ?_
  · simpa [reverse_eq] using entropy_map_le (fun p ↦ (p.2.2, p.2.1, p.1)) hκ
  · conv_lhs => rw [← reverse_reverse κ]
    have := markov0_reverse κ
    simpa [reverse_eq] using entropy_map_le (fun p ↦ (p.2.2, p.2.1, p.1)) hκ.reverse
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsZeroOrProbabilityMeasure.compProd
    {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    (μ : Measure α) [IsZeroOrProbabilityMeasure μ] (κ : Kernel α β)
    [IsZeroOrMarkovKernel κ] : IsZeroOrProbabilityMeasure (μ ⊗ₘ κ) := by
  rcases eq_zero_or_isMarkovKernel κ with rfl | hκ
  · simp only [Measure.compProd_zero_right]; infer_instance
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp only [Measure.compProd_zero_left]; infer_instance
  infer_instance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_condKernel_compProd_triple [Nonempty V] (ξ : Kernel T S) [IsZeroOrMarkovKernel ξ]
    (κ : Kernel (T × S) U) [IsMarkovKernel κ] (η : Kernel (T × S × U) V) [IsMarkovKernel η]
    (μ : Measure T) :
    (ProbabilityTheory.Kernel.entropy (condKernel (ξ ⊗ₖ κ ⊗ₖ η)) (μ ⊗ₘ (ξ ⊗ₖ κ))) = (ProbabilityTheory.Kernel.entropy η (μ ⊗ₘ (ξ ⊗ₖ κ))) :=
  entropy_congr (condKernel_compProd_ae_eq (ξ ⊗ₖ κ) η μ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_submodular_compProd {ξ : Kernel T S} [IsZeroOrMarkovKernel ξ]
    {κ : Kernel (T × S) U} [IsZeroOrMarkovKernel κ] {η : Kernel (T × S × U) V} [IsMarkovKernel η]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ (μ ⊗ₘ ξ))
    (hη : AEFiniteKernelSupport η (μ ⊗ₘ (ξ ⊗ₖ κ))) (hξ : AEFiniteKernelSupport ξ μ) :
    (ProbabilityTheory.Kernel.entropy η (μ ⊗ₘ (ξ ⊗ₖ κ)))
      ≤ (ProbabilityTheory.Kernel.entropy (snd (κ ⊗ₖ (comap η MeasurableEquiv.prodAssoc MeasurableEquiv.prodAssoc.measurable))) (μ ⊗ₘ ξ)) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [entropy_zero_measure, entropy_zero_kernel]
  rcases eq_zero_or_isMarkovKernel ξ with rfl | hξ'
  · simp [entropy_zero_measure, entropy_zero_kernel]
  have : Nonempty S := nonempty_of_isProbabilityMeasure_of_isMarkovKernel μ ξ
  have : Nonempty T := μ.nonempty_of_neZero
  rcases eq_zero_or_isMarkovKernel κ with rfl | hκ'
  · simp [entropy_zero_measure, entropy_zero_kernel]
  have : Nonempty U := nonempty_of_isMarkovKernel κ
  rcases eq_zero_or_isMarkovKernel η with rfl | hκ'
  · simp [entropy_zero_measure, entropy_zero_kernel]
  have : Nonempty V := nonempty_of_isMarkovKernel η
  have h_meas := (MeasurableEquiv.prodAssoc : (T × S) × U ≃ᵐ T × S × U).measurable
  have : FiniteSupport (μ ⊗ₘ ξ) := finiteSupport_of_compProd hξ
  have : FiniteSupport (μ ⊗ₘ (ξ ⊗ₖ κ)) := finiteSupport_of_compProd (hξ.compProd hκ)
  have h := entropy_condKernel_le_entropy_snd
    (κ := κ ⊗ₖ (comap η MeasurableEquiv.prodAssoc h_meas)) (μ := μ ⊗ₘ ξ) ?_
  · simp only [fst_compProd] at h
    have : condKernel (κ ⊗ₖ comap η ↑MeasurableEquiv.prodAssoc h_meas)
        =ᵐ[μ ⊗ₘ ξ ⊗ₘ κ] comap η ↑MeasurableEquiv.prodAssoc h_meas := by
      exact condKernel_compProd_ae_eq κ (comap η _ MeasurableEquiv.prodAssoc.measurable) (μ ⊗ₘ ξ)
    rwa [entropy_congr this, Measure.compProd_compProd'', entropy_comap_equiv] at h
  · refine (hκ.compProd ?_)
    convert hη.comap_equiv MeasurableEquiv.prodAssoc
    exact Measure.compProd_compProd'' _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_compProd_triple_add_entropy_le {ξ : Kernel T S} [IsZeroOrMarkovKernel ξ]
    {κ : Kernel (T × S) U} [IsMarkovKernel κ]
    {η : Kernel (T × S × U) V} [IsMarkovKernel η]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ (μ ⊗ₘ ξ))
    (hη : AEFiniteKernelSupport η (μ ⊗ₘ (ξ ⊗ₖ κ))) (hξ : AEFiniteKernelSupport ξ μ) :
    (ProbabilityTheory.Kernel.entropy ((ξ ⊗ₖ κ) ⊗ₖ η) μ) + (ProbabilityTheory.Kernel.entropy ξ μ)
      ≤ (ProbabilityTheory.Kernel.entropy (ξ ⊗ₖ snd (κ ⊗ₖ comap η MeasurableEquiv.prodAssoc MeasurableEquiv.prodAssoc.measurable)) μ) + (ProbabilityTheory.Kernel.entropy (ξ ⊗ₖ κ) μ) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [entropy_zero_measure, entropy_zero_kernel]
  rcases eq_zero_or_isMarkovKernel ξ with rfl | hξ'
  · simp [entropy_zero_measure, entropy_zero_kernel]
  have : Nonempty S := nonempty_of_isProbabilityMeasure_of_isMarkovKernel μ ξ
  have : Nonempty T := μ.nonempty_of_neZero
  have : Nonempty U := nonempty_of_isMarkovKernel κ
  have : Nonempty V := nonempty_of_isMarkovKernel η
  rw [chain_rule, chain_rule (κ := ξ ⊗ₖ snd (κ ⊗ₖ comap η MeasurableEquiv.prodAssoc
    MeasurableEquiv.prodAssoc.measurable))]
  · simp only [fst_compProd, entropy_condKernel_compProd_triple]
    calc (ProbabilityTheory.Kernel.entropy (ξ ⊗ₖ κ) μ) + (ProbabilityTheory.Kernel.entropy η (μ ⊗ₘ (ξ ⊗ₖ κ))) + (ProbabilityTheory.Kernel.entropy ξ μ)
      = (ProbabilityTheory.Kernel.entropy ξ μ) + (ProbabilityTheory.Kernel.entropy (ξ ⊗ₖ κ) μ) + (ProbabilityTheory.Kernel.entropy η (μ ⊗ₘ (ξ ⊗ₖ κ))) := by abel
    _ ≤ (ProbabilityTheory.Kernel.entropy ξ μ) + (ProbabilityTheory.Kernel.entropy (ξ ⊗ₖ κ) μ)
      + (ProbabilityTheory.Kernel.entropy (condKernel (ξ ⊗ₖ snd (κ ⊗ₖ comap η MeasurableEquiv.prodAssoc _))) (μ ⊗ₘ ξ)) := by
        refine add_le_add le_rfl ?_
        refine (entropy_submodular_compProd hκ hη hξ).trans_eq ?_
        refine entropy_congr ?_
        exact (condKernel_compProd_ae_eq _ _ _).symm
    _ = (ProbabilityTheory.Kernel.entropy ξ μ) + (ProbabilityTheory.Kernel.entropy (condKernel (ξ ⊗ₖ snd (κ ⊗ₖ comap η MeasurableEquiv.prodAssoc _))) (μ ⊗ₘ ξ)) +
          (ProbabilityTheory.Kernel.entropy (ξ ⊗ₖ κ) μ) := by abel
  · refine hξ.compProd ?_
    refine AEFiniteKernelSupport.snd ?_
    refine hκ.compProd ?_
    convert hη.comap_equiv MeasurableEquiv.prodAssoc
    exact Measure.compProd_compProd'' _ _ _
  · exact (hξ.compProd hκ).compProd hη
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_triple_add_entropy_le' {κ : Kernel T (S × U × V)} [IsZeroOrMarkovKernel κ]
    {μ : Measure T} [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy κ μ) + (ProbabilityTheory.Kernel.entropy (fst κ) μ) ≤ (ProbabilityTheory.Kernel.entropy (deleteMiddle κ) μ) + (ProbabilityTheory.Kernel.entropy (deleteRight κ) μ) := by
  rcases eq_zero_or_isMarkovKernel κ with rfl | hκ'
  · simp [entropy_zero_measure, entropy_zero_kernel, deleteMiddle_zero, deleteRight_zero]
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [entropy_zero_measure, entropy_zero_kernel]
  have : Nonempty (S × U × V) := nonempty_of_isProbabilityMeasure_of_isMarkovKernel μ κ
  inhabit (S × U × V)
  have : Nonempty U := ⟨(default : S × U × V).2.1⟩
  have : Nonempty V := ⟨(default : S × U × V).2.2⟩
  set κ' := map κ MeasurableEquiv.prodAssoc.symm with hκ'_def
  set ξ := fst (fst κ') with ξ_def
  let κ'' := condKernel (fst κ')
  let η := condKernel κ'
  have hξ_eq : ξ = fst κ := by
    rw [ξ_def, hκ'_def, fst_eq, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
     fst_eq, map_map _ (by fun_prop) (by fun_prop), map_map _ (by fun_prop) (by fun_prop), fst_eq]
    rfl
  have h_compProd_eq : ξ ⊗ₖ κ'' = fst κ' := (disintegration (fst κ')).symm
  have h_compProd_triple_eq : (ξ ⊗ₖ κ'') ⊗ₖ η = κ' := by
    rw [h_compProd_eq]
    exact (disintegration κ').symm
  have h_compProd_triple_eq' :
      ξ ⊗ₖ (κ'' ⊗ₖ comap η MeasurableEquiv.prodAssoc MeasurableEquiv.prodAssoc.measurable)
        = κ := by
    rw [← compProd_assoc', h_compProd_triple_eq,hκ'_def, map_map _ (by fun_prop) (by fun_prop)]
    simp
  have h := entropy_compProd_triple_add_entropy_le (ξ := ξ) (κ := κ'') (η := η) (μ := μ) ?_ ?_ ?_
  rotate_left
  · exact aefiniteKernelSupport_of_cond _ hκ.map.fst
  · rw [h_compProd_eq]
    apply aefiniteKernelSupport_of_cond
    exact hκ.map
  · exact hκ.map.fst.fst
  rw [← hξ_eq]
  have h_right : deleteRight κ = fst κ' := by
    rw [hκ'_def, deleteRight_eq, fst_eq, map_map _ (by fun_prop) (by fun_prop)]
    congr
  have h_middle : deleteMiddle κ
      = ξ ⊗ₖ snd
        (κ'' ⊗ₖ comap η MeasurableEquiv.prodAssoc MeasurableEquiv.prodAssoc.measurable) := by
    rw [← deleteMiddle_compProd, h_compProd_triple_eq']
  have hκ : (ProbabilityTheory.Kernel.entropy κ μ) = (ProbabilityTheory.Kernel.entropy κ' μ) := by
    rw [hκ'_def, entropy_map_of_injective _ _ _ (by fun_prop)]
    exact MeasurableEquiv.prodAssoc.symm.injective
  rw [h_right, h_middle, hκ, ← h_compProd_triple_eq, fst_compProd]
  · exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma entropy_triple_add_entropy_le (κ : Kernel T (S × U × V)) [IsZeroOrMarkovKernel κ]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) :
    (ProbabilityTheory.Kernel.entropy κ μ) + (ProbabilityTheory.Kernel.entropy (snd (snd κ)) μ) ≤ (ProbabilityTheory.Kernel.entropy (deleteMiddle κ) μ) + (ProbabilityTheory.Kernel.entropy (snd κ) μ) := by
  have h2 : fst (reverse κ) = snd (snd κ) := by
    rw [fst_eq, reverse_eq, snd_eq, map_map _ (by fun_prop) (by fun_prop), snd_eq,
      map_map _ (by fun_prop) (by fun_prop)]
    congr
  rw [← entropy_reverse hκ, ← h2]
  have := markov0_reverse κ
  refine (entropy_triple_add_entropy_le' (κ := reverse κ) (μ:= μ) hκ.reverse).trans ?_
  refine add_le_add ?_ ?_
  · rw [← entropy_swapRight]
    simp [swapRight_deleteMiddle_reverse, swapRight_deleteRight_reverse, swapRight_snd_reverse]
  · rw [← entropy_swapRight]
    simp [swapRight_deleteMiddle_reverse, swapRight_deleteRight_reverse, swapRight_snd_reverse]
end
end ProbabilityTheory.Kernel
end MartonFile24
section MartonFile25
open Function MeasureTheory Measure Set
open scoped ENNReal
namespace ProbabilityTheory
universe uΩ uS uT uU
variable {Ω : Type uΩ} {S : Type uS} {T : Type uT} [mΩ : MeasurableSpace Ω]
  {X : Ω → S} {Y : Ω → T} {μ : Measure Ω} {H : Set S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure IsUniform (H : Set S) (X : Ω → S) (μ : Measure Ω := by volume_tac) : Prop where
  eq_of_mem ⦃x⦄ (hx : x ∈ H) ⦃y⦄ (hy : y ∈ H) : μ (X ⁻¹' {x}) = μ (X ⁻¹' {y})
  measure_preimage_compl : μ (X ⁻¹' Hᶜ) = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isUniform_uniformOn [MeasurableSingletonClass Ω] {A : Set Ω} :
    IsUniform A id (uniformOn A) := by
  constructor
  · intro x hx y hy
    have h'x : {x} ∩ A = {x} := by ext y; simp (config := {contextual := true}) [hx]
    have h'y : {y} ∩ A = {y} := by ext y; simp (config := {contextual := true}) [hy]
    simp [uniformOn, cond, h'x, h'y]
  · exact uniformOn_apply_eq_zero (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_isUniform [MeasurableSpace S] [MeasurableSingletonClass S]
    (H : Finset S) (h : H.Nonempty) :
    ∃ (Ω : Type uS) (_ : MeasurableSpace Ω) (X : Ω → S) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧ Measurable X ∧ IsUniform H X μ ∧ (∀ ω, X ω ∈ H) ∧ FiniteRange X := by
  refine ⟨H, Subtype.instMeasurableSpace, fun x ↦ x, (Finset.card H : ℝ≥0∞)⁻¹ • ∑ i, .dirac i, ?_,
    measurable_subtype_coe, ⟨?_, ?_⟩, fun x ↦ x.2, ?_⟩
  · constructor
    simp only [Finset.univ_eq_attach, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      measure_univ, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [ENNReal.inv_mul_cancel]
    · simpa using h.ne_empty
    · simp
  · intro x hx y hy
    simp only [Finset.univ_eq_attach, Measure.smul_apply, Measure.coe_finsetSum,
      Finset.sum_apply, Measure.dirac_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨x, hx⟩, Finset.sum_eq_single ⟨y, hy⟩]
    · simp
    · rintro ⟨b, bH⟩ _hb h'b
      simp only [ne_eq, Subtype.mk.injEq] at h'b
      simp [h'b]
    · simp
    · rintro ⟨b, bH⟩ _hb h'b
      simp only [ne_eq, Subtype.mk.injEq] at h'b
      simp [h'b]
    · simp
  · simp
  · apply finiteRange_of_finset _ H _
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.comp [DecidableEq T] {H : Finset S} (h : IsUniform H X μ) {f : S → T}
    (hf : Injective f) : IsUniform (Finset.image f H) (f ∘ X) μ where
  eq_of_mem := by
    intro x hx y hy
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨x, hx, rfl⟩
    rcases hy with ⟨y, hy, rfl⟩
    have A z : f ⁻¹' {f z} = {z} := by ext; simp [hf.eq_iff]
    simp [preimage_comp, A, h.eq_of_mem hx hy]
  measure_preimage_compl := by simpa [preimage_comp, hf] using h.measure_preimage_compl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_isUniform_measureSpace {S : Type uS} [MeasurableSpace S]
    [MeasurableSingletonClass S] (H : Finset S) (h : H.Nonempty) :
    ∃ (Ω : Type uS) (mΩ : MeasureSpace Ω) (U : Ω → S),
    IsProbabilityMeasure (ℙ : Measure Ω) ∧ Measurable U ∧ IsUniform H U ∧ (∀ ω : Ω, U ω ∈ H) ∧
      FiniteRange U := by
  rcases exists_isUniform H h with ⟨Ω, mΩ, X, μ, hμ, Xmeas, Xunif, Xmem, Xfin⟩
  exact ⟨Ω, ⟨μ⟩, X, hμ, Xmeas, Xunif, Xmem, Xfin⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_isUniform_measureSpace' {S : Type uS} [MeasurableSpace S]
    [MeasurableSingletonClass S] (H : Set S) (hH : H.Finite) (h'H : H.Nonempty) :
    ∃ (Ω : Type uS) (mΩ : MeasureSpace Ω) (U : Ω → S),
    IsProbabilityMeasure (ℙ : Measure Ω) ∧ Measurable U ∧ IsUniform H U
      ∧ (∀ ω, U ω ∈ H) ∧ FiniteRange U := by
  set Hf := hH.toFinset
  have hHf : Hf.Nonempty := by simpa [Hf] using h'H
  obtain ⟨Ω, mΩ, U, hμ, hmes, hunif, hrange, hfin⟩ := exists_isUniform_measureSpace Hf hHf
  simp only [Finite.coe_toFinset, Finite.mem_toFinset, Hf] at hunif hrange
  exact ⟨Ω, mΩ, U, hμ, hmes, hunif, hrange, hfin⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.ae_mem (h : IsUniform H X μ) : ∀ᵐ ω ∂μ, X ω ∈ H := h.measure_preimage_compl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.nonempty {H : Finset S} (h : IsUniform H X μ) [hμ : NeZero μ] : H.Nonempty := by
  rcases Finset.eq_empty_or_nonempty H with rfl|h'
  · simpa [hμ.out] using h.measure_preimage_compl
  · exact h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.measure_preimage_of_nmem (h : IsUniform H X μ) {s : S} (hs : s ∉ H) :
    μ (X ⁻¹' {s}) = 0 := by
  apply le_antisymm ((measure_mono _).trans h.measure_preimage_compl.le) zero_le
  apply preimage_mono
  simpa using hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.measureReal_preimage_of_nmem (h : IsUniform H X μ) {s : S} (hs : s ∉ H) :
    μ.real (X ⁻¹' {s}) = 0 := by
  rw [measureReal_def, h.measure_preimage_of_nmem hs, ENNReal.toReal_zero]
variable [MeasurableSpace S] [DiscreteMeasurableSpace S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.measure_preimage_of_mem
    {H : Finset S} (h : IsUniform H X μ) (hX : Measurable X)
    {s : S} (hs : s ∈ H) :
    μ (X ⁻¹' {s}) = μ univ / Nat.card H := by
  have B : μ univ = (Nat.card H) * μ (X ⁻¹' {s}) := calc
    μ univ = μ (X ⁻¹' Hᶜ) + μ (X ⁻¹' H) := by
      rw [← measure_union (disjoint_compl_left.preimage _) (hX .of_discrete)]
      simp
    _ = μ (X ⁻¹' H) := by rw [h.measure_preimage_compl, zero_add]
    _ = ∑ x ∈ H, μ (X ⁻¹' {x}) := by
      have : X ⁻¹' H = ⋃ x ∈ H, X ⁻¹' ({x} : Set S) := by simp
      rw [this, measure_biUnion_finset]
      · intro y _hy z _hz hyz
        apply Disjoint.preimage
        simp [hyz]
      · intro y _hy
        exact hX .of_discrete
    _ = ∑ _x ∈ H, μ (X ⁻¹' {s}) :=
      Finset.sum_congr rfl fun x hx ↦ h.eq_of_mem (by simpa using hx) hs
    _ = H.card * μ (X ⁻¹' {s}) := by simp
    _ = (Nat.card H) * μ (X ⁻¹' {s}) := by
      congr; simp
  rcases Nat.eq_zero_or_pos (Nat.card H) with hH|hH
  · simp only [hH, CharP.cast_eq_zero, zero_mul, Measure.measure_univ_eq_zero] at B
    simp [B]
  · rwa [eq_comm, ← ENNReal.eq_div_iff] at B
    · simpa using Nat.pos_iff_ne_zero.mp hH
    · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.measureReal_preimage_of_mem {A : Finset S} [IsProbabilityMeasure μ]
    (h : IsUniform A X μ) (hX : Measurable X) {s : S} (hs : s ∈ A) :
    μ.real (X ⁻¹' {s}) = 1 / A.card := by
  simp [measureReal_def, h.measure_preimage_of_mem hX hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.measureReal_preimage_of_mem' {A : Finset S} [IsProbabilityMeasure μ]
    (h : IsUniform A X μ) (hX : Measurable X) {s : S} (hs : s ∈ A) :
    (μ.map X).real {s} = 1 / A.card := by
  rw [map_measureReal_apply hX (MeasurableSet.singleton s), h.measureReal_preimage_of_mem hX hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.measure_preimage {H : Finset S} (h : IsUniform H X μ) (hX : Measurable X)
    (H' : Set S) : μ (X ⁻¹' H') = (μ univ) * (Nat.card (H' ∩ H : Set S)) / Nat.card H := calc
  _ = μ (X ⁻¹' (H' ∩ H) ∪ X ⁻¹' (H' \ H)) := by simp
  _ = μ (X ⁻¹' (H' ∩ H)) + μ (X ⁻¹' (H' \ H)) :=
    measure_union (Disjoint.preimage X disjoint_inf_sdiff) (by measurability)
  _ = μ (X ⁻¹' (H' ∩ H).toFinite.toFinset) := by
    simp [Set.sdiff_eq_compl_inter, measure_mono_null inter_subset_left h.measure_preimage_compl,
      -preimage_compl]
  _ = μ univ * ∑ __ ∈ (H' ∩ H).toFinite.toFinset, (1 : ENNReal) / Nat.card H := by
    rewrite [← sum_measure_preimage_singleton _ (by measurability), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ hx ↦ ?_)
    rw [mul_one_div, h.measure_preimage_of_mem hX ((Finite.mem_toFinset _).mp hx).2]
  _ = (μ univ) * (Nat.card (H' ∩ H).Elem) / Nat.card H := by
    rw [Finset.sum_const, Nat.card_eq_card_finite_toFinset, nsmul_eq_mul, ← mul_assoc, mul_one_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.measureReal_preimage {H : Finset S} (h : IsUniform H X μ) (hX : Measurable X)
    (H' : Set S) :
    μ.real (X ⁻¹' H') = (μ.real univ) * (Nat.card (H' ∩ H).Elem) / Nat.card H := by
  simp [measureReal_def, h.measure_preimage hX H', ENNReal.toReal_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.nonempty_preimage_of_mem [NeZero μ] {H : Finset S} (h : IsUniform H X μ)
    (hX : Measurable X) {s : S} (hs : s ∈ H) : Set.Nonempty (X ⁻¹' {s}) := by
  apply MeasureTheory.nonempty_of_measure_ne_zero
  rewrite [h.measure_preimage_of_mem hX hs]
  simp [NeZero.ne]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.full_measure (h : IsUniform H X μ) (hX : Measurable X) :
    (μ.map X) H = μ Set.univ := by
    rw [Measure.map_apply hX (by measurability)]
    refine measure_eq_measure_of_null_sdiff (subset_univ _) ?h_nulldiff
    convert h.measure_preimage_compl
    ext ω; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.of_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] (h : IsUniform H X μ)
    {X' : Ω' → S} {μ' : Measure Ω'} (h' : IdentDistrib X X' μ μ') (hH : MeasurableSet (H : Set S)) :
    IsUniform H X' μ' := by
  constructor
  · intro x hx y hy
    rw [← h'.measure_mem_eq (MeasurableSet.singleton x),
      ← h'.measure_mem_eq (MeasurableSet.singleton y)]
    apply h.eq_of_mem hx hy
  · rw [← h'.measure_mem_eq hH.compl]
    exact h.measure_preimage_compl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.measure_preimage_ne_zero {H : Finset S} [NeZero μ] (h : IsUniform H X μ)
    (hX : Measurable X) {H' : Set S} (h' : (H' ∩ H).Nonempty) : μ (X ⁻¹' H') ≠ 0 := by
  simpa [h.measure_preimage hX H', NeZero.ne, Set.ncard_eq_zero (H.finite_toSet.inter_of_right _)] using h'.ne_empty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.restrict {H : Set S} (h : IsUniform H X μ) (hX : Measurable X) (H' : Set S) :
    IsUniform (H' ∩ H) X (μ[|X ⁻¹' H']) where
  eq_of_mem := fun x hx y hy ↦ by
    simp only [cond, Measure.smul_apply, smul_eq_mul]
    rw [μ.restrict_eq_self (preimage_mono (singleton_subset_iff.mpr hx.1)),
      μ.restrict_eq_self (preimage_mono (singleton_subset_iff.mpr hy.1)), h.eq_of_mem hx.2 hy.2]
  measure_preimage_compl := by
    rewrite [← nonpos_iff_eq_zero, Set.compl_inter, Set.preimage_union]
    calc
      _ ≤ (μ[|X ⁻¹' H']) (X ⁻¹' H'ᶜ) + (μ[|X ⁻¹' H']) (X ⁻¹' Hᶜ) := measure_union_le _ _
      _ = (μ[|X ⁻¹' H']) (X ⁻¹' H'ᶜ) + 0 := congrArg _ <| by
        simp only [cond, Measure.smul_apply, smul_eq_mul]
        convert mul_zero _
        exact eq_bot_mono (Measure.restrict_apply_le _ _) h.measure_preimage_compl
      _ = 0 := by
        simp only [cond, Measure.smul_apply, smul_eq_mul]
        rw [add_zero, Set.preimage_compl, Measure.restrict_apply <|
          MeasurableSet.compl (measurableSet_preimage hX .of_discrete),
          compl_inter_self, measure_empty, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IdentDistrib.of_isUniform {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [Finite H] [Countable S]
    {X : Ω → S} {X' : Ω' → S}
    (hX : Measurable X) (hX' : Measurable X') (hX_unif : IsUniform H X μ)
    (hX'_unif : IsUniform H X' μ') : IdentDistrib X X' μ μ' := by
  refine ⟨hX.aemeasurable, hX'.aemeasurable, ?_⟩
  ext E hE
  rw [← MeasureTheory.Measure.tsum_indicator_apply_singleton _ _ hE,
    ← MeasureTheory.Measure.tsum_indicator_apply_singleton _ _ hE]
  congr! 4 with _ x
  rw [Measure.map_apply hX (.singleton x), Measure.map_apply hX' (.singleton x)]
  set Hf := H.toFinite.toFinset
  have hX_unif' : IsUniform Hf X μ := by convert hX_unif; simp [Hf]
  have hX'_unif' : IsUniform Hf X' μ' := by convert hX'_unif; simp [Hf]
  by_cases h : x ∈ Hf
  · rw [IsUniform.measure_preimage_of_mem hX_unif' hX h,
      IsUniform.measure_preimage_of_mem hX'_unif' hX' h]
    simp
  · rw [IsUniform.measure_preimage_of_nmem hX_unif' h,
      IsUniform.measure_preimage_of_nmem hX'_unif' h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsUniform.map_eq_uniformOn [Countable S] [IsProbabilityMeasure μ]
    {H : Set S} (h : IsUniform H X μ) (hX : Measurable X) (hH : H.Finite) (h'H : H.Nonempty) :
    μ.map X = uniformOn H := by
  have : Finite H := hH
  have : IsProbabilityMeasure (uniformOn H) := isProbabilityMeasure_uniformOn hH h'H
  have : IdentDistrib X id μ (uniformOn (H : Set S)) :=
    .of_isUniform (H := H) hX measurable_id h isUniform_uniformOn
  simpa using this.map_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isUniform_iff_map_eq_uniformOn [Finite H] {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [Countable S] [IsProbabilityMeasure μ] {U : Ω → S} (hU : Measurable U) :
    IsUniform H U μ ↔ μ.map U = uniformOn H := by
  constructor
  · intro h_unif
    ext A hA
    let Hf := H.toFinite.toFinset
    have h_unif': IsUniform Hf U μ := (Set.Finite.coe_toFinset H.toFinite).symm ▸ h_unif
    let AHf := (A ∩ H).toFinite.toFinset
    rw [uniformOn_apply ‹_›, ← MeasureTheory.Measure.tsum_indicator_apply_singleton _ _ hA]
    classical
    calc ∑' x, Set.indicator A (fun x => (μ.map U) {x}) x
      _ = ∑' x, (if x ∈ (A ∩ H) then (1:ENNReal) / (Nat.card H) else 0) := by
        congr with x
        by_cases h : x ∈ A
        · by_cases h' : x ∈ H <;>
            simp [h, h', Hf, h_unif'.measure_preimage_of_mem hU, h_unif'.measure_preimage_of_nmem,
              map_apply hU (MeasurableSet.singleton x)]
        · simp [h]
      _ = Finset.sum AHf (fun _ ↦ (1:ENNReal) / (Nat.card H)) := by
        rw [tsum_eq_sum (s := (A ∩ H).toFinite.toFinset)]
        · apply Finset.sum_congr (by rfl)
          intro x hx
          simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, AHf] at hx
          simp [hx]
        intro x hx
        simp at hx
        simpa
      _ = Nat.card ↑(H ∩ A) / Nat.card H := by
        simp [Finset.sum_const, Set.inter_comm, AHf, ← Nat.card_eq_card_finite_toFinset]
        rfl
  intro this
  constructor
  · intro x hx y hy
    replace hx : {x} ∩ H = {x} := by simp [hx]
    replace hy : {y} ∩ H = {y} := by simp [hy]
    simp [← map_apply hU (MeasurableSet.singleton _), this, uniformOn_apply, hx, hy, Set.toFinite,
      Set.inter_comm H]
  · rw [← map_apply hU (by measurability), this, uniformOn_apply ‹_›]
    simp
end ProbabilityTheory
end MartonFile25
section MartonFile26
open MeasureTheory
variable {Ω Ω' α : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {μ : Measure Ω}
  {s t : Set Ω}
namespace ProbabilityTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cond_real_apply (hms : MeasurableSet s) (μ : Measure Ω) (t : Set Ω) :
    μ[|s].real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
  simp [Measure.real, cond_apply hms]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cond_isProbabilityMeasure_of_real {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {s : Set α} (hcs : μ.real s ≠ 0) :
    IsProbabilityMeasure μ[|s] := by
  apply cond_isProbabilityMeasure_of_finite
  · intro h
    simp [measureReal_def, h] at hcs
  · intro h
    simp [measureReal_def, h] at hcs
end ProbabilityTheory
end MartonFile26
end SourceMartonPureMeasure
