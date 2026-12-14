import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRForMathlibEntropyGroup
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRForMathlibEntropyKernelRuzsaDist
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRForMathlibFiniteRangeIdentDistrib
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRMathlibMeasureTheoryMeasureProbabilityMeasure

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/ForMathlib/Entropy/RuzsaDist.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open Filter Function MeasureTheory Measure ProbabilityTheory
open scoped Topology

variable {Ω Ω' Ω'' Ω''' G S T : Type*}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'}
  [mΩ'' : MeasurableSpace Ω''] {μ'' : Measure Ω''}
  [mΩ''' : MeasurableSpace Ω'''] {μ''' : Measure Ω'''}
  [hG : MeasurableSpace G]

lemma continuous_measureEntropy_probabilityMeasure {Ω : Type*} [Finite Ω]
    [TopologicalSpace Ω] [DiscreteTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] :
    Continuous (fun (μ : ProbabilityMeasure Ω) ↦ measureEntropy (S := Ω) μ) := by
  cases nonempty_fintype Ω
  unfold measureEntropy
  simp_rw [tsum_fintype]
  apply continuous_finsetSum
  intro ω _
  apply Real.continuous_negMulLog.comp
  simp only [measure_univ, inv_one, one_smul]
  exact continuous_probabilityMeasure_apply_of_isClopen (s := {ω}) <| isClopen_discrete _

lemma continuous_entropy_restrict_probabilityMeasure [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G] :
    Continuous (fun (μ : ProbabilityMeasure G) ↦ (ProbabilityTheory.entropy id μ.toMeasure)) := by
  simp only [entropy_def, Measure.map_id]
  exact continuous_measureEntropy_probabilityMeasure

variable [AddCommGroup G]
  {X : Ω → G} {Y : Ω' → G} {Z : Ω'' → G}

noncomputable
def rdist (X : Ω → G) (Y : Ω' → G) (μ : Measure Ω := by volume_tac)
    (μ' : Measure Ω' := by volume_tac) : ℝ :=
  (ProbabilityTheory.entropy (fun x ↦ x.1 - x.2) ((μ.map X).prod (μ'.map Y))) - (ProbabilityTheory.entropy X μ)/2 - (ProbabilityTheory.entropy Y μ')/2

lemma rdist_def (X : Ω → G) (Y : Ω' → G) (μ : Measure Ω) (μ' : Measure Ω') :
    (rdist X Y μ μ')
      = (ProbabilityTheory.entropy (fun x ↦ x.1 - x.2) ((μ.map X).prod (μ'.map Y))) - (ProbabilityTheory.entropy X μ)/2 - (ProbabilityTheory.entropy Y μ')/2 := rfl

lemma rdist_eq_rdistm : (rdist X Y μ μ') = Kernel.rdistm (μ.map X) (μ'.map Y) := rfl

lemma continuous_rdist_restrict_probabilityMeasure [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G] :
    Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦
        (rdist id id μ.1.toMeasure μ.2.toMeasure)) := by
  simp [rdist_def]
  have obs₀ : Continuous (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦
      (ProbabilityTheory.entropy (fun x ↦ x.1 - x.2) (μ.1.toMeasure.prod μ.2.toMeasure))) := by
    simp_rw [entropy_def]
    have diff_cts : Continuous (fun (x : G × G) ↦ x.1 - x.2) := by continuity
    have key₁ := ProbabilityMeasure.continuous_prod (α := G) (β := G)
    have key₂ := ProbabilityMeasure.continuous_map diff_cts
    convert! continuous_measureEntropy_probabilityMeasure.comp (key₂.comp key₁)
  have obs₁ : Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦ (ProbabilityTheory.entropy id μ.1.toMeasure)) := by
    convert (continuous_measureEntropy_probabilityMeasure (Ω := G)).comp continuous_fst
    simp [entropy_def]
  have obs₂ : Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦ (ProbabilityTheory.entropy id μ.2.toMeasure)) := by
    convert (continuous_measureEntropy_probabilityMeasure (Ω := G)).comp continuous_snd
    simp [entropy_def]
  exact (obs₀.sub (obs₁.div_const 2)).sub (obs₂.div_const 2)

lemma continuous_rdist_restrict_probabilityMeasure₁ [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G]
    (X : Ω → G) (P : Measure Ω := by volume_tac) [IsProbabilityMeasure P] (X_mble : Measurable X) :
    Continuous
      (fun (μ : ProbabilityMeasure G) ↦ (rdist id id (P.map X) μ.toMeasure)) := by
  have obs : IsProbabilityMeasure (P.map X) := by
    refine ⟨by simp [Measure.map_apply X_mble MeasurableSet.univ]⟩
  let ι : ProbabilityMeasure G → ProbabilityMeasure G × ProbabilityMeasure G :=
      fun ν ↦ ⟨⟨P.map X, obs⟩, ν⟩
  have ι_cont : Continuous ι := Continuous.prodMk_right _
  convert! continuous_rdist_restrict_probabilityMeasure.comp ι_cont

lemma rdist_eq_rdist_id_map : (rdist X Y μ μ') = (rdist id id (μ.map X) (μ'.map Y)) := by
  simp only [rdist_def, entropy_def, Measure.map_id]

lemma continuous_rdist_restrict_probabilityMeasure₁' [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G]
    (X : Ω → G) (P : Measure Ω := by volume_tac) [IsProbabilityMeasure P] (X_mble : Measurable X) :
    Continuous
      (fun (μ : ProbabilityMeasure G) ↦ (rdist X id P μ.toMeasure)) := by
  simp only [@rdist_eq_rdist_id_map Ω G G mΩ P hG, Measure.map_id]
  exact continuous_rdist_restrict_probabilityMeasure₁ _ _ X_mble

lemma ProbabilityTheory.IdentDistrib.rdist_congr {X' : Ω'' → G} {Y' : Ω''' → G}
    (hX : IdentDistrib X X' μ μ'') (hY : IdentDistrib Y Y' μ' μ''') :
    (rdist X Y μ μ') = (rdist X' Y' μ'' μ''') := by
  simp [rdist, hX.map_eq, hY.map_eq, hX.entropy_congr, hY.entropy_congr]

lemma ProbabilityTheory.IdentDistrib.rdist_congr_left {X' : Ω'' → G}
    (hY : AEMeasurable Y μ') (hX : IdentDistrib X X' μ μ'') :
    (rdist X Y μ μ') = (rdist X' Y μ'' μ') := hX.rdist_congr <| .refl hY

lemma ProbabilityTheory.IdentDistrib.rdist_congr_right {Y' : Ω''' → G}
    (hX : AEMeasurable X μ) (hY : IdentDistrib Y Y' μ' μ''') :
    (rdist X Y μ μ') = (rdist X Y' μ μ''') := (IdentDistrib.refl hX).rdist_congr hY

lemma tendsto_rdist_probabilityMeasure {α : Type*} {l : Filter α}
    [TopologicalSpace Ω] [BorelSpace Ω] [TopologicalSpace G] [BorelSpace G] [Finite G]
    [DiscreteTopology G]
    {X Y : Ω → G} (hX : Continuous X) (hY : Continuous Y)
    {μ : α → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} (hμ : Tendsto μ l (𝓝 ν)) :
    Tendsto (fun n ↦ (rdist X Y ((μ n : Measure Ω)) ((μ n : Measure Ω)))) l
      (𝓝 ((rdist X Y ν ν))) := by
  have J (η : ProbabilityMeasure Ω) :
      (rdist X Y η η) = (rdist ((id : G → G)) id (η.map X) (η.map Y)) := by
    apply ProbabilityTheory.IdentDistrib.rdist_congr
    · exact ⟨hX.aemeasurable, aemeasurable_id, by simp⟩
    · exact ⟨hY.aemeasurable, aemeasurable_id, by simp⟩
  simp_rw [J]
  have Z := ((continuous_rdist_restrict_probabilityMeasure (G := G)).tendsto
    ((ν.map X), (ν.map Y)))
  have T : Tendsto (fun n ↦ (((μ n).map X), ((μ n).map Y)))
      l (𝓝 (((ν.map X), (ν.map Y)))) := by
    apply Tendsto.prodMk_nhds
    · exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hμ hX
    · exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hμ hY
  apply Z.comp T

section rdist

variable [Countable G] [MeasurableSingletonClass G]

lemma ProbabilityTheory.IndepFun.rdist_eq [IsFiniteMeasure μ]
    {Y : Ω → G} (h : IndepFun X Y μ) (hX : Measurable X) (hY : Measurable Y) :
    (rdist X Y μ μ) = (ProbabilityTheory.entropy (X - Y) μ) - (ProbabilityTheory.entropy X μ)/2 - (ProbabilityTheory.entropy Y μ)/2 := by
  rw [rdist_def]
  congr 2
  have h_prod : (μ.map X).prod (μ.map Y) = μ.map ((pfrRandomPair X Y)) :=
    ((indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp h).symm
  rw [h_prod, entropy_def, map_map (by fun_prop) (by fun_prop)]
  rfl

lemma rdist_le_avg_ent {X : Ω → G} {Y : Ω' → G} [FiniteRange X] [FiniteRange Y] (hX : Measurable X)
    (hY : Measurable Y) (μ : Measure Ω := by volume_tac) (μ' : Measure Ω' := by volume_tac)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    (rdist X Y μ μ') ≤ ((ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ'))/2 := by
  rcases ProbabilityTheory.independent_copies_finiteRange hX hY μ μ'
    with ⟨ν, X', Y', hprob, hX', hY', h_indep, hidentX, hidentY, hfinX, hfinY⟩
  rw [← hidentX.rdist_congr hidentY,
    ← hidentX.entropy_congr, ← IdentDistrib.entropy_congr hidentY,
    h_indep.rdist_eq hX' hY']
  suffices (ProbabilityTheory.entropy (X' - Y') ν) ≤ (ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν) by linarith
  change (ProbabilityTheory.entropy ((fun x ↦ x.1 - x.2) ∘ (pfrRandomPair X' Y')) ν) ≤ (ProbabilityTheory.entropy X' ν) + (ProbabilityTheory.entropy Y' ν)
  exact ((entropy_comp_le ν (by fun_prop) _).trans) (entropy_pair_le_add hX' hY' ν)

lemma rdist_of_inj {H : Type*} [hH : MeasurableSpace H] [MeasurableSingletonClass H]
  [AddCommGroup H] [Countable H] (hX : Measurable X) (hY : Measurable Y)
  (φ : G →+ H) (hφ : Injective φ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    (rdist (φ ∘ X) (φ ∘ Y) μ μ') = (rdist X Y μ μ') := by
    rw [rdist_def, rdist_def]
    congr 2
    · rw [← entropy_comp_of_injective _ (by fun_prop) _ hφ]
      apply IdentDistrib.entropy_congr
      constructor
      · exact Measurable.aemeasurable .of_discrete
      · exact Measurable.aemeasurable .of_discrete
      set g := fun x : H × H ↦ x.1 - x.2
      set f := fun x : G × G ↦ (φ x.1, φ x.2)
      have : φ ∘ (fun x ↦ x.1 - x.2) = g ∘ f := by ext; simp [f, g]
      rw [this, ← Measure.map_map (g := g) (f := f) .of_discrete
        .of_discrete, ← Measure.map_map .of_discrete hX,
        ← Measure.map_map .of_discrete hY]
      congr
      exact Measure.map_prod_map _ _ .of_discrete .of_discrete
    · congr 1
      exact entropy_comp_of_injective _ hX _ hφ
    exact entropy_comp_of_injective _ hY _ hφ

lemma rdist_zero_eq_half_ent [IsFiniteMeasure μ] [IsProbabilityMeasure μ'] :
    (rdist X (fun _ ↦ 0) μ μ') = (ProbabilityTheory.entropy X μ)/2 := by
  have aux : (ProbabilityTheory.entropy (fun x => x.1 - x.2) ((μ.map X).prod (dirac 0)))
            = (ProbabilityTheory.entropy X μ) := by
    have h : ((μ.map X).prod (dirac 0)).map (fun x => x.1 - x.2) = Measure.map X μ := by
      rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]
    simp [entropy_def, h]
  simp [rdist_def, entropy_const (0 : G), aux]
  ring

lemma rdist_symm [IsFiniteMeasure μ] [IsFiniteMeasure μ'] :
    (rdist X Y μ μ') = (rdist Y X μ' μ) := by
  rw [rdist_def, rdist_def, sub_sub, sub_sub, add_comm]
  congr 1
  rw [← entropy_neg (by fun_prop)]
  have : (-fun x : G × G ↦ x.1 - x.2) = (fun x ↦ x.1 - x.2) ∘ Prod.swap := by ext ; simp
  rw [this, entropy_def, ← map_map (by fun_prop) measurable_swap, prod_swap]
  rfl

omit [Countable G] in

lemma continuous_rdist_restrict_probabilityMeasure₁_left [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G]
    (X : Ω → G) (P : Measure Ω := by volume_tac) [IsProbabilityMeasure P] (X_mble : Measurable X) :
    Continuous
      (fun (μ : ProbabilityMeasure G) ↦ (rdist id X μ.toMeasure P)) := by
  convert continuous_rdist_restrict_probabilityMeasure₁' X P X_mble using 2
  rw [rdist_symm]

variable [FiniteRange X] [FiniteRange Y]

lemma diff_ent_le_rdist [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) :
    |(ProbabilityTheory.entropy X μ) - (ProbabilityTheory.entropy Y μ')| ≤ 2 * (rdist X Y μ μ') := by
  obtain ⟨ν, X', Y', _, hX', hY', hind, hIdX, hIdY, _, _⟩ :=
    independent_copies_finiteRange hX hY μ μ'
  rw [← hIdX.rdist_congr hIdY, hind.rdist_eq hX' hY', ← hIdX.entropy_congr, ← hIdY.entropy_congr,
    abs_le]
  have := max_entropy_le_entropy_sub hX' hY' hind
  constructor
  · linarith[le_max_right (ProbabilityTheory.entropy X' ν) (ProbabilityTheory.entropy Y' ν)]
  · linarith[le_max_left (ProbabilityTheory.entropy X' ν) (ProbabilityTheory.entropy Y' ν)]

lemma diff_ent_le_rdist' [IsProbabilityMeasure μ] {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) [FiniteRange Y] :
    (ProbabilityTheory.entropy (X - Y) μ) - (ProbabilityTheory.entropy X μ) ≤ 2 * (rdist X Y μ μ) := by
  rw [h.rdist_eq hX hY]
  linarith[max_entropy_le_entropy_sub hX hY h, le_max_right (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ)]

lemma diff_ent_le_rdist'' [IsProbabilityMeasure μ] {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) [FiniteRange Y] :
    (ProbabilityTheory.entropy (X - Y) μ) - (ProbabilityTheory.entropy Y μ) ≤ 2 * (rdist X Y μ μ) := by
  rw [h.rdist_eq hX hY]
  linarith[max_entropy_le_entropy_sub hX hY h, le_max_left (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ)]

lemma rdist_nonneg [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) : 0 ≤ (rdist X Y μ μ') := by
  linarith [ge_trans (diff_ent_le_rdist hX hY) (abs_nonneg ((ProbabilityTheory.entropy X μ) - (ProbabilityTheory.entropy Y μ')))]

lemma ent_of_proj_le {UH : Ω' → G} [FiniteRange UH]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hU : Measurable UH) {H : AddSubgroup G} (hH : Set.Finite (H : Set G))

    (hunif : IsUniform H UH μ') :
    (ProbabilityTheory.entropy ((QuotientAddGroup.mk' H) ∘ X) μ) ≤ 2 * (rdist X UH μ μ') := by
  obtain ⟨ν, X', UH', hν, hX', hUH', h_ind, h_id_X', h_id_UH', _, _⟩ :=
    independent_copies_finiteRange hX hU μ μ'
  replace hunif : IsUniform H UH' ν :=
    IsUniform.of_identDistrib hunif h_id_UH'.symm .of_discrete
  rewrite [← (h_id_X'.comp (by fun_prop)).entropy_congr, ← h_id_X'.rdist_congr h_id_UH']
  let π := ⇑(QuotientAddGroup.mk' H)
  let νq := Measure.map (π ∘ X') ν
  have : Countable (HasQuotient.Quotient G H) := Quotient.countable
  have : MeasurableSingletonClass (HasQuotient.Quotient G H) :=
    { measurableSet_singleton := fun _ ↦ measurableSet_quotient.mpr .of_discrete }
  have : Finite H := hH
  have : (ProbabilityTheory.condEntropy (X' - UH') (π ∘ X') ν) = (ProbabilityTheory.entropy UH' ν) := by
    have h_meas_le : ∀ y ∈ FiniteRange.toFinset (π ∘ X'),
        νq.real {y} * (ProbabilityTheory.entropy (X' - UH') ((ProbabilityTheory.cond ν (((π ∘ X')) ⁻¹' {y})))) ≤ νq.real {y} * (ProbabilityTheory.entropy UH' ν) := by
      intro x _
      gcongr
      let ν' := ν[|π ∘ X' ← x]
      let π' := QuotientAddGroup.mk (s := H)
      have h_card : (π' ⁻¹' {x}).ncard = Nat.card H := Nat.card_congr <|
        (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H _).trans <| Equiv.prodUnique H _
      have : Finite (π' ⁻¹' {x}) :=
        Nat.finite_of_card_ne_zero <| h_card.trans_ne <| Nat.pos_iff_ne_zero.mp (Nat.card_pos)
      convert! entropy_le_log_card_of_mem_finite this (hX'.sub hUH') ?_
      · simp [hunif.entropy_eq' hH hUH', h_card]
        simp [← Nat.card_coe_set_eq]
      let T : Set (G × G) := ((π' ∘ X') ⁻¹' {x})ᶜ
      let U : Set (G × G) := UH' ⁻¹' Hᶜ
      have h_subset : (X' - UH') ⁻¹' (π' ⁻¹' {x})ᶜ ⊆ T ∪ U :=
        fun ω hω ↦ Classical.byContradiction fun h ↦ by simp_all [not_or, T, U, π']
      refine mem_ae_iff.mpr (nonpos_iff_eq_zero.mp ?_)
      calc
        _ ≤ ν' T + ν' U := (measure_mono h_subset).trans (measure_union_le T U)
        _ = ν' T + 0 := congrArg _ <| by
          simp only [ν', ProbabilityTheory.cond, smul_apply, smul_eq_mul]
          rw [nonpos_iff_eq_zero.mp <|
            (restrict_apply_le _ U).trans_eq hunif.measure_preimage_compl, mul_zero]
        _ = 0 := by
          have : restrict ν (π ∘ X' ⁻¹' {x}) T = 0 := by
            simp [restrict_apply .of_discrete, T, π', π]
          simp only [ν', ProbabilityTheory.cond, smul_apply, smul_eq_mul]
          simp [this]
    have h_one : ∑ x ∈ FiniteRange.toFinset (π ∘ X'), νq.real {x} = 1 := by
      rewrite [sum_measureReal_singleton]
      apply (ENNReal.toReal_eq_one_iff _).mpr
      rewrite [← measure_univ (μ := νq), ← FiniteRange.range]
      let rng := Set.range (π ∘ X')
      have h_compl : νq rngᶜ = 0 :=
        ae_map_mem_range .of_discrete Measurable.of_discrete.aemeasurable
      rw [← measure_add_measure_compl (MeasurableSet.of_discrete (s := rng)),
        h_compl, add_zero]
    have := FiniteRange.sub X' UH'
    have h_ge : (ProbabilityTheory.condEntropy (X' - UH') (π ∘ X') ν) ≥ (ProbabilityTheory.entropy UH' ν) := calc
      _ ≥ (ProbabilityTheory.condEntropy (X' - UH') X' ν) := condEntropy_comp_ge ν hX' (hX'.sub hUH') π
      _ = (ProbabilityTheory.condEntropy UH' X' ν) := condEntropy_sub_left hUH' hX'
      _ = (ProbabilityTheory.entropy UH' ν) := h_ind.symm.condEntropy_eq_entropy hUH' hX'
    have h_le : (ProbabilityTheory.condEntropy (X' - UH') (π ∘ X') ν) ≤ (ProbabilityTheory.entropy UH' ν) := by
      rewrite [condEntropy_eq_sum _ _ _ .of_discrete]
      apply (Finset.sum_le_sum h_meas_le).trans
      rewrite [← Finset.sum_mul, h_one, one_mul]
      rfl
    exact h_le.ge_iff_eq.mp h_ge
  have : (ProbabilityTheory.entropy (X' - UH') ν) = (ProbabilityTheory.entropy (π ∘ X') ν) + (ProbabilityTheory.entropy UH' ν) := by calc
    _ = (ProbabilityTheory.entropy ((pfrRandomPair (X' - UH') (π ∘ (X' - UH')))) ν) := (entropy_prod_comp (hX'.sub hUH') ν π).symm
    _ = (ProbabilityTheory.entropy ((pfrRandomPair (X' - UH') (π ∘ X'))) ν) := by
      apply IdentDistrib.entropy_congr <| IdentDistrib.of_ae_eq (Measurable.aemeasurable
        .of_discrete) <| mem_ae_iff.mpr _
      convert hunif.measure_preimage_compl
      ext; simp [π]
    _ = (ProbabilityTheory.entropy (π ∘ X') ν) + (ProbabilityTheory.entropy UH' ν) := by
      rewrite [chain_rule ν (by exact hX'.sub hUH') .of_discrete]
      congr
  have : (rdist X' UH' ν ν) = (ProbabilityTheory.entropy (π ∘ X') ν) + ((ProbabilityTheory.entropy UH' ν) - (ProbabilityTheory.entropy X' ν)) / 2 := by
    rewrite [h_ind.rdist_eq hX' hUH']
    linarith only [this]
  linarith only [this, (abs_le.mp (diff_ent_le_rdist hX' hUH' (μ := ν) (μ' := ν))).2]

lemma rdist_add_const [IsZeroOrProbabilityMeasure μ] [IsZeroOrProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) {c} :
    (rdist X (Y + fun _ ↦ c) μ μ') = (rdist X Y μ μ') := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [rdist_def, entropy_add_const hY]
  rcases eq_zero_or_isProbabilityMeasure μ' with rfl | hμ'
  · simp [rdist_def]
  obtain ⟨ν, X', Y', _, hX', hY', hind, hIdX, hIdY, -⟩ := independent_copies_finiteRange hX hY μ μ'
  have A : IdentDistrib (Y' + fun _ ↦ c) (Y + fun _ ↦ c) ν μ' := by
    change IdentDistrib (fun ω ↦ Y' ω + c) (fun ω ↦ Y ω + c) ν μ'
    apply hIdY.comp (measurable_add_const c)
  have B : IndepFun X' (Y' + fun _ ↦ c) ν := by
    change IndepFun X' (fun ω ↦ Y' ω + c) ν
    apply hind.comp measurable_id (measurable_add_const c)
  have C : X' - (Y' + fun _ ↦ c) = (X' - Y') + (fun _ ↦ -c) := by
    ext ω; simp; abel
  rw [← hIdX.rdist_congr hIdY, ← hIdX.rdist_congr A, hind.rdist_eq hX' hY',
    B.rdist_eq hX' (hY'.add_const _), entropy_add_const hY' c, C, entropy_add_const]
  exact hX'.sub hY'

lemma rdist_add_const' [IsZeroOrProbabilityMeasure μ] [IsZeroOrProbabilityMeasure μ']
    (c : G) (c' : G) (hX : Measurable X) (hY : Measurable Y) :
    (rdist (X + fun _ ↦ c) (Y + fun _ ↦ c') μ μ') = (rdist X Y μ μ') := by
  rw [rdist_add_const _ hY, rdist_symm, rdist_add_const hY hX, rdist_symm]
  fun_prop

lemma ent_of_diff_le (X : Ω → G) (Y : Ω → G) (Z : Ω → G)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h : IndepFun ((pfrRandomPair X Y)) Z μ)
    [IsProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (ProbabilityTheory.entropy (X - Y) μ) ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Z - Y) μ) - (ProbabilityTheory.entropy Z μ) := by
  have h1 : (ProbabilityTheory.entropy ((pfrRandomPair (X - Z) ((pfrRandomPair Y (X - Y))))) μ) + (ProbabilityTheory.entropy (X - Y) μ) ≤ (ProbabilityTheory.entropy ((pfrRandomPair (X - Z) (X - Y))) μ) + (ProbabilityTheory.entropy ((pfrRandomPair Y (X - Y))) μ) :=
    entropy_triple_add_entropy_le μ (hX.sub hZ) hY (hX.sub hY)
  have h2 : (ProbabilityTheory.entropy ((pfrRandomPair (X - Z) (X - Y))) μ) ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Y - Z) μ) := by
    calc (ProbabilityTheory.entropy ((pfrRandomPair (X - Z) (X - Y))) μ) ≤ (ProbabilityTheory.entropy ((pfrRandomPair (X - Z) (Y - Z))) μ) := by
          have : (pfrRandomPair (X - Z) (X - Y)) = (fun p ↦ (p.1, p.1 - p.2)) ∘ (pfrRandomPair (X - Z) (Y - Z)) := by ext1; simp
          rw [this]
          apply entropy_comp_le μ (by fun_prop)
    _ ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Y - Z) μ) := by
          have h : 0 ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Y - Z) μ) - (ProbabilityTheory.entropy ((pfrRandomPair (X - Z) (Y - Z))) μ) := by
            apply mutualInfo_nonneg (by fun_prop) (by fun_prop) μ
          linarith
  have h3 : (ProbabilityTheory.entropy ((pfrRandomPair Y (X - Y))) μ) ≤ (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) := by
    have : (pfrRandomPair Y (X - Y)) = (fun p ↦ (p.2, p.1 - p.2)) ∘ (pfrRandomPair X Y) := by ext1; simp
    rw [this]
    exact entropy_comp_le μ (hX.prodMk hY) _
  have h4 : (ProbabilityTheory.entropy ((pfrRandomPair (X - Z) ((pfrRandomPair Y (X - Y))))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X ((pfrRandomPair Y Z)))) μ) := by
    refine entropy_of_comp_eq_of_comp μ ((hX.sub hZ).prodMk (hY.prodMk (hX.sub hY)))
      (hX.prodMk (hY.prodMk hZ))
      (fun p : G × (G × G) ↦ (p.2.2 + p.2.1, p.2.1, -p.1 + p.2.2 + p.2.1))
      (fun p : G × G × G ↦ (p.1 - p.2.2, p.2.1, p.1 - p.2.1)) ?_ ?_
    · ext1; simp
    · ext1; simp
  have h5 : (ProbabilityTheory.entropy ((pfrRandomPair X ((pfrRandomPair Y Z)))) μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) + (ProbabilityTheory.entropy Z μ) := by
    rw [entropy_assoc hX hY hZ, entropy_pair_eq_add (hX.prodMk hY) hZ]
    exact h
  rw [h4, h5] at h1
  calc (ProbabilityTheory.entropy (X - Y) μ) ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Y - Z) μ) - (ProbabilityTheory.entropy Z μ) := by linarith
  _ = (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Z - Y) μ) - (ProbabilityTheory.entropy Z μ) := by
    congr 2
    rw [entropy_sub_comm hY hZ]

lemma rdist_triangle {X : Ω → G} {Y : Ω' → G} {Z : Ω'' → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [hμ : IsProbabilityMeasure μ] [hμ' : IsProbabilityMeasure μ']
    [hμ'' : IsProbabilityMeasure μ''] [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (rdist X Z μ μ'') ≤ (rdist X Y μ μ') + (rdist Y Z μ' μ'') := by
  obtain ⟨A, mA, μA, X', Y', Z', hμA, hInd, hX', hY', hZ', HX, HY, HZ, _, _, _⟩ :=
    independent_copies3_nondep_finiteRange hX hY hZ μ μ' μ''
  suffices (rdist X' Z' μA μA) ≤ (rdist X' Y' μA μA) + (rdist Y' Z' μA μA) by
    rwa [HX.rdist_congr HY, HY.rdist_congr HZ, HX.rdist_congr HZ] at this
  have IndepLem : IndepFun ((pfrRandomPair X' Z')) Y' μA :=
    iIndepFun.indepFun_prodMk hInd (fun i => by fin_cases i ; all_goals { simpa }) 0 2 1
      (by norm_cast) (by norm_cast)
  calc (rdist X' Z' μA μA) = (ProbabilityTheory.entropy (X' - Z') μA) - ((ProbabilityTheory.entropy X' μA) / 2 + (ProbabilityTheory.entropy Z' μA) / 2) := by
        rw [ProbabilityTheory.IndepFun.rdist_eq
          (by simpa using hInd.indepFun (show 0 ≠ 2 by norm_cast)) hX' hZ'] ; ring
    _ ≤ ((ProbabilityTheory.entropy (X' - Y') μA) + (ProbabilityTheory.entropy (Y' - Z') μA) - (ProbabilityTheory.entropy Y' μA)) - ((ProbabilityTheory.entropy X' μA) / 2 + (ProbabilityTheory.entropy Z' μA) / 2) :=
          sub_le_sub_right (ent_of_diff_le _ _ _ hX' hZ' hY' IndepLem) _
    _ = ((ProbabilityTheory.entropy (X' - Y') μA) - (ProbabilityTheory.entropy X' μA) / 2 - (ProbabilityTheory.entropy Y' μA) / 2) +
          ((ProbabilityTheory.entropy (Y' - Z') μA) - (ProbabilityTheory.entropy Y' μA) / 2 - (ProbabilityTheory.entropy Z' μA) / 2) := by ring
    _ = (rdist X' Y' μA μA) + (rdist Y' Z' μA μA) := by
        rw [ProbabilityTheory.IndepFun.rdist_eq (by simpa using (iIndepFun.indepFun hInd
          (show 0 ≠ 1 by norm_cast))) hX' hY', ProbabilityTheory.IndepFun.rdist_eq
          (by simpa using (iIndepFun.indepFun hInd (show 1 ≠ 2 by norm_cast))) hY' hZ']

end rdist

variable [MeasurableSpace S] [MeasurableSpace T] [Countable G] [MeasurableSingletonClass G]

noncomputable
def condRuzsaDist (X : Ω → G) (Z : Ω → S) (Y : Ω' → G) (W : Ω' → T)
    (μ : Measure Ω := by volume_tac) [IsFiniteMeasure μ]
    (μ' : Measure Ω' := by volume_tac) [IsFiniteMeasure μ'] : ℝ :=
  (ProbabilityTheory.Kernel.rdist (condDistrib X Z μ) (condDistrib Y W μ') (μ.map Z) (μ'.map W))

lemma condRuzsaDist_def (X : Ω → G) (Z : Ω → S) (Y : Ω' → G) (W : Ω' → T)
    (μ : Measure Ω) [IsFiniteMeasure μ] (μ' : Measure Ω') [IsFiniteMeasure μ'] :
    (condRuzsaDist X Z Y W μ μ')
      = (ProbabilityTheory.Kernel.rdist (condDistrib X Z μ) (condDistrib Y W μ') (μ.map Z) (μ'.map W)) := rfl

@[simp] lemma condRuszaDist_zero_right (X : Ω → G) (Z : Ω → S) (Y : Ω' → G) (W : Ω' → T)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    (condRuzsaDist X Z Y W μ 0) = 0 := by
  simp only [condRuzsaDist, Measure.map_zero, Kernel.rdist_zero_right]

@[simp] lemma condRuszaDist_zero_left (X : Ω → G) (Z : Ω → S) (Y : Ω' → G) (W : Ω' → T)
    (μ' : Measure Ω') [IsFiniteMeasure μ'] :
    (condRuzsaDist X Z Y W 0 μ') = 0 := by
  simp [condRuzsaDist]

variable [MeasurableSingletonClass S] [MeasurableSingletonClass T]

lemma condRuzsaDist_eq_sum' {X : Ω → G} {Z : Ω → S} {Y : Ω' → G} {W : Ω' → T}
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (μ : Measure Ω) [IsFiniteMeasure μ] (μ' : Measure Ω') [IsFiniteMeasure μ']
    [Fintype S] [Fintype T] :
    (condRuzsaDist X Z Y W μ μ')
      = ∑ z, ∑ w, μ.real (Z ⁻¹' {z}) * μ'.real (W ⁻¹' {w})
          * (rdist X Y ((μ[|Z ← z])) ((μ'[|W ← w]))) := by
  rw [condRuzsaDist_def, Kernel.rdist, integral_fintype .of_finite]
  simp_rw [Measure.prod_real_singleton, smul_eq_mul, Fintype.sum_prod_type,
    map_measureReal_apply hZ (.singleton _), map_measureReal_apply hW (.singleton _)]
  congr with z
  congr with w
  by_cases hz : μ.real (Z ⁻¹' {z}) = 0
  · simp only [mul_eq_mul_left_iff, mul_eq_zero]
    refine .inr <| .inl ?_
    simp [hz]
  by_cases hw : μ'.real (W ⁻¹' {w}) = 0
  · simp only [mul_eq_mul_left_iff, mul_eq_zero]
    refine .inr <| .inr ?_
    simp [hw]
  congr 1
  simp only [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top μ, or_false,
    measure_ne_top] at hz hw
  rw [rdist_eq_rdistm]
  rw [condDistrib_apply hX hZ _ _ hz, condDistrib_apply hY hW _ _ hw]

lemma condRuzsaDist_eq_sum {X : Ω → G} {Z : Ω → S} {Y : Ω' → G} {W : Ω' → T}
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (μ : Measure Ω) [IsFiniteMeasure μ] (μ' : Measure Ω') [IsFiniteMeasure μ']
    [FiniteRange Z] [FiniteRange W] :
    (condRuzsaDist X Z Y W μ μ')
      = ∑ z ∈ FiniteRange.toFinset Z, ∑ w ∈ FiniteRange.toFinset W,
        μ.real (Z ⁻¹' {z}) * μ'.real (W ⁻¹' {w})
          * (rdist X Y ((μ[|Z ← z])) ((μ'[|W ← w]))) := by
  have : ∀ᵐ x ∂Measure.prod (μ.map Z) (μ'.map W), x ∈
    ((((FiniteRange.toFinset Z) ×ˢ (FiniteRange.toFinset W)) : Finset (S × T)): Set (S × T)) := by
    apply Measure.prod_of_full_measure_finset
    all_goals {
      rw [Measure.map_apply ‹_›]
      convert measure_empty (μ := μ)
      simp [← FiniteRange.range]
      measurability
    }
  rw [condRuzsaDist_def, Kernel.rdist, integral_eq_setIntegral this, setIntegral_finset _ .finset]
  simp_rw [Measure.prod_real_singleton, smul_eq_mul, Finset.sum_product,
    map_measureReal_apply hZ (.singleton _), map_measureReal_apply hW (.singleton _)]
  congr with z
  congr with w
  by_cases hz : μ.real (Z ⁻¹' {z}) = 0
  · simp only [mul_eq_mul_left_iff, mul_eq_zero]
    refine Or.inr (Or.inl ?_)
    simp [hz]
  by_cases hw : μ'.real (W ⁻¹' {w}) = 0
  · simp only [mul_eq_mul_left_iff, mul_eq_zero]
    refine Or.inr (Or.inr ?_)
    simp [hw]
  congr 1
  simp only [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top μ, or_false,
    measure_ne_top] at hz hw
  rw [rdist_eq_rdistm, condDistrib_apply hX hZ _ _ hz, condDistrib_apply hY hW _ _ hw]

variable [Countable S]

lemma condRuzsaDist_symm [Countable T]
    {X : Ω → G} {Z : Ω → S} {Y : Ω' → G} {W : Ω' → T} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [FiniteRange Z] [FiniteRange W] :
    (condRuzsaDist X Z Y W μ μ') = (condRuzsaDist Y W X Z μ' μ) := by
  rw [condRuzsaDist_def, condRuzsaDist_def, Kernel.rdist_symm]

lemma condRuzsaDist_nonneg [Countable T] {X : Ω → G} (hX : Measurable X) [FiniteRange X]
    {Z : Ω → S} (hZ : Measurable Z) [FiniteRange Z]
    {Y : Ω' → G} (hY : Measurable Y) [FiniteRange Y]
    {W : Ω' → T} (hW : Measurable W) [FiniteRange W]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    0 ≤ (condRuzsaDist X Z Y W μ μ') := by
  rw [condRuzsaDist_def]
  refine Kernel.rdist_nonneg ?_ ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ hX hZ
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ hY hW

noncomputable
def condRuzsaDist' (X : Ω → G) (Y : Ω' → G) (W : Ω' → T)
    (μ : Measure Ω := by volume_tac) (μ' : Measure Ω' := by volume_tac) [IsFiniteMeasure μ'] : ℝ :=
  (ProbabilityTheory.Kernel.rdist (Kernel.const Unit (μ.map X)) (condDistrib Y W μ') (Measure.dirac ()) (μ'.map W))

lemma condRuzsaDist'_def {T : Type*} [MeasurableSpace T]
    (X : Ω → G) (Y : Ω' → G) (W : Ω' → T) (μ : Measure Ω) (μ' : Measure Ω')
    [IsFiniteMeasure μ'] :
    (condRuzsaDist' X Y W μ μ') =
      (ProbabilityTheory.Kernel.rdist (Kernel.const Unit (μ.map X)) (condDistrib Y W μ') (Measure.dirac ()) (μ'.map W)) :=
  rfl

@[simp] lemma condRuzsaDist'_zero_right {T : Type*} [MeasurableSpace T]
    (X : Ω → G) (Y : Ω' → G) (W : Ω' → T) (μ : Measure Ω) :
    (condRuzsaDist' X Y W μ 0) = 0 := by
  simp only [condRuzsaDist'_def, Measure.map_zero, Kernel.rdist_zero_right]

lemma condRuzsaDist'_eq_sum {X : Ω → G} {Y : Ω' → G} {W : Ω' → T} (hY : Measurable Y)
    (hW : Measurable W) (μ : Measure Ω) (μ' : Measure Ω') [IsFiniteMeasure μ'] [FiniteRange W] :
    (condRuzsaDist' X Y W μ μ')
      = ∑ w ∈ FiniteRange.toFinset W, μ'.real (W ⁻¹' {w}) * (rdist X Y μ ((μ'[|W ← w]))) := by
  have : ∀ᵐ x ∂Measure.prod (dirac ()) (μ'.map W), x ∈
    ((Finset.univ (α := Unit) ×ˢ FiniteRange.toFinset W : Finset (Unit × T)) : Set (Unit × T)) := by
    apply Measure.prod_of_full_measure_finset
    · simp
    rw [Measure.map_apply ‹_› (by measurability)]
    convert measure_empty (μ := μ)
    simp [← FiniteRange.range]
  rw [condRuzsaDist'_def, Kernel.rdist, integral_eq_setIntegral this, setIntegral_finset _ .finset]
  simp_rw [Measure.prod_real_singleton, smul_eq_mul, Finset.sum_product]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  simp_rw [map_measureReal_apply hW (.singleton _)]
  congr with w
  by_cases hw : μ'.real (W ⁻¹' {w}) = 0
  · simp [hw]
  rw [rdist_eq_rdistm, condDistrib_apply hY hW _ _]
  · congr
    simp
  · intro h
    simp [h, measureReal_def] at hw

lemma condRuzsaDist'_eq_sum' {X : Ω → G} {Y : Ω' → G} {W : Ω' → T} (hY : Measurable Y)
    (hW : Measurable W) (μ : Measure Ω) (μ' : Measure Ω') [IsFiniteMeasure μ'] [Fintype T] :
    (condRuzsaDist' X Y W μ μ')
      = ∑ w, μ'.real (W ⁻¹' {w}) * (rdist X Y μ ((μ'[|W ← w]))) := by
  rw [condRuzsaDist'_eq_sum hY hW μ μ']
  apply Finset.sum_subset
  · simp
  intro w _ hw
  simp only [FiniteRange.mem_iff, not_exists] at hw
  have : W⁻¹' {w} = ∅ := by
    ext ω; simp [hw ω]
  simp [this]

open scoped ENNReal

lemma condRuzsaDist'_prod_eq_sum {X : Ω → G} {Y : Ω' → G} {W W' : Ω' → T}
    (μ : Measure Ω) (μ' : Measure Ω') (hY : Measurable Y) (hW' : Measurable W') (hW : Measurable W)
    [IsFiniteMeasure μ'] [FiniteRange W] [FiniteRange W'] :
    (condRuzsaDist' X Y ((pfrRandomPair W' W)) μ μ')
      = ∑ w ∈ FiniteRange.toFinset W, μ'.real (W ⁻¹' {w}) * (condRuzsaDist' X Y W' μ ((μ'[|W ← w]))) := by
  have : (condRuzsaDist' X Y ((pfrRandomPair W' W)) μ μ') = ∑ w ∈ ((FiniteRange.toFinset W') ×ˢ FiniteRange.toFinset W),
    μ'.real ((fun a => (W' a, W a)) ⁻¹' {w}) * (rdist X Y μ (μ'[|(fun a ↦ (W' a, W a)) ⁻¹' {w}])) := by
    rw [condRuzsaDist'_eq_sum hY (hW'.prodMk hW)]
    apply Finset.sum_subset
    · intro (t, t')
      simp only [FiniteRange.mem_iff, Prod.mk.injEq, Finset.mem_product, forall_exists_index,
        and_imp]
      exact fun ω h1 h2 ↦ ⟨⟨ω, h1⟩, ⟨ω, h2⟩⟩
    intro (t, t') _ ht
    simp only [FiniteRange.mem_iff, Prod.mk.injEq, not_exists, not_and] at ht
    have : (fun a => (W' a, W a)) ⁻¹' {(t, t')} = ∅ := by
      ext ω
      simpa using ht ω
    simp [this]
  rw [this, Finset.sum_product_right]
  congr 1 with w
  rw [condRuzsaDist'_eq_sum hY hW', Finset.mul_sum]
  congr 1 with w'
  rw [← mul_assoc]
  have A : (fun a ↦ (W' a, W a)) ⁻¹' {(w', w)} = W' ⁻¹' {w'} ∩ W⁻¹' {w} := by ext; simp
  congr 1
  · simp only [A, ProbabilityTheory.cond_real_apply (hW (.singleton w))]
    obtain hw | hw := eq_or_ne (μ'.real (W ⁻¹' {w})) 0
    · have : μ'.real (W' ⁻¹' {w'} ∩ W ⁻¹' {w}) = 0 :=
        measureReal_mono_null Set.inter_subset_right hw
      simp [hw, this]
    · rw [mul_inv_cancel_left₀ hw, Set.inter_comm]
  · congr 1
    rw [A, cond_cond_eq_cond_inter' (hW (.singleton _)) (hW' (.singleton _)), Set.inter_comm]
    finiteness

lemma condRuzsaDist'_prod_eq_sum' {X : Ω → G} {Y : Ω' → G} {W W' : Ω' → T}
    (μ : Measure Ω) (μ' : Measure Ω') (hY : Measurable Y) (hW' : Measurable W') (hW : Measurable W)
    [IsFiniteMeasure μ'] [Fintype T] :
    (condRuzsaDist' X Y ((pfrRandomPair W' W)) μ μ')
      = ∑ w, μ'.real (W ⁻¹' {w}) * (condRuzsaDist' X Y W' μ ((μ'[|W ← w]))) := by
  rw [condRuzsaDist'_prod_eq_sum μ μ' hY hW' hW]
  apply Finset.sum_subset
  · simp
  intro w _ hw
  simp only [FiniteRange.mem_iff, not_exists] at hw
  have : W⁻¹' {w} = ∅ := by
    ext ω; simp [hw ω]
  simp [this]

lemma condRuzsaDist'_eq_integral (X : Ω → G) {Y : Ω' → G} {W : Ω' → T}
    (hY : Measurable Y) (hW : Measurable W)
    (μ : Measure Ω) (μ' : Measure Ω') [IsFiniteMeasure μ'] [FiniteRange W] :
    (condRuzsaDist' X Y W μ μ')
      = (μ'.map W)[fun w ↦ (rdist X Y μ ((μ'[|W ← w])))] := by
  rw [condRuzsaDist'_eq_sum hY hW]
  simp_rw [← smul_eq_mul]
  have : ∀ᵐ x ∂(μ'.map W), x ∈ (FiniteRange.toFinset W : Set T) := by
    rw [ae_map_iff (by measurability) (by exact Finset.measurableSet _)]
    simp [← FiniteRange.range]
  rw [integral_eq_setIntegral this,  setIntegral_finset _ .finset]
  simp [map_measureReal_apply hW (MeasurableSet.singleton _),]

lemma condRuzsaDist_of_const {X : Ω → G} (hX : Measurable X)
    (Y : Ω' → G) (W : Ω' → T) (c : S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [FiniteRange W] :
    (condRuzsaDist X ((fun _ ↦ c)) Y W μ μ') = (condRuzsaDist' X Y W μ μ') := by
  rw [condRuzsaDist_def, condRuzsaDist'_def, Measure.map_const, measure_univ, one_smul,
    Kernel.rdist, Kernel.rdist, integral_prod _ (integrable_of_finiteSupport _), integral_dirac,
    integral_prod _ (integrable_of_finiteSupport _), integral_dirac]
  congr!
  rw [condDistrib_apply hX measurable_const] <;> simp

variable [Countable T] in

lemma condRuzsaDist_of_indep
    {X : Ω → G} {Z : Ω → S} {Y : Ω → G} {W : Ω → T}
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : IndepFun ((pfrRandomPair X Z)) ((pfrRandomPair Y W)) μ) [FiniteRange Z] [FiniteRange W] :
    (condRuzsaDist X Z Y W μ μ) = (ProbabilityTheory.condEntropy (X - Y) ((pfrRandomPair Z W)) μ) - (ProbabilityTheory.condEntropy X Z μ)/2 - (ProbabilityTheory.condEntropy Y W μ)/2 := by
  rw [condRuzsaDist_def, Kernel.rdist_eq', condEntropy_eq_kernel_entropy _ (hZ.prodMk hW),
    condEntropy_eq_kernel_entropy hX hZ, condEntropy_eq_kernel_entropy hY hW]
  swap; · exact hX.sub hY
  congr 2
  have hZW : IndepFun Z W μ := h.comp measurable_snd measurable_snd
  have hZW_map : μ.map ((pfrRandomPair Z W)) = (μ.map Z).prod (μ.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).mp hZW
  rw [← hZW_map]
  refine Kernel.entropy_congr ?_
  have : Kernel.map (condDistrib ((pfrRandomPair X Y)) ((pfrRandomPair Z W)) μ) (fun x ↦ x.1 - x.2)
      =ᵐ[μ.map ((pfrRandomPair Z W))] condDistrib (X - Y) ((pfrRandomPair Z W)) μ :=
    (condDistrib_comp (by fun_prop) (by fun_prop) (by fun_prop)).symm
  refine (this.symm.trans ?_).symm
  suffices Kernel.prodMkRight T (condDistrib X Z μ)
        ×ₖ Kernel.prodMkLeft S (condDistrib Y W μ)
      =ᵐ[μ.map ((pfrRandomPair Z W))] condDistrib ((pfrRandomPair X Y)) ((pfrRandomPair Z W)) μ by
    filter_upwards [this] with x hx
    rw [Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop), hx]
  exact (condDistrib_eq_prod_of_indepFun hX hZ hY hW μ h).symm

variable [Countable T] in

lemma condRuzsaDist'_of_indep {X : Ω → G} {Y : Ω → G} {W : Ω → T}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : IndepFun X ((pfrRandomPair Y W)) μ) [FiniteRange W] :
    (condRuzsaDist' X Y W μ μ) = (ProbabilityTheory.condEntropy (X - Y) W μ) - (ProbabilityTheory.entropy X μ)/2 - (ProbabilityTheory.condEntropy Y W μ)/2 := by
  rw [condRuzsaDist'_def, Kernel.rdist_eq', condEntropy_eq_kernel_entropy _ hW,
    condEntropy_eq_kernel_entropy hY hW, entropy_eq_kernel_entropy]
  rotate_left
  · exact hX.sub hY
  congr 2
  let Z : Ω → Unit := fun _ ↦ ()
  rw [← condDistrib_unit_right hX μ]
  have h' : IndepFun ((pfrRandomPair X Z)) ((pfrRandomPair Y W)) μ := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have : (pfrRandomPair X Z) ⁻¹' s = X ⁻¹' ((fun c ↦ (c, ())) ⁻¹' s) := by ext1 y; simp
    rw [this]
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h
    exact h _ _ (measurable_prodMk_right hs) ht
  have h_indep := condDistrib_eq_prod_of_indepFun hX measurable_const hY hW _ h'
  have h_meas_eq : μ.map ((pfrRandomPair Z W)) = (Measure.dirac ()).prod (μ.map W) := by
    ext s hs
    rw [Measure.map_apply (measurable_const.prodMk hW) hs, Measure.prod_apply hs, lintegral_dirac,
      Measure.map_apply hW (measurable_prodMk_left hs)]
    congr
  rw [← h_meas_eq]
  have : Kernel.map (Kernel.prodMkRight T (condDistrib X Z μ)
        ×ₖ Kernel.prodMkLeft Unit (condDistrib Y W μ)) (fun x ↦ x.1 - x.2)
      =ᵐ[μ.map ((pfrRandomPair Z W))] Kernel.map (condDistrib ((pfrRandomPair X Y)) ((pfrRandomPair Z W)) μ) (fun x ↦ x.1 - x.2) := by
    filter_upwards [h_indep] with y hy
    conv_rhs => rw [Kernel.map_apply _ (by fun_prop), hy]
    rw [← Kernel.mapOfMeasurable_eq_map _ (by fun_prop)]
    rfl
  rw [Kernel.entropy_congr this]
  have : Kernel.map (condDistrib ((pfrRandomPair X Y)) ((pfrRandomPair Z W)) μ) (fun x ↦ x.1 - x.2)
      =ᵐ[μ.map ((pfrRandomPair Z W))] condDistrib (X - Y) ((pfrRandomPair Z W)) μ :=
    (condDistrib_comp (by fun_prop) (by fun_prop) (by fun_prop)).symm
  rw [Kernel.entropy_congr this]
  have h_meas : μ.map ((pfrRandomPair Z W)) = (μ.map W).map (Prod.mk ()) := by
    ext s hs
    rw [Measure.map_apply measurable_prodMk_left hs, h_meas_eq, Measure.prod_apply hs,
      lintegral_dirac]
  have h_ker : condDistrib (X - Y) ((pfrRandomPair Z W)) μ
      =ᵐ[μ.map ((pfrRandomPair Z W))] Kernel.prodMkLeft Unit (condDistrib (X - Y) W μ) := by
    rw [Filter.EventuallyEq, ae_iff_of_countable]
    intro x hx
    rw [Measure.map_apply (measurable_const.prodMk hW) (.singleton _)] at hx
    ext s hs
    have h_preimage_eq : (fun a ↦ (PUnit.unit, W a)) ⁻¹' {x} = W ⁻¹' {x.2} := by
      conv_lhs => rw [← Prod.eta x, ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
      ext1 y
      simp
    rw [Kernel.prodMkLeft_apply, condDistrib_apply' _ (measurable_const.prodMk hW) _ _ hx hs,
      condDistrib_apply' _ hW _ _ _ hs]
    rotate_left
    · exact hX.sub hY
    · convert hx
      exact h_preimage_eq.symm
    · exact hX.sub hY
    congr
  rw [Kernel.entropy_congr h_ker, h_meas, Kernel.entropy_prodMkLeft_unit]

omit [Countable S] in

set_option maxHeartbeats 1200000 in
lemma condRuzsaDist_of_copy {X : Ω → G} (hX : Measurable X) {Z : Ω → S} (hZ : Measurable Z)
    {Y : Ω' → G} (hY : Measurable Y) {W : Ω' → T} (hW : Measurable W)
    {X' : Ω'' → G} (hX' : Measurable X') {Z' : Ω'' → S} (hZ' : Measurable Z')
    {Y' : Ω''' → G} (hY' : Measurable Y') {W' : Ω''' → T} (hW' : Measurable W')
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure μ''] [IsFiniteMeasure μ''']
    (h1 : IdentDistrib ((pfrRandomPair X Z)) ((pfrRandomPair X' Z')) μ μ'') (h2 : IdentDistrib ((pfrRandomPair Y W)) ((pfrRandomPair Y' W')) μ' μ''')
    [FiniteRange Z] [FiniteRange W] [FiniteRange Z'] [FiniteRange W'] :
    (condRuzsaDist X Z Y W μ μ') = (condRuzsaDist X' Z' Y' W' μ'' μ''') := by
  classical
  set A := (FiniteRange.toFinset Z) ∪ (FiniteRange.toFinset Z')
  set B := (FiniteRange.toFinset W) ∪ (FiniteRange.toFinset W')
  have hfull : ∀ᵐ x ∂Measure.prod (μ.map Z) (μ'.map W), x ∈
      ((A ×ˢ B : Finset (S × T)): Set (S × T)) := by
    simp only [A, B]
    apply Measure.prod_of_full_measure_finset
    all_goals {
      rw [Measure.map_apply ‹_›]
      convert measure_empty (μ := μ)
      simp [← FiniteRange.range]
      measurability
    }
  have hfull' : ∀ᵐ x ∂Measure.prod (μ''.map Z') (μ'''.map W'), x ∈
    ((A ×ˢ B : Finset (S × T)): Set (S × T)) := by
    simp only [A, B]
    apply Measure.prod_of_full_measure_finset
    all_goals {
      rw [Measure.map_apply ‹_›]
      convert measure_empty (μ := μ)
      simp [← FiniteRange.range]
      measurability
    }
  rw [condRuzsaDist_def, condRuzsaDist_def, Kernel.rdist, Kernel.rdist,
    integral_eq_setIntegral hfull, integral_eq_setIntegral hfull', setIntegral_finset _ .finset,
    setIntegral_finset _ .finset]
  have hZZ' : μ.map Z = μ''.map Z' := (h1.comp measurable_snd).map_eq
  have hWW' : μ'.map W = μ'''.map W' := (h2.comp measurable_snd).map_eq
  simp_rw [Measure.prod_real_apply_singleton, ← hZZ', ← hWW',
    map_measureReal_apply hZ (.singleton _), map_measureReal_apply hW (.singleton _)]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  by_cases hz : μ (Z ⁻¹' {x.1}) = 0
  · simp only [smul_eq_mul, mul_eq_mul_left_iff, mul_eq_zero]
    refine .inr <| .inl ?_
    simp [Measure.real, hz]
  by_cases hw : μ' (W ⁻¹' {x.2}) = 0
  · simp only [smul_eq_mul, mul_eq_mul_left_iff, mul_eq_zero]
    refine .inr <| .inr ?_
    simp [Measure.real, hw]
  refine congrArg (fun v : ℝ ↦ (μ.real (Z ⁻¹' {x.1}) * μ'.real (W ⁻¹' {x.2})) • v) (congrArg₂ Kernel.rdistm ?_ ?_)
  · have hZZ'x : μ (Z ⁻¹' {x.1}) = μ'' (Z' ⁻¹' {x.1}) := by
      have : μ.map Z {x.1} = μ''.map Z' {x.1} := by rw [hZZ']
      rwa [Measure.map_apply hZ (.singleton _),
        Measure.map_apply hZ' (.singleton _)] at this
    ext s hs
    rw [condDistrib_apply' hX hZ _ _ hz hs, condDistrib_apply' hX' hZ' _ _ _ hs]
    swap; · rwa [hZZ'x] at hz
    rw [hZZ'x]
    refine congrArg (fun v : ℝ≥0∞ ↦ (μ'' (Z' ⁻¹' {x.1}))⁻¹ * v) ?_
    have : μ.map ((pfrRandomPair X Z)) (s ×ˢ {x.1}) = μ''.map ((pfrRandomPair X' Z')) (s ×ˢ {x.1}) := by rw [h1.map_eq]
    rwa [Measure.map_apply (hX.prodMk hZ) (hs.prod (.singleton _)),
      Measure.map_apply (hX'.prodMk hZ') (hs.prod (.singleton _)),
      Set.mk_preimage_prod, Set.mk_preimage_prod, Set.inter_comm,
      Set.inter_comm ((fun a ↦ X' a) ⁻¹' s)] at this
  · have hWW'x : μ' (W ⁻¹' {x.2}) = μ''' (W' ⁻¹' {x.2}) := by
      have : μ'.map W {x.2} = μ'''.map W' {x.2} := by rw [hWW']
      rwa [Measure.map_apply hW (.singleton _),
        Measure.map_apply hW' (.singleton _)] at this
    ext s hs
    rw [condDistrib_apply' hY hW _ _ hw hs, condDistrib_apply' hY' hW' _ _ _ hs]
    swap; · rwa [hWW'x] at hw
    rw [hWW'x]
    refine congrArg (fun v : ℝ≥0∞ ↦ (μ''' (W' ⁻¹' {x.2}))⁻¹ * v) ?_
    have : μ'.map ((pfrRandomPair Y W)) (s ×ˢ {x.2}) = μ'''.map ((pfrRandomPair Y' W')) (s ×ˢ {x.2}) := by rw [h2.map_eq]
    rwa [Measure.map_apply (hY.prodMk hW) (hs.prod (.singleton _)),
      Measure.map_apply (hY'.prodMk hW') (hs.prod (.singleton _)),
      Set.mk_preimage_prod, Set.mk_preimage_prod, Set.inter_comm,
      Set.inter_comm ((fun a ↦ Y' a) ⁻¹' s)] at this

set_option maxHeartbeats 1200000 in
lemma condRuzsaDist'_of_copy (X : Ω → G) {Y : Ω' → G} (hY : Measurable Y)
    {W : Ω' → T} (hW : Measurable W)
    (X' : Ω'' → G) {Y' : Ω''' → G} (hY' : Measurable Y') {W' : Ω''' → T} (hW' : Measurable W')
    [IsFiniteMeasure μ'] [IsFiniteMeasure μ''']
    (h1 : IdentDistrib X X' μ μ'') (h2 : IdentDistrib ((pfrRandomPair Y W)) ((pfrRandomPair Y' W')) μ' μ''')
    [FiniteRange W] [FiniteRange W'] :
    (condRuzsaDist' X Y W μ μ') = (condRuzsaDist' X' Y' W' μ'' μ''') := by
  classical
  set A := (FiniteRange.toFinset W) ∪ (FiniteRange.toFinset W')
  have hfull : ∀ᵐ x ∂Measure.prod (dirac ()) (μ'.map W), x ∈
      ((Finset.univ (α := Unit) ×ˢ A : Finset (Unit × T)) : Set (Unit × T)) := by
    apply Measure.prod_of_full_measure_finset
    · simp
    simp only [A]
    rw [Measure.map_apply ‹_› (by measurability)]
    convert measure_empty (μ := μ)
    simp [← FiniteRange.range]
  have hfull' : ∀ᵐ x ∂Measure.prod (dirac ()) (μ'''.map W'), x ∈
      ((Finset.univ (α := Unit) ×ˢ A : Finset (Unit × T)) : Set (Unit × T)) := by
    apply Measure.prod_of_full_measure_finset
    · simp
    simp only [A]
    rw [Measure.map_apply ‹_› (by measurability)]
    convert measure_empty (μ := μ)
    simp [← FiniteRange.range]
  rw [condRuzsaDist'_def, condRuzsaDist'_def, Kernel.rdist, Kernel.rdist,
    integral_eq_setIntegral hfull, integral_eq_setIntegral hfull', setIntegral_finset _ .finset,
    setIntegral_finset _ .finset]
  have hWW' : μ'.map W = μ'''.map W' := (h2.comp measurable_snd).map_eq
  simp_rw [Measure.prod_real_apply_singleton, ← hWW', map_measureReal_apply hW (.singleton _)]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  by_cases hw : μ' (W ⁻¹' {x.2}) = 0
  · simp only [smul_eq_mul, mul_eq_mul_left_iff, mul_eq_zero]
    refine .inr <| .inr ?_
    simp [Measure.real, hw]
  refine congrArg (fun v : ℝ ↦ ((dirac ()).real {x.1} * μ'.real (W ⁻¹' {x.2})) • v) (congrArg₂ Kernel.rdistm ?_ ?_)
  · rw [Kernel.const_apply, Kernel.const_apply, h1.map_eq]
  · have hWW'x : μ' (W ⁻¹' {x.2}) = μ''' (W' ⁻¹' {x.2}) := by
      have : μ'.map W {x.2} = μ'''.map W' {x.2} := by rw [hWW']
      rwa [Measure.map_apply hW (.singleton _),
        Measure.map_apply hW' (.singleton _)] at this
    ext s hs
    rw [condDistrib_apply' hY hW _ _ hw hs, condDistrib_apply' hY' hW' _ _ _ hs]
    swap; · rwa [hWW'x] at hw
    rw [hWW'x]
    refine congrArg (fun v : ℝ≥0∞ ↦ (μ''' (W' ⁻¹' {x.2}))⁻¹ * v) ?_
    have : μ'.map ((pfrRandomPair Y W)) (s ×ˢ {x.2}) = μ'''.map ((pfrRandomPair Y' W')) (s ×ˢ {x.2}) := by rw [h2.map_eq]
    rwa [Measure.map_apply (hY.prodMk hW) (hs.prod (.singleton _)),
      Measure.map_apply (hY'.prodMk hW') (hs.prod (.singleton _)),
      Set.mk_preimage_prod, Set.mk_preimage_prod, Set.inter_comm,
      Set.inter_comm ((fun a ↦ Y' a) ⁻¹' s)] at this

set_option maxHeartbeats 1200000 in
lemma condRuszaDist_prod_eq_of_indepFun {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → G} {Y : Ω' → G}
    {W W' : Ω' → T} (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hW' : Measurable W') (h : IndepFun ((pfrRandomPair Y W)) W' μ')
    [IsProbabilityMeasure μ'] [Finite T] :
    (condRuzsaDist' X Y ((pfrRandomPair W W')) μ μ') = (condRuzsaDist' X Y W μ μ') := by
  cases nonempty_fintype T
  rw [condRuzsaDist'_prod_eq_sum' _ _ hY hW hW']
  have : (condRuzsaDist' X Y W μ μ') = ∑ z, μ'.real (W' ⁻¹' {z}) * (condRuzsaDist' X Y W μ μ') := by
    rw [← Finset.sum_mul, sum_measureReal_preimage_singleton _ fun _ _ ↦ hW' <| .singleton _]
    simp
  rw [this]
  refine Finset.sum_congr rfl (fun w hwmem ↦ ?_)
  obtain hw | hw := eq_or_ne (μ'.real (W' ⁻¹' {w})) 0
  · simp [hw]
  refine congrArg (fun v : ℝ ↦ μ'.real (W' ⁻¹' {w}) * v) ?_
  apply condRuzsaDist'_of_copy _ hY hW _ hY hW (IdentDistrib.refl hX.aemeasurable)
    (h.identDistrib_cond (MeasurableSet.singleton w) (hY.prodMk hW) hW' ?_).symm
  intro h
  simp [measureReal_def, h] at hw

variable (μ μ') in
lemma condRuzsaDist_comp_right {T' : Type*} [Finite T] [Finite T'] [MeasurableSpace T']
    [MeasurableSingletonClass T'] [IsFiniteMeasure μ']
    (X : Ω → G) (Y : Ω' → G) (W : Ω' → T) (e : T → T')
    (hY : Measurable Y) (hW : Measurable W) (he : Measurable e)
    (h'e : Injective e) :
    (condRuzsaDist' X Y (e ∘ W) μ μ') = (condRuzsaDist' X Y W μ μ') := by
  cases nonempty_fintype T
  cases nonempty_fintype T'
  rw [condRuzsaDist'_eq_sum' hY (he.comp hW), condRuzsaDist'_eq_sum' hY hW]
  have A i : e ⁻¹' {e i} = {i} := by ext x; simp [h'e.eq_iff]
  symm
  refine Fintype.sum_of_injective e h'e _ _ (fun i hi ↦ ?_) (by simp [Set.preimage_comp, A])
  suffices e ⁻¹' {i} = ∅ by simp [Set.preimage_comp, this]
  simpa [Set.eq_empty_iff_forall_notMem] using hi

lemma condRuzsaDist_of_inj_map {G' : Type*} [Countable G'] [AddCommGroup G']
  [MeasurableSpace G'] [MeasurableSingletonClass G'] [IsProbabilityMeasure μ]
  (Y : Fin 4 → Ω → G) (h_indep : IndepFun ((pfrRandomPair (Y 0) (Y 2))) ((pfrRandomPair (Y 1) (Y 3))) μ)
  (h_meas : ∀ i, Measurable (Y i)) (π : G × G →+ G')
  (hπ : ∀ (h : G), Injective (fun g ↦ π (g, h)))
  [FiniteRange (Y 2)] [FiniteRange (Y 3)] :
    (condRuzsaDist (π ∘ (pfrRandomPair (Y 0) (Y 2))) (Y 2) (π ∘ (pfrRandomPair (Y 1) (Y 3))) (Y 3) μ μ) = (condRuzsaDist (Y 0) (Y 2) (Y 1) (Y 3) μ μ) := by
  let f (h : G) (g : G) : G' := π (g, h)
  let f' : G × G → G → G' := fun (h1, h2) ↦ fun g ↦ π (g, h1 - h2)
  have hf' (t : G × G) : Injective (f' t) := fun _ _ h ↦ hπ _ h
  let f'' : G × G → G' × G := fun (g, h) ↦ (π (g, h), h)
  have hf'' : Measurable f'' := .of_discrete
  have hm1 : Measurable (Y 0 - Y 1) := (h_meas 0).sub (h_meas 1)
  have hm2 : Measurable ((pfrRandomPair (Y 2) (Y 3))) := (h_meas 2).prodMk (h_meas 3)
  rw [condRuzsaDist_of_indep (h_meas 0) (h_meas 2) (h_meas 1) (h_meas 3) μ h_indep,
    condRuzsaDist_of_indep (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) μ
    (by exact h_indep.comp hf'' hf''),
    ← condEntropy_of_injective μ hm1 hm2 f' hf', ← map_comp_sub π,
    ← condEntropy_of_injective μ (h_meas 0) (h_meas 2) f hπ,
    ← condEntropy_of_injective μ (h_meas 1) (h_meas 3) f hπ]
  rfl

lemma condRuzsaDist'_of_inj_map [IsProbabilityMeasure μ] [Module (ZMod 2) G]
  {X B C : Ω → G}
    (hX : Measurable X) (hB : Measurable B) (hC : Measurable C)
    (h_indep : IndepFun X ((pfrRandomPair B C)) μ) [FiniteRange X] [FiniteRange B] [FiniteRange C] :
    (condRuzsaDist' X B (B + C) μ μ) = (condRuzsaDist' X C (B + C) μ μ) := by
  let π : G × G →+ G :=
  { toFun := fun x ↦ x.2 - x.1
    map_zero' := by simp
    map_add' := fun a b ↦ by simp only [Prod.snd_add, Prod.fst_add, ZModModule.sub_eq_add]; abel }
  let Y : Fin 4 → Ω → G := ![-X, C, fun _ ↦ 0, B + C]
  have : FiniteRange (Y 0) := by simp [Y]; infer_instance
  have : FiniteRange (Y 1) := by simp [Y]; infer_instance
  have : FiniteRange (Y 2) := by simp [Y]; infer_instance
  have : FiniteRange (Y 3) := by simp [Y]; infer_instance
  have hY_meas i : Measurable (Y i) := by
    fin_cases i; exacts [hX.neg, hC, measurable_const, hB.add hC]
  calc (condRuzsaDist' X B (B + C) μ μ)
    = (condRuzsaDist X (fun _ : Ω ↦ (0 : G)) B (B + C) μ μ) := by rw [condRuzsaDist_of_const hX]
  _ = (condRuzsaDist (π ∘ (pfrRandomPair (-X) (fun _ : Ω ↦ (0 : G)))) (fun _ : Ω ↦ (0 : G)) (π ∘ (pfrRandomPair C (B + C))) (B + C) μ μ) := by
    congr
    · ext1 ω; simp [π]
    · ext1 ω
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, comp_apply, Pi.add_apply, π]
      abel
  _ = (condRuzsaDist (π ∘ (pfrRandomPair (Y 0) (Y 2))) (Y 2) (π ∘ (pfrRandomPair (Y 1) (Y 3))) (Y 3) μ μ) := by congr
  _ = (condRuzsaDist (-X) (fun _ : Ω ↦ (0 : G)) C (B + C) μ μ) := by
    rw [condRuzsaDist_of_inj_map _ _ hY_meas π (fun _ ↦ sub_right_injective)]
    · congr
    · have h1 : ((pfrRandomPair (Y 0) (Y 2))) = (fun x ↦ (-x, 0)) ∘ X := by ext1 ω; simp [Y]
      have h2 : ((pfrRandomPair (Y 1) (Y 3))) = (fun p ↦ (p.2, p.1 + p.2)) ∘ ((pfrRandomPair B C)) := by
        ext ω : 1; simp [ZModModule.neg_eq_self, Y]
      rw [h1, h2]
      refine h_indep.comp ?_ ?_
      · exact measurable_neg.prodMk measurable_const
      · exact measurable_snd.prodMk (measurable_fst.add measurable_snd)
  _ = (condRuzsaDist' (-X) C (B + C) μ μ) := by rw [condRuzsaDist_of_const]; exact hX.neg
  _ = (condRuzsaDist' X C (B + C) μ μ) := by simp_rw [ZModModule.neg_eq_self]

lemma condRuzsaDist'_of_inj_map' [Module (ZMod 2) G] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ''] {A : Ω'' → G} {B C : Ω → G} (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) [FiniteRange A] [FiniteRange B] [FiniteRange C] :
    (condRuzsaDist' A B (B + C) μ'' μ) = (condRuzsaDist' A C (B + C) μ'' μ) := by

  let Ω' := Ω'' × Ω
  set X₂' : Ω' → G := A ∘ Prod.fst with hX₂'_def
  have hX₂' : Measurable X₂' := hA.comp measurable_fst
  let B' : Ω' → G := B ∘ Prod.snd
  have hB' : Measurable B' := hB.comp measurable_snd
  let C' : Ω' → G := C ∘ Prod.snd
  have hC' : Measurable C' := hC.comp measurable_snd
  let μ' : Measure Ω' := Measure.prod μ'' μ
  have : IsProbabilityMeasure μ' := by infer_instance

  have h1 : (condRuzsaDist' A B (B + C) μ'' μ) = (condRuzsaDist' X₂' B' (B' + C') μ' μ') := by
    refine condRuzsaDist'_of_copy A hB (by fun_prop) X₂' hB' (by fun_prop) ?_ ?_
    · constructor
      · exact hA.aemeasurable
      · exact hX₂'.aemeasurable
      · rw [← Measure.map_map hA measurable_fst]
        simp [μ']
    · constructor
      · exact (hB.prodMk (hB.add hC)).aemeasurable
      · exact (hB'.prodMk (hB'.add hC')).aemeasurable
      · have : (pfrRandomPair B' (B' + C')) = ((pfrRandomPair B (B + C))) ∘ Prod.snd := by ext1 _; simp [C', B']
        rw [this, ← Measure.map_map _ measurable_snd]
        · simp only [Measure.map_snd_prod, measure_univ, one_smul, μ']
        · exact hB.prodMk (hB.add hC)
  have h2 : (condRuzsaDist' A C (B + C) μ'' μ) = (condRuzsaDist' X₂' C' (B' + C') μ' μ') := by
    apply condRuzsaDist'_of_copy _ hC (by fun_prop) X₂' hC' (by fun_prop) ?_ ?_
    · constructor
      · exact hA.aemeasurable
      · exact hX₂'.aemeasurable
      · rw [← Measure.map_map hA measurable_fst]
        simp [μ']
    · constructor
      · exact (hC.prodMk (hB.add hC)).aemeasurable
      · exact (hC'.prodMk (hB'.add hC')).aemeasurable
      · have : (pfrRandomPair C' (B' + C')) = ((pfrRandomPair C (B + C))) ∘ Prod.snd := by ext1 _; simp [B', C']
        rw [this, ← Measure.map_map _ measurable_snd]
        · simp only [Measure.map_snd_prod, measure_univ, one_smul, μ']
        · exact hC.prodMk (hB.add hC)
  rw [h1, h2, condRuzsaDist'_of_inj_map hX₂' hB' hC']
  rw [indepFun_iff_map_prod_eq_prod_map_map hX₂'.aemeasurable (hB'.prodMk hC').aemeasurable]
  have h_prod : (fun ω ↦ (X₂' ω, pfrRandomPair B' C' ω)) = Prod.map A ((pfrRandomPair B C)) := by
    ext1
    simp only [comp_apply, X₂', B', C']
    rfl
  have h_comp_snd : (fun a ↦ (B' a, C' a)) = ((pfrRandomPair B C)) ∘ Prod.snd := by ext1; simp [B', C']
  rw [h_prod, h_comp_snd, hX₂'_def, ← Measure.map_map _ measurable_snd,
    ← Measure.map_map _ measurable_fst, Measure.map_prod_map]
  rotate_left
  · exact hA
  · exact hB.prodMk hC
  · exact hA
  · exact hB.prodMk hC
  simp [μ']

lemma kaimanovich_vershik {X Y Z : Ω → G} (h : iIndepFun ![X, Y, Z] μ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (ProbabilityTheory.entropy (X + Y + Z) μ) - (ProbabilityTheory.entropy (X + Y) μ) ≤ (ProbabilityTheory.entropy (Y + Z) μ) - (ProbabilityTheory.entropy Y μ) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  suffices ((ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ) + (ProbabilityTheory.entropy Z μ)) + (ProbabilityTheory.entropy (X + Y + Z) μ)
    ≤ ((ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy (Y + Z) μ)) + ((ProbabilityTheory.entropy Z μ) + (ProbabilityTheory.entropy (X + Y) μ)) by linarith
  have : ∀ (i : Fin 3), Measurable (![X, Y, Z] i) := fun i ↦ by fin_cases i <;> assumption
  convert entropy_triple_add_entropy_le μ hX hZ (show Measurable (X + (Y + Z)) by fun_prop)
    using 2
  · calc
      (ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ) + (ProbabilityTheory.entropy Z μ) = (ProbabilityTheory.entropy ((pfrRandomPair X Y)) μ) + (ProbabilityTheory.entropy Z μ) := by
        rw [IndepFun.entropy_pair_eq_add hX hY]
        exact h.indepFun (show 0 ≠ 1 by decide)
      _ = (ProbabilityTheory.entropy ((pfrRandomPair ((pfrRandomPair X Y)) Z)) μ) := by
        rw [IndepFun.entropy_pair_eq_add (hX.prodMk hY) hZ]
        exact h.indepFun_prodMk this 0 1 2 (by decide) (by decide)
      _ = (ProbabilityTheory.entropy ((pfrRandomPair X ((pfrRandomPair Z (X + (Y + Z)))))) μ) := by
        apply entropy_of_comp_eq_of_comp μ (by fun_prop) (by fun_prop)
          (fun ((x, y), z) ↦ (x, z, x + y + z)) (fun (a, b, c) ↦ ((a, c - a - b), b))
        all_goals { funext ω; dsimp [pfrRandomPair]; ext <;> dsimp; abel }
  · rw [add_assoc]
  · symm
    refine (entropy_add_right hX (by fun_prop) _).trans <|
      IndepFun.entropy_pair_eq_add hX (by fun_prop) ?_
    exact h.indepFun_add_right this 0 1 2 (by decide) (by decide)
  · rw [eq_comm, ← add_assoc]
    refine (entropy_add_right' hZ (by fun_prop) _).trans <|
      IndepFun.entropy_pair_eq_add hZ (by fun_prop) ?_
    exact h.indepFun_add_right this 2 0 1 (by decide) (by decide)

lemma kaimanovich_vershik' {X Y Z : Ω → G} (h : iIndepFun ![X, Y, Z] μ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (ProbabilityTheory.entropy (X - (Y + Z)) μ) - (ProbabilityTheory.entropy (X - Y) μ) ≤ (ProbabilityTheory.entropy (Y + Z) μ) - (ProbabilityTheory.entropy Y μ) := by
  rw [← entropy_neg (X := Y + Z) (by fun_prop), ← entropy_neg hY]
  simp_rw [sub_eq_add_neg, neg_add, ← add_assoc]
  refine kaimanovich_vershik ?_ hX hY.neg hZ.neg
  convert (h.neg 1).neg 2
  ext i; fin_cases i
  · simp (discharger := decide)
  · simp (discharger := decide)
  · rw [← show ∀ h : 2 < 3, (2 : Fin 3) = ⟨2, h⟩ by intro; rfl]
    simp (discharger := decide)

section BalogSzemerediGowers

lemma ent_bsg [IsProbabilityMeasure μ] {A B : Ω → G} (hA : Measurable A) (hB : Measurable B)
    [Finite G] :
    (μ.map (A + B))[fun z ↦ (rdist A B (μ[|(A + B) ⁻¹' {z}]) (μ[|(A + B) ⁻¹' {z}]))]
      ≤ 3 * (ProbabilityTheory.mutualInfo A B μ) + 2 * (ProbabilityTheory.entropy (A + B) μ) - (ProbabilityTheory.entropy A μ) - (ProbabilityTheory.entropy B μ) := by
  let Z := A + B
  have hZ : Measurable Z := hA.add hB
  obtain ⟨Ω', _, AB₁, AB₂, Z', ν, _, hAB₁, hAB₂, hZ', hABZ, hABZ₁, hABZ₂, hZ₁, hZ₂⟩ :=
    condIndep_copies' ((pfrRandomPair A B)) Z (hA.prodMk hB) hZ μ (fun (a, b) c ↦ c = a + b)
    .of_discrete (Eventually.of_forall fun _ ↦ rfl)
  let A₁ := fun ω ↦ (AB₁ ω).1
  let B₁ := fun ω ↦ (AB₁ ω).2
  let A₂ := fun ω ↦ (AB₂ ω).1
  let B₂ := fun ω ↦ (AB₂ ω).2
  replace hZ₁ : Z' = A₁ + B₁ := funext hZ₁
  replace hZ₂ : Z' = A₂ + B₂ := funext hZ₂
  have hA₁ : Measurable A₁ := hAB₁.fst
  have hB₁ : Measurable B₁ := hAB₁.snd
  have hA₂ : Measurable A₂ := hAB₂.fst
  have hB₂ : Measurable B₂ := hAB₂.snd
  have hZZ' : IdentDistrib Z' Z ν μ := hABZ₁.comp measurable_snd
  have :=
    calc
      (ProbabilityTheory.entropy ((pfrRandomPair A₁ ((pfrRandomPair B₁ (A₁ - B₂))))) ν)
        = (ProbabilityTheory.entropy ((pfrRandomPair ((pfrRandomPair A₁ B₁)) ((pfrRandomPair ((pfrRandomPair A₂ B₂)) Z')))) ν) := entropy_of_comp_eq_of_comp _
          (hA₁.prodMk <| hB₁.prodMk <| hA₁.sub hB₂) (hAB₁.prodMk <| hAB₂.prodMk hZ')
            (fun (a, b, c) ↦ ((a, b), (b + c, a - c), a + b))
            (fun ((a, b), (_c, d), _e) ↦ (a, b, a - d))
          (by funext; simpa [sub_add_eq_add_sub, Prod.ext_iff, ← hZ₁, hZ₂, two_nsmul,
            ← add_sub_assoc, add_comm, eq_sub_iff_add_eq]
             using congr_fun (hZ₂.symm.trans hZ₁) _) rfl
      _ = (ProbabilityTheory.entropy ((pfrRandomPair ((pfrRandomPair A₁ B₁)) Z')) ν) + (ProbabilityTheory.entropy ((pfrRandomPair ((pfrRandomPair A₂ B₂)) Z')) ν) - (ProbabilityTheory.entropy Z' ν) :=
        ent_of_cond_indep _ hAB₁ hAB₂ hZ' hABZ
      _ = 2 * (ProbabilityTheory.entropy ((pfrRandomPair ((pfrRandomPair A B)) Z)) μ) - (ProbabilityTheory.entropy Z μ) := by
        rw [two_mul]
        congr 1
        · congr 1 <;> exact IdentDistrib.entropy_congr ‹_›
        · exact hZZ'.entropy_congr
      _ = 2 * (ProbabilityTheory.entropy ((pfrRandomPair A B)) μ) - (ProbabilityTheory.entropy Z μ) := by
        congr 2
        exact entropy_prod_comp (hA.prodMk hB) _ fun x ↦ x.1 + x.2
  have :=
    calc
      (ProbabilityTheory.entropy ((pfrRandomPair A₁ (A₁ - B₂))) ν)
        = (ProbabilityTheory.entropy ((pfrRandomPair A₁ B₂)) ν) := entropy_sub_right hA₁ hB₂ _
      _ ≤ (ProbabilityTheory.entropy A₁ ν) + (ProbabilityTheory.entropy B₂ ν) := entropy_pair_le_add hA₁ hB₂ _
      _ = (ProbabilityTheory.entropy A μ) + (ProbabilityTheory.entropy B μ) := by
        congr 1
        · exact (hABZ₁.comp measurable_fst.fst).entropy_congr
        · exact (hABZ₂.comp measurable_fst.snd).entropy_congr
  have :=
    calc
      (ProbabilityTheory.entropy ((pfrRandomPair B₁ (A₁ - B₂))) ν)
        = (ProbabilityTheory.entropy ((pfrRandomPair A₂ B₁)) ν) := by
          rw [entropy_comm hB₁ (show Measurable (A₁ - B₂) from hA₁.sub hB₂),
            ← entropy_sub_left' hA₂ hB₁, sub_eq_sub_iff_add_eq_add.2 <| hZ₁.symm.trans hZ₂]
      _ ≤ (ProbabilityTheory.entropy A₂ ν) + (ProbabilityTheory.entropy B₁ ν) := entropy_pair_le_add hA₂ hB₁ _
      _ = (ProbabilityTheory.entropy A μ) + (ProbabilityTheory.entropy B μ) := by
        congr 1
        · exact (hABZ₂.comp measurable_fst.fst).entropy_congr
        · exact (hABZ₁.comp measurable_fst.snd).entropy_congr
  have :=
    calc
     _ ≤ _ := entropy_triple_add_entropy_le ν hA₁ hB₁ (show Measurable (A₁ - B₂) from hA₁.sub hB₂)
     _ ≤ _ := add_le_add ‹_› ‹_›
  have :=
    calc
      (ProbabilityTheory.condEntropy (A₁ - B₂) Z' ν)
        ≤ (ProbabilityTheory.entropy (A₁ - B₂) ν) := condEntropy_le_entropy _ (hA₁.sub hB₂) hZ'
      _ ≤ _ := le_sub_iff_add_le'.2 ‹_›
      _ = 2 * (ProbabilityTheory.mutualInfo A B μ) + (ProbabilityTheory.entropy Z μ) := by
        rw [‹(ProbabilityTheory.entropy ((pfrRandomPair A₁ ((pfrRandomPair B₁ (A₁ - B₂))))) ν) = _›, mutualInfo_def]; ring
  have hA₁Z :=
    calc
      (ProbabilityTheory.condEntropy A₁ Z' ν)
      _ = (ProbabilityTheory.entropy ((pfrRandomPair A₁ B₁)) ν) - (ProbabilityTheory.entropy Z' ν) := by
        rw [chain_rule'', hZ₁, entropy_add_right, entropy_comm] <;> assumption
      _ = (ProbabilityTheory.entropy ((pfrRandomPair A B)) μ) - (ProbabilityTheory.entropy Z μ) := by
        congr 1
        · exact (hABZ₁.comp measurable_fst).entropy_congr
        · exact hZZ'.entropy_congr
      _ = (ProbabilityTheory.entropy A μ) + (ProbabilityTheory.entropy B μ) - (ProbabilityTheory.mutualInfo A B μ) - (ProbabilityTheory.entropy Z μ) := by
        rw [← entropy_add_entropy_sub_mutualInfo]
  have hB₂Z :=
    calc
      (ProbabilityTheory.condEntropy B₂ Z' ν)
      _ = (ProbabilityTheory.entropy ((pfrRandomPair A₂ B₂)) ν) - (ProbabilityTheory.entropy Z' ν) := by
        rw [chain_rule'', hZ₂, entropy_add_right', entropy_comm] <;> assumption
      _ = (ProbabilityTheory.entropy ((pfrRandomPair A B)) μ) - (ProbabilityTheory.entropy Z μ) := by
        congr 1
        · exact (hABZ₂.comp measurable_fst).entropy_congr
        · exact hZZ'.entropy_congr
      _ = (ProbabilityTheory.entropy A μ) + (ProbabilityTheory.entropy B μ) - (ProbabilityTheory.mutualInfo A B μ) - (ProbabilityTheory.entropy Z μ) := by
        rw [← entropy_add_entropy_sub_mutualInfo]
  calc
    (μ.map Z)[fun z ↦ (rdist A B (μ[|Z ← z]) (μ[|Z ← z]))]
      = (ν.map Z')[fun z ↦ (rdist A₁ B₂ (ν[|Z' ← z]) (ν[|Z' ← z]))] := by
        rw [hZZ'.map_eq]
        refine integral_congr_ae <| Eventually.of_forall fun z ↦ ?_
        have hAA₁ : IdentDistrib A₁ A (ν[|Z' ← z]) (μ[|Z ← z]) :=
          (hABZ₁.comp <| measurable_fst.fst.prodMk measurable_snd).cond
            (.singleton z) hZ' hZ
        have hBB₂ : IdentDistrib B₂ B (ν[|Z' ← z]) (μ[|Z ← z]) :=
          (hABZ₂.comp <| measurable_fst.snd.prodMk measurable_snd).cond
            .of_discrete hZ' hZ
        dsimp (config := {zeta := false}) [rdist]
        rw [← hAA₁.entropy_congr, ← hBB₂.entropy_congr, hAA₁.map_eq, hBB₂.map_eq]
    _ = (ν.map Z')[fun z ↦
          (ProbabilityTheory.entropy (A₁ - B₂) (ν[|Z' ← z])) - (ProbabilityTheory.entropy A₁ (ν[|Z' ← z]))/2 - (ProbabilityTheory.entropy B₂ (ν[|Z' ← z]))/2] := by
        apply integral_congr_ae
        apply hABZ.mono
        intro z hz
        exact (hz.comp measurable_fst measurable_snd).rdist_eq hA₁ hB₂
    _ = (ProbabilityTheory.condEntropy (A₁ - B₂) Z' ν) - (ProbabilityTheory.condEntropy A₁ Z' ν) / 2 - (ProbabilityTheory.condEntropy B₂ Z' ν) / 2 := by
        rw [integral_sub, integral_sub, integral_div, integral_div]
        · rfl
        all_goals exact .of_finite
    _ ≤ 2 * (ProbabilityTheory.mutualInfo A B μ) + (ProbabilityTheory.entropy Z μ) - (ProbabilityTheory.condEntropy A₁ Z' ν) / 2 - (ProbabilityTheory.condEntropy B₂ Z' ν) / 2 :=
        sub_le_sub_right (sub_le_sub_right ‹_› _) _
    _ = _ := by rw [hA₁Z, hB₂Z]; ring

end BalogSzemerediGowers

variable (μ μ') in

lemma condRuzsaDist_le [Countable T] {X : Ω → G} {Z : Ω → S} {Y : Ω' → G} {W : Ω' → T}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] [FiniteRange W] :
      (condRuzsaDist X Z Y W μ μ') ≤ (rdist X Y μ μ') + (ProbabilityTheory.mutualInfo X Z μ)/2 + (ProbabilityTheory.mutualInfo Y W μ')/2 := by
  have hXZ : Measurable ((pfrRandomPair X Z) : Ω → G × S):= hX.prodMk hZ
  have hYW : Measurable ((pfrRandomPair Y W) : Ω' → G × T):= hY.prodMk hW
  obtain ⟨ν, XZ', YW', _, hXZ', hYW', hind, hIdXZ, hIdYW, _, _⟩ :=
    independent_copies_finiteRange hXZ hYW μ μ'
  let X' := Prod.fst ∘ XZ'
  let Z' := Prod.snd ∘ XZ'
  let Y' := Prod.fst ∘ YW'
  let W' := Prod.snd ∘ YW'
  have hX' : Measurable X' := hXZ'.fst
  have hZ' : Measurable Z' := hXZ'.snd
  have hY' : Measurable Y' := hYW'.fst
  have hW' : Measurable W' := hYW'.snd
  have : FiniteRange W' := instFiniteRangeComp ..
  have : FiniteRange X' := instFiniteRangeComp ..
  have : FiniteRange Y' := instFiniteRangeComp ..
  have : FiniteRange Z' := instFiniteRangeComp ..
  have hind' : IndepFun X' Y' ν := hind.comp measurable_fst measurable_fst
  rw [show XZ' = (pfrRandomPair X' Z') by rfl] at hIdXZ hind
  rw [show YW' = (pfrRandomPair Y' W') by rfl] at hIdYW hind
  rw [← condRuzsaDist_of_copy hX' hZ' hY' hW' hX hZ hY hW hIdXZ hIdYW,
    condRuzsaDist_of_indep hX' hZ' hY' hW' _ hind]
  have hIdX : IdentDistrib X X' μ ν := hIdXZ.symm.comp measurable_fst
  have hIdY : IdentDistrib Y Y' μ' ν := hIdYW.symm.comp measurable_fst
  rw [hIdX.rdist_congr hIdY, hIdXZ.symm.mutualInfo_eq, hIdYW.symm.mutualInfo_eq,
    hind'.rdist_eq hX' hY', mutualInfo_eq_entropy_sub_condEntropy hX' hZ',
    mutualInfo_eq_entropy_sub_condEntropy hY' hW']
  have h := condEntropy_le_entropy ν (X := X' - Y') (hX'.sub hY') (hZ'.prodMk hW')
  linarith [h, entropy_nonneg Z' ν, entropy_nonneg W' ν]

variable (μ μ') in
lemma condRuzsaDist_le' [Countable T] {X : Ω → G} {Y : Ω' → G} {W : Ω' → T}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    [FiniteRange X] [FiniteRange Y] [FiniteRange W] :
    (condRuzsaDist' X Y W μ μ') ≤ (rdist X Y μ μ') + (ProbabilityTheory.mutualInfo Y W μ')/2 := by
  rw [← condRuzsaDist_of_const hX _ _ (0 : Fin 1)]
  refine (condRuzsaDist_le μ μ' hX measurable_const hY hW).trans ?_
  simp [mutualInfo_const hX (0 : Fin 1)]

variable (μ μ') in
lemma condRuzsaDist_le'_prod [Countable T] {X : Ω → G} {Y : Ω' → G} {W Z : Ω' → T}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) (hZ : Measurable Z)
    [FiniteRange X] [FiniteRange Y] [FiniteRange W] [FiniteRange Z] :
    (condRuzsaDist' X Y ((pfrRandomPair W Z)) μ μ') ≤ (condRuzsaDist' X Y Z μ μ') + (ProbabilityTheory.condMutualInfo Y W Z μ')/2 := by
  rw [condRuzsaDist'_prod_eq_sum _ _ hY hW hZ, condRuzsaDist'_eq_sum hY hZ,
    condMutualInfo_eq_sum hZ, Finset.sum_div, ← Finset.sum_add_distrib]
  gcongr with z
  rw [mul_div_assoc, ← mul_add]
  rcases eq_or_ne (μ' (Z ⁻¹' {z})) 0 with hz | hz
  · simp [measureReal_def, hz]
  · have : IsProbabilityMeasure (μ'[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure hz
    gcongr
    exact condRuzsaDist_le' _ _ hX hY hW

variable (μ) in
lemma comparison_of_ruzsa_distances [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → G} {Y : Ω' → G} {Z : Ω' → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (h : IndepFun Y Z μ')
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (rdist X (Y+ Z) μ μ') - (rdist X Y μ μ') ≤ ((ProbabilityTheory.entropy (Y + Z) μ') - (ProbabilityTheory.entropy Y μ')) / 2 ∧
    (Module (ZMod 2) G →
      (ProbabilityTheory.entropy (Y + Z) μ') - (ProbabilityTheory.entropy Y μ') = (rdist Y Z μ' μ') + (ProbabilityTheory.entropy Z μ') / 2 - (ProbabilityTheory.entropy Y μ') / 2) := by
  obtain ⟨Ω'', mΩ'', μ'', X', Y', Z', hμ, hi, hX', hY', hZ', h2X', h2Y', h2Z', _, _, _⟩ :=
    independent_copies3_nondep_finiteRange hX hY hZ μ μ' μ'
  have hY'Z' : IndepFun Y' Z' μ'' := hi.indepFun (show (1 : Fin 3) ≠ 2 by decide)
  have h2 : IdentDistrib (Y' + Z') (Y + Z) μ'' μ' := h2Y'.add h2Z' hY'Z' h
  have hm : ∀ (i : Fin 3), Measurable (![X', Y', Z'] i) :=
    fun i ↦ by fin_cases i <;> (dsimp; assumption)
  have hXY' : IndepFun X' Y' μ'' := hi.indepFun (show (0 : Fin 3) ≠ 1 by decide)
  have hYZ' : IndepFun Y' Z' μ'' := hi.indepFun (show (1 : Fin 3) ≠ 2 by decide)
  have hXYZ' : IndepFun X' (Y' + Z') μ'' := by
    symm
    exact hi.indepFun_add_left hm 1 2 0 (by decide) (by decide)
  rw [← h2X'.rdist_congr h2Y', ← h2X'.rdist_congr h2, ← h2Y'.rdist_congr h2Z',
    ← h2.entropy_congr, ← h2Y'.entropy_congr, ← h2Z'.entropy_congr]
  rw [hXY'.rdist_eq hX' hY', hYZ'.rdist_eq hY' hZ', hXYZ'.rdist_eq hX' (hY'.add hZ')]
  constructor
  · linarith [kaimanovich_vershik' hi hX' hY' hZ']
  · intro hG
    rw [ZModModule.sub_eq_add Y' Z']
    ring

variable (μ) in

lemma condRuzsaDist_diff_le [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → G} {Y : Ω' → G} {Z : Ω' → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (h : IndepFun Y Z μ')
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (rdist X (Y+ Z) μ μ') - (rdist X Y μ μ') ≤ ((ProbabilityTheory.entropy (Y + Z) μ') - (ProbabilityTheory.entropy Y μ')) / 2 :=
  (comparison_of_ruzsa_distances μ hX hY hZ h).1

variable (μ) [Module (ZMod 2) G] in
lemma entropy_sub_entropy_eq_condRuzsaDist_add [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → G} {Y : Ω' → G} {Z : Ω' → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (h : IndepFun Y Z μ')
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (ProbabilityTheory.entropy (Y + Z) μ') - (ProbabilityTheory.entropy Y μ') = (rdist Y Z μ' μ') + (ProbabilityTheory.entropy Z μ') / 2 - (ProbabilityTheory.entropy Y μ') / 2 :=
  (comparison_of_ruzsa_distances μ hX hY hZ h).2 ‹_›

variable (μ) [Module (ZMod 2) G] in
lemma condRuzsaDist_diff_le' [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → G} {Y : Ω' → G} {Z : Ω' → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (h : IndepFun Y Z μ')
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (rdist X (Y + Z) μ μ') - (rdist X Y μ μ') ≤
    (rdist Y Z μ' μ') / 2 + (ProbabilityTheory.entropy Z μ') / 4 - (ProbabilityTheory.entropy Y μ') / 4 := by
  linarith [condRuzsaDist_diff_le μ hX hY hZ h,
    entropy_sub_entropy_eq_condRuzsaDist_add μ hX hY hZ h]

variable (μ) in
lemma condRuzsaDist_diff_le'' [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → G} {Y : Ω' → G} {Z : Ω' → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (h : IndepFun Y Z μ')
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (condRuzsaDist' X Y (Y+ Z) μ μ') - (rdist X Y μ μ') ≤ ((ProbabilityTheory.entropy (Y+ Z) μ') - (ProbabilityTheory.entropy Z μ'))/2 := by
  rw [← mutualInfo_add_right hY hZ h]
  linarith [condRuzsaDist_le' (W := Y + Z) μ μ' hX hY (by fun_prop)]

variable (μ) [Module (ZMod 2) G] in
lemma condRuzsaDist_diff_le''' [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → G} {Y : Ω' → G} {Z : Ω' → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (h : IndepFun Y Z μ')
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (condRuzsaDist' X Y (Y+ Z) μ μ') - (rdist X Y μ μ') ≤
    (rdist Y Z μ' μ')/2 + (ProbabilityTheory.entropy Y μ')/4 - (ProbabilityTheory.entropy Z μ')/4 := by
  linarith [condRuzsaDist_diff_le'' μ hX hY hZ h,
    entropy_sub_entropy_eq_condRuzsaDist_add μ hX hY hZ h]

variable (μ) in
lemma condRuzsaDist_diff_ofsum_le [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : Ω → G} {Y Z Z' : Ω' → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hZ' : Measurable Z')
    (h : iIndepFun ![Y, Z, Z'] μ')
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] [FiniteRange Z'] :
    (condRuzsaDist' X (Y + Z) (Y + Z + Z') μ μ') - (rdist X Y μ μ') ≤
    ((ProbabilityTheory.entropy (Y + Z + Z') μ') + (ProbabilityTheory.entropy (Y + Z) μ') - (ProbabilityTheory.entropy Y μ') - (ProbabilityTheory.entropy Z' μ'))/2 := by
  have hadd : IndepFun (Y + Z) Z' μ' :=
    (h.indepFun_add_left (Fin.cases hY <| Fin.cases hZ <| Fin.cases hZ' Fin.rec0) 0 1 2
      (show 0 ≠ 2 by decide) (show 1 ≠ 2 by decide))
  have h1 := condRuzsaDist_diff_le'' μ hX (show Measurable (Y + Z) by fun_prop) hZ' hadd
  have h2 := condRuzsaDist_diff_le μ hX hY hZ (h.indepFun (show 0 ≠ 1 by decide))
  linarith [h1, h2]
