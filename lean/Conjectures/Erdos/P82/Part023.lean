import Conjectures.Erdos.P82.Part022

section SourceMartonPureRuzsa
section MartonFile33
open Filter Function MeasureTheory Measure ProbabilityTheory
open scoped Topology
variable {Ω Ω' Ω'' Ω''' G S T : Type}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'}
  [mΩ'' : MeasurableSpace Ω''] {μ'' : Measure Ω''}
  [mΩ''' : MeasurableSpace Ω'''] {μ''' : Measure Ω'''}
  [hG : MeasurableSpace G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_measureEntropy_probabilityMeasure {Ω : Type} [Finite Ω]
    [TopologicalSpace Ω] [DiscreteTopology Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] :
    Continuous (fun (μ : ProbabilityMeasure Ω) ↦ measureEntropy (S := Ω) μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  cases nonempty_fintype Ω
  unfold measureEntropy
  simp_rw [tsum_fintype]
  apply continuous_finsetSum
  intro ω _
  apply Real.continuous_negMulLog.comp
  simp only [measure_univ, inv_one, one_smul]
  exact continuous_probabilityMeasure_apply_of_isClopen (s := {ω}) <| isClopen_discrete _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_entropy_restrict_probabilityMeasure [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G] :
    Continuous (fun (μ : ProbabilityMeasure G) ↦ (ProbabilityTheory.entropy id (μ.toMeasure))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  simp only [entropy_def, Measure.map_id]
  exact continuous_measureEntropy_probabilityMeasure
variable [AddCommGroup G]
  {X : Ω → G} {Y : Ω' → G} {Z : Ω'' → G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def rdist (X : Ω → G) (Y : Ω' → G) (μ : Measure Ω := by volume_tac)
    (μ' : Measure Ω' := by volume_tac) : ℝ :=
  (ProbabilityTheory.entropy (fun x ↦ x.1 - x.2) ((μ.map X).prod (μ'.map Y))) - (ProbabilityTheory.entropy X μ)/2 - (ProbabilityTheory.entropy Y μ')/2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_def (X : Ω → G) (Y : Ω' → G) (μ : Measure Ω) (μ' : Measure Ω') :
    (rdist X Y μ μ')
      = (ProbabilityTheory.entropy (fun x ↦ x.1 - x.2) ((μ.map X).prod (μ'.map Y))) - (ProbabilityTheory.entropy X μ)/2 - (ProbabilityTheory.entropy Y μ')/2 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_eq_rdistm : (rdist X Y μ μ') = Kernel.rdistm (μ.map X) (μ'.map Y) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_rdist_restrict_probabilityMeasure [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G] :
    Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦
        (rdist id id (μ.1.toMeasure) (μ.2.toMeasure))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst4 := @FiniteRange.sub.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst7 := @pfr_prob0_prod.{0,0}
  have _inst8 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  simp [rdist_def]
  have obs₀ : Continuous (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦
      (ProbabilityTheory.entropy (fun x ↦ x.1 - x.2) (μ.1.toMeasure.prod μ.2.toMeasure))) := by
    simp_rw [entropy_def]
    have diff_cts : Continuous (fun (x : G × G) ↦ x.1 - x.2) := by continuity
    have key₁ := ProbabilityMeasure.continuous_prod (α := G) (β := G)
    have key₂ := ProbabilityMeasure.continuous_map diff_cts
    convert! continuous_measureEntropy_probabilityMeasure.comp (key₂.comp key₁)
  have obs₁ : Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦ (ProbabilityTheory.entropy id (μ.1.toMeasure))) := by
    convert (continuous_measureEntropy_probabilityMeasure (Ω := G)).comp continuous_fst
    simp [entropy_def]
  have obs₂ : Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦ (ProbabilityTheory.entropy id (μ.2.toMeasure))) := by
    convert (continuous_measureEntropy_probabilityMeasure (Ω := G)).comp continuous_snd
    simp [entropy_def]
  exact (obs₀.sub (obs₁.div_const _)).sub (obs₂.div_const _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_rdist_restrict_probabilityMeasure₁ [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G]
    (X : Ω → G) (P : Measure Ω := by volume_tac) [IsProbabilityMeasure P] (X_mble : Measurable X) :
    Continuous
      (fun (μ : ProbabilityMeasure G) ↦ (rdist id id (P.map X) (μ.toMeasure))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst6 := @pfr_prob0_prod.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have obs : IsProbabilityMeasure (P.map X) := by
    refine ⟨by simp [Measure.map_apply X_mble MeasurableSet.univ]⟩
  let ι : ProbabilityMeasure G → ProbabilityMeasure G × ProbabilityMeasure G :=
      fun ν ↦ ⟨⟨P.map X, obs⟩, ν⟩
  have ι_cont : Continuous ι := Continuous.prodMk_right _
  convert! continuous_rdist_restrict_probabilityMeasure.comp ι_cont
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_eq_rdist_id_map : (rdist X Y μ μ') = (rdist id id (μ.map X) (μ'.map Y)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  simp only [rdist_def, entropy_def, Measure.map_id]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_rdist_restrict_probabilityMeasure₁' [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G]
    (X : Ω → G) (P : Measure Ω := by volume_tac) [IsProbabilityMeasure P] (X_mble : Measurable X) :
    Continuous
      (fun (μ : ProbabilityMeasure G) ↦ (rdist X id P (μ.toMeasure))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  simp only [@rdist_eq_rdist_id_map Ω G G mΩ P hG, Measure.map_id]
  exact continuous_rdist_restrict_probabilityMeasure₁ _ _ X_mble
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProbabilityTheory.IdentDistrib.rdist_congr {X' : Ω'' → G} {Y' : Ω''' → G}
    (hX : IdentDistrib X X' μ μ'') (hY : IdentDistrib Y Y' μ' μ''') :
    (rdist X Y μ μ') = (rdist X' Y' μ'' μ''') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  simp [rdist, hX.map_eq, hY.map_eq, hX.entropy_congr, hY.entropy_congr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProbabilityTheory.IdentDistrib.rdist_congr_left {X' : Ω'' → G}
    (hY : AEMeasurable Y μ') (hX : IdentDistrib X X' μ μ'') :
    (rdist X Y μ μ') = (rdist X' Y μ'' μ') := hX.rdist_congr <| .refl hY
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProbabilityTheory.IdentDistrib.rdist_congr_right {Y' : Ω''' → G}
    (hX : AEMeasurable X μ) (hY : IdentDistrib Y Y' μ' μ''') :
    (rdist X Y μ μ') = (rdist X Y' μ μ''') := (IdentDistrib.refl hX).rdist_congr hY
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tendsto_rdist_probabilityMeasure {α : Type} {l : Filter α}
    [TopologicalSpace Ω] [BorelSpace Ω] [TopologicalSpace G] [BorelSpace G] [Finite G]
    [DiscreteTopology G]
    {X Y : Ω → G} (hX : Continuous X) (hY : Continuous Y)
    {μ : α → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} (hμ : Tendsto μ l (𝓝 ν)) :
    Tendsto (fun n ↦ (rdist X Y ((μ n : Measure Ω)) ((μ n : Measure Ω)))) l
      (𝓝 ((rdist X Y ν ν))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst6 := @pfr_prob0_prod.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProbabilityTheory.IndepFun.rdist_eq [IsFiniteMeasure μ]
    {Y : Ω → G} (h : IndepFun X Y μ) (hX : Measurable X) (hY : Measurable Y) :
    (rdist X Y μ μ) = (ProbabilityTheory.entropy (X - Y) μ) - (ProbabilityTheory.entropy X μ)/2 - (ProbabilityTheory.entropy Y μ)/2 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  rw [rdist_def]
  congr 2
  have h_prod : (μ.map X).prod (μ.map Y) = μ.map ((Proof82Pair (X) (Y))) :=
    ((indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp h).symm
  rw [h_prod, entropy_def, map_map (by fun_prop) (by fun_prop)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_symm [IsFiniteMeasure μ] [IsFiniteMeasure μ'] :
    (rdist X Y μ μ') = (rdist Y X μ' μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.sub.{0,0}
  have _inst4 := @FiniteRange.neg.{0,0}
  rw [rdist_def, rdist_def, sub_sub, sub_sub, add_comm]
  congr 1
  rw [← entropy_neg (by fun_prop)]
  have : (-fun x : G × G ↦ x.1 - x.2) = (fun x ↦ x.1 - x.2) ∘ Prod.swap := by ext ; simp
  rw [this, entropy_def, ← map_map (by fun_prop) measurable_swap, prod_swap]
  rfl
omit [Countable G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_rdist_restrict_probabilityMeasure₁_left [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G]
    (X : Ω → G) (P : Measure Ω := by volume_tac) [IsProbabilityMeasure P] (X_mble : Measurable X) :
    Continuous
      (fun (μ : ProbabilityMeasure G) ↦ (rdist id X (μ.toMeasure) P)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  convert continuous_rdist_restrict_probabilityMeasure₁' X P X_mble using 2
  rw [rdist_symm]
variable [FiniteRange X] [FiniteRange Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma diff_ent_le_rdist [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) :
    |(ProbabilityTheory.entropy X μ) - (ProbabilityTheory.entropy Y μ')| ≤ 2 * (rdist X Y μ μ') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @FiniteRange.ofConst.{0,0}
  obtain ⟨ν, X', Y', _, hX', hY', hind, hIdX, hIdY, _, _⟩ :=
    independent_copies_finiteRange hX hY μ μ'
  rw [← hIdX.rdist_congr hIdY, hind.rdist_eq hX' hY', ← hIdX.entropy_congr, ← hIdY.entropy_congr,
    abs_le]
  have := max_entropy_le_entropy_sub hX' hY' hind
  constructor
  · linarith[le_max_right (ProbabilityTheory.entropy X' ν) (ProbabilityTheory.entropy Y' ν)]
  · linarith[le_max_left (ProbabilityTheory.entropy X' ν) (ProbabilityTheory.entropy Y' ν)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma diff_ent_le_rdist' [IsProbabilityMeasure μ] {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) [FiniteRange Y] :
    (ProbabilityTheory.entropy (X - Y) μ) - (ProbabilityTheory.entropy X μ) ≤ 2 * (rdist X Y μ μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [h.rdist_eq hX hY]
  linarith[max_entropy_le_entropy_sub hX hY h, le_max_right (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma diff_ent_le_rdist'' [IsProbabilityMeasure μ] {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) [FiniteRange Y] :
    (ProbabilityTheory.entropy (X - Y) μ) - (ProbabilityTheory.entropy Y μ) ≤ 2 * (rdist X Y μ μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  rw [h.rdist_eq hX hY]
  linarith[max_entropy_le_entropy_sub hX hY h, le_max_left (ProbabilityTheory.entropy X μ) (ProbabilityTheory.entropy Y μ)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_nonneg [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) : 0 ≤ (rdist X Y μ μ') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  linarith [ge_trans (diff_ent_le_rdist hX hY) (abs_nonneg ((ProbabilityTheory.entropy X μ) - (ProbabilityTheory.entropy Y μ')))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_add_const [IsZeroOrProbabilityMeasure μ] [IsZeroOrProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) {c} :
    (rdist X (Y + fun _ ↦ c) μ μ') = (rdist X Y μ μ') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst4 := @FiniteRange.sub.{0,0}
  have _inst5 := @FiniteRange.ofConst.{0,0}
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp [rdist_def, entropy_add_const hY]
  rcases eq_zero_or_isProbabilityMeasure μ' with rfl | hμ'
  · simp [rdist_def, entropy_zero_measure]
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_of_diff_le (X : Ω → G) (Y : Ω → G) (Z : Ω → G)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h : IndepFun ((Proof82Pair (X) (Y))) Z μ)
    [IsProbabilityMeasure μ] [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (ProbabilityTheory.entropy (X - Y) μ) ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Z - Y) μ) - (ProbabilityTheory.entropy Z μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst5 := @FiniteRange.sub.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst7 := @pfr_prob0_prod.{0,0}
  have h1 : (ProbabilityTheory.entropy ((Proof82Pair (X - Z) ((Proof82Pair (Y) (X - Y))))) μ) + (ProbabilityTheory.entropy (X - Y) μ) ≤ (ProbabilityTheory.entropy ((Proof82Pair (X - Z) (X - Y))) μ) + (ProbabilityTheory.entropy ((Proof82Pair (Y) (X - Y))) μ) :=
    entropy_triple_add_entropy_le μ (hX.sub hZ) hY (hX.sub hY)
  have h2 : (ProbabilityTheory.entropy ((Proof82Pair (X - Z) (X - Y))) μ) ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Y - Z) μ) := by
    calc (ProbabilityTheory.entropy ((Proof82Pair (X - Z) (X - Y))) μ) ≤ (ProbabilityTheory.entropy ((Proof82Pair (X - Z) (Y - Z))) μ) := by
          have : (Proof82Pair (X - Z) (X - Y)) = (fun p ↦ (p.1, p.1 - p.2)) ∘ (Proof82Pair (X - Z) (Y - Z)) := by ext1; simp
          rw [this]
          apply entropy_comp_le μ (by fun_prop)
    _ ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Y - Z) μ) := by
          have h : 0 ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Y - Z) μ) - (ProbabilityTheory.entropy ((Proof82Pair (X - Z) (Y - Z))) μ) := by
            apply mutualInfo_nonneg (by fun_prop) (by fun_prop) μ
          linarith
  have h3 : (ProbabilityTheory.entropy ((Proof82Pair (Y) (X - Y))) μ) ≤ (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) := by
    have : (Proof82Pair (Y) (X - Y)) = (fun p ↦ (p.2, p.1 - p.2)) ∘ (Proof82Pair (X) (Y)) := by ext1; simp
    rw [this]
    exact entropy_comp_le μ (hX.prodMk hY) _
  have h4 : (ProbabilityTheory.entropy ((Proof82Pair (X - Z) ((Proof82Pair (Y) (X - Y))))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) ((Proof82Pair (Y) (Z))))) μ) := by
    refine entropy_of_comp_eq_of_comp μ ((hX.sub hZ).prodMk (hY.prodMk (hX.sub hY)))
      (hX.prodMk (hY.prodMk hZ))
      (fun p : G × (G × G) ↦ (p.2.2 + p.2.1, p.2.1, -p.1 + p.2.2 + p.2.1))
      (fun p : G × G × G ↦ (p.1 - p.2.2, p.2.1, p.1 - p.2.1)) ?_ ?_
    · ext1; simp
    · ext1; simp
  have h5 : (ProbabilityTheory.entropy ((Proof82Pair (X) ((Proof82Pair (Y) (Z))))) μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) + (ProbabilityTheory.entropy Z μ) := by
    rw [entropy_assoc hX hY hZ, entropy_pair_eq_add (hX.prodMk hY) hZ]
    exact h
  rw [h4, h5] at h1
  calc (ProbabilityTheory.entropy (X - Y) μ) ≤ (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Y - Z) μ) - (ProbabilityTheory.entropy Z μ) := by linarith
  _ = (ProbabilityTheory.entropy (X - Z) μ) + (ProbabilityTheory.entropy (Z - Y) μ) - (ProbabilityTheory.entropy Z μ) := by
    congr 2
    rw [entropy_sub_comm hY hZ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rdist_triangle {X : Ω → G} {Y : Ω' → G} {Z : Ω'' → G}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [hμ : IsProbabilityMeasure μ] [hμ' : IsProbabilityMeasure μ']
    [hμ'' : IsProbabilityMeasure μ''] [FiniteRange X] [FiniteRange Y] [FiniteRange Z] :
    (rdist X Z μ μ'') ≤ (rdist X Y μ μ') + (rdist Y Z μ' μ'') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst3 := @FiniteRange.sub.{0,0}
  obtain ⟨A, mA, μA, X', Y', Z', hμA, hInd, hX', hY', hZ', HX, HY, HZ, _, _, _⟩ :=
    independent_copies3_nondep_finiteRange hX hY hZ μ μ' μ''
  suffices (rdist X' Z' μA μA) ≤ (rdist X' Y' μA μA) + (rdist Y' Z' μA μA) by
    rwa [HX.rdist_congr HY, HY.rdist_congr HZ, HX.rdist_congr HZ] at this
  have IndepLem : IndepFun ((Proof82Pair (X') (Z'))) Y' μA :=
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def condRuzsaDist (X : Ω → G) (Z : Ω → S) (Y : Ω' → G) (W : Ω' → T)
    (μ : Measure Ω := by volume_tac) [IsFiniteMeasure μ]
    (μ' : Measure Ω' := by volume_tac) [IsFiniteMeasure μ'] : ℝ :=
  (ProbabilityTheory.Kernel.rdist (condDistrib X Z μ) (condDistrib Y W μ') (μ.map Z) (μ'.map W))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_def (X : Ω → G) (Z : Ω → S) (Y : Ω' → G) (W : Ω' → T)
    (μ : Measure Ω) [IsFiniteMeasure μ] (μ' : Measure Ω') [IsFiniteMeasure μ'] :
    (condRuzsaDist X Z Y W μ μ')
      = (ProbabilityTheory.Kernel.rdist (condDistrib X Z μ) (condDistrib Y W μ') (μ.map Z) (μ'.map W)) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuszaDist_zero_right (X : Ω → G) (Z : Ω → S) (Y : Ω' → G) (W : Ω' → T)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    (condRuzsaDist X Z Y W μ 0) = 0 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofConst.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  simp only [condRuzsaDist, Measure.map_zero, Kernel.rdist_zero_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuszaDist_zero_left (X : Ω → G) (Z : Ω → S) (Y : Ω' → G) (W : Ω' → T)
    (μ' : Measure Ω') [IsFiniteMeasure μ'] :
    (condRuzsaDist X Z Y W 0 μ') = 0 := by
  simp [condRuzsaDist, Kernel.rdist_zero_left]
variable [MeasurableSingletonClass S] [MeasurableSingletonClass T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_eq_sum' {X : Ω → G} {Z : Ω → S} {Y : Ω' → G} {W : Ω' → T}
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (μ : Measure Ω) [IsFiniteMeasure μ] (μ' : Measure Ω') [IsFiniteMeasure μ']
    [Fintype S] [Fintype T] :
    (condRuzsaDist X Z Y W μ μ')
      = ∑ z, ∑ w, μ.real (Z ⁻¹' {z}) * μ'.real (W ⁻¹' {w})
          * (rdist X Y ((μ[|Z ← z])) ((μ'[|W ← w]))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.finsum.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rw [condRuzsaDist_def, Kernel.rdist, integral_fintype .of_finite]
  simp_rw [Measure.prod_real_singleton, smul_eq_mul, Fintype.sum_prod_type,
    map_measureReal_apply hZ (.singleton _), map_measureReal_apply hW (.singleton _)]
  apply Finset.sum_congr rfl
  intro z hzMem
  apply Finset.sum_congr rfl
  intro w hwMem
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_eq_sum {X : Ω → G} {Z : Ω → S} {Y : Ω' → G} {W : Ω' → T}
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (μ : Measure Ω) [IsFiniteMeasure μ] (μ' : Measure Ω') [IsFiniteMeasure μ']
    [FiniteRange Z] [FiniteRange W] :
    (condRuzsaDist X Z Y W μ μ')
      = ∑ z ∈ FiniteRange.toFinset Z, ∑ w ∈ FiniteRange.toFinset W,
        μ.real (Z ⁻¹' {z}) * μ'.real (W ⁻¹' {w})
          * (rdist X Y ((μ[|Z ← z])) ((μ'[|W ← w]))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.finsum.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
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
  apply Finset.sum_congr rfl
  intro z hzMem
  apply Finset.sum_congr rfl
  intro w hwMem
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_symm [Countable T]
    {X : Ω → G} {Z : Ω → S} {Y : Ω' → G} {W : Ω' → T} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [FiniteRange Z] [FiniteRange W] :
    (condRuzsaDist X Z Y W μ μ') = (condRuzsaDist Y W X Z μ' μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [condRuzsaDist_def, condRuzsaDist_def, Kernel.rdist_symm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_nonneg [Countable T] {X : Ω → G} (hX : Measurable X) [FiniteRange X]
    {Z : Ω → S} (hZ : Measurable Z) [FiniteRange Z]
    {Y : Ω' → G} (hY : Measurable Y) [FiniteRange Y]
    {W : Ω' → T} (hW : Measurable W) [FiniteRange W]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    0 ≤ (condRuzsaDist X Z Y W μ μ') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [condRuzsaDist_def]
  refine Kernel.rdist_nonneg ?_ ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ hX hZ
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ hY hW
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def condRuzsaDist' (X : Ω → G) (Y : Ω' → G) (W : Ω' → T)
    (μ : Measure Ω := by volume_tac) (μ' : Measure Ω' := by volume_tac) [IsFiniteMeasure μ'] : ℝ :=
  (ProbabilityTheory.Kernel.rdist (Kernel.const Unit (μ.map X)) (condDistrib Y W μ') (Measure.dirac ()) (μ'.map W))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist'_def {T : Type} [MeasurableSpace T]
    (X : Ω → G) (Y : Ω' → G) (W : Ω' → T) (μ : Measure Ω) (μ' : Measure Ω')
    [IsFiniteMeasure μ'] :
    (condRuzsaDist' X Y W μ μ') =
      (ProbabilityTheory.Kernel.rdist (Kernel.const Unit (μ.map X)) (condDistrib Y W μ') (Measure.dirac ()) (μ'.map W)) :=
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist'_zero_right {T : Type} [MeasurableSpace T]
    (X : Ω → G) (Y : Ω' → G) (W : Ω' → T) (μ : Measure Ω) :
    (condRuzsaDist' X Y W μ 0) = 0 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofConst.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  simp only [condRuzsaDist'_def, Measure.map_zero, Kernel.rdist_zero_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist'_eq_sum {X : Ω → G} {Y : Ω' → G} {W : Ω' → T} (hY : Measurable Y)
    (hW : Measurable W) (μ : Measure Ω) (μ' : Measure Ω') [IsFiniteMeasure μ'] [FiniteRange W] :
    (condRuzsaDist' X Y W μ μ')
      = ∑ w ∈ FiniteRange.toFinset W, μ'.real (W ⁻¹' {w}) * (rdist X Y μ ((μ'[|W ← w]))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.finsum.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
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
  apply Finset.sum_congr rfl
  intro w hwMem
  by_cases hw : μ'.real (W ⁻¹' {w}) = 0
  · simp [hw]
  rw [rdist_eq_rdistm, condDistrib_apply hY hW _ _]
  · congr
    simp
  · intro h
    simp [h, measureReal_def] at hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist'_eq_sum' {X : Ω → G} {Y : Ω' → G} {W : Ω' → T} (hY : Measurable Y)
    (hW : Measurable W) (μ : Measure Ω) (μ' : Measure Ω') [IsFiniteMeasure μ'] [Fintype T] :
    (condRuzsaDist' X Y W μ μ')
      = ∑ w, μ'.real (W ⁻¹' {w}) * (rdist X Y μ ((μ'[|W ← w]))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.finsum.{0,0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rw [condRuzsaDist'_eq_sum hY hW μ μ']
  apply Finset.sum_subset
  · simp
  intro w _ hw
  simp only [FiniteRange.mem_iff, not_exists] at hw
  have : W⁻¹' {w} = ∅ := by
    ext ω; simp [hw ω]
  simp [this]
open scoped ENNReal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist'_prod_eq_sum {X : Ω → G} {Y : Ω' → G} {W W' : Ω' → T}
    (μ : Measure Ω) (μ' : Measure Ω') (hY : Measurable Y) (hW' : Measurable W') (hW : Measurable W)
    [IsFiniteMeasure μ'] [FiniteRange W] [FiniteRange W'] :
    (condRuzsaDist' X Y ((Proof82Pair (W') (W))) μ μ')
      = ∑ w ∈ FiniteRange.toFinset W, μ'.real (W ⁻¹' {w}) * (condRuzsaDist' X Y W' μ ((μ'[|W ← w]))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.finsum.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst4 := @pfr_prob0_prod.{0,0}
  have : (condRuzsaDist' X Y ((Proof82Pair (W') (W))) μ μ') = ∑ w ∈ ((FiniteRange.toFinset W') ×ˢ FiniteRange.toFinset W),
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist'_prod_eq_sum' {X : Ω → G} {Y : Ω' → G} {W W' : Ω' → T}
    (μ : Measure Ω) (μ' : Measure Ω') (hY : Measurable Y) (hW' : Measurable W') (hW : Measurable W)
    [IsFiniteMeasure μ'] [Fintype T] :
    (condRuzsaDist' X Y ((Proof82Pair (W') (W))) μ μ')
      = ∑ w, μ'.real (W ⁻¹' {w}) * (condRuzsaDist' X Y W' μ ((μ'[|W ← w]))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.finsum.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rw [condRuzsaDist'_prod_eq_sum μ μ' hY hW' hW]
  apply Finset.sum_subset
  · simp
  intro w _ hw
  simp only [FiniteRange.mem_iff, not_exists] at hw
  have : W⁻¹' {w} = ∅ := by
    ext ω; simp [hw ω]
  simp [this]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist'_eq_integral (X : Ω → G) {Y : Ω' → G} {W : Ω' → T}
    (hY : Measurable Y) (hW : Measurable W)
    (μ : Measure Ω) (μ' : Measure Ω') [IsFiniteMeasure μ'] [FiniteRange W] :
    (condRuzsaDist' X Y W μ μ')
      = (μ'.map W)[fun w ↦ (rdist X Y μ ((μ'[|W ← w])))] := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [condRuzsaDist'_eq_sum hY hW]
  simp_rw [← smul_eq_mul]
  have : ∀ᵐ x ∂(μ'.map W), x ∈ (FiniteRange.toFinset W : Set T) := by
    rw [ae_map_iff (by measurability) (by exact Finset.measurableSet _)]
    simp [← FiniteRange.range]
  rw [integral_eq_setIntegral this,  setIntegral_finset _ .finset]
  simp [map_measureReal_apply hW (MeasurableSet.singleton _),]
section
variable [Countable T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_of_const {X : Ω → G} (hX : Measurable X)
    (Y : Ω' → G) (W : Ω' → T) (c : S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [FiniteRange W] :
    (condRuzsaDist X ((fun _ ↦ c)) Y W μ μ') = (condRuzsaDist' X Y W μ μ') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofConst.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _d := @ProbabilityTheory.finiteSupport_of_dirac.{0}
  have _p := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _f := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rw [condRuzsaDist_def, condRuzsaDist'_def, Measure.map_const, measure_univ, one_smul,
    Kernel.rdist, Kernel.rdist, integral_prod _ (integrable_of_finiteSupport _), integral_dirac,
    integral_prod _ (integrable_of_finiteSupport _), integral_dirac]
  congr!
  rw [condDistrib_apply hX measurable_const] <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_of_indep
    {X : Ω → G} {Z : Ω → S} {Y : Ω → G} {W : Ω → T}
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : IndepFun ((Proof82Pair (X) (Z))) ((Proof82Pair (Y) (W))) μ) [FiniteRange Z] [FiniteRange W] :
    (condRuzsaDist X Z Y W μ μ) = (ProbabilityTheory.condEntropy (X - Y) ((Proof82Pair (Z) (W))) μ) - (ProbabilityTheory.condEntropy X Z μ)/2 - (ProbabilityTheory.condEntropy Y W μ)/2 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst4 := @FiniteRange.sub.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst7 := @pfr_prob0_prod.{0,0}
  rw [condRuzsaDist_def, Kernel.rdist_eq', condEntropy_eq_kernel_entropy _ (hZ.prodMk hW),
    condEntropy_eq_kernel_entropy hX hZ, condEntropy_eq_kernel_entropy hY hW]
  swap; · exact hX.sub hY
  congr 2
  have hZW : IndepFun Z W μ := h.comp measurable_snd measurable_snd
  have hZW_map : μ.map ((Proof82Pair (Z) (W))) = (μ.map Z).prod (μ.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).mp hZW
  rw [← hZW_map]
  refine Kernel.entropy_congr ?_
  have : Kernel.map (condDistrib ((Proof82Pair (X) (Y))) ((Proof82Pair (Z) (W))) μ) (fun x ↦ x.1 - x.2)
      =ᵐ[μ.map ((Proof82Pair (Z) (W)))] condDistrib (X - Y) ((Proof82Pair (Z) (W))) μ :=
    (condDistrib_comp (by fun_prop) (by fun_prop) (by fun_prop)).symm
  refine (this.symm.trans ?_).symm
  suffices Kernel.prodMkRight T (condDistrib X Z μ)
        ×ₖ Kernel.prodMkLeft S (condDistrib Y W μ)
      =ᵐ[μ.map ((Proof82Pair (Z) (W)))] condDistrib ((Proof82Pair (X) (Y))) ((Proof82Pair (Z) (W))) μ by
    filter_upwards [this] with x hx
    rw [Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop), hx]
  exact (condDistrib_eq_prod_of_indepFun hX hZ hY hW μ h).symm
end
omit [Countable S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_of_copy {X : Ω → G} (hX : Measurable X) {Z : Ω → S} (hZ : Measurable Z)
    {Y : Ω' → G} (hY : Measurable Y) {W : Ω' → T} (hW : Measurable W)
    {X' : Ω'' → G} (hX' : Measurable X') {Z' : Ω'' → S} (hZ' : Measurable Z')
    {Y' : Ω''' → G} (hY' : Measurable Y') {W' : Ω''' → T} (hW' : Measurable W')
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure μ''] [IsFiniteMeasure μ''']
    (h1 : IdentDistrib ((Proof82Pair (X) (Z))) ((Proof82Pair (X') (Z'))) μ μ'') (h2 : IdentDistrib ((Proof82Pair (Y) (W))) ((Proof82Pair (Y') (W'))) μ' μ''')
    [FiniteRange Z] [FiniteRange W] [FiniteRange Z'] [FiniteRange W'] :
    (condRuzsaDist X Z Y W μ μ') = (condRuzsaDist X' Z' Y' W' μ'' μ''') := by
  classical
  set A := (FiniteRange.toFinset Z) ∪ (FiniteRange.toFinset Z')
  set B := (FiniteRange.toFinset W) ∪ (FiniteRange.toFinset W')
  have hfull : ∀ᵐ x ∂Measure.prod (μ.map Z) (μ'.map W), x ∈
      ((A ×ˢ B : Finset (S × T)): Set (S × T)) := by
    apply Measure.prod_of_full_measure_finset
    · apply measure_mono_null _ (FiniteRange.null_of_compl μ Z hZ.aemeasurable)
      exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_left)
    · apply measure_mono_null _ (FiniteRange.null_of_compl μ' W hW.aemeasurable)
      exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_left)
  have hfull' : ∀ᵐ x ∂Measure.prod (μ''.map Z') (μ'''.map W'), x ∈
    ((A ×ˢ B : Finset (S × T)): Set (S × T)) := by
    apply Measure.prod_of_full_measure_finset
    · apply measure_mono_null _ (FiniteRange.null_of_compl μ'' Z' hZ'.aemeasurable)
      exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_right)
    · apply measure_mono_null _ (FiniteRange.null_of_compl μ''' W' hW'.aemeasurable)
      exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_right)
  rw [condRuzsaDist_def, condRuzsaDist_def, Kernel.rdist, Kernel.rdist,
    integral_eq_setIntegral hfull, integral_eq_setIntegral hfull', setIntegral_finset _ .finset,
    setIntegral_finset _ .finset]
  have hZZ' : μ.map Z = μ''.map Z' := (h1.comp measurable_snd).map_eq
  have hWW' : μ'.map W = μ'''.map W' := (h2.comp measurable_snd).map_eq
  simp_rw [Measure.prod_real_apply_singleton, ← hZZ', ← hWW',
    map_measureReal_apply hZ (.singleton _), map_measureReal_apply hW (.singleton _)]
  apply Finset.sum_congr rfl
  intro x hxMem
  by_cases hz : μ (Z ⁻¹' {x.1}) = 0
  · simp only [smul_eq_mul, mul_eq_mul_left_iff, mul_eq_zero]
    refine .inr <| .inl ?_
    simp [Measure.real, hz]
  by_cases hw : μ' (W ⁻¹' {x.2}) = 0
  · simp only [smul_eq_mul, mul_eq_mul_left_iff, mul_eq_zero]
    refine .inr <| .inr ?_
    simp [Measure.real, hw]
  simp only [smul_eq_mul]
  apply congrArg (fun r : ℝ => _ * r)
  apply congrArg₂ Kernel.rdistm
  · have hZZ'x : μ (Z ⁻¹' {x.1}) = μ'' (Z' ⁻¹' {x.1}) := by
      have : μ.map Z {x.1} = μ''.map Z' {x.1} := by rw [hZZ']
      rwa [Measure.map_apply hZ (.singleton _),
        Measure.map_apply hZ' (.singleton _)] at this
    ext s hs
    rw [condDistrib_apply' hX hZ _ _ hz hs, condDistrib_apply' hX' hZ' _ _ _ hs]
    swap; · rwa [hZZ'x] at hz
    rw [hZZ'x]
    congr 1
    have : μ.map ((Proof82Pair (X) (Z))) (s ×ˢ {x.1}) = μ''.map ((Proof82Pair (X') (Z'))) (s ×ˢ {x.1}) := by rw [h1.map_eq]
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
    congr 1
    have : μ'.map ((Proof82Pair (Y) (W))) (s ×ˢ {x.2}) = μ'''.map ((Proof82Pair (Y') (W'))) (s ×ˢ {x.2}) := by rw [h2.map_eq]
    rwa [Measure.map_apply (hY.prodMk hW) (hs.prod (.singleton _)),
      Measure.map_apply (hY'.prodMk hW') (hs.prod (.singleton _)),
      Set.mk_preimage_prod, Set.mk_preimage_prod, Set.inter_comm,
      Set.inter_comm ((fun a ↦ Y' a) ⁻¹' s)] at this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist'_of_copy (X : Ω → G) {Y : Ω' → G} (hY : Measurable Y)
    {W : Ω' → T} (hW : Measurable W)
    (X' : Ω'' → G) {Y' : Ω''' → G} (hY' : Measurable Y') {W' : Ω''' → T} (hW' : Measurable W')
    [IsFiniteMeasure μ'] [IsFiniteMeasure μ''']
    (h1 : IdentDistrib X X' μ μ'') (h2 : IdentDistrib ((Proof82Pair (Y) (W))) ((Proof82Pair (Y') (W'))) μ' μ''')
    [FiniteRange W] [FiniteRange W'] :
    (condRuzsaDist' X Y W μ μ') = (condRuzsaDist' X' Y' W' μ'' μ''') := by
  classical
  set A := (FiniteRange.toFinset W) ∪ (FiniteRange.toFinset W')
  have hfull : ∀ᵐ x ∂Measure.prod (dirac ()) (μ'.map W), x ∈
      ((Finset.univ (α := Unit) ×ˢ A : Finset (Unit × T)) : Set (Unit × T)) := by
    apply Measure.prod_of_full_measure_finset
    · simp
    apply measure_mono_null _ (FiniteRange.null_of_compl μ' W hW.aemeasurable)
    exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_left)
  have hfull' : ∀ᵐ x ∂Measure.prod (dirac ()) (μ'''.map W'), x ∈
      ((Finset.univ (α := Unit) ×ˢ A : Finset (Unit × T)) : Set (Unit × T)) := by
    apply Measure.prod_of_full_measure_finset
    · simp
    apply measure_mono_null _ (FiniteRange.null_of_compl μ''' W' hW'.aemeasurable)
    exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.subset_union_right)
  rw [condRuzsaDist'_def, condRuzsaDist'_def, Kernel.rdist, Kernel.rdist,
    integral_eq_setIntegral hfull, integral_eq_setIntegral hfull', setIntegral_finset _ .finset,
    setIntegral_finset _ .finset]
  have hWW' : μ'.map W = μ'''.map W' := (h2.comp measurable_snd).map_eq
  simp_rw [Measure.prod_real_apply_singleton, ← hWW', map_measureReal_apply hW (.singleton _)]
  apply Finset.sum_congr rfl
  intro x hxMem
  by_cases hw : μ' (W ⁻¹' {x.2}) = 0
  · simp only [smul_eq_mul, mul_eq_mul_left_iff, mul_eq_zero]
    refine .inr <| .inr ?_
    simp [Measure.real, hw]
  simp only [smul_eq_mul]
  apply congrArg (fun r : ℝ => _ * r)
  apply congrArg₂ Kernel.rdistm
  · rw [Kernel.const_apply, Kernel.const_apply, h1.map_eq]
  · have hWW'x : μ' (W ⁻¹' {x.2}) = μ''' (W' ⁻¹' {x.2}) := by
      have : μ'.map W {x.2} = μ'''.map W' {x.2} := by rw [hWW']
      rwa [Measure.map_apply hW (.singleton _),
        Measure.map_apply hW' (.singleton _)] at this
    ext s hs
    rw [condDistrib_apply' hY hW _ _ hw hs, condDistrib_apply' hY' hW' _ _ _ hs]
    swap; · rwa [hWW'x] at hw
    rw [hWW'x]
    congr 1
    have : μ'.map ((Proof82Pair (Y) (W))) (s ×ˢ {x.2}) = μ'''.map ((Proof82Pair (Y') (W'))) (s ×ˢ {x.2}) := by rw [h2.map_eq]
    rwa [Measure.map_apply (hY.prodMk hW) (hs.prod (.singleton _)),
      Measure.map_apply (hY'.prodMk hW') (hs.prod (.singleton _)),
      Set.mk_preimage_prod, Set.mk_preimage_prod, Set.inter_comm,
      Set.inter_comm ((fun a ↦ Y' a) ⁻¹' s)] at this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma kaimanovich_vershik {X Y Z : Ω → G} (h : iIndepFun ![X, Y, Z] μ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (ProbabilityTheory.entropy (X + Y + Z) μ) - (ProbabilityTheory.entropy (X + Y) μ) ≤ (ProbabilityTheory.entropy (Y + Z) μ) - (ProbabilityTheory.entropy Y μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _XY := FiniteRange.add X Y
  have _YZ := FiniteRange.add Y Z
  have _XYZ := FiniteRange.add X (Y + Z)
  have _inst3 := @FiniteRange.sub.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst5 := @pfr_prob0_prod.{0,0}
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  suffices ((ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ) + (ProbabilityTheory.entropy Z μ)) + (ProbabilityTheory.entropy (X + Y + Z) μ)
    ≤ ((ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy (Y + Z) μ)) + ((ProbabilityTheory.entropy Z μ) + (ProbabilityTheory.entropy (X + Y) μ)) by linarith
  have : ∀ (i : Fin 3), Measurable (![X, Y, Z] i) := fun i ↦ by fin_cases i <;> assumption
  convert entropy_triple_add_entropy_le μ hX hZ (show Measurable (X + (Y + Z)) by fun_prop)
    using 2
  · calc
      (ProbabilityTheory.entropy X μ) + (ProbabilityTheory.entropy Y μ) + (ProbabilityTheory.entropy Z μ) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) μ) + (ProbabilityTheory.entropy Z μ) := by
        rw [IndepFun.entropy_pair_eq_add hX hY]
        exact h.indepFun (show 0 ≠ 1 by decide)
      _ = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X) (Y))) (Z))) μ) := by
        rw [IndepFun.entropy_pair_eq_add (hX.prodMk hY) hZ]
        exact h.indepFun_prodMk this 0 1 2 (by decide) (by decide)
      _ = (ProbabilityTheory.entropy ((Proof82Pair (X) ((Proof82Pair (Z ) (X + (Y + Z)))))) μ) := by
        apply entropy_of_comp_eq_of_comp μ (by fun_prop) (by fun_prop)
          (fun ((x, y), z) ↦ (x, z, x + y + z)) (fun (a, b, c) ↦ ((a, c - a - b), b))
        all_goals { funext ω; dsimp [Proof82Pair]; ext <;> dsimp; abel }
  · rw [add_assoc]
  · symm
    refine (entropy_add_right hX (by fun_prop) _).trans <|
      IndepFun.entropy_pair_eq_add hX (by fun_prop) ?_
    exact h.indepFun_add_right this 0 1 2 (by decide) (by decide)
  · rw [eq_comm, ← add_assoc]
    refine (entropy_add_right' hZ (by fun_prop) _).trans <|
      IndepFun.entropy_pair_eq_add hZ (by fun_prop) ?_
    exact h.indepFun_add_right this 2 0 1 (by decide) (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProbabilityTheory.iIndepFun.neg {Ω ι : Type} [MeasurableSpace Ω]
    {α : ι → Type} [∀ i, MeasurableSpace (α i)] {f : ∀ i, Ω → α i}
    {μ : Measure Ω} (i : ι) [Neg (α i)] [MeasurableNeg (α i)] [DecidableEq ι]
    (h : iIndepFun f μ) : iIndepFun (update f i (-(f i))) μ := by
  convert h.comp (update (fun _ ↦ id) i (fun x ↦ -x)) _ with j
  · by_cases hj : j = i
    · subst hj; ext x; simp
    · simp [hj]
  intro j
  by_cases hj : j = i
  · subst hj; simp [measurable_neg]
  · simp [hj, measurable_id]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma kaimanovich_vershik' {X Y Z : Ω → G} (h : iIndepFun ![X, Y, Z] μ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] :
    (ProbabilityTheory.entropy (X - (Y + Z)) μ) - (ProbabilityTheory.entropy (X - Y) μ) ≤ (ProbabilityTheory.entropy (Y + Z) μ) - (ProbabilityTheory.entropy Y μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @FiniteRange.neg.{0,0}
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ent_bsg [IsProbabilityMeasure μ] {A B : Ω → G} (hA : Measurable A) (hB : Measurable B)
    [Finite G] :
    (μ.map (A + B))[fun z ↦ (rdist A B (μ[|(A + B) ⁻¹' {z}]) (μ[|(A + B) ⁻¹' {z}]))]
      ≤ 3 * (ProbabilityTheory.mutualInfo A B μ) + 2 * (ProbabilityTheory.entropy (A + B) μ) - (ProbabilityTheory.entropy A μ) - (ProbabilityTheory.entropy B μ) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst5 := @FiniteRange.sub.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst8 := @pfr_prob0_prod.{0,0}
  have _inst9 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  let Z := A + B
  have hZ : Measurable Z := hA.add hB
  obtain ⟨Ω', _, AB₁, AB₂, Z', ν, _, hAB₁, hAB₂, hZ', hABZ, hABZ₁, hABZ₂, hZ₁, hZ₂⟩ :=
    condIndep_copies' ((Proof82Pair (A) (B))) Z (hA.prodMk hB) hZ μ (fun (a, b) c ↦ c = a + b)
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
      (ProbabilityTheory.entropy ((Proof82Pair (A₁) ((Proof82Pair (B₁) (A₁ - B₂))))) ν)
        = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (A₁) (B₁))) ((Proof82Pair ((Proof82Pair (A₂) (B₂))) (Z'))))) ν) := entropy_of_comp_eq_of_comp _
          (hA₁.prodMk <| hB₁.prodMk <| hA₁.sub hB₂) (hAB₁.prodMk <| hAB₂.prodMk hZ')
            (fun (a, b, c) ↦ ((a, b), (b + c, a - c), a + b))
            (fun ((a, b), (_c, d), _e) ↦ (a, b, a - d))
          (by funext; simpa [sub_add_eq_add_sub, Prod.ext_iff, ← hZ₁, hZ₂, two_nsmul,
            ← add_sub_assoc, add_comm, eq_sub_iff_add_eq]
             using congr_fun (hZ₂.symm.trans hZ₁) _) rfl
      _ = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (A₁) (B₁))) (Z'))) ν) + (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (A₂) (B₂))) (Z'))) ν) - (ProbabilityTheory.entropy Z' ν) :=
        ent_of_cond_indep _ hAB₁ hAB₂ hZ' hABZ
      _ = 2 * (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (A) (B))) (Z))) μ) - (ProbabilityTheory.entropy Z μ) := by
        rw [two_mul]
        congr 1
        congr 1 <;> exact IdentDistrib.entropy_congr ‹_›
        exact hZZ'.entropy_congr
      _ = 2 * (ProbabilityTheory.entropy ((Proof82Pair (A) (B))) μ) - (ProbabilityTheory.entropy Z μ) := by
        congr 2
        exact entropy_prod_comp (hA.prodMk hB) _ fun x ↦ x.1 + x.2
  have :=
    calc
      (ProbabilityTheory.entropy ((Proof82Pair (A₁) (A₁ - B₂))) ν)
        = (ProbabilityTheory.entropy ((Proof82Pair (A₁) (B₂))) ν) := entropy_sub_right hA₁ hB₂ _
      _ ≤ (ProbabilityTheory.entropy A₁ ν) + (ProbabilityTheory.entropy B₂ ν) := entropy_pair_le_add hA₁ hB₂ _
      _ = (ProbabilityTheory.entropy A μ) + (ProbabilityTheory.entropy B μ) := by
        congr 1
        · exact (hABZ₁.comp measurable_fst.fst).entropy_congr
        · exact (hABZ₂.comp measurable_fst.snd).entropy_congr
  have :=
    calc
      (ProbabilityTheory.entropy ((Proof82Pair (B₁) (A₁ - B₂))) ν)
        = (ProbabilityTheory.entropy ((Proof82Pair (A₂) (B₁))) ν) := by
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
        rw [‹(ProbabilityTheory.entropy ((Proof82Pair (A₁) ((Proof82Pair (B₁) (A₁ - B₂))))) ν) = _›, mutualInfo_def]; ring
  have hA₁Z :=
    calc
      (ProbabilityTheory.condEntropy A₁ Z' ν)
      _ = (ProbabilityTheory.entropy ((Proof82Pair (A₁) (B₁))) ν) - (ProbabilityTheory.entropy Z' ν) := by
        rw [chain_rule'', hZ₁, entropy_add_right, entropy_comm] <;> assumption
      _ = (ProbabilityTheory.entropy ((Proof82Pair (A) (B))) μ) - (ProbabilityTheory.entropy Z μ) := by
        congr 1
        · exact (hABZ₁.comp measurable_fst).entropy_congr
        · exact hZZ'.entropy_congr
      _ = (ProbabilityTheory.entropy A μ) + (ProbabilityTheory.entropy B μ) - (ProbabilityTheory.mutualInfo A B μ) - (ProbabilityTheory.entropy Z μ) := by
        rw [← entropy_add_entropy_sub_mutualInfo]
  have hB₂Z :=
    calc
      (ProbabilityTheory.condEntropy B₂ Z' ν)
      _ = (ProbabilityTheory.entropy ((Proof82Pair (A₂) (B₂))) ν) - (ProbabilityTheory.entropy Z' ν) := by
        rw [chain_rule'', hZ₂, entropy_add_right', entropy_comm] <;> assumption
      _ = (ProbabilityTheory.entropy ((Proof82Pair (A) (B))) μ) - (ProbabilityTheory.entropy Z μ) := by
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_le [Countable T] {X : Ω → G} {Z : Ω → S} {Y : Ω' → G} {W : Ω' → T}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y) (hW : Measurable W)
    [FiniteRange X] [FiniteRange Z] [FiniteRange Y] [FiniteRange W] :
      (condRuzsaDist X Z Y W μ μ') ≤ (rdist X Y μ μ') + (ProbabilityTheory.mutualInfo X Z μ)/2 + (ProbabilityTheory.mutualInfo Y W μ')/2 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst5 := @FiniteRange.sub.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst7 := @pfr_prob0_prod.{0,0}
  have hXZ : Measurable ((Proof82Pair (X) (Z)) : Ω → G × S):= hX.prodMk hZ
  have hYW : Measurable ((Proof82Pair (Y) (W)) : Ω' → G × T):= hY.prodMk hW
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
  have : FiniteRange W' := FiniteRange.ofCompLeft ..
  have : FiniteRange X' := FiniteRange.ofCompLeft ..
  have : FiniteRange Y' := FiniteRange.ofCompLeft ..
  have : FiniteRange Z' := FiniteRange.ofCompLeft ..
  have hind' : IndepFun X' Y' ν := hind.comp measurable_fst measurable_fst
  rw [show XZ' = (Proof82Pair (X') (Z')) by rfl] at hIdXZ hind
  rw [show YW' = (Proof82Pair (Y') (W')) by rfl] at hIdYW hind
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condRuzsaDist_le' [Countable T] {X : Ω → G} {Y : Ω' → G} {W : Ω' → T}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    [FiniteRange X] [FiniteRange Y] [FiniteRange W] :
    (condRuzsaDist' X Y W μ μ') ≤ (rdist X Y μ μ') + (ProbabilityTheory.mutualInfo Y W μ')/2 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst3 := @FiniteRange.ofConst.{0,0}
  rw [← condRuzsaDist_of_const hX _ _ (0 : Fin 1)]
  refine (condRuzsaDist_le μ μ' hX measurable_const hY hW).trans ?_
  simp [mutualInfo_const hX (0 : Fin 1)]
end MartonFile33
section MartonFile34
open MeasureTheory ProbabilityTheory Real
variable {Ω : Type} {G : Type} [MeasureSpace Ω] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] {X : Ω → G}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def symmGroup (X : Ω → G) (hX : Measurable X) : AddSubgroup G where
  carrier := {x | IdentDistrib X (fun ω ↦ X ω + x)}
/-
-/add_mem' := by
    intro x y hx hy
    let f : G → G := fun g ↦ g + x
    have : IdentDistrib (f ∘ X) (fun ω ↦ f (X ω + y)) := hy.comp <| measurable_add_const _
    have Z := hx.trans this
    dsimp
    convert Z using 1
    ext ω
    simp only [f]
    abel
  zero_mem' := by simpa using IdentDistrib.refl hX.aemeasurable
  neg_mem' := by
    intro x hx
    dsimp at hx ⊢
    let f : G → G := fun g ↦ g - x
    have : IdentDistrib (f ∘ X) (fun ω ↦ f (X ω + x)) := hx.comp <| measurable_sub_const' _
    convert this.symm using 1
    · ext ω
      simp only [f]
      abel
    · ext ω
      simp only [Function.comp_apply, f]
      abel_nf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_symmGroup (hX : Measurable X) {x : G} :
    x ∈ symmGroup X hX ↔ IdentDistrib X (fun ω ↦ X ω + x) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProbabilityTheory.IdentDistrib.symmGroup_eq {Ω' : Type} [MeasureSpace Ω'] {X' : Ω' → G}
    (hX : Measurable X) (hX' : Measurable X') (h : IdentDistrib X X') :
    symmGroup X hX = symmGroup X' hX' := by
  ext x
  have A : Measurable (fun a ↦ a + x) := measurable_add_const _
  exact ⟨fun H ↦ h.symm.trans (H.trans (h.comp A)), fun H ↦ h.trans (H.trans (h.symm.comp A))⟩
variable [Finite G] [MeasurableSingletonClass G] [IsProbabilityMeasure (ℙ : Measure Ω)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sub_mem_symmGroup (hX : Measurable X) (hdist : (rdist X X (MeasureTheory.volume) (MeasureTheory.volume)) = 0)
    {x y : G} (hx : ℙ (X ⁻¹' {x}) ≠ 0) (hy : ℙ (X ⁻¹' {y}) ≠ 0) : x - y ∈ symmGroup X hX := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst4 := @FiniteRange.sub.{0,0}
  have _inst5 := @FiniteRange.ofConst.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  rcases ProbabilityTheory.independent_copies_two hX hX with
    ⟨Ω', mΩ', X', Y', hP, hX', hY', h_indep, hidX, hidY⟩
  rw [hidX.symm.symmGroup_eq hX hX']
  have A : (ProbabilityTheory.condEntropy (X' - Y') Y' (MeasureTheory.volume)) = (ProbabilityTheory.entropy (X' - Y') (MeasureTheory.volume)) := calc
    (ProbabilityTheory.condEntropy (X' - Y') Y' (MeasureTheory.volume)) = (ProbabilityTheory.condEntropy X' Y' (MeasureTheory.volume)) := condEntropy_sub_right hX' hY'
    _ = (ProbabilityTheory.entropy X' (MeasureTheory.volume)) := h_indep.condEntropy_eq_entropy hX' hY'
    _ = (ProbabilityTheory.entropy (X' - Y') (MeasureTheory.volume)) := by
      have : (rdist X' Y' (MeasureTheory.volume) (MeasureTheory.volume)) = 0 := by rwa [hidX.rdist_congr hidY]
      rw [h_indep.rdist_eq hX' hY', ← (hidX.trans hidY.symm).entropy_congr] at this
      linarith
  have I : IndepFun (X' - Y') Y' := by
    refine (mutualInfo_eq_zero (by fun_prop) hY').1 ?_
    rw [mutualInfo_eq_entropy_sub_condEntropy (by fun_prop) hY', A, sub_self]
  have M : ∀ c, ℙ (Y' ⁻¹' {c}) ≠ 0 → IdentDistrib (fun ω ↦ X' ω - c) (X' - Y') := by
    intro c hc
    let F := fun ω ↦ X' ω - c
    refine ⟨by fun_prop, by fun_prop, ?_⟩
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs]
    have : ℙ (F ⁻¹' s) * ℙ (Y' ⁻¹' {c}) = ℙ ((X' - Y') ⁻¹' s) * ℙ (Y' ⁻¹' {c}) := by calc
      ℙ (F ⁻¹' s) * ℙ (Y' ⁻¹' {c}) = ℙ (F ⁻¹' s ∩ Y' ⁻¹' {c}) := by
        have hFY' : IndepFun F Y' := by
          have : Measurable (fun z ↦ z - c) := measurable_sub_const' c
          apply h_indep.comp this measurable_id
        rw [indepFun_iff_measure_inter_preimage_eq_mul.1 hFY' _ _ hs .of_discrete]
      _ = ℙ ((X' - Y') ⁻¹' s ∩ Y' ⁻¹' {c}) := by
        congr 1; ext z; simp +contextual [F]
      _ = ℙ ((X' - Y') ⁻¹' s) * ℙ (Y' ⁻¹' {c}) := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul.1 I _ _ hs .of_discrete]
    rwa [ENNReal.mul_left_inj hc (measure_ne_top ℙ _)] at this
  have J : IdentDistrib (fun ω ↦ X' ω - x) (fun ω ↦ X' ω - y) := by
    have Px : ℙ (Y' ⁻¹' {x}) ≠ 0 := by
      convert hx; exact hidY.measure_mem_eq .of_discrete
    have Py : ℙ (Y' ⁻¹' {y}) ≠ 0 := by
      convert hy; exact hidY.measure_mem_eq .of_discrete
    exact (M x Px).trans (M y Py).symm
  have : IdentDistrib X' (fun ω ↦ X' ω + (x - y)) := by
    have : Measurable (fun c ↦ c + x) := measurable_add_const x
    convert J.comp this using 1
    · ext ω; simp
    · ext ω; simp; abel
  exact this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isUniform_sub_const_of_rdist_eq_zero (hX : Measurable X) (hdist : (rdist X X (MeasureTheory.volume) (MeasureTheory.volume)) = 0) {x₀ : G}
    (hx₀ : ℙ (X ⁻¹' {x₀}) ≠ 0) : IsUniform (symmGroup X hX) (fun ω ↦ X ω - x₀) where
  eq_of_mem := by
    have _inst0 := @FiniteRange.ofFinite.{0,0}
    have _inst2 := @FiniteRange.sub.{0,0}
    have _inst3 := @FiniteRange.neg.{0,0}
    have _inst4 := @FiniteRange.ofConst.{0,0}
    have _inst5 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
    have B c z : (fun ω ↦ X ω - c) ⁻¹' {z} = X ⁻¹' {c + z} := by
      ext w; simp [sub_eq_iff_eq_add']
    have A : ∀ (z : G), z ∈ symmGroup X hX →
        ℙ ((fun ω ↦ X ω - x₀) ⁻¹' {z}) = ℙ ((fun ω ↦ X ω - x₀) ⁻¹' {0}) := by
      intro z hz
      have : X ⁻¹' {x₀ + z} = (fun ω ↦ X ω - z) ⁻¹' {x₀} := by simp [B, add_comm]
      simp_rw [B, add_zero, this]
      have Z := (mem_symmGroup hX).1 (AddSubgroup.neg_mem (symmGroup X hX) hz)
      simp [← sub_eq_add_neg] at Z
      exact Z.symm.measure_mem_eq .of_discrete
    intro x hx y hy
    rw [A x hx, A y hy]
  measure_preimage_compl := by
    apply (measure_preimage_eq_zero_iff_of_countable (Set.to_countable _)).2
    intro x hx
    contrapose! hx
    have B : (fun ω ↦ X ω - x₀) ⁻¹' {x} = X ⁻¹' {x₀ + x} := by
      ext w; simp [sub_eq_iff_eq_add']
    rw [B] at hx
    simpa using sub_mem_symmGroup hX hdist hx hx₀
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_isUniform_of_rdist_self_eq_zero (hX : Measurable X) (hdist : (rdist X X (MeasureTheory.volume) (MeasureTheory.volume)) = 0) :
    ∃ H : AddSubgroup G, ∃ U : Ω → G, Measurable U ∧ IsUniform H U ∧ (rdist X U (MeasureTheory.volume) (MeasureTheory.volume)) = 0 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @FiniteRange.ofConst.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  obtain ⟨x₀, h₀⟩ : ∃ x₀, ℙ (X ⁻¹' {x₀}) ≠ 0 := by
    by_contra! h
    have A a : (ℙ : Measure Ω).map X {a} = 0 := by
      rw [Measure.map_apply hX .of_discrete]
      exact h _
    have B : (ℙ : Measure Ω).map X = 0 := by
      rw [← Measure.sum_smul_dirac (μ := (ℙ : Measure Ω).map X)]
      simp [A]
    exact IsProbabilityMeasure.ne_zero _ B
  refine ⟨symmGroup X hX, fun ω ↦ X ω - x₀, hX.sub_const _,
    isUniform_sub_const_of_rdist_eq_zero hX hdist h₀, ?_⟩
  simp_rw [sub_eq_add_neg, ← Pi.add_def, rdist_add_const hX hX, hdist]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_isUniform_of_rdist_eq_zero
    {Ω' : Type} [MeasureSpace Ω'] [IsProbabilityMeasure (ℙ : Measure Ω')] {X' : Ω' → G}
    (hX : Measurable X) (hX' : Measurable X') (hdist : (rdist X X' (MeasureTheory.volume) (MeasureTheory.volume)) = 0) :
    ∃ H : AddSubgroup G, ∃ U : Ω → G,
      Measurable U ∧ IsUniform H U ∧ (rdist X U (MeasureTheory.volume) (MeasureTheory.volume)) = 0 ∧ (rdist X' U (MeasureTheory.volume) (MeasureTheory.volume)) = 0 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.ofConst.{0,0}
  have h' : (rdist X X (MeasureTheory.volume) (MeasureTheory.volume)) = 0 := by
    apply le_antisymm _ (rdist_nonneg hX hX)
    calc
      (rdist X X (MeasureTheory.volume) (MeasureTheory.volume)) ≤ (rdist X X' (MeasureTheory.volume) (MeasureTheory.volume)) + (rdist X' X (MeasureTheory.volume) (MeasureTheory.volume)) := rdist_triangle hX hX' hX
      _ = 0 := by rw [hdist, rdist_symm, hdist, zero_add]
  rcases exists_isUniform_of_rdist_self_eq_zero hX h' with ⟨H, U, hmeas, hunif, hd⟩
  refine ⟨H, U, hmeas, hunif, hd, ?_⟩
  apply le_antisymm _ (rdist_nonneg hX' hmeas)
  calc
    (rdist X' U (MeasureTheory.volume) (MeasureTheory.volume)) ≤ (rdist X' X (MeasureTheory.volume) (MeasureTheory.volume)) + (rdist X U (MeasureTheory.volume) (MeasureTheory.volume)) := rdist_triangle hX' hX hmeas
    _ = 0 := by rw [hd, rdist_symm, hdist, zero_add]
end MartonFile34
section MartonFile35
open Finset
variable {M : Type} [AddCommMonoid M] {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Fin.sum_univ_castSucc' (f : Fin (n + 1) → M) :
    ∑ i : Fin n, f i.castSucc = ∑ i ∈ .Iio (.last _), f i := by
  convert (sum_image (castSucc_injective _).injOn).symm
  refine coe_injective ?_
  ext
  simp [← Fin.lt_last_iff_ne_last, ← Fin.val_fin_lt]
end MartonFile35
section MartonFile36
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fin.cast_bijective {k l : ℕ} (h : k = l) : Function.Bijective (Fin.cast h) := by
  subst l; simpa using Function.bijective_id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fin.cast_surjective {k l : ℕ} (h : k = l) : Function.Surjective (Fin.cast h) :=
  (Fin.cast_bijective h).surjective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Fin.forall_fin_three {p : Fin 3 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 :=
  Fin.forall_fin_succ.trans <| and_congr_right fun _ => Fin.forall_fin_two
end MartonFile36
section MartonFile37
variable {ι α β M : Type} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mM : MeasurableSpace M} [AddCommMonoid M] [MeasurableAdd₂ M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Finset.measurable_sum'' {f : ι → α → β → M} {g : α → β} {s : Finset ι}
    (hf : ∀ i ∈ s, Measurable ↿(f i)) (hg : Measurable g) :
    Measurable fun a ↦ (∑ i ∈ s, f i a) (g a) := by simp; fun_prop (disch := assumption)
end MartonFile37
section MartonFile38
open Finset
namespace Fin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Iio_succ_eq_Iic_castSucc {n : ℕ} (k : Fin n) : Iio k.succ = Iic k.castSucc := rfl
end Fin
end MartonFile38
end SourceMartonPureRuzsa
section SourceMartonPureBridge
namespace Bounty.Regular82.Marton
noncomputable section
open Ent MeasureTheory ProbabilityTheory
open scoped Classical
variable {G Ω Ω' : Type} [Fintype G] [AddCommGroup G]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace Ω] [MeasurableSpace Ω']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entropy_real (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → G) :
    entropy X μ = Ent.H (fun x => (μ.map X).real {x}) := by
  rw [entropy_eq_sum, tsum_fintype]
  simp only [Ent.H, cross, av, cost, Real.negMulLog, neg_mul, mul_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rdist_real (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (X : Ω → G) (Y : Ω' → G) :
    rdist X Y μ ν =
      dist (fun x => (μ.map X).real {x}) (fun y => (ν.map Y).real {y}) := by
  rw [rdist_def, entropy_real, entropy_real, entropy_real, dist]
  simp_rw [real_difference]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_uniform (ν : Measure Ω') [IsProbabilityMeasure ν] {U : Ω' → G}
    {V : AddSubgroup G} (hu : IsUniform (V : Set G) U ν) (hU : Measurable U) (x : G) :
    (ν.map U).real {x} = uniform V x := by
  rw [hu.map_eq_uniformOn hU (Set.toFinite _) (ZeroMemClass.coe_nonempty V),
    uniformOn_real_singleton (Set.toFinite _)]
  simp only [uniform, SetLike.mem_coe, ← Nat.card_coe_set_eq]
  rfl
end
end Bounty.Regular82.Marton
end SourceMartonPureBridge
