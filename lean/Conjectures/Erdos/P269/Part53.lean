import Conjectures.Erdos.P269.Part52
noncomputable section
/- Inlined local module SourceStageReservedSuffix. -/
section


/-! The label caps themselves come from prechosen amplifier and slot budgets. -/

namespace Erdos269Proof

def sourceStageReservedSuffix (ampBound stepBudget : ℕ → ℤ) : ℕ → ℕ → ℤ × ℤ
  | 0, _ => (1, 0)
  | n + 1, i =>
      let later := sourceStageReservedSuffix ampBound stepBudget n (i + 1)
      (ampBound i * later.1, later.2 + later.1 * stepBudget i)

theorem sourceStage_reserved_suffix_nonneg (ampBound stepBudget : ℕ → ℤ)
    (ha : ∀ i, 1 ≤ ampBound i) (he : ∀ i, 0 ≤ stepBudget i) (n i : ℕ) :
    1 ≤ (sourceStageReservedSuffix ampBound stepBudget n i).1 ∧
      0 ≤ (sourceStageReservedSuffix ampBound stepBudget n i).2 := by
  induction n generalizing i with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨hamp, hshift⟩ := ih (i + 1)
    exact ⟨one_le_mul_of_one_le_of_one_le (ha i) hamp,
      (add_nonneg) hshift (mul_nonneg (zero_le_one.trans hamp) (he i))⟩

theorem sourceStage_reserved_suffix_schedule {ι : Type*} (steps : ℕ)
    (ampBound stepBound : ℕ → ℤ) (slotCap : ℕ → ℕ) (slots : ℕ → Finset ι)
    (ha : ∀ i, 1 ≤ ampBound i) (he : ∀ i, 0 ≤ stepBound i)
    (hslots : ∀ i, (slots i).card ≤ slotCap i)
    (hfinished : ∀ i, steps ≤ i → ampBound i = 1 ∧ slots i = ∅) :
    let reserve := fun i => sourceStageReservedSuffix ampBound (fun j => (slotCap j : ℤ) * stepBound j) (steps - i) i
    let scaleCap := fun i => (reserve i).1
    let shiftCap := fun i => (reserve i).2
    (∀ i, 1 ≤ scaleCap i ∧ 0 ≤ shiftCap i) ∧
    (∀ i, ampBound i * scaleCap (i + 1) ≤ scaleCap i) ∧
    ∀ i, shiftCap (i + 1) + scaleCap (i + 1) * ((slots i).card : ℤ) * stepBound i ≤ shiftCap i := by
  let reserve := fun i => sourceStageReservedSuffix ampBound (fun j => (slotCap j : ℤ) * stepBound j) (steps - i) i
  have hn (i : ℕ) : 1 ≤ (reserve i).1 ∧ 0 ≤ (reserve i).2 :=
    sourceStage_reserved_suffix_nonneg ampBound (fun j => (slotCap j : ℤ) * stepBound j) ha
      (fun j => mul_nonneg (Int.natCast_nonneg _) (he j)) _ _
  refine ⟨hn, ?_, ?_⟩
  · intro i
    change ampBound i * (reserve (i + 1)).1 ≤ (reserve i).1
    by_cases hi : i < steps
    · have hrem : steps - i = steps - (i + 1) + 1 := by omega
      simp only [reserve, hrem, sourceStageReservedSuffix, le_rfl]
    · have hdone : steps ≤ i := le_of_not_gt hi
      simp [reserve, Nat.sub_eq_zero_of_le hdone, Nat.sub_eq_zero_of_le (by omega : steps ≤ i + 1),
        sourceStageReservedSuffix, (hfinished i hdone).1]
  · intro i
    change (reserve (i + 1)).2 + (reserve (i + 1)).1 * ((slots i).card : ℤ) * stepBound i ≤ (reserve i).2
    by_cases hi : i < steps
    · have hrem : steps - i = steps - (i + 1) + 1 := by omega
      have hrec : (reserve i).2 = (reserve (i + 1)).2 + (reserve (i + 1)).1 * ((slotCap i : ℤ) * stepBound i) := by
        simp only [reserve, hrem, sourceStageReservedSuffix]
      rw [hrec, ← mul_assoc]
      have hc : ((slots i).card : ℤ) ≤ slotCap i := by exact_mod_cast hslots i
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (zero_le_one.trans (hn (i + 1)).1)) (he i))
    · have hdone : steps ≤ i := le_of_not_gt hi
      simp [reserve, Nat.sub_eq_zero_of_le hdone, Nat.sub_eq_zero_of_le (by omega : steps ≤ i + 1),
        sourceStageReservedSuffix, (hfinished i hdone).2]

end Erdos269Proof

end

/- Inlined local module ForcingGuardSurvival. -/
section




/-! Surviving the actual suffix multipliers preserves each ancestor's source guards. -/

namespace Erdos269Proof

private theorem sourceStage_zero_suffix_label {ι : Type*} (slots : ℕ → Finset ι)
    (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ) (n i : ℕ) :
    (⟨(sourceStageReservedSuffix amp (fun _ => 0) n i).1, 0⟩ : SourceStageLongLabel) ∈
      sourceStageActualSuffixLabels slots clock amp n i := by
  classical
  induction n generalizing i with
  | zero => simp [sourceStageReservedSuffix, sourceStageActualSuffixLabels]
  | succ n ih =>
    have hp := sourceStageActualLongLabels.mem_prepend (clock i) (amp i) (ih (i + 1))
      (S := (∅ : Finset ι)) (Finset.empty_subset (slots i))
    simpa [sourceStageReservedSuffix, sourceStageActualSuffixLabels, SourceStageLongLabel.prepend,
      sourceStageOffset] using hp

private theorem sourceStage_zero_suffix_scale_last (amp : ℕ → ℤ) (n i : ℕ) :
    (sourceStageReservedSuffix amp (fun _ => 0) (n + 1) i).1 =
      (sourceStageReservedSuffix amp (fun _ => 0) n i).1 * amp (i + n) := by
  induction n generalizing i with
  | zero => simp [sourceStageReservedSuffix]
  | succ n ih =>
    change amp i * (sourceStageReservedSuffix amp (fun _ => 0) (n + 1) (i + 1)).1 =
      (amp i * (sourceStageReservedSuffix amp (fun _ => 0) n (i + 1)).1) * amp (i + (n + 1))
    rw [ih, mul_assoc, show i + 1 + n = i + (n + 1) by omega]

private theorem sourceStage_ancestor_survives_of_zero_suffixes {X : Type*}
    (amp : ℕ → ℤ) (survives : ℕ → X → ℤ → Prop) (x : X) (n : ℕ) (μ : ℤ)
    (h : ∀ i ≤ n, survives i x ((sourceStageReservedSuffix amp (fun _ => 0) (n - i) i).1 * μ)) :
    sourceStageAncestorSurvives amp survives n x μ := by
  induction n generalizing μ with
  | zero => simpa [sourceStageReservedSuffix, sourceStageAncestorSurvives] using h 0 le_rfl
  | succ n ih =>
    refine ⟨?_, ih (amp n * μ) ?_⟩
    · simpa [sourceStageReservedSuffix] using h (n + 1) le_rfl
    · intro i hi
      have hs := h i (hi.trans (Nat.le_succ n))
      rwa [show n + 1 - i = (n - i) + 1 by omega, sourceStage_zero_suffix_scale_last,
        show i + (n - i) = n by omega, mul_assoc] at hs

theorem sourceStage_ancestor_survives_actual_multipliers {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (survives : ℕ → X → ℤ → Prop) (x : X) (steps : ℕ) (μ : ℤ)
    (h : ∀ i ≤ steps, ∀ L ∈ sourceStageActualSuffixLabels slots clock amp (steps - i) i,
      survives i x (L.scale μ)) :
    sourceStageAncestorSurvives amp survives steps x μ := by
  apply sourceStage_ancestor_survives_of_zero_suffixes amp survives x steps μ
  intro i hi
  exact h i hi _ (sourceStage_zero_suffix_label slots clock amp (steps - i) i)

end Erdos269Proof


end

/- Inlined local module ForcingFrameGuardSurvival. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Bad-set avoidance clears guards at the actual ancestor scales. -/

namespace Erdos269Proof.PrimeSpectralMeshFrame

theorem ancestor_guards_of_surviving_actual_bad
    {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    {ι : Type*} (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (stage : ℕ → ForcingActualGuardStage frame.time.toLinearMap.ker) (steps multiplier : ℕ)
    (hmultipliers : ∀ i ≤ steps, (stage i).multipliers multiplier =
      forcingGuardMultipliers (sourceStageActualSuffixLabels slots clock amp (steps - i) i) multiplier)
    {x : frame.lattice} (hx : x ∈ tube.bases)
    (hclear : ∀ i ≤ steps, x ∉ frame.guardBadOn tube (stage i) multiplier) :
    sourceStageAncestorSurvives amp (fun i y m => ∀ f ∈ (stage i).guards,
      f.clear (stage i).timeRadius (stage i).phaseRadius (stage i).ownCap (stage i).amplifier
        (frame.time y) (sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed y)
        (m : ℝ)) steps x multiplier := by
  apply sourceStage_ancestor_survives_actual_multipliers slots clock amp
  intro i hi label hlabel guard hguard
  by_contra hbad
  apply hclear i hi
  apply mem_sourceChamberBadAtMultipliers.mpr
  refine ⟨hx, label.scale multiplier, ?_, guard, hguard, hbad⟩
  rw [hmultipliers i hi]
  exact Finset.mem_image_of_mem _ hlabel

end Erdos269Proof.PrimeSpectralMeshFrame


end

/- Inlined local module ForcingAnnotatedGuardSurvival. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual numbered guard history clears every ancestor at the selected multiplier. -/

namespace Erdos269Proof.PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c Y : ℝ}
  (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
  {P₀ : Type*} {root : P₀ → Submodule ℤ ((frame.lattice × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic (integerColumnSpace frame.columns)}
  {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  {period : Fin r → ℝ} {precision loss : ℕ → ℝ} {Dmax : ℝ} {slotCap : ℕ → ℕ}
  (run : SourceStageAnnotatedRun (integerColumnSpace frame.columns) frame.time frame.speed
    frame.reference_time_speed Y root arithmetic steps M U arity scaleCap shiftCap ampCap stepCap
    period precision loss Dmax slotCap)
  {later : ℕ → ℤ × ℤ} {plan : ℕ → SourceStageStepBounds}
  (guard : ∀ i : Fin steps, SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
    (precision i) (later i) (plan i) (run.link i))

noncomputable def traceGuardStage (i : Fin steps) : ForcingActualGuardStage frame.time.toLinearMap.ker :=
  (guard i).actual (sourceStageActualSuffixLabels run.trace.slots
    (fun k z => run.trace.clock k z ref) run.trace.amplifier (steps - (i.val + 1)) (i.val + 1))

theorem trace_ancestor_guards_of_surviving_bad
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (multiplier : ℕ) {x : frame.lattice} (hx : x ∈ tube.bases)
    (hInitial : ∀ m, (run.path 0).state.guard x m)
    (hclear : ∀ i : Fin steps, x ∉ frame.guardBadOn tube (frame.traceGuardStage run guard i) multiplier) :
    sourceStageAncestorSurvives run.trace.amplifier (fun i => (run.trace.level i).guard) steps x multiplier := by
  apply sourceStage_ancestor_survives_actual_multipliers run.trace.slots (fun i z => run.trace.clock i z ref)
  intro i hi L hL
  cases i with
  | zero => exact hInitial _
  | succ k =>
    let j : Fin steps := ⟨k, hi⟩
    let suff := sourceStageActualSuffixLabels run.trace.slots (fun k z => run.trace.clock k z ref)
      run.trace.amplifier (steps - (k + 1)) (k + 1)
    change (run.path (k + 1)).state.guard x (L.scale multiplier)
    have hadvance : (run.path (k + 1)).state = (run.link j).next := run.advance j
    rw [hadvance]
    apply ((guard j).survives suff x (L.scale multiplier)).mpr
    intro f hf
    by_contra h
    apply hclear j
    apply mem_sourceChamberBadAtMultipliers.mpr
    refine ⟨hx, L.scale multiplier, ?_, f, hf, h⟩
    change L.scale multiplier ∈ forcingGuardMultipliers suff multiplier
    exact Finset.mem_image_of_mem _ hL

end Erdos269Proof.PrimeSpectralMeshFrame

end

/- Inlined local module SpectralPrimeForcingActualBadAt. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Apply the actual guard, deferred and original deletions at the jointly selected multiplier. -/

namespace Erdos269Proof.PrimeSpectralMeshFrame

open scoped Classical

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
variable (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)


theorem actual_bad_on_final_at {I J K Clock : Type*}
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (stages : Finset I)
    (stage : I → ForcingActualGuardStage frame.time.toLinearMap.ker)
    (guardCoefficient : I → ℝ)
    (labels : Finset K) (arc : K → ForcingOriginalArc r Clock)
    (period : Fin r → ℝ) (own : Fin r → Clock → ℤ)
    (rank : J → ℕ) (chart : (j : J) → SourceStageRawChart (integerColumnSpace frame.columns) (rank j))
    (outer : J → Set frame.lattice) (scaleCap shiftCap : J → ℤ)
    (ratioKeys sparseKeys : Finset (J × SourceStageLongLabel))
    (ratio : J → SourceStageLongLabel → ℚ) (M U multiplier : ℕ)
    {a θ ω γ Y p ξ σ cT cW CΔ Cd Co Clabels : ℝ}
    (hY : 1 ≤ Y) (hξ : 0 ≤ ξ) (hcT : 0 < cT) (hcW : 0 < cW) (hCΔ : 0 < CΔ) (hCo : 0 ≤ Co)
    (hT : cT * Y ^ (1 - θ) ≤ tube.T) (hP : cW * Y ^ (-a - ω) ≤ tube.P)
    (hΔ : frame.timePhaseCovolume ≤ CΔ * Y ^ γ)
    (hmainSaving : p + θ + (a + ω) * (frame.phaseRank : ℝ) + γ ≤ σ)
    (hmultiplier : multiplier ∈ Finset.Ico M (2 * M))
    (havoid : ∀ key ∈ ratioKeys, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
      (u : ℚ) ≠ ratio key.1 key.2 * (multiplier : ℚ))
    (hbases : ∀ key ∈ ratioKeys, (tube.bases : Set frame.lattice) ⊆ outer key.1)
    (hratioKey : ∀ key ∈ ratioKeys, key.2.bounded (scaleCap key.1) (shiftCap key.1))
    (hratio : ∀ key ∈ ratioKeys, ∀ w : SourceStageForecastWitness
      ((chart key.1).restrictBase (fun x : frame.lattice => (x : integerColumnSpace frame.columns)))
      (outer key.1) M U (scaleCap key.1) (shiftCap key.1),
      (w.short : ℚ) = ratio key.1 w.long * (w.μ : ℚ))
    (hsparseKey : ∀ key ∈ sparseKeys, key.2.bounded (scaleCap key.1) (shiftCap key.1))
    (hsparse : ∀ key ∈ sparseKeys, ∀ l m,
      sourceStageForecastDomain (Set.univ : Set Unit) M U (scaleCap key.1) (shiftCap key.1) () l m →
      ((sourceStageFixedLabelOccupied (integerColumnSpace frame.columns) (chart key.1) tube.bases l m).card : ℝ) <
        tube.nominalPopulation / Y ^ p)
    (hsparseLabels : ((sparseKeys.card * U : ℕ) : ℝ) ≤ Cd * Y ^ ξ)
    (hguardCoefficient : ∀ i ∈ stages, 0 ≤ guardCoefficient i)
    (hguard : ∀ i ∈ stages,
      ((frame.guardBadOn tube (stage i) multiplier).card : ℝ) ≤
        guardCoefficient i * Y ^ (-p) * tube.nominalPopulation)
    (hmainLabels : (labels.card : ℝ) ≤ Clabels * Y ^ ξ)
    (hmain : ∀ j ∈ labels,
      ((frame.mainBadOn tube period own (arc j)).card : ℝ) ≤ Co * Y ^ (1 - σ)) :
    let N := tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume
    let Cbad := (∑ i ∈ stages, guardCoefficient i) + Cd + Clabels * (Co * CΔ / (cT * cW ^ frame.phaseRank))
    ∃ bad : Finset frame.lattice,
      bad ⊆ tube.bases ∧ (bad.card : ℝ) ≤ Cbad * N * Y ^ (-p + ξ) ∧
      ∀ x ∈ tube.bases, x ∉ bad →
        (∀ i ∈ stages, x ∉ frame.guardBadOn tube (stage i) multiplier) ∧
        (∀ key ∈ ratioKeys ∪ sparseKeys, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
          (chart key.1).count (x : integerColumnSpace frame.columns)
            (key.2.own u multiplier) (key.2.scale multiplier) = 0) ∧
        (∀ j ∈ labels, frame.mainArcAt period own (arc j) x = 0) := by
  classical
  dsimp only
  let N := tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume
  let G := frame.lattice
  let W := integerColumnSpace frame.columns
  let embed (x : G) : W := x
  let raw (j : J) := (chart j).restrictBase embed
  have hN : 0 < N := div_pos (mul_pos tube.Tpos (pow_pos tube.Ppos _)) frame.forcing_covolume_pos
  have hNominal : tube.nominalPopulation = N :=
    tube.nominal_eq_tube_population.trans (frame.forcing_tube_population tube.center tube.Tpos tube.Ppos)
  have hcap (key : J × SourceStageLongLabel) (hk : key ∈ sparseKeys) (u : ℤ)
      (hlo : -(U : ℤ) ≤ u) (hhi : u ≤ -1) :
      (sourceStageOccupancy tube.bases
        (fun x => (raw key.1).count x (key.2.own u multiplier) (key.2.scale multiplier))).card ≤ ⌊N / Y ^ p⌋₊ := by
    exact sourceStage_sparse_forecast_count_cap W (chart key.1) tube.bases (N / Y ^ p)
      (fun l m h => by rw [← hNominal]; exact hsparse key hk l m h)
      (hsparseKey key hk) hmultiplier hlo hhi
  let cap := ⌊N / Y ^ p⌋₊
  obtain ⟨deferred, hsub, hcard, hzero⟩ := sourceStage_delete_heterogeneous_saved_supports_at
    rank raw tube.bases outer scaleCap shiftCap ratioKeys sparseKeys ratio M U multiplier
    (fun _ => cap) hmultiplier havoid hbases hratioKey hratio hcap
  have hcard' : deferred.card ≤ (sparseKeys.card * U) * cap := by
    exact hcard.trans_eq (by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      ac_rfl)
  let guard := fun i => frame.guardBadOn tube (stage i) multiplier
  let original := fun j => frame.mainBadOn tube period own (arc j)
  let originals := labels.biUnion original
  let bad := forcingActualBad stages guard deferred originals
  let Cmain := Co * CΔ / (cT * cW ^ frame.phaseRank)
  have hCmain : 0 ≤ Cmain := by dsimp only [Cmain]; positivity
  have hguard' (i : I) (hi : i ∈ stages) : ((guard i).card : ℝ) ≤ guardCoefficient i * Y ^ (-p) * N := by
    rw [← hNominal]
    exact hguard i hi
  have hdeferred := forcing_deferred_support_budget deferred _ (zero_lt_one.trans_le hY) hN.le hsparseLabels hcard'
  have hmain' (j : K) (hj : j ∈ labels) : ((original j).card : ℝ) ≤ Cmain * N * Y ^ (-p) :=
    (hmain j hj).trans (forcing_original_exclusion_bound_in_volume hY hcT hcW hCΔ hCo
      hT hP frame.forcing_covolume_pos hΔ hmainSaving)
  refine ⟨bad, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_forcingActualBad.mp hx with ⟨i, _, h⟩ | h | h
    · exact (mem_sourceChamberBadAtMultipliers.mp h).1
    · exact hsub h
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hj).1
  · have hunion := forcing_actual_bad_union_budget stages guard guardCoefficient deferred labels original
      (Y := Y) (N := N) (p := p) (ξ := ξ) (Co := Cmain)
      hY hN.le hξ hguardCoefficient hCmain hguard' hdeferred hmainLabels hmain'
    change (bad.card : ℝ) ≤ ((∑ i ∈ stages, guardCoefficient i) + Cd + Clabels * Cmain) * N * Y ^ (-p + ξ)
    dsimp only at hunion
    convert hunion using 1 <;>
      apply congrArg (fun points : Finset frame.lattice => (points.card : ℝ)) <;>
      ext x <;> simp only [bad, originals, mem_forcingActualBad, Finset.mem_biUnion]
  · intro x hx hbad
    have hd : x ∉ deferred := fun h => hbad (mem_forcingActualBad.mpr (Or.inr (Or.inl h)))
    refine ⟨fun i hi h => hbad (mem_forcingActualBad.mpr (Or.inl ⟨i, hi, h⟩)), ?_, ?_⟩
    · intro key hk u hlo hhi
      change (chart key.1).count (embed x) (key.2.own u multiplier) (key.2.scale multiplier) = 0
      rw [← (chart key.1).restrictBase_count embed x (key.2.own u multiplier) (key.2.scale multiplier)]
      exact hzero x hx hd key hk u hlo hhi
    · intro j hj
      by_contra hn
      have hmem : x ∈ original j := Finset.mem_filter.mpr ⟨hx, hn⟩
      exact hbad (mem_forcingActualBad.mpr (Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩))))


end Erdos269Proof.PrimeSpectralMeshFrame

end

/- Inlined local module SpectralPrimeForcingFixedDeletion. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! All saved guards, deferred supports and original exclusions share a fixed deletion coefficient. -/

namespace Erdos269Proof

open scoped Classical

noncomputable section

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)


theorem choose_actual_sparse_deletion_with_fixed_coefficient {I : Type*}
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (stages : Finset I) (guardStages M : ℕ) (hstage : stages.card ≤ guardStages)
    (oldSurvives : ℕ → frame.lattice → Prop)
    (events : Finset (P × ℤ)) (long : ℕ → List (P → ℤ)) (short : P → ℤ)
    (m : ℕ → ℤ)
    (isSparse : ℕ → LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) → Prop)
    {loss ξ Co cT cW : ℝ} (hY : 0 < Y) (hCo : 0 ≤ Co) (hcT : 0 < cT) (hcW : 0 < cW) :
    let N := tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume
    let Cbad := (∑ _i ∈ stages, sourceChamberSlabConstant frame.phaseRank *
      (1 + (r : ℝ) * latticeCoordinateConstantSum r)) +
      1 + 1 * (Co * forcingCovolumeCoefficient frame.phaseRank / (cT * cW ^ frame.phaseRank))
    let sparse := fun multiplier => G.literalSparseCrossingKeys events (long multiplier) short (isSparse multiplier)
    (∃ multiplier ∈ Finset.Ico M (2 * M), ∃ bad : Finset frame.lattice,
      bad ⊆ tube.bases ∧ (bad.card : ℝ) ≤ Cbad * N * Y ^ (-loss + ξ) ∧
        ∀ x ∈ tube.bases, x ∉ bad → oldSurvives multiplier x) →
    (∀ multiplier ∈ Finset.Ico M (2 * M),
      ((G.literalAllKeys events (long multiplier) short).card : ℝ) ≤ Y ^ ξ) →
    (∀ multiplier ∈ Finset.Ico M (2 * M), ∀ key ∈ sparse multiplier,
      ((G.literalSparseRootOccupied frame tube.bases (m multiplier) key).card : ℝ) ≤
        tube.nominalPopulation / Y ^ loss) →
    ∃ multiplier ∈ Finset.Ico M (2 * M), ∃ bad : Finset frame.lattice,
      bad ⊆ tube.bases ∧
        (bad.card : ℝ) ≤ forcingCertifiedDeletionCoefficient r guardStages Co cT cW * N * Y ^ (-loss + ξ) ∧
        ∀ x ∈ tube.bases, x ∉ bad → oldSurvives multiplier x ∧
          ∀ key ∈ sparse multiplier, G.literalCrossingAt frame (m multiplier) key x = 0 := by
  intro N Cbad sparse hchosen hcount hforecast
  have hlabels (multiplier : ℕ) (hm : multiplier ∈ Finset.Ico M (2 * M)) :
      ((sparse multiplier).card : ℝ) ≤ 1 * Y ^ ξ := by
    have hsub : sparse multiplier ⊆ G.literalAllKeys events (long multiplier) short :=
      (Finset.filter_subset _ _).trans (G.literalCrossingKeys_subset_all _ _ _)
    rw [one_mul]
    exact (show ((sparse multiplier).card : ℝ) ≤ (G.literalAllKeys events (long multiplier) short).card by
      exact_mod_cast Finset.card_le_card hsub).trans (hcount multiplier hm)
  obtain ⟨multiplier, hmultiplier, bad, hsub, hcard, hgood⟩ :=
    G.add_actual_literal_sparse_roots frame tube M oldSurvives sparse m hY hchosen hlabels hforecast
  have hN : 0 ≤ N := (div_pos (mul_pos tube.Tpos (pow_pos tube.Ppos _)) frame.forcing_covolume_pos).le
  have hCoeff : Cbad + 1 ≤ forcingCertifiedDeletionCoefficient r guardStages Co cT cW :=
    forcing_certified_deletion_coefficient_le frame.phase_rank_le hCo hcT hcW stages hstage
  exact ⟨multiplier, hmultiplier, bad, hsub, hcard.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hN) (Real.rpow_nonneg hY.le _)), hgood⟩

end MainPrimeOrientedRoster

end

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingFixedDeletionAt. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Add every actual sparse original crossing at the already selected physical multiplier. -/

namespace Erdos269Proof.MainPrimeOrientedRoster

open scoped Classical

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)


theorem add_literal_sparse_deletion_at {I : Type*}
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (stages : Finset I) (guardStages : ℕ) (hstage : stages.card ≤ guardStages)
    (oldSurvives : frame.lattice → Prop)
    (labels : Finset (LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))) (m : ℤ)
    {pLoss ξ Co cT cW : ℝ} (hY : 0 < Y) (hCo : 0 ≤ Co) (hcT : 0 < cT) (hcW : 0 < cW) :
    let N := tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume
    let Cbad := (∑ _i ∈ stages, sourceChamberSlabConstant frame.phaseRank *
      (1 + (r : ℝ) * latticeCoordinateConstantSum r)) +
      1 + 1 * (Co * forcingCovolumeCoefficient frame.phaseRank / (cT * cW ^ frame.phaseRank))
    (∃ bad : Finset frame.lattice, bad ⊆ tube.bases ∧
      (bad.card : ℝ) ≤ Cbad * N * Y ^ (-pLoss + ξ) ∧ ∀ x ∈ tube.bases, x ∉ bad → oldSurvives x) →
    (labels.card : ℝ) ≤ Y ^ ξ →
    (∀ key ∈ labels, ((G.literalSparseRootOccupied frame tube.bases m key).card : ℝ) ≤
      tube.nominalPopulation / Y ^ pLoss) →
    ∃ bad : Finset frame.lattice, bad ⊆ tube.bases ∧
      (bad.card : ℝ) ≤ forcingCertifiedDeletionCoefficient r guardStages Co cT cW * N * Y ^ (-pLoss + ξ) ∧
      ∀ x ∈ tube.bases, x ∉ bad → oldSurvives x ∧ ∀ key ∈ labels, G.literalCrossingAt frame m key x = 0 := by
  classical
  intro N Cbad hchosen hlabels hsparse
  obtain ⟨bad, hsub, hcard, hsurvive⟩ := hchosen
  let support := fun key => G.literalSparseRootOccupied frame tube.bases m key
  let sparse := labels.biUnion support
  have hN : 0 ≤ N := (div_pos (mul_pos tube.Tpos (pow_pos tube.Ppos _)) frame.forcing_covolume_pos).le
  have hNominal : tube.nominalPopulation = N := tube.nominal_eq_tube_population.trans
    (frame.forcing_tube_population tube.center tube.Tpos tube.Ppos)
  have hSparseBudget : (sparse.card : ℝ) ≤ (1 * 1) * N * Y ^ (-pLoss + ξ) := by
    apply forcing_actual_labels_union_bound labels support hY hN zero_le_one (by simpa only [one_mul] using hlabels)
    intro key hk
    simpa only [hNominal, div_eq_mul_inv, ← Real.rpow_neg hY.le, one_mul] using hsparse key hk
  have hCoeff : Cbad + 1 ≤ forcingCertifiedDeletionCoefficient r guardStages Co cT cW :=
    forcing_certified_deletion_coefficient_le frame.phase_rank_le hCo hcT hcW stages hstage
  refine ⟨bad ∪ sparse, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hsub hx
    · obtain ⟨key, _, hs⟩ := Finset.mem_biUnion.mp hx
      exact ((G.mem_literalSparseRootOccupied frame tube.bases m key x).mp hs).1
  · calc
      _ ≤ (bad.card : ℝ) + sparse.card := by exact_mod_cast Finset.card_union_le bad sparse
      _ ≤ Cbad * N * Y ^ (-pLoss + ξ) + (1 * 1) * N * Y ^ (-pLoss + ξ) := add_le_add hcard hSparseBudget
      _ = (Cbad + 1) * N * Y ^ (-pLoss + ξ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hN) (Real.rpow_nonneg hY.le _)
  · intro x hx hxBad
    refine ⟨hsurvive x hx (fun hb => hxBad (Finset.mem_union_left _ hb)), ?_⟩
    intro key hk
    apply G.literalCrossingAt_eq_zero_of_empty frame m key x
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hnonempty
    have ho : x ∈ support key := (G.mem_literalSparseRootOccupied frame tube.bases m key x).mpr ⟨hx, hnonempty⟩
    exact hxBad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨key, hk, ho⟩))

end Erdos269Proof.MainPrimeOrientedRoster

end

/- Inlined local module ForcingAnnotatedTraceDeletion. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]







/-! Select one multiplier and certify the surviving bases of the actual annotated trace. -/
namespace Erdos269Proof.MainPrimeOrientedRoster

open scoped Classical

noncomputable section

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {X h H τ ℓ μFrame g c A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (p i : ℕ))) ref X h H τ ℓ μFrame g c)
  (G : MainPrimeOrientedRoster p ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)



variable {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  {P₀ : Type*} {root : P₀ → Submodule ℤ ((frame.lattice × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic (integerColumnSpace frame.columns)}
  {period : Fin r → ℝ} {precision loss : ℕ → ℝ} {Dmax : ℝ} {slotCap : ℕ → ℕ}
  (run : SourceStageAnnotatedRun (integerColumnSpace frame.columns) frame.time frame.speed frame.reference_time_speed
    Y root arithmetic steps M U arity scaleCap shiftCap ampCap stepCap period precision loss Dmax slotCap)

abbrev traceArcUnion (events : Finset (P × ℤ)) (short : P → ℤ) (μ : ℕ) : Finset (Erdos269Proof.MainPrimeOrientedRoster.LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  G.literalArcKeys events (traceLongWord frame run.trace μ) short ∪
    G.literalArcKeys (traceReachedEvents frame run.trace μ) [] (fun _ => -1)

abbrev traceAllExclusionKeys (events : Finset (P × ℤ)) (short : P → ℤ) (μ : ℕ) : Finset (Erdos269Proof.MainPrimeOrientedRoster.LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  G.literalAllKeys events (traceLongWord frame run.trace μ) short ∪
    G.literalAllKeys (traceReachedEvents frame run.trace μ) [] (fun _ => -1)

abbrev traceSparseUnion (events : Finset (P × ℤ)) (short : P → ℤ) (μ : ℕ) (sparse : (Erdos269Proof.MainPrimeOrientedRoster.LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) → Prop) : Finset (Erdos269Proof.MainPrimeOrientedRoster.LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  G.literalSparseCrossingKeys events (traceLongWord frame run.trace μ) short sparse ∪
    G.literalSparseCrossingKeys (traceReachedEvents frame run.trace μ) [] (fun _ => -1) sparse



theorem choose_annotated_trace_survivors
    (B : run.DeferredRegistry)
    {later : ℕ → ℤ × ℤ} {plan : ℕ → SourceStageStepBounds}
    (guards : ∀ i : Fin steps, SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
      (precision i) (later i) (plan i) (run.link i))
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (training : Finset frame.lattice)
    (choices : ∀ i a, G.InitialChoice (fun x u m => x ∈ training ∧
      (u,m) ∈ forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0)) i a)
    (allowed : Set (SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed))
    (htube : tube ∈ allowed)
    {a θ ω β pLoss ξ σ cT cW Co Cordinary : ℝ}
    (hChoices : ∀ i a, a ∈ G.initialTerms i →
      G.InitialChoiceCertified frame.time frame.speed frame.reference_time_speed allowed training
        (forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0))
        (Y ^ pLoss) M U (forcingInitialOrdinaryCap Cordinary Y) i a (choices i a))
    (hY : 1 ≤ Y) (hξ : 0 ≤ ξ) (hcT : 0 < cT) (hcW : 0 < cW) (hCo : 0 ≤ Co)
    (hOrdinary : 0 ≤ Cordinary)
    (hT : cT * Y ^ (1 - θ) ≤ tube.T) (hP : cW * Y ^ (-a - ω) ≤ tube.P)
    (hΔ : frame.timePhaseCovolume ≤ forcingCovolumeCoefficient frame.phaseRank * Y ^ β)
    (hmainSaving : pLoss + θ + (a + ω) * (frame.phaseRank : ℝ) + β ≤ σ)
    (capacity : SourceForcingPrefixCapacity) (hArity : 1 ≤ arity) (hArityCap : arity ≤ capacity.maxArity)
    (hSlots : ∀ i : Fin steps, slotCap i ≤ capacity.maxSlots)
    (hInitial : ∀ row, ((run.path 0).state.roster row).length ≤
      (G.initialSourceRoster (fun x u m => x ∈ training ∧
        (u,m) ∈ forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0)) choices row).length)
    (hM : M = sourceStagePreMuBand (capacity.ratioKeyCap r bands steps) U)
    (hTubeFamily : ∀ i ≤ steps, tube ∈ (run.path i).family)
    (hTubeOuter : ∀ i ≤ steps, (tube.bases : Set frame.lattice) ⊆ (run.path i).state.outer)
    (hDensity : ∀ i ≤ steps, Y ^ pLoss ≤ (run.path i).density)
    (hTraining : tube.bases ⊆ training) (hInitialGuard : ∀ x m, (run.path 0).state.guard x m)
    (hSuffix : ∀ i ≤ steps, ∀ row L,
      L ∈ sourceStageActualSuffixLabels run.trace.slots (fun j a => run.trace.clock j a row)
        run.trace.amplifier (steps - i) i → L.bounded (scaleCap i) (shiftCap i))
    (hSparseLabels : ((B.births.keys B.births.sparseEntries run.trace.slots
      (fun row i j => run.trace.clock i j row) run.trace.amplifier).card : ℝ) * (U : ℝ) ≤ Y ^ ξ)
    (events : Finset (P × ℤ)) (short : P → ℤ)
    (hAdmit : ∀ μ ∈ Finset.Ico M (2*M), ∀ key ∈ G.literalAllKeys events (traceLongWord frame run.trace μ) short,
      (literalInitialOwn key, traceInitialScale frame run.trace μ) ∈
        forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0))
    (hLabels : ∀ μ ∈ Finset.Ico M (2*M), ((G.traceAllExclusionKeys frame run events short μ).card : ℝ) ≤ Y ^ ξ)
    (hGuard : ∀ μ ∈ Finset.Ico M (2*M), ∀ i : Fin steps,
      ((frame.guardBadOn tube (frame.traceGuardStage run guards i) μ).card : ℝ) ≤
        sourceChamberSlabConstant frame.phaseRank * (1 + (r : ℝ) * latticeCoordinateConstantSum r) *
          Y ^ (-pLoss) * tube.nominalPopulation)
    (hArc : ∀ μ ∈ Finset.Ico M (2*M), ∀ key ∈ G.traceArcUnion frame run events short μ,
      ((frame.mainBadOn tube (mainRowPeriods (fun j => (p j : ℕ))) (fun i e => e i)
        (G.literalArc (traceInitialScale frame run.trace μ) key)).card : ℝ) ≤ Co * Y ^ (1 - σ)) :
    let sparse (μ : ℕ) := G.literalSparseCrossingKeys events (traceLongWord frame run.trace μ) short
      (fun key => (choices (p.symm key.1.1) key.2.2.2).OmitsSparse)
    let crossingBound := forcingInitialCrossingCoefficient r Cordinary *
      Y ^ (r - Module.finrank ℝ (integerColumnSpace frame.columns))
    ∃ μ ∈ Finset.Ico M (2 * M), ∃ bad : Finset frame.lattice, bad ⊆ tube.bases ∧
      (bad.card : ℝ) ≤ forcingCertifiedDeletionCoefficient r steps Co cT cW *
        (tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume) * Y ^ (-pLoss + ξ) ∧
      ∀ x ∈ tube.bases, x ∉ bad →
        (∀ key ∈ G.literalAllKeys (traceReachedEvents frame run.trace μ) [] (fun _ => -1),
          G.cutoffAt frame (traceInitialScale frame run.trace μ) key x) →
        (∀ key ∈ G.literalAllKeys events (traceLongWord frame run.trace μ) short,
          G.cutoffAt frame (traceInitialScale frame run.trace μ) key x) →
        FinalTraceBaseCertificate frame G run.trace training choices μ short events (sparse μ) crossingBound x := by
  classical
  letI decFin : (n : ℕ) → DecidableEq (Fin n) := fun _ a b => Classical.propDecidable (a = b)
  intro sparse crossingBound
  let labels := forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0)
  let clocks := fun row i j => run.trace.clock i j row
  let rat := B.births.keys B.births.ratioEntries run.trace.slots clocks run.trace.amplifier
  let spr := B.births.keys B.births.sparseEntries run.trace.slots clocks run.trace.amplifier
  let roots := G.initialRatioKeys run.trace.slots run.trace.clock run.trace.amplifier steps training labels choices
  have hY₀ := zero_lt_one.trans_le hY
  have hM₀ : 0 < M := by rw [hM]; unfold sourceStagePreMuBand; positivity
  have hSize : (rat.card + roots.card) * (U + 1) < M :=
    (B.joint_ratio_key_capacity G training labels choices capacity hArity hArityCap hSlots hInitial).2.trans_le hM.symm.le
  have hLong (row : Fin r) (L : SourceStageLongLabel)
      (hL : L ∈ sourceStageActualSuffixLabels run.trace.slots (fun j a => run.trace.clock j a row)
        run.trace.amplifier steps 0) : L.bounded (scaleCap 0) (shiftCap 0) :=
    hSuffix 0 (Nat.zero_le _) row L (by simpa only [Nat.sub_zero] using hL)
  obtain ⟨slopes, hslopes⟩ := G.initialRatioKeys_slopes run.trace.slots run.trace.clock run.trace.amplifier steps
    training labels choices frame.time frame.speed frame.reference_time_speed allowed (Y ^ pLoss) M U
    (forcingInitialOrdinaryCap Cordinary Y) hChoices (fun row L hL => (hLong row L hL).1.1)
  obtain ⟨μ, hμ, havoid, hOriginalAvoid⟩ :=
    sourceStage_common_ratio_multiplier rat roots B.births.ratio slopes M U hSize
  let long := traceLongWord frame run.trace μ
  let reached := traceReachedEvents frame run.trace μ
  let scale := traceInitialScale frame run.trace μ
  let isSparse : (Erdos269Proof.MainPrimeOrientedRoster.LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) → Prop := fun key => (choices (p.symm key.1.1) key.2.2.2).OmitsSparse
  let arc := G.traceArcUnion frame run events short μ
  let sparseAll := G.traceSparseUnion frame run events short μ isSparse
  let stages : Finset (Fin steps) := Finset.univ
  let guardCoefficient := fun _ : Fin steps =>
    sourceChamberSlabConstant frame.phaseRank * (1 + (r : ℝ) * latticeCoordinateConstantSum r)
  let takeGuard := frame.traceGuardStage run guards
  let per := mainRowPeriods (fun j => (p j : ℕ))
  have hOrdLabel (key : (Erdos269Proof.MainPrimeOrientedRoster.LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))) (hk : key ∈ G.literalCrossingKeys events long short) :
      (literalInitialOwn key, scale) ∈ labels :=
    hAdmit μ hμ key (G.literalCrossingKeys_subset_all events long short hk)
  have hReachLabel (key : (Erdos269Proof.MainPrimeOrientedRoster.LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))) (hk : key ∈ G.literalAllKeys reached [] (fun _ => -1)) :
      (literalInitialOwn key, scale) ∈ labels :=
    G.reached_root_literal_classification_label run.trace.slots (run.trace.forcingPrimeClock p)
      run.trace.amplifier steps M U μ hM₀ hμ (fun q => hLong (p.symm q)) key hk
  have hCap (selected : Finset B.births.entries) (key : B.births.entries × SourceStageLongLabel)
      (hk : key ∈ B.births.keys selected run.trace.slots clocks run.trace.amplifier) :
      key.2.bounded (B.births.born key.1).scaleCap (B.births.born key.1).shiftCap := by
    rcases key with ⟨j, L⟩
    have hL := (mem_sourceStageRealizedKeys selected B.births.depth steps run.trace.slots
      (fun j => clocks j.1.1) run.trace.amplifier j L).mp hk
    rw [(B.forecast_caps j).1, (B.forecast_caps j).2]
    exact hSuffix _ (B.depth_le j) j.1.1 L hL.2
  obtain ⟨hOuter, hFamily, hD⟩ := B.forecast_scope tube hTubeFamily hTubeOuter hDensity
  obtain ⟨hRBase, hRat, hSpr⟩ := B.births.forecast_inputs run.trace.slots clocks run.trace.amplifier tube
    (Real.rpow_pos_of_pos hY₀ _) hOuter hFamily hD
  have hArcLabels : (arc.card : ℝ) ≤ Y ^ ξ := by
    have hsub := Finset.union_subset_union (G.literalArcKeys_subset_all events long short)
      (G.literalArcKeys_subset_all reached [] (fun _ => -1))
    exact (show (arc.card : ℝ) ≤ (G.traceAllExclusionKeys frame run events short μ).card by
      exact_mod_cast Finset.card_le_card hsub).trans (hLabels μ hμ)
  have hSparseAllLabels : (sparseAll.card : ℝ) ≤ Y ^ ξ := by
    have hleft := (Finset.filter_subset isSparse _).trans (G.literalCrossingKeys_subset_all events long short)
    have hright := (Finset.filter_subset isSparse _).trans (G.literalCrossingKeys_subset_all reached [] (fun _ => -1))
    exact (show (sparseAll.card : ℝ) ≤ (G.traceAllExclusionKeys frame run events short μ).card by
      exact_mod_cast Finset.card_le_card (Finset.union_subset_union hleft hright)).trans (hLabels μ hμ)
  have hOld := frame.actual_bad_on_final_at tube stages takeGuard guardCoefficient arc (G.literalArc scale)
    per (fun j e => e j) (fun j => (B.births.born j).rank) (fun j => (B.births.born j).ambient)
    (fun j => (B.births.born j).outer) (fun j => (B.births.born j).scaleCap)
    (fun j => (B.births.born j).shiftCap) rat spr B.births.ratio M U μ
    (Cd := 1) (Clabels := 1) hY hξ hcT hcW (forcing_covolume_coefficient_pos _) hCo
    hT hP hΔ hmainSaving hμ havoid hRBase (hCap _) hRat (hCap _) hSpr
    (by simpa only [Nat.cast_mul, one_mul] using hSparseLabels)
    (fun _ _ => mul_nonneg (sourceChamberSlabConstant_pos _).le (by positivity [latticeCoordinateConstantSum_pos r]))
    (fun i _ => hGuard μ hμ i) (by simpa only [one_mul] using hArcLabels) (hArc μ hμ)
  have hSparseOcc (key : (Erdos269Proof.MainPrimeOrientedRoster.LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))) (hk : key ∈ sparseAll) :
      ((G.literalSparseRootOccupied frame tube.bases scale key).card : ℝ) ≤ tube.nominalPopulation / Y ^ pLoss := by
    rcases Finset.mem_union.mp hk with h₁ | h₂
    · exact G.literal_initial_sparse_occupied_bound frame allowed training labels (Y ^ pLoss) M U choices
        hChoices tube htube events long short scale hOrdLabel key h₁
    · exact G.literal_initial_sparse_occupied_bound frame allowed training labels (Y ^ pLoss) M U choices
        hChoices tube htube reached [] (fun _ => -1) scale
        (fun key hk => hReachLabel key (G.literalCrossingKeys_subset_all reached [] (fun _ => -1) hk)) key h₂
  obtain ⟨bad, hsub, hcount, hsurvive⟩ := G.add_literal_sparse_deletion_at frame tube stages steps
    (by simp [stages]) _ sparseAll scale hY₀ hCo hcT hcW hOld hSparseAllLabels hSparseOcc
  refine ⟨μ,hμ,bad,hsub,hcount,?_⟩
  intro x hx hbad hCutLeft hCutOrd
  obtain ⟨⟨hGuardZero,hBirthZero,hArcZero⟩, hSparseZero⟩ := hsurvive x hx hbad
  have hArcOrd key hk := hArcZero key (Finset.mem_union_left _ hk)
  have hArcLeft key hk := hArcZero key (Finset.mem_union_right _ hk)
  have hSparseOrd key hk := hSparseZero key (Finset.mem_union_left _ hk)
  have hSparseLeft key hk := hSparseZero key (Finset.mem_union_right _ hk)
  have htrain := hTraining hx
  have hfinal := hTubeOuter steps le_rfl hx
  have hAnc := frame.trace_ancestor_guards_of_surviving_bad run guards tube μ hx (hInitialGuard x)
    (fun i => hGuardZero i (Finset.mem_univ _))
  refine ⟨htrain,hfinal,hAnc,?_,hCutLeft,hArcLeft,hSparseLeft,?_,hCutOrd,hArcOrd,hSparseOrd,?_⟩
  · intro row u ulo uhi c k raw hr
    obtain ⟨pos, hp⟩ := List.mem_iff_get.mp hr
    obtain ⟨j, hj, hrow, _, hpath⟩ := B.lineage row pos (by rw [hp]; trivial)
    have hz := B.births.terminal_deferred_zero run.trace.slots clocks run.trace.amplifier x (μ := μ)
      ulo uhi (fun key hk l hlo hhi => hBirthZero key (by simpa only [Finset.mem_union] using hk) l hlo hhi)
      row _ ⟨j, hj⟩ hrow hpath
    simpa only [hp, RecursiveSourceChart.count] using hz
  · intro q offset hevent a ha hratio
    obtain ⟨L,hL,u,hlo,hhi,rfl⟩ := (mem_forcingReachedRootEvents run.trace.slots
      (run.trace.forcingPrimeClock p) run.trace.amplifier steps U μ q offset).mp hevent
    have hk : (⟨p.symm q, a, L⟩ : InitialRatioKey (r := r) (A := A) (Y := Y) (γ := γ)
        (ε := ε) (bands := bands)) ∈ roots :=
      (G.mem_initialRatioKeys run.trace.slots run.trace.clock run.trace.amplifier steps training labels choices _).mpr
        ⟨ha, by cases he : choices (p.symm q) a <;> simpa [he, InitialChoice.OmitsRatio, InitialChoice.isRatio] using hratio, hL⟩
    have hscale : L.scale μ = scale := by
      simpa only [Nat.zero_add] using
        (sourceStage_reached_suffix_scale run.trace.slots (fun j z => run.trace.clock j z (p.symm q))
          run.trace.amplifier steps 0 μ hL)
    have hLab : (L.own u μ, L.scale μ) ∈ labels := by
      have hmu := Finset.mem_Ico.mp hμ
      exact forcing_initial_classification_of_forecast (X := Unit) (outer := Set.univ) hM₀
        (x := ()) ⟨Set.mem_univ _, L, u, μ, hLong _ _ hL, hlo, hhi, hmu.1, hmu.2, rfl, rfl⟩
    have hμ₁ : (0 : ℤ) < μ := by exact_mod_cast hM₀.trans_le (Finset.mem_Ico.mp hμ).1
    have hμ₂ : (μ : ℤ) < 2 * (M : ℤ) := by exact_mod_cast (Finset.mem_Ico.mp hμ).2
    have hU : |u| ≤ (U : ℤ) := abs_le.mpr ⟨hlo, hhi.trans (by have := Int.natCast_nonneg U; omega)⟩
    have h := (hslopes _ hk x htrain hμ₁ hμ₂ hU hLab
      (by exact_mod_cast hOriginalAvoid _ hk u hU (by omega))).1
    simpa only [frame.root_own_eq_integral_coordinates, hscale] using h
  · intro key hk _
    have hh := G.literal_initial_crossing_bound frame allowed training labels (Y ^ pLoss) M U choices
      hChoices events long short x htrain scale hOrdinary hY hOrdLabel hSparseOrd key hk
    rwa [G.abs_literalCrossingAt frame scale key x] at hh

end
end Erdos269Proof.MainPrimeOrientedRoster

end

/- Inlined local module ForcingLiteralArcBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Uniform terminal loss and cutoff estimates for the actual marked labels. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

theorem exists_forcing_uniform_rotation {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) {c κ : ℝ} (hc : 0 < c)
    (hsep : PrimeLogSeparation p c κ) :
    ∃ d : ℝ, 0 < d ∧ ∀ i j : ι, i ≠ j →
      RotationFiniteType (Real.log (p i) / Real.log (p j)) (max 1 ⌈κ⌉₊) d := by
  let f (ij : ι × ι) := if h : ij.1 ≠ ij.2 then
    Classical.choose (rotationFiniteType_of_primeLogSeparation hp hc hsep h) else 1
  have hpos (ij : ι × ι) : 0 < f ij := by
    dsimp [f]
    split
    · rename_i h
      exact (Classical.choose_spec (rotationFiniteType_of_primeLogSeparation hp hc hsep h)).1
    · norm_num
  let values := ({1} : Finset ℝ) ∪ (Finset.univ : Finset (ι × ι)).image f
  have hn : values.Nonempty := ⟨1, by simp [values]⟩
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image values id hn
  have hdp : 0 < d := by
    rcases Finset.mem_union.mp hd with h | h
    · have he : d = 1 := Finset.mem_singleton.mp h
      rw [he]
      norm_num
    · obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp h
      exact hpos ij
  refine ⟨d,hdp,fun i j hij => ⟨hdp,?_⟩⟩
  intro m hm n
  have hf := hmin (f (i,j))
    (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ _)))
  have hh := (Classical.choose_spec (rotationFiniteType_of_primeLogSeparation hp hc hsep hij)).2 m hm n
  exact hf.trans (by simpa [f, hij] using hh)

theorem main_terminal_other_axes_card {r : ℕ} (i : Fin r) (j : MainComplement (Fin r) i) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    letI : DecidableEq (MainComplement (Fin r) i) := fun a b => Classical.propDecidable (a = b)
    Fintype.card {k : MainComplement (Fin r) i // k ≠ j} = r - 2 := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (MainComplement (Fin r) i) := fun a b => Classical.propDecidable (a = b)
  have hi : Fintype.card (MainComplement (Fin r) i) + 1 = r := by
    simpa only [Fintype.card_option, Fintype.card_fin] using
      Fintype.card_congr (Equiv.optionSubtypeNe i)
  have hj : Fintype.card {k : MainComplement (Fin r) i // k ≠ j} + 1 =
      Fintype.card (MainComplement (Fin r) i) := by
    simpa only [Fintype.card_option] using Fintype.card_congr (Equiv.optionSubtypeNe j)
  omega

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)


theorem literalArc_bad_bound
    {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (m : ℤ) (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (hk : key ∈ G.literalArcKeys events long short)
    (hP : ∀ t ∈ P, t.Prime)
    (hπ : ∀ k, (mainRowPeriods (fun j => (p j : ℕ)) k)⁻¹ ≤ Q)
    {κ : ℕ} {cf Atime Aphase boost σ : ℝ}
    (hrotation : ∀ i j : Fin r, i ≠ j →
      RotationFiniteType (mainRowPeriods (fun k => (p k : ℕ)) i /
        mainRowPeriods (fun k => (p k : ℕ)) j) κ cf)
    (hY : 1 ≤ Y) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hγ : 0 ≤ γ) (hm : 0 ≤ m) (hmCap : (m : ℝ) ≤ Y ^ boost)
    (hAt : 0 ≤ Atime) (hAp : 0 ≤ Aphase)
    (hT : tube.T ≤ Atime * Y) (hPhase : tube.P ≤ Aphase * Y)
    (hthin : 2 * tube.P *
      (1 + mainPrimeSpeedBound (fun k => (p k : ℕ)) c / c) < 1)
    (hsmall : 4 * Q * Y ^ (-(b - boost)) ≤ 1)
    (hwidth : σ + (boost + γ) * ((r - 2 : ℕ) : ℝ) ≤ b - boost)
    (hrot : σ + (boost + γ) * ((r - 2 : ℕ) : ℝ) ≤ 1 / (κ : ℝ)) :
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let boxSize := 2 * (mainPrimeSpeedBound (fun k => (p k : ℕ)) c * Atime + Aphase) + 2
    ((frame.mainBadOn tube period (fun i e => e i) (G.literalArc m key)).card : ℝ) ≤
      forcingMainArcCoefficient κ cf boxSize (4 * Q) ((A + 1) ^ (r - 2)) * Y ^ (1 - σ) := by
  let period := mainRowPeriods (fun k => (p k : ℕ))
  let i := p.symm key.1.1
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (MainComplement (Fin r) i) := fun a b => Classical.propDecidable (a = b)
  let s := key.2.2.2.2.1
  let j := G.literalArcFree i s
  let ret := G.returns i s
  let loss := (boost + γ) * ((r - 2 : ℕ) : ℝ)
  have hterm : mainRowTerminal s.band := ((G.mem_literalArcKeys events long short key).mp hk).2.2.2.2
  have ⟨_, hbottom, hw, _, hs⟩ := G.literalArcFree_spec i s hterm
  have hperiod (k : Fin r) : 0 < period k :=
    Real.log_pos (by exact_mod_cast (hP (p k) (p k).property).one_lt)
  have hsrc : mainLogRow (fun k : MainComplement (Fin r) i => period k) ret.source =
      period j * (ret.source j : ℝ) := by
    change (∑ k : MainComplement (Fin r) i, (ret.source k : ℝ) * period k) = _
    rw [Finset.sum_eq_single j]
    · ring
    · intro k _ hk
      simp [ret, hs k hk]
    · simp
  have hgap : |period i * (ret.clock i : ℝ) - period j * (ret.source j : ℝ)| ≤
      4 * Y ^ (-b) := by
    rw [← hsrc, ← hw]
    exact (G.returns_valid i s).1.residual
  have hδ : |(m : ℝ) * (period i * (ret.clock i : ℝ) - period j * (ret.source j : ℝ)) /
      period j| ≤ 4 * Q * Y ^ (-(b - boost)) := by
    simpa only [one_mul] using forcing_main_terminal_scaled_width
      (zero_lt_one.trans_le hY) (hperiod j) (by exact_mod_cast hm) (by norm_num : (0 : ℝ) ≤ 4)
      (zero_le_one : (0 : ℝ) ≤ 1) (by simpa only [one_mul] using hmCap) hgap (hπ j)
  have hoff : ((mainRowTerminalOffsets s.box j m).card : ℝ) ≤ (A + 1) ^ (r - 2) * Y ^ loss := by
    have hh := forcing_main_funded_terminal_offsets s j hbottom m hY hγ hA
      (zero_le_one : (0 : ℝ) ≤ 1) hm (by simpa only [one_mul] using hmCap)
    let d := Fintype.card {k : MainComplement (Fin r) i // k ≠ j}
    have hsize : d = r - 2 := main_terminal_other_axes_card i j
    have heq : (1 * (A + 1)) ^ d * Y ^ ((boost + γ) * (d : ℝ)) =
        (A + 1) ^ (r - 2) * Y ^ loss := by rw [hsize,one_mul]
    exact hh.trans_eq heq
  have hrot' := hrotation i (j : Fin r) (Ne.symm j.property)
  have hh := frame.original_terminal_arc_bound tube i key.1.2 key.2.1.2 (key.2.2.1 : ℤ)
    (key.2.2.2.2.2 - G.literalReflection i) (fun k : MainComplement (Fin r) i => period k)
    (period i) (fun e : Fin r → ℤ => e i) ret s.box j m hY hc hκ hrot'
    hAt hAp (by positivity : 0 ≤ 4 * Q) (by positivity : 0 ≤ (A + 1) ^ (r - 2)) hT hPhase hthin
    (hδ.trans hsmall) hδ hoff hwidth hrot
  have hset := frame.mainBadOn_with_instances tube period (fun i (e : Fin r → ℤ) => e i)
    (G.literalArc m key) inferInstance (Classical.decEq _)
  dsimp only
  rw [hset]
  dsimp only [literalArc]
  exact hh

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingLiteralLosses. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! Uniform size and terminal-arc loss for the realized long clock and short preband. -/

namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section


theorem eventually_actual_main_clock_label_bound
    {r maxLong bands : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {D CU ξ : ℝ} (hCU : 0 ≤ CU) (hξ : 0 < ξ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {A Q γ ε c₀ a₀ ν b : ℝ}
        (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
        (q : P) {Buf δ sep κ : ℝ} (setup : ForcingClockPreband P q Y Buf δ D sep κ)
        (left middle right : ℝ) (long : List (P → ℤ)),
        long.length ≤ maxLong → (setup.U : ℝ) ≤ CU * (Real.log Y) ^ ((P.card : ℝ) * (D + 1)) →
        let H := ⌈(Buf * Real.log Y + 2) / δ⌉₊
        let events := forcingCommonLiteralEvents P H left middle right
        ((G.literalAllKeys events long setup.short).card : ℝ) ≤ Y ^ ξ := by
  let K := 3 * forcingCommonArcRosterConstant r bands maxLong * CU ^ 2
  have hK : 0 ≤ K := by dsimp [K, forcingCommonArcRosterConstant]; positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    sourceChamber_polylog_roster_absorbed (p := 2 * (P.card : ℝ) * (D + 1)) hK hξ] with Y hY hsmall
  intro W A Q γ ε c₀ a₀ ν b G q Buf δ sep κ setup left middle right long hlong hU
  intro H events
  have hHU : H ≤ setup.U := (Nat.le_add_right _ _).trans (setup.height q)
  have h1 : (1 : ℝ) ≤ (setup.U : ℝ) := by
    exact_mod_cast (Nat.one_le_of_lt setup.H_pos).trans hHU
  have hH : (H : ℝ) ≤ setup.U := by exact_mod_cast hHU
  let e := (P.card : ℝ) * (D + 1)
  have hHcap : 2 * (H : ℝ) + 1 ≤ (3 * CU) * (Real.log Y) ^ e := by
    change (setup.U : ℝ) ≤ CU * (Real.log Y) ^ e at hU
    linarith only [h1, hH, hU]
  have hcount := G.literalAllKeys_polylog H maxLong setup.U left middle right long setup.short hlong
    (fun t => (Nat.le_add_left _ _).trans (setup.height t)) hY hHcap hU
  have hpower : e + (P.card : ℝ) * (D + 1) = 2 * (P.card : ℝ) * (D + 1) := by
    dsimp only [e]
    ring
  have hconstant : forcingCommonArcRosterConstant r bands maxLong * (3 * CU) * CU = K := by
    dsimp only [K]
    ring
  exact hcount.trans (by simpa only [hpower, hconstant] using hsmall)

namespace PrimeForcingBudget

variable {r heightDegree : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
variable (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)


theorem eventually_actual_literal_arc_bound {P : Finset ℕ} (p : Fin r ≃ P) (ref : Fin r)
    (hP : ∀ t ∈ P, t.Prime) (hr : 2 ≤ r) {κ : ℕ} (hκ : 0 < κ)
    {c cf ATime APhase A Q boost γ : ℝ} (hc : 0 < c) (hcf : 0 < cf)
    (hAtime : 0 ≤ ATime) (hAphase : 0 ≤ APhase) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hBoost : 0 ≤ boost) (hγ : 0 ≤ γ) (hp : budget.p ≤ budget.a / 8)
    (hshift : boost + γ ≤ budget.a / (8 * ((r : ℝ) + 1)))
    (hrot : ((r : ℝ) + 1) * aCap ≤ 1 / (κ : ℝ))
    (hπ : ∀ k, (mainRowPeriods (fun j => (p j : ℕ)) k)⁻¹ ≤ Q)
    (hrotation : ∀ i j : Fin r, i ≠ j →
      RotationFiniteType (mainRowPeriods (fun k => (p k : ℕ)) i /
        mainRowPeriods (fun k => (p k : ℕ)) j) κ cf) :
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let boxSize := 2 * (mainPrimeSpeedBound (fun k => (p k : ℕ)) c * ATime + APhase) + 2
    let Co := forcingMainArcCoefficient κ cf boxSize (4 * Q) ((A + 1) ^ (r - 2))
    0 ≤ Co ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ {X h μ g : ℝ}
        (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)
        (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed),
      let b := ((frame.phaseRank : ℝ) + 1) * budget.a
      let σ := ((frame.phaseRank : ℝ) + 1 / 2) * budget.a
      ∀ {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {ε c₀ a₀ ν : ℝ} {bands : ℕ}
        (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
        (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
        (m : ℤ) {θ ω : ℝ}, 0 ≤ θ → 0 ≤ ω → θ + ω ≤ budget.a / (16 * ((r : ℝ) + 1)) →
      0 ≤ m → (m : ℝ) ≤ Y ^ boost → tube.T ≤ ATime * Y → tube.P ≤ APhase * Y ^ (-budget.a + ω) →
      budget.p + θ + (budget.a + ω) * (frame.phaseRank : ℝ) + budget.β ≤ σ ∧
        ∀ key ∈ G.literalArcKeys events long short,
          ((frame.mainBadOn tube period (fun i e => e i) (G.literalArc m key)).card : ℝ) ≤ Co * Y ^ (1 - σ) := by
  let Speed := mainPrimeSpeedBound (fun k => (p k : ℕ)) c
  have hSpeed : 0 ≤ Speed := by unfold Speed mainPrimeSpeedBound; positivity
  have hfac : 0 ≤ 1 + Speed / c := by positivity
  have hR : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hsmallA : budget.a / (8 * ((r : ℝ) + 1)) ≤ budget.a / 8 :=
    div_le_div_of_nonneg_left budget.a_pos.le (by norm_num) (by linarith)
  have hboostA : boost ≤ budget.a / 8 := by linarith only [hγ, hshift, hsmallA]
  refine ⟨?_, ?_⟩
  · dsimp [forcingMainArcCoefficient]
    positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_const_mul_rpow_lt (2 * APhase * (1 + Speed / c))
      (show -(budget.a / 2) < 0 by linarith [budget.a_pos]),
    eventually_const_mul_rpow_lt (4 * Q) (show -(budget.a / 2) < 0 by linarith [budget.a_pos])]
    with Y hY hthin hsmall
  intro X h μ g frame tube b σ W ε c₀ a₀ ν bands G events long short m θ ω hθ hω hsuffix hm hmCap hT hPcap
  have hωA : ω ≤ budget.a / 16 := by
    have hsmall : budget.a / (16 * ((r : ℝ) + 1)) ≤ budget.a / 16 :=
      div_le_div_of_nonneg_left budget.a_pos.le (by norm_num) (by linarith)
    linarith only [hθ, hsuffix, hsmall]
  have hPdecay : tube.P ≤ APhase * Y ^ (-(budget.a / 2)) :=
    hPcap.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
      (by linarith [budget.a_pos])) hAphase)
  have hPlinear : tube.P ≤ APhase * Y :=
    hPdecay.trans (mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY
        (show -(budget.a / 2) ≤ 1 by linarith [budget.a_pos])) hAphase)
  have hthin' : 2 * tube.P * (1 + Speed / c) < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPdecay (by norm_num)) hfac)
    rw [show 2 * (APhase * Y ^ (-(budget.a / 2))) * (1 + Speed / c) =
      (2 * APhase * (1 + Speed / c)) * Y ^ (-(budget.a / 2)) by ring]
    simpa only [Real.rpow_zero] using hthin
  have hb : budget.a ≤ b := by
    dsimp only [b]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) frame.phaseRank) budget.a_pos.le]
  have hsmall' : 4 * Q * Y ^ (-(b - boost)) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
      (show -(b - boost) ≤ -(budget.a / 2) by linarith only [hb, hboostA, budget.a_pos])) (by positivity)).trans
        (by simpa only [Real.rpow_zero] using hsmall.le)
  have hrCast : (((r - 2 : ℕ) : ℝ)) = (r : ℝ) - 2 := by rw [Nat.cast_sub hr, Nat.cast_ofNat]
  obtain ⟨hN, hWidth, hDisc⟩ := budget.main_terminal_arc_margins
    ((by decide : 1 ≤ (2 : ℕ)).trans hr) frame.phase_rank_le κ
    hθ hω hBoost hsuffix hshift hγ hp hrot
  refine ⟨hN.le, ?_⟩
  intro key hkey
  apply G.literalArc_bad_bound frame tube events long short m key hkey hP hπ
    hrotation hY hc hκ hA hQ hγ hm hmCap hAtime hAphase hT hPlinear hthin' hsmall'
  · simpa only [hrCast, mul_comm (boost + γ)] using hWidth.le
  · simpa only [hrCast, mul_comm (boost + γ)] using hDisc.le

end PrimeForcingBudget

end

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingPlannedGuardLoss. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The radius ledger and planned guard certificates bound all actual guard losses. -/
namespace Erdos269Proof

open Filter
open scoped Classical

namespace PrimeForcingBudget


theorem eventually_planned_trace_guard_losses
    {r d heightDegree : ℕ} {C Cp L aCap H τ ℓ κ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {F : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ budget.a (fun _ => 0) (fun pre => 2 * F pre + 3))
    {v : Fin r → ℝ} {ref : Fin r} {h c : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hp : budget.p ≤ R.densityLimit) :
    ∀ᶠ n : ℕ in atTop,
      let Y := spectralDyadic n ^ τ
      ∀ (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
        budget.μ (h * heightDegree + budget.μ) c)
        (hY : 1 ≤ Y) {P : Type*} {root : P → Submodule ℤ ((frame.lattice × ℤ) × ℤ)}
        {period : Fin r → ℝ} {M U : ℕ}
        (run : R.FullPlannedLabeling hY budget.p period M U
          (integerColumnSpace frame.columns) frame.time frame.speed frame.reference_time_speed
          (root := root))
        (guards : ∀ i : Fin (r + 1), SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
          (R.labelingPrecision i) (R.labelingCaps Y hY (i.val + 1))
          (R.labelingStep Y hY i) (run.link i))
        (hPrefix : ∀ i ≤ r + 1, R.AnnotatedPrefix budget.p i (run.path i))
        (hT₀ : (run.path 0).timeRadius = Y) (hP₀ : (run.path 0).phaseRadius = Y ^ (-budget.a))
        (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed),
      let ledger := SourceStageRadiusLedger.of_annotated_run R run hT₀ hP₀
      tube.center = (3 * tube.T) • frame.speed →
      tube.T = ledger.time R.stages.length / 4 → tube.P = ledger.phase R.stages.length →
      tube.ε = latticeCoordinateConstantSum r / Y ^ (2 * budget.a) →
      Y ^ (1 - 4 * budget.a) ≤ tube.T → Y ^ (-C * budget.a) ≤ tube.P →
      (r : ℝ) * latticeCoordinateConstantSum r ≤ Y ^ (2 * budget.a) →
      ∀ (μ : ℕ) (i : Fin (r + 1)),
        ((frame.guardBadOn tube (frame.traceGuardStage run
          (later := fun k => R.labelingCaps Y hY (k + 1)) (plan := R.labelingStep Y hY) guards i) μ).card : ℝ) ≤
          sourceChamberSlabConstant frame.phaseRank * (1 + (r : ℝ) * latticeCoordinateConstantSum r) *
            Y ^ (-budget.p) * tube.nominalPopulation := by
  let maxSlots := R.terminalCapacity.maxSlots
  let suffixCap := 2 ^ ((r + 1) * maxSlots)
  filter_upwards [(spectralDyadic_rpow_tendsto hτ).eventually
    (R.eventually_observation_guard_reserves suffixCap)] with n hReserve
  intro Y frame hY P root period M U run guards hPrefix hT₀ hP₀ tube ledger hc ht hw hε htm hpm hm μ i
  let j : Fin R.stages.length := ⟨i.val, by rw [R.stages_length]; exact i.isLt⟩
  let suffix := sourceStageActualSuffixLabels run.trace.slots (fun k z => run.trace.clock k z ref)
    run.trace.amplifier (r + 1 - (i.val + 1)) (i.val + 1)
  let stage := frame.traceGuardStage run
    (later := fun k => R.labelingCaps Y hY (k + 1)) (plan := R.labelingStep Y hY) guards i
  have hslots := run.trace.slots_card_at maxSlots (fun k =>
    (run.certify k).slots_bound.trans (R.labelingSlots_le hY (by rw [R.stages_length]; exact k.isLt)))
  have hSuffix : suffix.card ≤ suffixCap := by
    apply (sourceStage_actual_suffix_label_card _ _ _ _ _).trans
    exact Nat.pow_le_pow_right (by decide)
      ((sourceStage_actual_suffix_slots_le run.trace.slots maxSlots hslots _ _).trans
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hForms : (guards i).forms.card ≤ (R.labelingBudget i).guards :=
    (guards i).forms_bound.trans_eq (congrArg SourceForcingPrefixCapacity.guards
      (hPrefix i (Nat.le_of_lt i.isLt)).budget_eq)
  obtain ⟨hfour, hcount⟩ := hReserve j
  have hlabels := hcount (guards i).forms suffix μ hForms hSuffix
  have hchoice (f : SourceChamberForm frame.time.toLinearMap.ker) (hf : f ∈ stage.guards) (hn : f.own ≠ 0) :
      (f.timeAmplitude stage.timeRadius ≤ |f.own| / 32 ∨
        64 * |f.own| * stage.ownCap * Y ^ R.labelingPrecision i ≤ f.timeAmplitude stage.timeRadius) ∧
      (f.phaseAmplitude stage.phaseRadius ≤ |f.own| / 32 ∨
        64 * |f.own| * stage.ownCap * Y ^ R.labelingPrecision i ≤ f.phaseAmplitude stage.phaseRadius) := by
    have hf' : f ∈ (guards i).forms := hf
    have h := (guards i).chamber.choices f hf' hn
    simpa only [stage, PrimeSpectralMeshFrame.traceGuardStage, SourceStagePlannedGuardCertificate.actual,
      (guards i).time_eq, (guards i).phase_eq] using And.intro h.1 h.2.1
  exact budget.guard_loss_on_observed_radius_ledger frame ledger j tube stage suffix μ hτ hh hcap hp
    hc ht hw hε rfl rfl (by simpa only [stage, PrimeSpectralMeshFrame.traceGuardStage,
      SourceStagePlannedGuardCertificate.actual] using
      (show (1 : ℝ) ≤ (sourceStageLiveOwnCap M U (R.labelingCaps Y hY (i.val + 1))
        (R.labelingStep Y hY i) : ℝ) by exact_mod_cast (guards i).own_cap))
    rfl htm hpm hm hfour hchoice hlabels

end PrimeForcingBudget
end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingPlannedTraceDeletion. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]








/-! One eventual event pays the actual guard, deferred-source and original-filter losses. -/

namespace Erdos269Proof

open Filter
open scoped BigOperators Classical

noncomputable section


namespace SpectralPrimeFixedForcing

variable {r : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes)

private theorem observed_arc_rotation_exists : ∃ cf : ℝ, 0 < cf ∧
    ∀ i j : Fin r, i ≠ j → RotationFiniteType
      (mainRowPeriods (fun k => (S.labels k : ℕ)) i /
        mainRowPeriods (fun k => (S.labels k : ℕ)) j) S.κ cf := by
  obtain ⟨cf, hc, hrot⟩ := exists_forcing_uniform_rotation
    (fun i => S.prime (S.labels i) (S.labels i).property) S.log_pos S.logSep
  exact ⟨cf, hc, fun i j hij => by
    simpa only [mainRowPeriods, Nat.ceil_natCast,
      max_eq_right ((by decide : 1 ≤ (2 : ℕ)).trans S.kappa_ge)] using hrot i j hij⟩

def observedArcRotation : ℝ := Classical.choose S.observed_arc_rotation_exists

theorem observed_arc_rotation : 0 < S.observedArcRotation ∧
    ∀ i j : Fin r, i ≠ j → RotationFiniteType
      (mainRowPeriods (fun k => (S.labels k : ℕ)) i /
        mainRowPeriods (fun k => (S.labels k : ℕ)) j) S.κ S.observedArcRotation :=
  Classical.choose_spec S.observed_arc_rotation_exists

def observedArcCoefficient : ℝ := forcingMainArcCoefficient S.κ S.observedArcRotation
  (2 * (mainPrimeSpeedBound (fun k => (S.labels k : ℕ)) S.cSpeed * (1 / 4) + 1) + 2)
  (4 * S.Q) ((S.A + 1) ^ (r - 2))

end SpectralPrimeFixedForcing

namespace PrimeForcingBudget



theorem eventually_dyadic_planned_trace_deletion
    {r d : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes)
    {Cp aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L aCap pCap H τ ℓ)
    {F : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a (fun _ => 0) (fun pre => 2 * F pre + 3))
    (hp : budget.p ≤ R.densityLimit) (hrot : ((r : ℝ) + 1) * aCap ≤ 1 / (S.κ : ℝ))
    {h : ℝ} (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) :
    ∀ᶠ n : ℕ in atTop,
      let X := spectralDyadic n
      let Y := X ^ τ
      let g := h * (S.degree : ℝ) + budget.μ
      let cap := R.terminalCapacity
      let ratioKeyCap := cap.ratioKeyCap r R.bands (r + 1)
      let ordinary := S.observedOrdinaryCap R.bands S.A
      let period := mainRowPeriods (fun i => (S.labels i : ℕ))
      ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
          X h H τ ℓ budget.μ g S.cSpeed), frame.phaseRank = d →
      ∀ (startup : SpectralPrimeSourceStartup S R budget.p budget.β ratioKeyCap Y frame)
        {c₀ a₀ ν : ℝ}
        (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
          S.A S.Q Y R.ε R.ε c₀ a₀ ν (((d : ℝ) + 1) * budget.a) R.bands)
        {B : ℤ} (initial : startup.NormalizedInitial G (forcingInitialOrdinaryCap ordinary Y) B (F []))
        (run : R.FullPlannedLabeling startup.large budget.p period startup.M startup.setup.U
          (integerColumnSpace frame.columns) frame.time frame.speed frame.reference_time_speed initial.root)
        (hInitial : run.path 0 = initial.state)
        (hPrefix : ∀ i ≤ r + 1, R.AnnotatedPrefix budget.p i (run.path i))
        (guards : ∀ i : Fin (r + 1), SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
          (R.labelingPrecision i) (R.labelingCaps Y startup.large (i.val + 1))
          (R.labelingStep Y startup.large i) (run.link i))
        (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed),
      let ledger := SourceStageRadiusLedger.of_annotated_run R run
        (by rw [hInitial, initial.time_eq]) (by rw [hInitial, initial.phase_eq])
      let short := startup.setup.short
      let events := startup.observedLiteralEvents
      let sparse (μ : ℕ) := G.literalSparseCrossingKeys events
        (MainPrimeOrientedRoster.traceLongWord frame run.trace μ) short
        (fun key => (initial.choices (S.labels.symm key.1.1) key.2.2.2).OmitsSparse)
      tube.center = (3 * tube.T) • frame.speed →
      tube.T = ledger.time R.stages.length / 4 → tube.P = ledger.phase R.stages.length →
      tube.ε = latticeCoordinateConstantSum r / Y ^ (2 * budget.a) →
      Y ^ (1 - 4 * budget.a) ≤ tube.T → Y ^ (-S.C * budget.a) ≤ tube.P →
      (r : ℝ) * latticeCoordinateConstantSum r ≤ Y ^ (2 * budget.a) →
      ∃ μ ∈ Finset.Ico startup.M (2 * startup.M), ∃ bad : Finset frame.lattice, bad ⊆ tube.bases ∧
        (bad.card : ℝ) ≤ forcingCertifiedDeletionCoefficient r (r + 1) S.observedArcCoefficient (1/4) 1 *
          (tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume) * Y ^ (-budget.p + budget.ξ) ∧
        ∀ x ∈ tube.bases, x ∉ bad →
          (∀ key ∈ G.literalAllKeys (MainPrimeOrientedRoster.traceReachedEvents frame run.trace μ) [] (fun _ => -1),
            G.cutoffAt frame (MainPrimeOrientedRoster.traceInitialScale frame run.trace μ) key x) →
          (∀ key ∈ G.literalAllKeys events (MainPrimeOrientedRoster.traceLongWord frame run.trace μ) short,
            G.cutoffAt frame (MainPrimeOrientedRoster.traceInitialScale frame run.trace μ) key x) →
          MainPrimeOrientedRoster.FinalTraceBaseCertificate frame G run.trace startup.bases initial.choices
            μ short events (sparse μ)
            (S.observedCrossingCoefficient R.bands S.A *
              Y ^ (r - Module.finrank ℝ (integerColumnSpace frame.columns))) x := by
  let slotCap := R.terminalCapacity.maxSlots
  let longCap := (r + 1) * slotCap
  let power := (S.P.card : ℝ) * (((S.κ : ℝ) + 2) + 1)
  let θ := R.radiusLossFrom 0
  have hκ : 0 < S.κ := (by decide : 0 < (2 : ℕ)).trans_le S.kappa_ge
  have hr : 2 ≤ r := by have := S.rank_ge; omega
  have hA : 0 ≤ S.A := by unfold SpectralPrimeFixedForcing.A; positivity
  have hε : 0 < R.ε := R.main.2.2.2.2.2.2.1
  have hsmallε : R.ε < budget.a / (16 * ((r : ℝ) + 1)) := R.main.2.2.2.2.2.2.2.2.1
  have hshift : R.ε / 2 + R.ε ≤ budget.a / (8 * ((r : ℝ) + 1)) := by
    have hR : (r : ℝ) + 1 ≠ 0 := by positivity
    have hdouble : 2 * (budget.a / (16 * ((r : ℝ) + 1))) = budget.a / (8 * ((r : ℝ) + 1)) := by
      field_simp [hR] <;> ring
    rw [← hdouble]
    linarith only [hsmallε, hε]
  have hθ : 0 ≤ θ := R.radiusLossFrom_nonneg 0
  have hθsum : θ + θ ≤ budget.a / (16 * ((r : ℝ) + 1)) := R.radiusLoss_total.2.1.le
  obtain ⟨hCo, hArc⟩ := budget.eventually_actual_literal_arc_bound S.labels S.ref S.prime hr hκ
    (ATime := 1/4) (APhase := 1) (boost := R.ε / 2) (γ := R.ε)
    S.speed_pos S.observed_arc_rotation.1 (by norm_num) zero_le_one
    hA S.Q_nonneg (by positivity) hε.le (hp.trans R.density_aperture) hshift hrot
    (fun j => (S.periodCaps j).1) S.observed_arc_rotation.2
  change 0 ≤ S.observedArcCoefficient at hCo
  have hCommon := eventually_actual_main_clock_label_bound (maxLong := longCap) (bands := R.bands)
    (p := S.labels) (ref := S.ref) (D := (S.κ : ℝ) + 2) (ξ := budget.ξ / 2) S.CU_pos.le (by positivity [budget.ξ_pos])
  have hReached := MainPrimeOrientedRoster.eventually_reached_root_keys_power (p := S.labels) (ref := S.ref)
    (maxSlots := slotCap) (steps := r + 1) (bands := R.bands) (power := power) (ξ := budget.ξ / 2)
    S.CU_pos.le (by positivity [budget.ξ_pos])
  have hSparse := SourceStageDeferredBirthRegistry.eventual_sparse_keys_power
    (entryCap := R.terminalCapacity.saved r R.bands (r + 1)) (maxSlots := slotCap) (steps := r + 1)
    (power := power) S.CU_pos.le budget.ξ_pos
  have hUnion := eventually_const_mul_rpow_lt 2 (show budget.ξ / 2 < budget.ξ by linarith [budget.ξ_pos])
  have hGuard := budget.eventually_planned_trace_guard_losses R
    (v := spectralReciprocals (fun i => (S.labels i : ℕ))) (ref := S.ref) (c := S.cSpeed) hτ hh hcap hp
  have hMesh := budget.eventually_dyadic_mesh (v := spectralReciprocals (fun i => (S.labels i : ℕ)))
    (ref := S.ref) (c := S.cSpeed) hτ hh hcap S.rank_le_L
  have hYlarge := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hYlarge.eventually hArc, hYlarge.eventually hCommon, hYlarge.eventually hReached,
    hYlarge.eventually hSparse, hYlarge.eventually hUnion, hGuard, hMesh]
    with n hArc hCommon hReached hSparse hUnion hGuard hMesh
  intro X Y g capacity ratioKeyCap ordinary period frame hRank startup c₀ a₀ ν G B initial run hInitial hPrefix guards
    tube ledger short events sparse hc ht hw hεtube htm hpm hm
  have hY := startup.large
  have hY₀ := zero_lt_one.trans_le hY
  by_cases hNonempty : tube.bases.Nonempty
  swap
  · have hz : tube.bases = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNonempty
    have hM := startup.M_pos
    refine ⟨startup.M, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ∅, Finset.empty_subset _, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      have hCoefficient : 0 ≤ forcingCertifiedDeletionCoefficient r (r + 1) S.observedArcCoefficient (1 / 4) 1 := by
        have hit := forcing_certified_deletion_coefficient_le (guardStages := r + 1) frame.phase_rank_le
          hCo (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one (∅ : Finset Unit) (by simp)
        simp only [Finset.sum_empty, zero_add, one_mul, one_pow, mul_one] at hit
        have hdiv : 0 ≤ S.observedArcCoefficient * forcingCovolumeCoefficient frame.phaseRank / (1 / 4) :=
          div_nonneg (mul_nonneg hCo (forcing_covolume_coefficient_pos _).le) (by norm_num)
        linarith only [hit, hdiv]
      exact mul_nonneg (mul_nonneg
        hCoefficient
        (div_pos (mul_pos tube.Tpos (pow_pos tube.Ppos _)) frame.forcing_covolume_pos).le)
        (Real.rpow_nonneg hY₀.le _)
    · simp [hz]
  obtain ⟨x, hx⟩ := hNonempty
  have hFamily (i : ℕ) (hi : i ≤ r + 1) : tube ∈ (run.path i).family := by
    rw [(hPrefix i hi).family_eq]
    exact ledger.observed_in_suffix_family hY₀ (by rwa [R.stages_length]) tube hc ht hw hεtube
  have hOuter (i : ℕ) (hi : i ≤ r + 1) : (tube.bases : Set frame.lattice) ⊆ (run.path i).state.outer := by
    rw [(run.path i).outer_eq]
    exact ledger.observed_bases_in_center_tube hY₀ (by rwa [R.stages_length]) tube hc ht hw
  have hstartup : tube ∈ startup.family := by
    have h := hFamily 0 (Nat.zero_le _)
    rwa [hInitial, initial.family_eq] at h
  have hGuard₀ (x : frame.lattice) (m : ℤ) : (run.path 0).state.guard x m := by rw [hInitial, initial.guard_true]; trivial
  have hInitialLen (i : Fin r) : ((run.path 0).state.roster i).length ≤
      (G.initialSourceRoster startup.domain initial.choices i).length := by
    rw [hInitial, initial.roster_length]
    rfl
  have hArity : 1 ≤ capacity.maxArity := sourceForcingCapacity_maxArity_pos r R.bands _ _ R.stages
  have hSlotCap (i : Fin (r + 1)) : (R.labelingStep Y hY i).slots ≤ slotCap :=
    R.labelingSlots_le hY (by rw [R.stages_length]; exact i.isLt)
  have hSlots' (i : Fin (r + 1)) : (run.trace.link i).slots.card ≤ slotCap :=
    (run.certify i).slots_bound.trans (hSlotCap i)
  have hSlots := run.trace.slots_card_at slotCap hSlots'
  have hSuffix : ∀ i ≤ r + 1, ∀ row L,
      L ∈ sourceStageActualSuffixLabels run.trace.slots (fun j z => run.trace.clock j z row)
        run.trace.amplifier (r + 1 - i) i → L.bounded (startup.caps i).1 (startup.caps i).2 := by
    intro i hi row L hL
    exact run.trace.suffix_labels_within_plan startup.plan startup.plan_length
      (fun j => (run.certify j).slots_bound) row _ _ L hL
  obtain ⟨births⟩ := run.exists_deferred_registry hArity (by rw [hInitial]; exact initial.no_deferred)
  have hRoot : (∑ i, ((run.trace.level 0).roster i).length) ≤ sourceForcingRootCap r R.bands := by
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hInitialLen i)).trans ?_
    simpa only [MainPrimeOrientedRoster.InitialRootProfileIndex, Fintype.card_sigma, Fintype.card_fin] using initial.root_count
  have hBirthCard : births.births.entries.card ≤ capacity.saved r R.bands (r + 1) := by
    have he := births.births.entries_card_of_roster capacity.maxArity hArity
      (fun _ hi row => run.trace.roster_length_le hi row)
    exact he.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hRoot))
  have hSparseLabels := hSparse births.births.entries births.births.sparseEntries run.trace.slots
    (fun row i z => run.trace.clock i z row) run.trace.amplifier startup.setup.U hBirthCard hSlots startup.short_polylog
  have hGuard' := hGuard frame hY run guards hPrefix
    (by rw [hInitial, initial.time_eq]) (by rw [hInitial, initial.phase_eq])
    tube hc ht hw hεtube htm hpm hm
  obtain ⟨_, _, _, _, hT, hTupper, hwlower, hwupper⟩ := ledger.final_bounds hY
  have hTlow : (1 / 4) * Y ^ (1 - θ) ≤ tube.T := by rw [ht]; linarith only [hT]
  have hPlo : 1 * Y ^ (-budget.a - θ) ≤ tube.P := by rw [one_mul, hw]; exact hwlower
  have hTup : tube.T ≤ (1 / 4) * Y := by rw [ht]; linarith only [hTupper]
  have hPup : tube.P ≤ 1 * Y ^ (-budget.a + θ) := by
    rw [one_mul, hw]
    exact hwupper.trans (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hθ]))
  let σ := ((d : ℝ) + 1 / 2) * budget.a
  have hShape (m : ℤ) (hm₀ : 0 ≤ m) (hmCap : (m : ℝ) ≤ Y ^ (R.ε / 2))
      (ev : Finset (S.P × ℤ)) (long : List (S.P → ℤ)) (sh : S.P → ℤ) :
      budget.p + θ + (budget.a + θ) * (d : ℝ) + budget.β ≤ σ ∧
      ∀ key ∈ G.literalArcKeys ev long sh,
        ((frame.mainBadOn tube period (fun i e => e i) (G.literalArc m key)).card : ℝ) ≤
          S.observedArcCoefficient * Y ^ (1 - σ) := by
    have hArc' := @hArc X h budget.μ g frame tube
    dsimp only at hArc'
    rw [hRank] at hArc'
    exact hArc' G ev long sh m hθ hθ hθsum hm₀ hmCap hTup hPup
  have hSave := (hShape 0 (by norm_num)
    (by simpa only [Int.cast_zero] using Real.rpow_nonneg hY₀.le (R.ε / 2)) events [] short).1
  have hArc' (μ : ℕ) (hμ : μ ∈ Finset.Ico startup.M (2 * startup.M)) :
      ∀ key ∈ G.traceArcUnion frame run events short μ,
        ((frame.mainBadOn tube period (fun i e => e i)
          (G.literalArc (MainPrimeOrientedRoster.traceInitialScale frame run.trace μ) key)).card : ℝ) ≤
            S.observedArcCoefficient * Y ^ (1 - σ) := by
    let m := MainPrimeOrientedRoster.traceInitialScale frame run.trace μ
    have hTag : (0, m) ∈ startup.labels := startup.initialScale_mem_labels run.trace hμ x (hOuter _ le_rfl hx)
    have hBound := startup.label_bounds budget.p_pos.le hp hTag
    have hcommon := (hShape m hBound.2.1.le hBound.2.2 events
      (MainPrimeOrientedRoster.traceLongWord frame run.trace μ) short).2
    have hreach := (hShape m hBound.2.1.le hBound.2.2
      (MainPrimeOrientedRoster.traceReachedEvents frame run.trace μ) [] (fun _ => -1)).2
    exact fun key hk => (Finset.mem_union.mp hk).elim (hcommon key) (hreach key)
  have hLabels (μ : ℕ) : ((G.traceAllExclusionKeys frame run events short μ).card : ℝ) ≤ Y ^ budget.ξ := by
    let long := MainPrimeOrientedRoster.traceLongWord frame run.trace μ
    have hLong : long.length ≤ longCap := by
      dsimp only [long, MainPrimeOrientedRoster.traceLongWord]
      rw [sourceStageScaledClocks_length]
      exact run.trace.sum_slot_card_le slotCap hSlots'
    let common := G.literalAllKeys events long short
    let reached := G.literalAllKeys (MainPrimeOrientedRoster.traceReachedEvents frame run.trace μ) [] (fun _ => -1)
    have hLeft : (common.card : ℝ) ≤ Y ^ (budget.ξ / 2) :=
      hCommon G (S.labels S.ref) startup.setup startup.setup.cuts.left
        (2 * (Real.log Y) ^ (-((S.κ : ℝ) + 2))) startup.setup.cuts.right long hLong startup.short_polylog
    have hRight : (reached.card : ℝ) ≤ Y ^ (budget.ξ / 2) :=
      hReached G run.trace.slots (run.trace.forcingPrimeClock S.labels) run.trace.amplifier
        startup.setup.U μ hSlots startup.short_polylog
    have hCard : ((G.traceAllExclusionKeys frame run events short μ).card : ℝ) ≤
        (common.card : ℝ) + reached.card := by
      unfold MainPrimeOrientedRoster.traceAllExclusionKeys
      exact_mod_cast Finset.card_union_le common reached
    exact hCard.trans ((by linarith only [hLeft,hRight] : (common.card : ℝ) + reached.card ≤
      2 * Y ^ (budget.ξ / 2)).trans hUnion.le)
  exact G.choose_annotated_trace_survivors frame run births
    (later := fun k => R.labelingCaps Y hY (k + 1)) (plan := R.labelingStep Y hY)
    guards tube startup.bases initial.choices
    startup.family hstartup (a := budget.a) (θ := θ) (ω := θ) (β := budget.β)
    (pLoss := budget.p) (ξ := budget.ξ) (σ := σ) (cT := 1/4) (cW := 1)
    (Co := S.observedArcCoefficient) (Cordinary := ordinary)
    initial.certified hY budget.ξ_pos.le (by norm_num) zero_lt_one hCo
    (S.observedOrdinaryCap_nonneg R.bands hA) hTlow hPlo (hMesh frame).covolume_le (by simpa only [hRank] using hSave)
    capacity hArity le_rfl hSlotCap hInitialLen rfl hFamily hOuter
    (fun i hi => (hPrefix i hi).density_eq.ge) (startup.tube_bases_subset hstartup) hGuard₀ hSuffix
    (by
      rw [← Nat.cast_mul]
      unfold SourceStageDeferredBirthRegistry.keys SourceStageDeferredBirthRegistry.depth
      exact hSparseLabels) events short
    (fun μ hμ key hk => G.literalClassificationLabel run.trace startup.setup le_rfl startup.M_pos
      (startup.caps_pos _).1 (startup.caps_pos _).2 startup.setup.cuts.left
      (2 * (Real.log Y) ^ (-((S.κ : ℝ) + 2))) startup.setup.cuts.right x (hOuter _ le_rfl hx) hμ key hk)
    (fun μ _ => hLabels μ) (fun μ _ => hGuard' μ) hArc'

end PrimeForcingBudget
end
end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingTerminalCorners. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The chosen multiplier, actual terminal profile, and all surviving corners share one final tube. -/

namespace Erdos269Proof

open Filter
open scoped Classical

universe u

namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
variable (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)

abbrev ActualSurvives {I J K Clock : Type*}
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (stages : Finset I) (stage : I → ForcingActualGuardStage frame.time.toLinearMap.ker)
    (labels : ℕ → Finset K) (arc : ℕ → K → ForcingOriginalArc r Clock)
    (period : Fin r → ℝ) (own : Fin r → Clock → ℤ)
    (rank : J → ℕ) (chart : (j : J) → SourceStageRawChart (integerColumnSpace frame.columns) (rank j))
    (keys : Finset (J × SourceStageLongLabel)) (U multiplier : ℕ) (x : frame.lattice) : Prop :=
  (∀ i ∈ stages, x ∉ frame.guardBadOn tube (stage i) multiplier) ∧
    (∀ key ∈ keys, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
      (chart key.1).count (x : integerColumnSpace frame.columns)
        (key.2.own u multiplier) (key.2.scale multiplier) = 0) ∧
    (∀ j ∈ labels multiplier, frame.mainArcAt period own (arc multiplier j) x = 0)

theorem guard_clear_of_not_badOn
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (stage : ForcingActualGuardStage frame.time.toLinearMap.ker) (multiplier : ℕ) {x : frame.lattice}
    (hx : x ∈ tube.bases) (hs : x ∉ frame.guardBadOn tube stage multiplier)
    (q : ℤ) (hq : q ∈ stage.multipliers multiplier)
    (f : SourceChamberForm frame.time.toLinearMap.ker) (hf : f ∈ stage.guards) :
    f.clear stage.timeRadius stage.phaseRadius stage.ownCap stage.amplifier (frame.time x)
      (sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed x) (q : ℝ) := by
  by_contra h
  exact hs (mem_sourceChamberBadAtMultipliers.mpr ⟨hx, q, hq, f, hf, h⟩)

end PrimeSpectralMeshFrame


theorem PrimeForcingBudget.eventually_dyadic_actual_terminal_corners
    {r heightDegree : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    (entryCap gateCap maskCap steps maxSlots : ℕ)
    {v : Fin r → ℝ} {ref : Fin r} {h c θ ω cT cW cB CW Cshort shortPower rootCoeff deletionCoefficient : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hL : (r : ℝ) + 1 ≤ L)
    (hC : 10 < C) (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (haperture : θ + ω ≤ budget.a / 8)
    (hcT : 0 < cT) (hcW : 0 < cW) (hcB : 0 < cB) (hCW : 0 ≤ CW) (hShort : 0 ≤ Cshort)
    (hProfileSlack : ((r * maskCap : ℕ) : ℝ) * budget.p < budget.profileExponent) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
        budget.μ (h * heightDegree + budget.μ) c)
        (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
        (T w b q : ℝ) (M U : ℕ),
        let Y := spectralDyadic n ^ τ
        let T₀ := Y ^ (1 - 2 * budget.a)
        let ρ := Y ^ (-10 * budget.a)
        let m := Y ^ (1 - 3 * budget.a)
        ∀ {I J K Clock : Type*}
          (stages : Finset I) (stage : I → ForcingActualGuardStage frame.time.toLinearMap.ker)
          (labels : ℕ → Finset K) (arc : ℕ → K → ForcingOriginalArc r Clock)
          (period : Fin r → ℝ) (own : Fin r → Clock → ℤ)
          (rank : J → ℕ) (chart : (j : J) → SourceStageRawChart (integerColumnSpace frame.columns) (rank j))
          (keys : Finset (J × SourceStageLongLabel))
          (terminal : ∀ multiplier ∈ Finset.Ico M (2 * M), ForcingSavedTerminalData.{u} frame.terminalPoint)
          (curvature : ℕ → ℝ → frame.time.toLinearMap.ker → ℝ),
          frame.time tube.center = 3 * T / 4 →
          sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center = 0 →
          tube.T = T / 4 → tube.P = w →
          cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-budget.a - ω) ≤ w → w ≤ CW * Y ^ (-budget.a + ω) →
          cB * w * Y ^ (-budget.β) ≤ b →
          (U : ℝ) + 1 ≤ Cshort * (Real.log Y) ^ shortPower →
          (∀ (multiplier : ℕ) (hmultiplier : multiplier ∈ Finset.Ico M (2 * M)),
            (terminal multiplier hmultiplier).Bounded Y budget.p rootCoeff entryCap gateCap maskCap steps maxSlots U) →
          (∀ multiplier ∈ Finset.Ico M (2 * M),
            b ≤ w ∧ 0 < q ∧ ∃ center : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker, ∀ i,
              ‖center i‖ + b ≤ w ∧ ForcingBlockCurvature (curvature multiplier)
                (forcingFullBlock T T₀ i) (center i) b q) →
          (∃ multiplier ∈ Finset.Ico M (2 * M), ∃ bad : Finset frame.lattice,
            bad ⊆ tube.bases ∧ (bad.card : ℝ) ≤ deletionCoefficient *
              (tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume) * Y ^ (-budget.p + budget.ξ) ∧
            ∀ x ∈ tube.bases, x ∉ bad →
              frame.ActualSurvives tube stages stage labels arc period own rank chart keys U multiplier x) →
          ∃ (multiplier : ℕ) (hmultiplier : multiplier ∈ Finset.Ico M (2 * M)),
            ∃ bad : Finset frame.lattice, bad ⊆ tube.bases ∧ 0 < q ∧
              ∃ (i : Fin ⌊T / (2 * T₀)⌋₊) (center : frame.time.toLinearMap.ker) (x : Fin 4 → frame.lattice),
                ForcingSelectedCorners frame.time frame.speed frame.reference_time_speed bad
                  (terminal multiplier hmultiplier).profile (forcingFullBlock T T₀ i) center
                  (curvature multiplier) T T₀ (T / 2 + ((i.val : ℝ) + 1 / 2) * T₀) b ρ m q x ∧
                (∀ j, x j ∈ tube.bases ∧
                  frame.ActualSurvives tube stages stage labels arc period own rank chart keys U multiplier (x j)) := by
  have hCorners := budget.eventually_dyadic_corners (v := v) (ref := ref) (c := c)
    (Cprofile := 1) (Cbad := deletionCoefficient / 4) hτ hh hcap hL hC hθ hω haperture hcT hcW hcB hCW zero_lt_one
  have hProfile := eventually_forcing_terminal_profile_power r entryCap gateCap maskCap steps maxSlots
    (rootCoeff := rootCoeff) (shortPower := shortPower) hShort hProfileSlack
  filter_upwards [hCorners, (spectralDyadic_rpow_tendsto hτ).eventually hProfile] with n hselect hprofile
  intro frame tube T w b q M U
  dsimp only
  intro I J K Clock stages stage labels arc period own rank chart keys terminal curvature
    htime horigin htubeT htubeP hT hw hwupper hb hU hterminal hblocks hexclusions
  let Y := spectralDyadic n ^ τ
  let T₀ := Y ^ (1 - 2 * budget.a)
  let N := tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume
  have hY : 1 ≤ Y := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hτ.le
  have hr : 0 < r := (by decide : 0 < (3 : ℕ)).trans_le (frame.dimension_ge.trans frame.dimension_le)
  have hE : Module.finrank ℝ (integerColumnSpace frame.columns) ≤ r := frame.ambient_rank.le.trans frame.dimension_le
  letI : Module.Finite ℤ frame.lattice := ZLattice.module_finite ℝ frame.lattice
  obtain ⟨multiplier, hmultiplier, bad, hsub, hbound, hgood⟩ := hexclusions
  obtain ⟨hbupper, hq, centers, hsigned⟩ := hblocks multiplier hmultiplier
  let data := terminal multiplier hmultiplier
  let Profile : Fin ⌊T / (2 * T₀)⌋₊ → Type _ := fun _ => data.Profile
  let profileFinite (i : Fin ⌊T / (2 * T₀)⌋₊) : Fintype (Profile i) := data.profileFintype
  have hraw := data.card_profile_bound hY budget.p_pos.le hr hE frame.integral_rank_le (hterminal multiplier hmultiplier)
  have hprof : ∀ i, (@Fintype.card (Profile i) (profileFinite i) : ℝ) ≤ 1 * Y ^ budget.profileExponent := by
    intro i
    rw [one_mul]
    exact hprofile _ U hU hraw
  have hNominal : tube.nominalPopulation = N := tube.nominal_eq_tube_population.trans
    (frame.forcing_tube_population tube.center tube.Tpos tube.Ppos)
  change (bad.card : ℝ) ≤ deletionCoefficient * N * Y ^ (-budget.p + budget.ξ) at hbound
  rw [← hNominal] at hbound
  have hbad := frame.bad_count_for_selector tube bad htubeT htubeP hbound
  obtain ⟨i, x, hcorners⟩ := @hselect frame T w b q centers bad Profile profileFinite (fun _ => data.profile)
    (curvature multiplier) hT hw hwupper hb hbupper hbad hprof (fun i => (hsigned i).2)
  have hfit : b + ‖centers i - sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed
      tube.center‖ ≤ tube.P := by
    rw [horigin, sub_zero, htubeP, add_comm]
    exact (hsigned i).1
  have hmem := tube.selected_corners_mem bad data.profile (forcingFullBlock T T₀ i) (centers i)
    (curvature multiplier) htime htubeT hfit hcorners
  exact ⟨multiplier, hmultiplier, bad, hsub, hq, i, centers i, x, hcorners,
    fun j => ⟨(hmem j).1, hgood (x j) (hmem j).1 (hmem j).2⟩⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingFixedCorners. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Choose four certified corners after the common multiplier and signed blocks have been fixed. -/

namespace Erdos269Proof

open Filter
open scoped Classical

universe u


theorem PrimeForcingBudget.eventually_dyadic_fixed_corners
    {r heightDegree : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    (entryCap gateCap maskCap steps maxSlots : ℕ)
    {v : Fin r → ℝ} {ref : Fin r} {h c θ ω cT cW cB CW Cshort shortPower rootCoeff deletionCoefficient : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hL : (r : ℝ) + 1 ≤ L)
    (hC : 10 < C) (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (haperture : θ + ω ≤ budget.a / 8)
    (hcT : 0 < cT) (hcW : 0 < cW) (hcB : 0 < cB) (hCW : 0 ≤ CW) (hShort : 0 ≤ Cshort)
    (hProfileSlack : ((r * maskCap : ℕ) : ℝ) * budget.p < budget.profileExponent) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
        budget.μ (h * heightDegree + budget.μ) c)
        (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
        (T w b q : ℝ) (U : ℕ)
        (bad : Finset frame.lattice) (data : ForcingSavedTerminalData.{u} frame.terminalPoint)
        (curvature : ℝ → frame.time.toLinearMap.ker → ℝ),
        let Y := spectralDyadic n ^ τ
        let T₀ := Y ^ (1 - 2 * budget.a)
        let ρ := Y ^ (-10 * budget.a)
        let m := Y ^ (1 - 3 * budget.a)
        frame.time tube.center = 3 * T / 4 →
        sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center = 0 →
        tube.T = T / 4 → tube.P = w →
        cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-budget.a - ω) ≤ w → w ≤ CW * Y ^ (-budget.a + ω) →
        cB * w * Y ^ (-budget.β) ≤ b → b ≤ w →
        (U : ℝ) + 1 ≤ Cshort * (Real.log Y) ^ shortPower →
        data.Bounded Y budget.p rootCoeff entryCap gateCap maskCap steps maxSlots U →
        (bad.card : ℝ) ≤ deletionCoefficient *
          (tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume) * Y ^ (-budget.p + budget.ξ) →
        ∀ center : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker,
        (∀ i, ‖center i‖ + b ≤ w ∧ ForcingBlockCurvature curvature
          (forcingFullBlock T T₀ i) (center i) b q) →
        ∃ (i : Fin ⌊T / (2 * T₀)⌋₊) (x : Fin 4 → frame.lattice),
          ForcingSelectedCorners frame.time frame.speed frame.reference_time_speed bad
            data.profile (forcingFullBlock T T₀ i) (center i) curvature T T₀
            (T / 2 + ((i.val : ℝ) + 1 / 2) * T₀) b ρ m q x ∧
          (∀ j, x j ∈ tube.bases ∧ x j ∉ bad) ∧ ‖center i‖ + b ≤ w := by
  have hCorners := budget.eventually_dyadic_corners (v := v) (ref := ref) (c := c)
    (Cprofile := 1) (Cbad := deletionCoefficient / 4) hτ hh hcap hL hC hθ hω haperture hcT hcW hcB hCW zero_lt_one
  have hProfile := eventually_forcing_terminal_profile_power r entryCap gateCap maskCap steps maxSlots
    (rootCoeff := rootCoeff) (shortPower := shortPower) hShort hProfileSlack
  filter_upwards [hCorners, (spectralDyadic_rpow_tendsto hτ).eventually hProfile] with n hselect hprofile
  intro frame tube T w b q U bad data curvature
  dsimp only
  intro htime horigin htubeT htubeP hT hw hwupper hb hbupper hU hterminal hbound centers hsigned
  let Y := spectralDyadic n ^ τ
  let T₀ := Y ^ (1 - 2 * budget.a)
  let N := tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume
  have hY : 1 ≤ Y := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hτ.le
  have hr : 0 < r := (by decide : 0 < (3 : ℕ)).trans_le (frame.dimension_ge.trans frame.dimension_le)
  have hE : Module.finrank ℝ (integerColumnSpace frame.columns) ≤ r := frame.ambient_rank.le.trans frame.dimension_le
  letI : Module.Finite ℤ frame.lattice := ZLattice.module_finite ℝ frame.lattice
  let Profile : Fin ⌊T / (2 * T₀)⌋₊ → Type _ := fun _ => data.Profile
  let profileFinite (i : Fin ⌊T / (2 * T₀)⌋₊) : Fintype (Profile i) := data.profileFintype
  have hraw := data.card_profile_bound hY budget.p_pos.le hr hE frame.integral_rank_le hterminal
  have hprof : ∀ i, (@Fintype.card (Profile i) (profileFinite i) : ℝ) ≤ 1 * Y ^ budget.profileExponent := by
    intro i
    rw [one_mul]
    exact hprofile _ U hU hraw
  have hNominal : tube.nominalPopulation = N := tube.nominal_eq_tube_population.trans
    (frame.forcing_tube_population tube.center tube.Tpos tube.Ppos)
  change (bad.card : ℝ) ≤ deletionCoefficient * N * Y ^ (-budget.p + budget.ξ) at hbound
  rw [← hNominal] at hbound
  have hbad := frame.bad_count_for_selector tube bad htubeT htubeP hbound
  obtain ⟨i, x, hcorners⟩ := @hselect frame T w b q centers bad Profile profileFinite (fun _ => data.profile)
    curvature hT hw hwupper hb hbupper hbad hprof (fun i => (hsigned i).2)
  have hfit : b + ‖centers i - sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed
      tube.center‖ ≤ tube.P := by
    rw [horigin, sub_zero, htubeP, add_comm]
    exact (hsigned i).1
  have hmem := tube.selected_corners_mem bad data.profile (forcingFullBlock T T₀ i) (centers i)
    curvature htime htubeT hfit hcorners
  exact ⟨i, x, hcorners, hmem, (hsigned i).1⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingTraceCorners. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The actual trace survivors, radius ledger, and signed block use the very same multiplier. -/

namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section




theorem PrimeForcingBudget.eventually_dyadic_certified_trace_corners
    {r d n : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r n C Cp L aCap pCap H τ ℓ)
    {κ : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ budget.a low high)
    (entryCap gateCap maskCap steps : ℕ)
    {h c cB cq Cshort shortPower rootCoeff Co : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hL : (r : ℝ) + 1 ≤ L)
    (hC : 10 < C) (hcB : 0 < cB) (hShort : 0 ≤ Cshort)
    (hProfileSlack : ((r * maskCap : ℕ) : ℝ) * budget.p < budget.profileExponent) :
    ∀ᶠ k : ℕ in atTop,
      let X := spectralDyadic k
      let Y := X ^ τ
      let g := h * (n : ℝ) + budget.μ
      ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun j => (p j : ℕ))) ref
        X h H τ ℓ budget.μ g c)
        (ledger : SourceStageRadiusLedger R Y)
        (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed),
        let T := ledger.time R.stages.length
        let w := ledger.phase R.stages.length
        let T₀ := Y ^ (1 - 2 * budget.a)
        let radius := cB * w * Y ^ (-budget.β)
        let q₀ := cq * w * Y ^ (-budget.β) * T ^ (P.card - 3)
        let deletionCoefficient := forcingCertifiedDeletionCoefficient r steps Co (1 / 4) 1
        ∀ {A Q γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
          (G : MainPrimeOrientedRoster p ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)
          {M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
          (run : SourceStageRealizedTrace (Fin r) frame.lattice ℕ steps M U arity scaleCap shiftCap ampCap stepCap)
          (training : Finset frame.lattice)
          (choices : ∀ i a, G.InitialChoice (fun x u m => x ∈ training ∧
            (u,m) ∈ forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0)) i a)
          (short : P → ℤ) (events : Finset (P × ℤ)) (crossingBound : ℝ)
          {P₀ P₁ : Type} [Fintype P₀] [Fintype P₁] [DecidableEq P₀] [DecidableEq P₁]
          {root : P₀ → Submodule ℤ ((frame.lattice × ℤ) × ℤ)}
          {saved : P₁ → SourceStageSavedMaskBase frame.lattice}
          (data : SourceStageTerminalRosterData frame.terminalPoint root saved
            (sourceStageJointTerminalRoster (run.level steps).roster))
          (hfinite : ∀ i, Finite (frame.lattice ⧸ sourceRootTerminalBasePeriod (root i)))
          (curvature : ℕ → ℝ → frame.time.toLinearMap.ker → ℝ),
        let sparse (μ : ℕ) := G.literalSparseCrossingKeys events (MainPrimeOrientedRoster.traceLongWord frame run μ) short
          (fun key => (choices (p.symm key.1.1) key.2.2.2).OmitsSparse)
        tube.center = (3 * tube.T) • frame.speed → tube.T = T / 4 → tube.P = w →
        (U : ℝ) + 1 ≤ Cshort * (Real.log Y) ^ shortPower →
        (∀ μ ∈ Finset.Ico M (2*M), (data.forcingSavedTerminalData U μ hfinite).Bounded
          Y budget.p rootCoeff entryCap gateCap maskCap 0 0 U) →
        (∀ μ ∈ Finset.Ico M (2*M), radius ≤ w ∧ 0 < q₀ ∧
          ∃ center : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker, ∀ i,
            ‖center i‖ + radius ≤ w ∧ ForcingBlockCurvature (curvature μ)
              (forcingFullBlock T T₀ i) (center i) radius q₀) →
        (∃ μ ∈ Finset.Ico M (2*M), ∃ bad : Finset frame.lattice, bad ⊆ tube.bases ∧
          (bad.card : ℝ) ≤ deletionCoefficient * (tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume) *
            Y ^ (-budget.p + budget.ξ) ∧
          ∀ x ∈ tube.bases, x ∉ bad →
            (∀ key ∈ G.literalAllKeys (MainPrimeOrientedRoster.traceReachedEvents frame run μ) [] (fun _ => -1),
              G.cutoffAt frame (MainPrimeOrientedRoster.traceInitialScale frame run μ) key x) →
            (∀ key ∈ G.literalAllKeys events (MainPrimeOrientedRoster.traceLongWord frame run μ) short,
              G.cutoffAt frame (MainPrimeOrientedRoster.traceInitialScale frame run μ) key x) →
            MainPrimeOrientedRoster.FinalTraceBaseCertificate frame G run training choices μ short events (sparse μ) crossingBound x) →
        ∃ μ ∈ Finset.Ico M (2*M), ∃ bad : Finset frame.lattice, bad ⊆ tube.bases ∧
          ∃ (centers : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker)
            (i : Fin ⌊T / (2 * T₀)⌋₊) (x : Fin 4 → frame.lattice),
            Y ^ (1 - R.radiusLossFrom 0) ≤ T ∧ T ≤ Y ∧
            Y ^ (-budget.a - R.radiusLossFrom 0) ≤ w ∧ w ≤ Y ^ (-budget.a) ∧
            ‖centers i‖ + radius ≤ w ∧
            ForcingSelectedCorners frame.time frame.speed frame.reference_time_speed bad
              (data.forcingSavedTerminalData U μ hfinite).profile (forcingFullBlock T T₀ i) (centers i)
              (curvature μ) T T₀ (T / 2 + ((i.val : ℝ) + 1 / 2) * T₀) radius
              (Y ^ (-10 * budget.a)) (Y ^ (1 - 3 * budget.a)) q₀ x ∧
            (∀ j, x j ∈ tube.bases ∧ x j ∉ bad) ∧
            ∀ z ∈ tube.bases, z ∉ bad →
              (∀ key ∈ G.literalAllKeys (MainPrimeOrientedRoster.traceReachedEvents frame run μ) [] (fun _ => -1),
                G.cutoffAt frame (MainPrimeOrientedRoster.traceInitialScale frame run μ) key z) →
              (∀ key ∈ G.literalAllKeys events (MainPrimeOrientedRoster.traceLongWord frame run μ) short,
                G.cutoffAt frame (MainPrimeOrientedRoster.traceInitialScale frame run μ) key z) →
              MainPrimeOrientedRoster.FinalTraceBaseCertificate frame G run training choices μ short events (sparse μ) crossingBound z := by
  let θ := R.radiusLossFrom 0
  have hθ : 0 ≤ θ := R.radiusLossFrom_nonneg 0
  have hAperture : θ + θ ≤ budget.a / 8 := by
    have hR : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    apply R.radiusLoss_total.2.1.le.trans
    exact div_le_div_of_nonneg_left budget.a_pos.le (by norm_num) (by linarith)
  have hSelect := budget.eventually_dyadic_fixed_corners entryCap gateCap maskCap 0 0
    (v := spectralReciprocals (fun j => (p j : ℕ))) (ref := ref) (c := c)
    (θ := θ) (ω := θ) (cT := 1) (cW := 1) (CW := 1) (cB := cB)
    (rootCoeff := rootCoeff) (Cshort := Cshort) (shortPower := shortPower)
    (deletionCoefficient := forcingCertifiedDeletionCoefficient r steps Co (1 / 4) 1)
    hτ hh hcap hL hC hθ hθ hAperture zero_lt_one zero_lt_one hcB zero_le_one hShort hProfileSlack
  filter_upwards [hSelect] with k hSelect
  intro X Y g frame ledger tube T w T₀ radius q₀ Cbad A Q γ ε c₀ a₀ ν b bands G M U arity
    scaleCap shiftCap ampCap stepCap run training choices short events crossingBound
    P₀ P₁ _ _ _ _ root saved data hfinite curvature sparse hCenter hTubeT hTubeW hU hData hBlocks hBad
  obtain ⟨μ,hμ,bad,hsub,hcard,hgood⟩ := hBad
  obtain ⟨hRadius, _, centers, hSigned⟩ := hBlocks μ hμ
  have hY : 1 ≤ Y := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hτ.le
  obtain ⟨_, _, _, _, hT, hTupper, hw, hwupper⟩ := ledger.final_bounds hY
  have htime : frame.time tube.center = 3 * T / 4 := by
    rw [hCenter, map_smul, frame.reference_time_speed, smul_eq_mul, mul_one, hTubeT]
    ring
  have hphase : sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center = 0 := by
    rw [hCenter, map_smul, forcing_phase_coordinate_on_direction, smul_zero]
  have hwUpper : w ≤ 1 * Y ^ (-budget.a + θ) := by
    rw [one_mul]
    exact hwupper.trans (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hθ]))
  obtain ⟨i,x,hcorners,hmem,hfit⟩ := hSelect frame tube T w radius q₀ U bad
    (data.forcingSavedTerminalData U μ hfinite) (curvature μ) htime hphase hTubeT hTubeW
    (by simpa only [one_mul] using hT) (by simpa only [one_mul] using hw) hwUpper le_rfl hRadius hU
    (hData μ hμ) hcard centers hSigned
  exact ⟨μ,hμ,bad,hsub,centers,i,x,hT,hTupper,hw,hwupper,hfit,hcorners,hmem,hgood⟩

end
end Erdos269Proof

end

/- Inlined local module ForcingFinishAnnotatedRun. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]







/-! The realized source trace determines the observed tube, terminal coloring, and forcing word. -/
namespace Erdos269Proof.SpectralPrimeFixedForcing

open Filter
open scoped Classical

noncomputable section

theorem eventually_dyadic_finish_annotated_run
    {r d : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes) (denominator : ℤ)
    {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {F : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a (fun _ => 0) (fun pre => 2 * F pre + 3))
    (hd : 1 ≤ d) (hdr : d ≤ r) (hOrb : R.ε < sourceForcingOrbitalCap r (S.κ : ℝ) budget.a)
    (hpd : budget.p ≤ R.densityLimit) (hpa : budget.p ≤ budget.a / 8) (hCp : R.profileCost ≤ Cp)
    {h : ℝ} (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hμBudget : h ≤ budget.μ) :
    ∀ᶠ n : ℕ in atTop,
      let X := spectralDyadic n
      let Y := X ^ τ
      let g := h * (S.degree : ℝ) + budget.μ
      let η := budget.a / (100 * ((S.κ : ℝ) + 1))
      let c₀ := η / (100 * (r : ℝ))
      let a₀ := budget.a - η / (4 * (d : ℝ))
      let ν := (d : ℝ) * budget.a - η
      let b := ((d : ℝ) + 1) * budget.a
      let ratioCap := R.terminalCapacity.ratioKeyCap r R.bands (r + 1)
      let Cordinary := S.observedOrdinaryCap R.bands S.A
      ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
        S.ref X h H τ ℓ budget.μ g S.cSpeed), frame.phaseRank = d →
      ∀ (startup : SpectralPrimeSourceStartup S R budget.p budget.β ratioCap Y frame)
        (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
          S.A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands)
        (initial : startup.NormalizedInitial G (forcingInitialOrdinaryCap Cordinary Y) ⌈Cordinary * Y⌉ (F []))
        (annotated : R.FullPlannedLabeling startup.large budget.p
          (mainRowPeriods (fun i => (S.labels i : ℕ))) startup.M startup.setup.U
          (integerColumnSpace frame.columns) frame.time frame.speed frame.reference_time_speed initial.root)
        (hinit : annotated.path 0 = initial.state)
        (hPrefix : ∀ i ≤ r + 1, R.AnnotatedPrefix budget.p i (annotated.path i))
        (guards : ∀ i : Fin (r + 1),
          SourceStagePlannedGuardCertificate (annotated.path i) (annotated.path (i.val + 1))
            (R.labelingPrecision i) (R.labelingCaps Y startup.large (i.val + 1))
            (R.labelingStep Y startup.large i) (annotated.link i)),
      ∃ (I : Type) (inst : Fintype I), Nonempty (@PrefixForcingSample (S.P : Set ℕ) I inst denominator) := by
  obtain ⟨_, _, hSample⟩ :=
    S.eventually_dyadic_sample_of_certified_trace denominator budget R hd hdr hOrb hpd hτ hh hcap
  obtain ⟨_, cB, cq, _, hcB, hcq, hBlocks⟩ :=
    S.eventually_dyadic_signedBlocks_of_annotated budget R hd hdr hOrb hpd hτ hℓ hh hcap hμBudget
  let entryCap := R.terminalCapacity.saved r R.bands (r + 1)
  let gateCap := R.terminalCapacity.gateCap
  let maskCap := R.terminalCapacity.maskCap r R.bands (r + 1)
  let Cshort := S.CU + 1
  let shortPower := (S.P.card : ℝ) * (((S.κ : ℝ) + 2) + 1)
  let rootCoeff := ((2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r)
  have hShort : 0 ≤ Cshort := by dsimp [Cshort]; linarith [S.CU_pos]
  have hPow : 0 ≤ shortPower := by dsimp [shortPower]; positivity
  have hTube := budget.eventually_observed_radius_ledger_tube
    (v := spectralReciprocals (fun i => (S.labels i : ℕ))) (ref := S.ref) (c := S.cSpeed) (R := R)
    hτ hh hcap S.rank_le_L S.ten_lt_C (by linarith [budget.a_pos])
  have hCorners := budget.eventually_dyadic_certified_trace_corners
    (p := S.labels) (ref := S.ref) R entryCap gateCap maskCap (r + 1)
    (c := S.cSpeed) (cB := cB) (cq := cq) (Cshort := Cshort) (shortPower := shortPower)
    (rootCoeff := rootCoeff) (Co := S.observedArcCoefficient) hτ hh hcap S.rank_le_L S.ten_lt_C hcB hShort
    (R.terminal_profile_margin budget.p_pos.le hCp budget.profile_bound)
  have hDeletion := budget.eventually_dyadic_planned_trace_deletion S R hpd
    (S.aCap_rotation denominator) hτ hh hcap
  have hLog := (spectralDyadic_rpow_tendsto hτ).eventually
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [hSample hcq, hBlocks, hTube, hCorners, hDeletion, hLog]
    with n hSample hBlocks hTube hCorners hDeletion hLog
  intro X Y g η c₀ a₀ ν b ratioCap Cordinary frame hrank startup G initial annotated hinit hPrefix
    guards
  let ledger := SourceStageRadiusLedger.of_annotated_run R annotated
    (by rw [hinit, initial.time_eq]) (by rw [hinit, initial.phase_eq])
  let events := startup.observedLiteralEvents
  let crossingBound := S.observedCrossingCoefficient R.bands S.A * Y ^ forcingObservedCrossingPower r d
  obtain ⟨tube, hCenter, hTubeT, hTubeP, hTubeE, hTmin, hPmin, hMesh, _⟩ := hTube frame ledger
  have hBad := hDeletion frame hrank startup G initial annotated hinit hPrefix guards tube
    hCenter hTubeT hTubeP hTubeE hTmin hPmin hMesh
  have hCrossingEq :
      crossingBound = S.observedCrossingCoefficient R.bands S.A *
        Y ^ (r - Module.finrank ℝ (integerColumnSpace frame.columns)) := by
    dsimp only [crossingBound]
    rw [frame.observedCrossingPower_eq hrank, Real.rpow_natCast]
  obtain ⟨p, q, _, hwall, hSigned⟩ := hBlocks frame
  let T := ledger.time R.stages.length
  let w := ledger.phase R.stages.length
  let radius := cB * w * Y ^ (-budget.β)
  let W := integerColumnSpace frame.columns
  let u : EuclideanSpace ℝ (Fin r) := frame.speed
  let chart := @forcingClockProductChart r S.P (clockWallTargetBase W u S.ref p q) _
    (clockReferenceWallNormedSpace W u S.ref p q) S.labels W u S.ref
    (clockWallTargetSplit W u S.ref p q hwall)
  let curvature (μ : ℕ) : ℝ → frame.time.toLinearMap.ker → ℝ :=
    let long := MainPrimeOrientedRoster.traceLongWord frame annotated.trace μ
    let m := MainPrimeOrientedRoster.traceInitialScale frame annotated.trace μ
    let mainClock := spectralClockOrientedMainClock G m
    let mainPoint := spectralClockOrientedMainPoint S.labels frame p q hwall G S.speed_pos m
    let word := forcingClockRosterWord mainClock long.get startup.setup.short
    forcingProjectedCurvature S.P (fun j => forcingClockTime (S.labels S.ref) (forcingPacketShift word j))
      (forcingPacketSign word) (fun j z =>
        @forcingClockRosterPhase _ _ _ mainClock long.get startup.setup.short
          (clockWallTargetBase W u S.ref p q × ℝ) _
          (@Prod.normedSpace ℝ (clockWallTargetBase W u S.ref p q) ℝ _ _ _
            (clockReferenceWallNormedSpace W u S.ref p q) _) S.order (S.labels S.ref) chart mainPoint j
          (frame.clockCurvaturePhaseSplit S.speed_pos p q hwall z))
  have hShort' : (startup.setup.U : ℝ) + 1 ≤ Cshort * (Real.log Y) ^ shortPower := by
    have hOne : 1 ≤ (Real.log Y) ^ shortPower := Real.one_le_rpow hLog hPow
    calc
      _ ≤ S.CU * (Real.log Y) ^ shortPower + (Real.log Y) ^ shortPower :=
        (add_le_add) startup.short_polylog hOne
      _ = _ := by rw [show Cshort = S.CU + 1 from rfl, add_mul, one_mul]
  let data := (annotated.path (r + 1)).terminalRosterData
  have hGate : (annotated.path (r + 1)).budget.gateCap ≤ gateCap := by
    have hBudget : (annotated.path (r + 1)).budget = R.terminalCapacity := by
      rw [(hPrefix (r + 1) le_rfl).budget_eq]
      unfold PrimeForcingRankNumerics.labelingBudget PrimeForcingRankNumerics.terminalCapacity
      rw [List.take_of_length_le R.stages_length.le]
    exact (congrArg SourceForcingPrefixCapacity.gateCap hBudget).le
  have hData (μ : ℕ) :
      (data.forcingSavedTerminalData startup.setup.U μ initial.root_finite).Bounded
        Y budget.p rootCoeff entryCap gateCap maskCap 0 0 startup.setup.U := by
    have hArity : 1 ≤ R.terminalCapacity.maxArity :=
      sourceForcingCapacity_maxArity_pos r R.bands _ _ R.stages
    simpa only [initial.actualForcingSavedTerminalData_eq annotated μ, data] using
      initial.actualForcingSavedTerminalData_bounded annotated hinit hArity le_rfl le_rfl hGate μ
  have hBlocks' (μ : ℕ) (hμ : μ ∈ Finset.Ico startup.M (2 * startup.M)) :
      radius ≤ w ∧ 0 < cq * w * Y ^ (-budget.β) * T ^ (S.P.card - 3) ∧
      ∃ center : Fin ⌊T / (2 * Y ^ (1 - 2 * budget.a))⌋₊ → frame.time.toLinearMap.ker, ∀ i,
        ‖center i‖ + radius ≤ w ∧ ForcingBlockCurvature (curvature μ)
          (forcingFullBlock T (Y ^ (1 - 2 * budget.a)) i) (center i) radius
          (cq * w * Y ^ (-budget.β) * T ^ (S.P.card - 3)) := by
    obtain ⟨_, _, hRadius, hCurvature, centers, hCenters⟩ := hSigned startup G annotated hμ ledger
    exact ⟨hRadius, hCurvature, centers, hCenters⟩
  obtain ⟨μ, hμ, bad, _, centers, i, x, _, _, _, _, hfit, selected, hmem, hgood⟩ :=
    hCorners frame ledger tube G annotated.trace startup.bases initial.choices startup.setup.short
      events crossingBound data initial.root_finite curvature hCenter hTubeT hTubeP hShort'
      (fun μ _ => hData μ) hBlocks'
      (by
        obtain ⟨μ, hμ, bad, hsub, hcard, hgood⟩ := hBad
        refine ⟨μ, hμ, bad, hsub, hcard, ?_⟩
        intro z hz ho hcut hcommon
        rw [hCrossingEq]
        exact hgood z hz ho hcut hcommon)
  refine hSample frame p q hwall startup G initial annotated hinit hμ
    tube hCenter hTubeT hTubeP bad (radius := radius)
    ⟨i, centers i, x, ?_, hmem, hfit, fun j => hgood (x j) (hmem j).1 (hmem j).2⟩
  exact selected

end
end Erdos269Proof.SpectralPrimeFixedForcing

end

/- Inlined local module SpectralPrimeForcingProof. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual numbered run, multiplier sieve, and signed blocks supply the exact target packet. -/
namespace Erdos269Proof

open Filter

theorem SpectralPrimeFixedForcing.exists_prefix_packet
    {r : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes) (denominator : ℤ) :
    ∃ (I : Type) (inst : Fintype I), Nonempty (@PrefixForcingSample (S.P : Set ℕ) I inst denominator) := by
  apply S.prefix_packet_of_ranked_construction denominator
  intro d Cp H τ ℓ pCap budget F₀ inputDegree outputDegree R h
    hF₀ hd hdr hτ hℓ hh _ hcap hμ _ hpa hProfile hp hOrb
  have hr : 0 < r := (by decide : 0 < (3 : ℕ)).trans_le S.rank_ge
  have hd₁ : 1 ≤ d := (by decide : 1 ≤ (2 : ℕ)).trans hd
  have hdr₀ : d ≤ r := (Nat.le_succ d).trans hdr
  let F := sourceStagePhysicalForwardExponent r inputDegree outputDegree F₀
  have hFinish :=
    S.eventually_dyadic_finish_annotated_run denominator budget (F := F) R hd₁ hdr₀ hOrb hp hpa hProfile
      hτ hℓ hh.le hcap hμ
  apply S.frame_packet_of_annotated_run denominator budget inputDegree outputDegree R hr hF₀ hp hτ hh.le hcap
  refine hFinish.mono ?_
  intro n hFinish
  unfold SpectralPrimeFixedForcing.AnnotatedFinishAt
  intro ratioCap speed COrd X Y a η c₀ a₀ ν b period
    frame hrank _ startup G initial run hInit hPrefix guards _
  exact hFinish frame hrank startup G initial run hInit hPrefix guards

theorem erdos269_exact :
    True ↔ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≥ 2 → Irrational (Erdos269.series (P : Set ℕ)) :=
  erdos269_target_of_spectral_packets (fun S denominator _ => S.exists_prefix_packet denominator)

end Erdos269Proof

end
