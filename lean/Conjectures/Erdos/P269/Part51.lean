import Conjectures.Erdos.P269.Part50
noncomputable section
/- Inlined local module SourceStageChosenTrainedReplacement. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]










/-! Box the actual trained successors and retain the literal forecast birth at every deferred leaf. -/
namespace Erdos269Proof.SourceStageLivePointwiseChoice

variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y η s p a loss : ℝ}
  {P : Type*} {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
  (old : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W))
  [DecidableEq (SourceStageLiveOccurrence old.state)]
  {period : Fin r → ℝ} {M U : ℕ} {later : ℤ × ℤ} {f : SourceStageStepBounds}
  (choice : SourceStageLivePointwiseChoice time direction hdir old.state (fun e => (old.live e).data)
    period Y η old.exponent s old.timeRadius old.phaseRadius old.budget M U later f)

noncomputable def nextFamily (a loss : ℝ) :=
  sourceStageCompressedTubes (witnessIntegerLattice W) time direction hdir
    Y choice.chamber.timeRadius choice.chamber.phaseRadius loss loss (latticeCoordinateConstantSum r / Y ^ (2 * a))

def annotatedValid (a p loss nextF nextPeriod : ℝ) :=
  SourceStageAnnotatedOutput old choice.outer nextF nextPeriod (nextFamily old choice a loss) (Y ^ p)
    (old.budget.extend r (sourceStageLiveWidthTop old.exponent η))
    (sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p))
    M U later.1 later.2 choice.slots choice.schedule.clock (choice.chamber.amplifier : ℤ)


theorem annotated_trained_client (hr : 0 < r) {N nextF nextPeriod : ℝ}
    (hY : 1 ≤ Y) (hη : 0 < η) (hs : 0 ≤ s)
    (hForward : SourceStagePlannedForwardBounds r Y old.exponent η p N nextF M U later f)
    (hPeriod : old.periodCap * (sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p) *
      (4 * (M : ℝ) * (U : ℝ))) ≤ nextPeriod)
    (e : SourceStageLiveOccurrence old.state) (current : choice.ChosenForecast e a p loss) :
    choice.TrainedPacketClient e current ((r.factorial : ℝ) * (Y ^ old.exponent) ^ r) N
      (annotatedValid old choice a p loss nextF nextPeriod e.row) := by
  let D := choice.D e
  let parent (e : SourceStageLiveOccurrence old.state) : choice.Arithmetic e :=
    (old.live e).rationalBounds.restrict_samples choice.outer_subset
  let ηTop := sourceStageLiveWidthTop old.exponent η
  let box := sourceStageLiveLeafBox r Y old.exponent f
  let clock := fun a => choice.schedule.clock a e.row
  let d := choice.schedule.reindex e
  let Dmax := sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p)
  let G := current.geometry
  let Q := (old.live e).data.period
  let valid := annotatedValid old choice a p loss nextF nextPeriod e.row
  have hk := choice.rank_bound e
  have hFc := old.exponent_nonneg
  obtain ⟨hRows,hBase,hInv⟩ := choice.trained_row_base_inverse hY hFc e (parent e)
  obtain ⟨_, hCQ, hCS, hCK, hCB⟩ := hForward.fit e.rank hk
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans hY) _) _),
    hRows, hBase, hInv, (fun q hq => hCS q (hq.trans hk)), (fun q hq => hCK q (hq.trans hk)), ?_⟩
  intro I C bands S hEnds hOrigin hS out hTrained hRank
  have hOuterEq : G.outer = choice.outer := current.outer_eq
  have hFamilyEq : G.family = nextFamily old choice a loss := current.family
  have hDensityEq : G.density = Y ^ p := current.density
  have hDensity : G.density ≤ Y ^ p := hDensityEq.le
  have hEmbed : D.embed = sourceStageLatticePoint W := rfl
  have hInt : D.integrality.HasTerminalForms root (fun j : old.saved => j.1) :=
    (old.live e).integrality
  have hFrozen : D.inherited.length ≤ old.budget.frozen := (old.live e).frozen_bound
  have hRows' : Fintype.card (Fin e.chart.gates.length) ≤ old.budget.rows := by simpa using choice.row_bound e
  have hSlots := choice.slots_within_budget
  have hIndex : sourceStageIndexCap (Module.finrank ℝ W) G.density = Dmax :=
    congrArg (sourceStageIndexCap (Module.finrank ℝ W)) hDensityEq
  have hValid (entry : RecursiveSourceChart (witnessIntegerLattice W)) :
      SourceStageAnnotatedOutput old G.outer nextF nextPeriod G.family G.density
        (old.budget.extend r ηTop) Dmax M U later.1 later.2 choice.slots choice.schedule.clock
        (D.amplifier : ℤ) e.row entry → valid entry := by
    intro h
    change SourceStageAnnotatedOutput old choice.outer nextF nextPeriod (nextFamily old choice a loss) (Y ^ p)
      (old.budget.extend r ηTop) Dmax M U later.1 later.2 choice.slots choice.schedule.clock
      (D.amplifier : ℤ) e.row entry
    simpa only [hOuterEq, hFamilyEq, hDensityEq] using h
  dsimp only [SourceFrozenPolarData.PreparedTrainedStopped] at hTrained
  cases hTrained with
  | deferred prepared =>
    exact ⟨_, hRank, hValid _ (D.annotated_deferred_of_prepared old choice.schedule.clock e.row d box Q G
      nextF nextPeriod Dmax ηTop I C bands S hEmbed prepared), fun _ _ _ _ => rfl⟩
  | terminal prepared =>
    exact ⟨_, hRank, hValid _ (D.annotated_terminal_of_prepared old choice.schedule.clock e.row d box Q G
      nextF nextPeriod Dmax ηTop I C bands S hEmbed hInt hDensity le_rfl hr hk hRows' hFrozen hSlots hEnds prepared),
      fun _ _ _ _ => rfl⟩
  | continued fit den hDen hDenCap hHeight prepared =>
    let cap := D.leafCap C d
    let rows := D.clippedRows I C d
    have hShiftInt : (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset clock S)).HasTerminalForms
        root (fun j : old.saved => j.1) :=
      SourceStageMasks.HasTerminalForms.shift
        (SourceStageMasks.HasTerminalForms.relabel hInt (fun h _ => h) (fun _ m => (D.amplifier : ℤ) * m)) _
    obtain ⟨extra, hExtra, hExtraDen, cert, hSavedFrozen, hPositive, hSavedPeriod, hRegistry⟩ :=
      SourceStagePreparedLeaf.continued_registry_period (point := sourceStageLatticePoint W) prepared hShiftInt
    let canonical := fit.clippedChildBoxData cap box cert
    let child := canonical.boxedChart
    have hNewRank : fit.rank ≤ r := fit.fewer.le.trans hk
    have hDim : Module.finrank ℝ W ≤ r := by simpa using W.finrank_le
    rw [hIndex] at hDenCap hExtraDen hSavedPeriod
    obtain ⟨saved,caps,hSaved,hCaps,hArith⟩ := choice.stopped_rational_gates hY hFc hη hs parent e I C bands hOrigin
      hForward.one_le ((le_abs_self _).trans hForward.leafBox) hForward.endpoints
    have hbox (x : witnessIntegerLattice W) (h m : ℤ) (hd : G.domain x h m) :
        rows.clip x m ⊆ sourceStageIntegerBox (fun _ => -box) (fun _ => box) m := by
      have hm := (choice.label_allowed h m hd.label).1
      exact D.leafCap_box I C d box (fun S hS j => choice.box_bounds e S (sourceStageClipCell_subset C hS) j) (x : W) hm
    have hArith' : ∀ g ∈ saved ++ caps, g.IsRational ∧ g.Bounded G.outer (parent e).denominator N := by
      rw [hOuterEq]
      exact hArith
    have hArithChild := hForward.boxed_fitted_output hk hDim fit hDen hDenCap hHeight
      (parent e).denominator_pos (parent e).denominator_le G.positiveM saved caps (fun _ => 1)
      hSaved cap hCaps hArith' cert hbox
    have hLen := D.preparedStopped_continued_boxed_gate_cap clock d box Q G old.budget ηTop hk hSlots I C bands hEnds S prepared
    have hPer : (canonical.boxedData.period : ℝ) ≤ nextPeriod := by
      have hNonneg : 0 ≤ Dmax := (Nat.cast_nonneg den).trans hDenCap
      exact hSavedPeriod.trans
        ((mul_le_mul_of_nonneg_right (old.live e).period_bound
          (mul_nonneg hNonneg (by positivity))).trans hPeriod)
    have hEntry : SourceStageAnnotatedEntry root (sourceStageRationalArithmetic W) G.outer
        (Y ^ nextF) nextPeriod (old.budget.extend r ηTop) (old.saved ∪ extra) (.continued fit.rank child) := by
      refine ⟨⟨canonical.boxedData, canonical.boxedAxes, hArithChild, by omega, hNewRank, ?_, ?_, hPer, hRegistry⟩⟩
      · change canonical.boxedChart.gates.length ≤ _
        rw [canonical.boxedChart_gates_length]
        exact hLen
      · change cert.frozen.length ≤ _
        rw [hSavedFrozen]
        exact (D.polarGuards_length_le I).trans (by
          unfold SourceForcingPrefixCapacity.extend
          exact Nat.add_le_add hFrozen hRows')
    have hOut : valid (.continued fit.rank child) :=
      hValid _ ⟨⟨extra, hExtra, hExtraDen, hEntry⟩, fun hd => hd.elim⟩
    exact ⟨.continued fit.rank child, fit.fewer, hOut, fun x h m _ => (canonical.boxedChart_count x h m).symm⟩

end Erdos269Proof.SourceStageLivePointwiseChoice

end

/- Inlined local module SourceStageAnnotatedChosenExact. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The selected chamber radii are explicit on the numbered successor. -/

namespace Erdos269Proof

open scoped BigOperators


theorem SourceStageLivePointwiseChoice.annotateLinkExact
    {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)]
    [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y η : ℝ}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    (old : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
    [DecidableEq (SourceStageLiveOccurrence old.state)]
    (hY : 0 < Y) (period : Fin r → ℝ) {s : ℝ} {M U : ℕ} {later : ℤ × ℤ} {f : SourceStageStepBounds}
    (choice : SourceStageLivePointwiseChoice time direction hdir old.state (fun e => (old.live e).data)
      period Y η old.exponent s old.timeRadius old.phaseRadius old.budget M U later f)
    (hOwn : 0 < sourceStageLiveOwnCap M U later f) (hScale : 0 < sourceStageLiveScaleCap M later)
    (exponent periodCap Dmax : ℝ) (hExponent : 0 ≤ exponent)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (density : ℝ) (hDensity : 0 < density) (hDen : ∀ b ∈ old.saved, (b.denominator : ℝ) ≤ Dmax) :
    let top := sourceStageLiveWidthTop old.exponent η
    let budget := old.budget.extend r top
    let valid := SourceStageAnnotatedOutput old choice.outer exponent periodCap family density budget Dmax
      M U later.1 later.2 choice.slots choice.schedule.clock (choice.chamber.amplifier : ℤ)
    ∀ (link : SourceStageAdaptiveLink (ι := ℕ) old.state M U (old.budget.arity r top)
      (f.amp * later.1) (later.2 + later.1 * ((f.slots : ℤ) * f.step)) later.1 later.2 f.amp f.step),
      link.outer = choice.outer →
      link.guard = choice.guard →
      link.amplifier = (choice.chamber.amplifier : ℤ) →
      link.slots.card = choice.slots.card →
      (∃ encode : SourceStageVectorSlot choice.D top ↪ ℕ, link.slots = choice.slots.map encode ∧
        ∀ a, link.clock (encode a) = choice.schedule.clock a) →
      (∀ row t, t ∈ link.roster row → valid row t.2) →
      ∃ next : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
        next.state = link.next ∧ next.budget = budget ∧ next.exponent = exponent ∧
        next.periodCap = periodCap ∧ next.family = family ∧ next.density = density ∧
        next.timeRadius = choice.chamber.timeRadius ∧ next.phaseRadius = choice.chamber.phaseRadius ∧
        SourceStageAnnotatedLinkCertificate old next period η (old.budget.radiusCost r * η) Dmax f.slots link ∧
        Nonempty (SourceStagePlannedGuardCertificate old next η later f link) := by
  dsimp only
  intro link hOuter hGuard hAmp hSlotsCard hEncoding hValid
  obtain ⟨encode, hSlots, hClock⟩ := hEncoding
  let top := sourceStageLiveWidthTop old.exponent η
  let budget := old.budget.extend r top
  have hRef : ∀ b ∈ link.slots, ∃ ref : Fin r, ∀ i,
      |period i * (link.clock b i : ℝ) - period ref * (link.clock b ref : ℝ)| < Y ^ (-η) := by
    rw [hSlots]
    exact sourceStage_numbered_clock_reference period choice.slots choice.schedule.clock
      (fun a => a.1.row) encode hClock (fun a _ i => choice.schedule.phase_error a i)
  have hRoster : (sourceStageJointTerminalRoster link.roster).length ≤ budget.occurrences := by
    rw [sourceStageJointTerminalRoster_length]
    calc
      _ ≤ ∑ row : Fin r, (old.state.roster row).length * old.budget.arity r top :=
        Finset.sum_le_sum (fun row _ => link.length_bound row)
      _ = (sourceStageJointTerminalRoster old.state.roster).length * old.budget.arity r top := by
        rw [sourceStageJointTerminalRoster_length, Finset.sum_mul]
      _ ≤ budget.occurrences := Nat.mul_le_mul_right _ old.roster_bound
  obtain ⟨next, hState, hBudget, hExp, hPeriod, hFamily, hDensityEq, hTime, hPhase, hCert⟩ :=
    sourceStage_annotate_numbered_link old hY period η (old.budget.radiusCost r * η) Dmax f.slots
      link (by exact_mod_cast hOwn) choice.chamber hOuter hGuard hAmp choice.radius_loss
      (by rw [hSlotsCard]; exact choice.slots_bound) hRef budget hRoster exponent periodCap
      hExponent family density hDensity hDen
      (fun row t ht => by simpa only [hOuter] using (hValid row t ht).entry)
      (fun row t ht => by
        rw [hSlots, hOuter, hAmp]
        exact SourceStageDeferredStep.of_clockEncoding (hValid row t ht).deferred encode
          (fun a => congrFun (hClock a) row))
  let forms := sourceStageLiveGuards old.state (sourceStageLiveSeed time direction hdir old.state (fun e => (old.live e).data))
  have hCount : (∑ row : Fin r, (old.state.roster row).length) ≤ old.budget.occurrences := by
    simpa only [sourceStageJointTerminalRoster_length] using old.roster_bound
  have hRows := sourceStage_live_guard_count old.state
    (sourceStageLiveSeed time direction hdir old.state (fun e => (old.live e).data))
    old.budget.occurrences old.budget.rows hCount
    (fun e => by simpa only [Fintype.card_fin] using (old.live e).row_bound)
  have hForms : forms.card ≤ old.budget.guards := by
    apply hRows.trans
    unfold SourceForcingPrefixCapacity.guards SourceForcingPrefixCapacity.bases
    apply Nat.mul_le_mul_left
    rw [mul_comm (2 ^ old.budget.rows) old.budget.rows, Nat.mul_add, mul_one]
    omega
  exact ⟨next, hState, hBudget, hExp, hPeriod, hFamily, hDensityEq, hTime, hPhase, hCert,
    ⟨⟨forms, rfl, hForms, by omega, by omega, choice.chamber, hTime, hPhase, hOuter, hGuard, hAmp, choice.radius_loss⟩⟩⟩

end Erdos269Proof

end

/- Inlined local module SourceStageAnnotatedTrainedLink. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual spectral forecast and fitted replacement produce the numbered annotated source link. -/
namespace Erdos269Proof

open Filter

universe u


theorem PrimeForcingRankNumerics.eventually_sourceStage_annotated_trained_link
    {r d : ℕ} {κ a p : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high) (hr : 0 < r)
    (ha : 0 < a) (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit) :
    ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y, ∀ i : Fin R.stages.length,
      let η := R.stages[i.val]?.getD 0
      let later := sourceStageSuffixCaps ((R.labelPlan Y hY).drop (i.val + 1))
      let loss := R.radiusLossFrom (i.val + 1)
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        {P : Type u} (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ))
        [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
        (old : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W)),
      ∀ [DecidableEq (SourceStageLiveOccurrence old.state)]
        (period : Fin r → ℝ) (s : ℝ) (M U : ℕ) (f : SourceStageStepBounds)
        (choice : SourceStageLivePointwiseChoice time direction hdir old.state (fun e => (old.live e).data)
          period Y η old.exponent s old.timeRadius old.phaseRadius old.budget M U later f)
        (N nextF nextPeriod : ℝ),
      0 ≤ s → 0 < M → (U : ℝ) ≤ Y ^ p → 2 * (M : ℝ) ≤ Y ^ p →
      0 < sourceStageLiveOwnCap M U later f → 0 < sourceStageLiveScaleCap M later →
      0 ≤ nextF →
      SourceStagePlannedForwardBounds r Y old.exponent η p N nextF M U later f →
      let Dmax := sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p)
      (∀ b ∈ old.saved, (b.denominator : ℝ) ≤ Dmax) →
      old.periodCap * (Dmax * (4 * (M : ℝ) * (U : ℝ))) ≤ nextPeriod →
      let top := sourceStageLiveWidthTop old.exponent η
      ∃ link : SourceStageAdaptiveLink (ι := ℕ) old.state M U (old.budget.arity r top)
        (f.amp * later.1) (later.2 + later.1 * ((f.slots : ℤ) * f.step)) later.1 later.2 f.amp f.step,
      ∃ next : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W),
        next.state = link.next ∧ next.budget = old.budget.extend r top ∧ next.exponent = nextF ∧
        next.periodCap = nextPeriod ∧
        next.family = SourceStageLivePointwiseChoice.nextFamily old choice a loss ∧ next.density = Y ^ p ∧
        next.timeRadius = choice.chamber.timeRadius ∧ next.phaseRadius = choice.chamber.phaseRadius ∧
        SourceStageAnnotatedLinkCertificate old next period η (old.budget.radiusCost r * η) Dmax f.slots link ∧
        Nonempty (SourceStagePlannedGuardCertificate old next η later f link) := by
  have hη (i : Fin R.stages.length) : 0 < R.stages[i.val]?.getD 0 :=
    R.precision_pos _ (by simp)
  have hPackets := (eventually_all (ι := Fin R.stages.length)).mpr fun i =>
    eventually_sourceStage_chosen_trained_packet (r := r) (hη i)
  filter_upwards [hPackets, R.eventually_sourceStage_chosen_forecast ha hp₀ hp] with Y hPackets hForecast
  intro hY i
  dsimp only
  intro W _ time direction hdir P root _ old _ period s M U f choice N nextF nextPeriod
    hs hM hU hScaleBound hOwn hScale hNext hForward hDen hPeriod
  let η := R.stages[i.val]?.getD 0
  let loss := R.radiusLossFrom (i.val + 1)
  let later := sourceStageSuffixCaps ((R.labelPlan Y hY).drop (i.val + 1))
  let top := sourceStageLiveWidthTop old.exponent η
  let budget := old.budget.extend r top
  let Dmax := sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p)
  let family := SourceStageLivePointwiseChoice.nextFamily old choice a loss
  let valid := SourceStageLivePointwiseChoice.annotatedValid old choice a p loss nextF nextPeriod
  have hGate : old.budget.gateCap ≤ budget.gateCap := by
    unfold budget SourceForcingPrefixCapacity.extend SourceForcingPrefixCapacity.gateCap
    dsimp only
    omega
  have passive : choice.PassiveClient valid :=
    SourceStageAnnotatedOutput.passive old choice.outer nextF nextPeriod family (Y ^ p) budget Dmax
      M U later.1 later.2 choice.slots choice.schedule.clock (choice.chamber.amplifier : ℤ) hGate
  have active (e : SourceStageLiveOccurrence old.state) :
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W),
        roster.length ≤ old.budget.arity r top ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow e.rank ∧ valid e.row t.2) ∧
        ∀ x h m, choice.good x h m →
          sourceStagePacketSum choice.slots (fun S => e.chart.count x
            (h + m * sourceStageOffset (fun a => choice.schedule.clock a e.row) S)
            ((choice.chamber.amplifier : ℤ) * m)) = recursiveSourceRosterCount roster x h m := by
    obtain ⟨current⟩ := hForecast hY i hM hU hScaleBound choice e
    have client := SourceStageLivePointwiseChoice.annotated_trained_client old choice hr hY (hη i) hs
      hForward hPeriod e current
    exact hPackets i W time direction hdir old.state (fun e => (old.live e).data)
      period old.exponent s old.timeRadius old.phaseRadius old.budget M U later f choice e
      a p loss ((r.factorial : ℝ) * (Y ^ old.exponent) ^ r) N current (valid e.row) client
  obtain ⟨link, hOuter, hGuard, hAmp, hSlots, hEncode, hValid⟩ := choice.number_packets valid passive active
  have hYp := zero_lt_one.trans_le hY
  exact ⟨link, SourceStageLivePointwiseChoice.annotateLinkExact old hYp period choice hOwn hScale nextF nextPeriod
    Dmax hNext family (Y ^ p) (Real.rpow_pos_of_pos hYp _) hDen link hOuter hGuard hAmp hSlots hEncode hValid⟩

end Erdos269Proof

end

/- Inlined local module SourceStagePlannedNumberedStage. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Realize every reached initial segment using the actual chamber, fitted leaves and numbered clocks. -/
namespace Erdos269Proof.PrimeForcingRankNumerics

open Filter

universe u

variable {r d : ℕ} {κ a : ℝ} {F : List ℝ → ℝ}
  (R : PrimeForcingRankNumerics r d κ a (fun _ => 0) (fun pre => 2 * F pre + 3))

private theorem labeling_period_step {Y p : ℝ} (hY : 0 < Y) (i : ℕ) :
    labelingPeriod Y p i * Y ^ (2 * p) = labelingPeriod Y p (i + 1) := by
  unfold labelingPeriod
  rw [← Real.rpow_add hY]
  push_cast
  congr 1
  ring


theorem eventually_numbered_annotated_stage (hr : 0 < r) (ha : 0 < a)
    (hF : ∀ pre, 0 ≤ F pre) {p : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit)
    (period : Fin r → ℝ) (hperiod : ∀ j, 0 < period j) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ hY : 1 < Y, ∀ i : Fin R.stages.length,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        {P : Type u} (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ))
        (old : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W)),
      R.AnnotatedPrefix p i old →
      ∀ (M U : ℕ), 0 < M → 0 < U → (2 * (M : ℝ)) ≤ Y ^ p → (U : ℝ) ≤ Y ^ p →
      sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p) * (4 * (M : ℝ) * (U : ℝ)) ≤ Y ^ (2 * p) →
      ∀ N : ℝ, SourceStagePlannedForwardBounds r Y (F (R.stages.take i.val)) (R.labelingPrecision i) p
        N (F (R.stages.take (i.val + 1))) M U (R.labelingCaps Y hY.le (i.val + 1))
        (R.labelingStep Y hY.le i) →
      Nonempty (R.NumberedAnnotatedStage hY.le p period M U i old) := by
  classical
  filter_upwards [R.eventually_choose_annotated_stage hr hF hp₀ hp period hperiod,
    R.eventually_sourceStage_annotated_trained_link hr ha hp₀ hp] with Y hChoose hTrain
  intro hY i W _ time direction hdir P root old hOld M U hM hU hMpower hUpower hFactor N hForward
  let η := R.labelingPrecision i
  let pre := R.stages.take i.val
  let post := R.stages.drop (i.val + 1)
  let later := R.labelingCaps Y hY.le (i.val + 1)
  let f := R.labelingStep Y hY.le i
  let s := adaptiveScheduleCost (fun pre => (sourceForcingCapacity r R.bands (fun _ => 0)
    (fun pre => 2 * F pre + 3) pre).stageCost r) (pre ++ [η]) post + p
  have hη : 0 < η := R.precision_pos η (by simp [η, labelingPrecision, i.isLt])
  have hStage : R.stages = pre ++ η :: post := by
    calc
      _ = pre ++ R.stages.drop i.val := (List.take_append_drop _ _).symm
      _ = _ := by rw [List.drop_eq_getElem_cons i.isLt]; simp [post, η, labelingPrecision]
  have hs : 0 ≤ s := add_nonneg (R.stopped_label_exponents hp₀ hp pre post hStage).2.1 hp₀
  have hPlan : f = (R.labelingBudget i).plannedStep r (sourceStageLiveWidthTop (F pre) η)
      Y η hY.le hη.le := R.labelingStep_eq hY.le i.isLt
  have hSelected : Nonempty (SourceStageLivePointwiseChoice time direction hdir old.state
      (fun e => (old.live e).data) period Y η old.exponent s old.timeRadius old.phaseRadius old.budget
      M U later f) := by
    rw [hPlan]
    exact hChoose hY i W time direction hdir root old hOld.budget_eq hOld.exponent_eq hOld.period_eq.le
      M U hM hU hMpower hUpower
  obtain ⟨choice⟩ := hSelected
  have hLater : 1 ≤ later.1 ∧ 0 ≤ later.2 := sourceStage_suffix_caps_pos _
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  have hScale : 0 < sourceStageLiveScaleCap M later := by
    unfold sourceStageLiveScaleCap
    exact mul_pos (mul_pos (by decide) hM') (zero_lt_one.trans_le hLater.1)
  have hOwn : 0 < sourceStageLiveOwnCap M U later f := by
    unfold sourceStageLiveOwnCap sourceStageLiveBeforeCap
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hU' (mul_nonneg (mul_nonneg (by decide) hM'.le) hLater.2))
      (mul_nonneg hScale.le (mul_nonneg (Int.natCast_nonneg _) f.step_nonneg))
  have hPeriod : old.periodCap * (sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p) *
      (4 * (M : ℝ) * (U : ℝ))) ≤ labelingPeriod Y p (i.val + 1) := by
    rw [hOld.period_eq, ← labeling_period_step (zero_lt_one.trans hY) i.val]
    apply mul_le_mul_of_nonneg_left hFactor
    exact Real.rpow_nonneg (zero_lt_one.trans hY).le _
  have hForward' : SourceStagePlannedForwardBounds r Y old.exponent η p N
      (F (R.stages.take (i.val + 1))) M U later f := by
    rw [hOld.exponent_eq]
    exact hForward
  obtain ⟨link, next, hAdvance, hBudget, hExponent, hNextPeriod, hFamily, hDensity, hTime, hPhase,
      hCert, ⟨guard⟩⟩ :=
    hTrain hY.le i W time direction hdir root old period s M U f choice
      N (F (R.stages.take (i.val + 1))) (labelingPeriod Y p (i.val + 1))
      hs hM hUpower hMpower hOwn hScale (hF _) hForward' hOld.saved_den hPeriod
  have hBudget' : next.budget = R.labelingBudget (i.val + 1) := by
    rw [hBudget, hOld.budget_eq, hOld.exponent_eq, R.labelingBudget_succ i.isLt, labelingPrecision]
  have hFamily' : next.family = R.labelingFamily time direction hdir Y (i.val + 1)
      next.timeRadius next.phaseRadius := by
    rw [hTime, hPhase]
    exact hFamily
  have hLoss : old.budget.radiusCost r * η = R.labelingLoss i := by
    change old.budget.radiusCost r * η = (R.labelingBudget i).radiusCost r * η
    rw [hOld.budget_eq]
  exact ⟨⟨link, next, hAdvance,
    ⟨hBudget', hExponent, hNextPeriod, hDensity, hFamily', hCert.saved_den⟩, hLoss ▸ hCert, guard⟩⟩

end Erdos269Proof.PrimeForcingRankNumerics

end

/- Inlined local module SpectralPrimeActualAnnotatedRun. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The original normalized roster runs through the full actual source forecast at the same dyadic frame. -/
namespace Erdos269Proof

open Filter

noncomputable def PrimeForcingBudget.ActualAnnotatedRunAt
    {r d : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes)
    {denominator : ℤ} {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {F : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a (fun _ => 0) (fun pre => 2 * F pre + 3))
    (ratioKeyCap : ℕ) (h : ℝ) (n : ℕ) : Prop :=
  let period := mainRowPeriods (fun i => (S.labels i : ℕ))
  let X := spectralDyadic n
  let Y := X ^ τ
  ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
      X h H τ ℓ budget.μ (h * S.degree + budget.μ) S.cSpeed)
    (startup : SpectralPrimeSourceStartup S R budget.p budget.β ratioKeyCap Y frame),
  ∀ {A c₀ a₀ ν b : ℝ}
    {G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
      A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands}
    {cap : Finset ℤ} {B : ℤ} (initial : startup.NormalizedInitial G cap B (F [])),
    (∀ i : Fin R.stages.length, ∃ N : ℝ,
      SourceStagePlannedForwardBounds r Y (F (R.stages.take i.val)) (R.labelingPrecision i) budget.p
        N (F (R.stages.take (i.val + 1))) startup.M startup.setup.U (startup.caps (i.val + 1))
        (sourceStageStepAt startup.plan i.val)) →
    ∃ run : R.FullPlannedLabeling startup.large budget.p period startup.M startup.setup.U
        (integerColumnSpace frame.columns) frame.time frame.speed frame.reference_time_speed initial.root,
      run.path 0 = initial.state ∧ (∀ i ≤ r + 1, R.AnnotatedPrefix budget.p i (run.path i)) ∧
      Nonempty (∀ i : Fin (r + 1),
        SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
          (R.labelingPrecision i) (R.labelingCaps Y startup.large (i.val + 1))
          (R.labelingStep Y startup.large i) (run.link i)) ∧
      ∀ (row : Fin r) (c : ℤ) (k : ℕ) (raw : SourceStageRawChart frame.lattice k),
        (c, .continued k raw) ∉ (run.path (r + 1)).state.roster row

theorem PrimeForcingBudget.eventually_dyadic_actual_annotated_run
    {r d : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes)
    {denominator : ℤ} {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {F : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a (fun _ => 0) (fun pre => 2 * F pre + 3))
    (hr : 0 < r) (hF : ∀ pre, 0 ≤ F pre) (hp : budget.p ≤ R.densityLimit)
    {h : ℝ} (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (ratioKeyCap : ℕ) :
    ∀ᶠ n : ℕ in atTop, budget.ActualAnnotatedRunAt S (F := F) R ratioKeyCap h n := by
  let period := mainRowPeriods (fun i => (S.labels i : ℕ))
  have hperiod (j : Fin r) : 0 < period j := by
    change 0 < Real.log (S.labels j : ℕ)
    exact Real.log_pos (by exact_mod_cast (S.prime _ (S.labels j).property).one_lt)
  have hStage := PrimeForcingRankNumerics.eventually_numbered_annotated_stage.{0}
    R hr budget.a_pos hF budget.p_pos.le hp period hperiod
  have hDyadic := spectralDyadic_rpow_tendsto hτ
  have hCaps := budget.eventually_dyadic_source_root_caps S R hτ hh hcap hp ratioKeyCap
  have hStages := hDyadic.eventually hStage
  have hLarge : ∀ᶠ n : ℕ in atTop, 1 < spectralDyadic n ^ τ :=
    hDyadic.eventually (eventually_gt_atTop (1 : ℝ))
  refine (hStages.and (hLarge.and hCaps)).mono ?_
  rintro n ⟨hStage, hLarge, hCaps⟩
  unfold PrimeForcingBudget.ActualAnnotatedRunAt
  intro periodAt X Y frame startup A c₀ a₀ ν b G cap B initial hForward
  obtain ⟨_, _, _, hFactor, _⟩ := hCaps frame startup
  refine initial.assemble_full_annotated_run period ?_
  intro i old hOld
  obtain ⟨N, hN⟩ := hForward i
  exact hStage hLarge i (integerColumnSpace frame.columns) frame.time frame.speed
    frame.reference_time_speed initial.root old hOld startup.M startup.setup.U startup.M_pos
    (zero_lt_one.trans_le startup.short_pos) startup.band_power startup.short_power hFactor N hN

end Erdos269Proof

end

/- Inlined local module SpectralPrimeAnnotatedDriver. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A single actual annotated run supplies every stage input to the final frame proof. -/
namespace Erdos269Proof

open Filter

noncomputable section

def SpectralPrimeFixedForcing.AnnotatedFinishAt
    {r d : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes) (denominator : ℤ)
    {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {F₀ : ℝ} (inputDegree outputDegree : ℕ)
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a
      (fun _ => 0) (sourceStageRootHistoryHigh r inputDegree outputDegree F₀))
    (h : ℝ) (n : ℕ) : Prop :=
  let ratioCap := R.terminalCapacity.ratioKeyCap r R.bands (r + 1)
  let speed := ‖WithLp.toLp 2 (spectralReciprocals (fun i => (S.labels i : ℕ)))‖ + (r : ℝ) * S.cSpeed
  let COrd := MainPrimeOrientedRoster.initialOrdinaryCoefficient r R.bands S.A S.Q S.Q S.Q⁻¹ (speed + 2)
  let X := spectralDyadic n
  let Y := X ^ τ
  let a := budget.a
  let η := a / (100 * ((S.κ : ℝ) + 1))
  let c₀ := η / (100 * (r : ℝ))
  let a₀ := a - η / (4 * (d : ℝ))
  let ν := (d : ℝ) * a - η
  let b := ((d : ℝ) + 1) * a
  let period := mainRowPeriods (fun i => (S.labels i : ℕ))
  ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
    X h H τ ℓ budget.μ (h * S.degree + budget.μ) S.cSpeed),
    frame.phaseRank = d → frame.ForcingMesh a S.C budget.β →
    ∀ (start : SpectralPrimeSourceStartup S R budget.p budget.β ratioCap Y frame)
      (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
        S.A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands)
      (initial : start.NormalizedInitial G (forcingInitialOrdinaryCap COrd Y) ⌈COrd * Y⌉ F₀)
      (run : R.FullPlannedLabeling start.large budget.p period start.M start.setup.U
        (integerColumnSpace frame.columns) frame.time frame.speed frame.reference_time_speed initial.root),
    run.path 0 = initial.state →
    (∀ i ≤ r + 1, R.AnnotatedPrefix budget.p i (run.path i)) →
    (∀ i : Fin (r + 1),
      SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
        (R.labelingPrecision i) (R.labelingCaps Y start.large (i.val + 1))
        (R.labelingStep Y start.large i) (run.link i)) →
    (∀ (row : Fin r) (c : ℤ) (k : ℕ) (raw : SourceStageRawChart frame.lattice k),
      (c, .continued k raw) ∉ (run.path (r + 1)).state.roster row) →
    ∃ (I : Type) (inst : Fintype I),
      Nonempty (@PrefixForcingSample (S.P : Set ℕ) I inst denominator)

theorem SpectralPrimeFixedForcing.frame_packet_of_annotated_run
    {r d : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes) (denominator : ℤ)
    {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {F₀ : ℝ} (inputDegree outputDegree : ℕ)
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a
      (fun _ => 0) (sourceStageRootHistoryHigh r inputDegree outputDegree F₀))
    {h : ℝ} (hr : 0 < r) (hF₀ : 0 ≤ F₀) (hp : budget.p ≤ R.densityLimit)
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (finish : ∀ᶠ n : ℕ in atTop,
      S.AnnotatedFinishAt denominator budget inputDegree outputDegree R h n) :
    S.FramePacketConstruction denominator budget inputDegree outputDegree R h := by
  let F := sourceStagePhysicalForwardExponent r inputDegree outputDegree F₀
  let ratioCap := R.terminalCapacity.ratioKeyCap r R.bands (r + 1)
  have hF (pre : List ℝ) : 0 ≤ F pre := sourceStagePhysicalForwardExponent_nonneg hF₀ pre
  have hRun := budget.eventually_dyadic_actual_annotated_run S (F := F) R hr hF hp hτ hh hcap ratioCap
  unfold SpectralPrimeFixedForcing.FramePacketConstruction
  refine (hRun.and finish).mono ?_
  rintro n ⟨hRun, hFinish⟩
  unfold SpectralPrimeFixedForcing.FramePacketAt
  intro _ _ _ _ X Y a η c₀ a₀ ν b frame hRank hMesh start G initial hForward
  obtain ⟨run, hRoot, hPrefix, ⟨guards⟩, hFinal⟩ :=
    hRun frame start initial (fun i => ⟨_, hForward i⟩)
  exact hFinish frame hRank hMesh start G initial run hRoot hPrefix guards hFinal

end
end Erdos269Proof

end

/- Inlined local module SourceStageTerminalRosterProfileBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Apply the saved-profile budget to the actual final terminal roster. -/
namespace Erdos269Proof

variable {X E P₀ P₁ L : Type*} [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
variable {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}
variable {roster : RecursiveSourceRoster X}

namespace SourceStageTerminalRosterData

variable (D : SourceStageTerminalRosterData point root saved roster)

theorem card_index_le (rank : ℕ) : Fintype.card (D.Index rank) ≤ (sourceStageTerminalRoster roster).length := by
  simpa only [Fintype.card_fin] using
    (Fintype.card_le_of_injective (α := D.Index rank) Subtype.val Subtype.coe_injective)

theorem card_indices :
    Fintype.card (D.Index 0) + Fintype.card (D.Index 1) = (sourceStageTerminalRoster roster).length := by
  let e : D.Index 1 ≃ {j : Fin (sourceStageTerminalRoster roster).length // ¬ (D j).rank = 0} :=
    Equiv.subtypeEquivRight (fun j => by have := (D j).small; omega)
  let e' : D.Index 0 ⊕ D.Index 1 ≃ Fin (sourceStageTerminalRoster roster).length :=
    (Equiv.sumCongr (Equiv.refl (D.Index 0)) e).trans (Equiv.sumCompl (fun j => (D j).rank = 0))
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr e'

theorem shape_length_eq {rank : ℕ} (j : D.Index rank) :
    (D.shapes rank j).length = (D j.1).certificate.shapes.length := by
  obtain ⟨i, hi⟩ := j
  cases hi
  rfl

variable (own scale : L → ℤ)

theorem family_gate_length (rank : ℕ) (j : D.Index rank × L) :
    ((D.family own scale rank).chart j).gates.length = (D j.1.1).certificate.shapes.length :=
  ((D.tableCertificate j.1).gates_match (own j.2) (scale j.2)).length_eq.trans (D.shape_length_eq j.1)

variable [Fintype L] [DecidableEq L]


theorem profile_card_bound [FiniteDimensional ℝ E] [Fintype P₀] [Fintype P₁] [DecidableEq P₀] [DecidableEq P₁]
    [∀ p, Fintype (X ⧸ sourceStageTerminalMixedPeriods root saved p)]
    (d entryCap gateCap maskCap U : ℕ) {Dmax : ℝ} (hDmax : 1 ≤ Dmax)
    (hd : Module.finrank ℝ E ≤ d) (hmask : Fintype.card (P₀ ⊕ P₁) ≤ maskCap)
    (hcosets : ∀ p, (Fintype.card (X ⧸ sourceStageTerminalMixedPeriods root saved p) : ℝ) ≤ Dmax ^ d)
    (hentry : roster.length ≤ entryCap)
    (hgates : ∀ j, (D j).certificate.shapes.length ≤ gateCap) (hlabels : Fintype.card L ≤ U) :
    let K := entryCap * gateCap
    let T := entryCap * (gateCap + gateCap ^ 2)
    let C : ℝ := (d + 2) * (2 * (T : ℝ) + 1) ^ (d + 1) * (8 * ((T : ℝ) + 2) ^ 2) ^ K
    (Fintype.card (D.Profile own scale) : ℝ) ≤
      C * ((U : ℝ) + 1) ^ (d + 1 + 2 * K) * Dmax ^ (d * maskCap) := by
  dsimp only
  have hterminal : (sourceStageTerminalRoster roster).length ≤ entryCap :=
    (List.length_filter_le _ _).trans hentry
  have hlabel : Fintype.card (D.Index 0 × L) + Fintype.card (D.Index 1 × L) ≤ entryCap * U := by
    rw [Fintype.card_prod, Fintype.card_prod, ← Nat.add_mul, D.card_indices]
    exact Nat.mul_le_mul hterminal hlabels
  have hkeys : Fintype.card (SourceStageTerminalShapeKey (D.shapes 1)) ≤ entryCap * gateCap := by
    have hshape (j : D.Index 1) : (D.shapes 1 j).length ≤ gateCap := by
      rw [D.shape_length_eq]
      exact hgates j.1
    exact (sourceStageTerminalShapeKey_card_le (D.shapes 1) hshape).trans
      (Nat.mul_le_mul_right _ ((D.card_index_le 1).trans hterminal))
  obtain ⟨hraw, hgate⟩ := sourceStageTerminalTest_label_budget (D.family own scale 0) (D.family own scale 1)
    entryCap gateCap U hlabel
    (fun j => (D.family_gate_length own scale 0 j).trans_le (hgates j.1.1))
    (fun j => (D.family_gate_length own scale 1 j).trans_le (hgates j.1.1))
  exact sourceStageTerminalProfile_short_label_bound (D.family own scale 0) (D.family own scale 1)
    (sourceStageTerminalMixedPeriods root saved) (D.gateKey own scale)
    d maskCap (entryCap * gateCap) (entryCap * (gateCap + gateCap ^ 2)) U
    hDmax hd hmask hkeys hcosets hraw hgate

end SourceStageTerminalRosterData

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingTerminalProfile. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual terminal profile counts both root and fitted mask periods. -/

namespace Erdos269Proof

open Filter

universe u

structure ForcingSavedTerminalData {G E : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
    (point : G →+ E) where
  ZeroIndex : Type u
  OneIndex : Type u
  RootIndex : Type u
  SavedIndex : Type u
  RoundIndex : Type u
  [zeroFintype : Fintype ZeroIndex]
  [oneFintype : Fintype OneIndex]
  [rootFintype : Fintype RootIndex]
  [savedFintype : Fintype SavedIndex]
  [roundFintype : Fintype RoundIndex]
  [zeroDecidableEq : DecidableEq ZeroIndex]
  [oneDecidableEq : DecidableEq OneIndex]
  [rootDecidableEq : DecidableEq RootIndex]
  [savedDecidableEq : DecidableEq SavedIndex]
  [roundDecidableEq : DecidableEq RoundIndex]
  zero : SourceStageTerminalFamily ZeroIndex point 0
  one : SourceStageTerminalFamily OneIndex point 1
  root : RootIndex → Submodule ℤ ((G × ℤ) × ℤ)
  saved : SavedIndex → SourceStageSavedMaskBase G
  rootFinite : ∀ i, Finite (G ⧸ sourceRootTerminalBasePeriod (root i))
  roundKey : one.Gate → RoundIndex
  roundSlope : RoundIndex → E →ₗ[ℝ] ℝ

namespace ForcingSavedTerminalData

variable {G E : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
variable {point : G →+ E} (data : ForcingSavedTerminalData.{u} point)

noncomputable abbrev period := sourceStageTerminalMixedPeriods data.root data.saved

noncomputable abbrev Profile :=
  letI := data.zeroFintype
  letI := data.oneFintype
  letI := data.zeroDecidableEq
  letI := data.oneDecidableEq
  SourceStageTerminalProfile data.zero data.one data.period data.roundKey

noncomputable def profile (x : G) : data.Profile :=
  letI := data.zeroFintype
  letI := data.oneFintype
  letI := data.zeroDecidableEq
  letI := data.oneDecidableEq
  sourceStageTerminalProfile data.zero data.one data.period data.roundKey data.roundSlope x

noncomputable def quotientFintype [Module.Free ℤ G] [Module.Finite ℤ G] :
    ∀ i, Fintype (G ⧸ data.period i) :=
  sourceStageTerminalMixedPeriods_quotientFintype data.root data.saved data.rootFinite

noncomputable def profileFintype [Module.Free ℤ G] [Module.Finite ℤ G] : Fintype data.Profile := by
  letI := data.zeroFintype
  letI := data.oneFintype
  letI := data.zeroDecidableEq
  letI := data.oneDecidableEq
  letI := data.rootFintype
  letI := data.savedFintype
  letI := data.roundFintype
  letI := data.rootDecidableEq
  letI := data.savedDecidableEq
  letI := data.roundDecidableEq
  letI := data.quotientFintype
  dsimp only [Profile]
  infer_instance

structure Bounded [FiniteDimensional ℝ E] (Y p rootCoeff : ℝ)
    (entryCap gateCap maskCap steps maxSlots U : ℕ) : Prop where
  root_index : ∀ i, (Nat.card (G ⧸ sourceRootTerminalBasePeriod (data.root i)) : ℝ) ≤ rootCoeff * Y ^ p
  saved_denominator : ∀ i, ((data.saved i).denominator : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ E) (Y ^ p)
  period_count :
    letI := data.rootFintype
    letI := data.savedFintype
    Fintype.card (data.RootIndex ⊕ data.SavedIndex) ≤ maskCap
  round_count : @Fintype.card data.RoundIndex data.roundFintype ≤ entryCap * gateCap
  label_count : @Fintype.card data.ZeroIndex data.zeroFintype + @Fintype.card data.OneIndex data.oneFintype ≤
    (entryCap * 2 ^ (steps * maxSlots)) * U
  zero_gates : ∀ i, (data.zero.chart i).gates.length ≤ gateCap
  one_gates : ∀ i, (data.one.chart i).gates.length ≤ gateCap

end ForcingSavedTerminalData

noncomputable def forcingTerminalIndexCoefficient (d : ℕ) (rootCoeff : ℝ) : ℝ :=
  max rootCoeff ((2 + (d : ℝ)) ^ d * (2 : ℝ) ^ d)

noncomputable def forcingTerminalProfileCoefficient (d entryCap gateCap steps maxSlots : ℕ) : ℝ :=
  let T : ℕ := (entryCap * 2 ^ (steps * maxSlots)) * (gateCap + gateCap ^ 2)
  let K : ℕ := entryCap * gateCap
  (d + 2) * (2 * (T : ℝ) + 1) ^ (d + 1) * (8 * ((T : ℝ) + 2) ^ 2) ^ K

theorem ForcingSavedTerminalData.card_profile_bound {G E : Type*} [AddCommGroup G]
    [Module.Free ℤ G] [Module.Finite ℤ G] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {point : G →+ E} (data : ForcingSavedTerminalData.{u} point)
    {Y p rootCoeff : ℝ} {d entryCap gateCap maskCap steps maxSlots U : ℕ}
    (hY : 1 ≤ Y) (hp : 0 ≤ p) (hd : 0 < d) (hE : Module.finrank ℝ E ≤ d) (hG : Module.finrank ℤ G ≤ d)
    (h : data.Bounded Y p rootCoeff entryCap gateCap maskCap steps maxSlots U) :
    (@Fintype.card data.Profile data.profileFintype : ℝ) ≤
      forcingTerminalProfileCoefficient d entryCap gateCap steps maxSlots *
        ((U : ℝ) + 1) ^ (d + 1 + 2 * (entryCap * gateCap)) *
        (forcingTerminalIndexCoefficient d rootCoeff * Y ^ p) ^ (d * maskCap) := by
  letI := data.zeroFintype
  letI := data.oneFintype
  letI := data.zeroDecidableEq
  letI := data.oneDecidableEq
  letI := data.rootFintype
  letI := data.savedFintype
  letI := data.roundFintype
  letI := data.rootDecidableEq
  letI := data.savedDecidableEq
  letI := data.roundDecidableEq
  letI := data.quotientFintype
  let CD : ℝ := (2 + (d : ℝ)) ^ d * (2 : ℝ) ^ d
  let F : ℝ := forcingTerminalIndexCoefficient d rootCoeff
  let Dmax := F * Y ^ p
  have hC : 1 ≤ CD := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])) (one_le_pow₀ (by norm_num))
  have hD : 1 ≤ Dmax := one_le_mul_of_one_le_of_one_le (hC.trans (le_max_right _ _)) (Real.one_le_rpow hY hp)
  have hpow : 0 ≤ Y ^ p := Real.rpow_nonneg (zero_le_one.trans hY) _
  have hRoot (i : data.RootIndex) : (Nat.card (G ⧸ sourceRootTerminalBasePeriod (data.root i)) : ℝ) ≤ Dmax :=
    (h.root_index i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  have hSaved (i : data.SavedIndex) : ((data.saved i).denominator : ℝ) ≤ Dmax :=
    ((h.saved_denominator i).trans (sourceStageIndexCap_le_of_density hE le_rfl hpow)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)
  have hcoset := sourceStageTerminalMixedPeriods_coset_bound data.root data.saved hG hd hD hRoot hSaved
  let J := entryCap * 2 ^ (steps * maxSlots)
  obtain ⟨hRaw, hGate⟩ := sourceStageTerminalTest_label_budget data.zero data.one J gateCap U
    h.label_count h.zero_gates h.one_gates
  exact sourceStageTerminalProfile_short_label_bound data.zero data.one data.period data.roundKey
    d maskCap (entryCap * gateCap) (J * (gateCap + gateCap ^ 2)) U hD hE h.period_count h.round_count
    hcoset hRaw hGate

theorem eventually_forcing_terminal_profile_power (d entryCap gateCap maskCap steps maxSlots : ℕ)
    {Cshort shortPower p profileExponent rootCoeff : ℝ} (hShort : 0 ≤ Cshort)
    (hSlack : ((d * maskCap : ℕ) : ℝ) * p < profileExponent) :
    ∀ᶠ Y : ℝ in atTop, ∀ (N : ℝ) (U : ℕ),
      (U : ℝ) + 1 ≤ Cshort * (Real.log Y) ^ shortPower →
      N ≤ forcingTerminalProfileCoefficient d entryCap gateCap steps maxSlots *
        ((U : ℝ) + 1) ^ (d + 1 + 2 * (entryCap * gateCap)) *
        (forcingTerminalIndexCoefficient d rootCoeff * Y ^ p) ^ (d * maskCap) →
      N ≤ Y ^ profileExponent := by
  have hC : 0 ≤ forcingTerminalProfileCoefficient d entryCap gateCap steps maxSlots := by
    dsimp only [forcingTerminalProfileCoefficient]
    positivity
  have hD : 0 ≤ forcingTerminalIndexCoefficient d rootCoeff :=
    (show 0 ≤ (2 + (d : ℝ)) ^ d * (2 : ℝ) ^ d by positivity).trans (le_max_right _ _)
  filter_upwards [eventually_sourceStageTerminalProfile_absorb_short_labels (d + 1 + 2 * (entryCap * gateCap))
    (d * maskCap) hC hShort hD hSlack] with Y hY
  exact fun N U => hY N ((U : ℝ) + 1) (by positivity)

namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
variable (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)

noncomputable abbrev terminalPoint : frame.lattice →+ integerColumnSpace frame.columns :=
  frame.lattice.subtype.toAddMonoidHom

theorem integral_rank_le : Module.finrank ℤ frame.lattice ≤ r :=
  ((ZLattice.rank ℝ frame.lattice).trans frame.ambient_rank).le.trans frame.dimension_le

end PrimeSpectralMeshFrame

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalConsumer. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Feed the joint profile of the actual terminal roster into same-multiplier corner selection. -/
namespace Erdos269Proof

theorem card_sourceStageShortLabel (U : ℕ) : Fintype.card (SourceStageShortLabel U) = U := by
  change Fintype.card (↥(Finset.Icc (-(U : ℤ)) (-1))) = U
  rw [Fintype.card_coe]
  simp [Int.card_Icc]

namespace SourceStageTerminalRosterData

variable {G E : Type*} {P₀ P₁ : Type}
    [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
    [Fintype P₀] [Fintype P₁] [DecidableEq P₀] [DecidableEq P₁]
    {point : G →+ E} {root : P₀ → Submodule ℤ ((G × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase G}
    {roster : RecursiveSourceRoster G}
    (D : SourceStageTerminalRosterData point root saved roster)

noncomputable def forcingSavedTerminalData (U μ : ℕ)
    (hFinite : ∀ i, Finite (G ⧸ sourceRootTerminalBasePeriod (root i))) :
    ForcingSavedTerminalData.{0} point where
  ZeroIndex := D.Index 0 × SourceStageShortLabel U
  OneIndex := D.Index 1 × SourceStageShortLabel U
  RootIndex := P₀
  SavedIndex := P₁
  RoundIndex := SourceStageTerminalShapeKey (D.shapes 1)
  zero := D.family (fun l : SourceStageShortLabel U => l.1) (fun _ => (μ : ℤ)) 0
  one := D.family (fun l : SourceStageShortLabel U => l.1) (fun _ => (μ : ℤ)) 1
  root := root
  saved := saved
  rootFinite := hFinite
  roundKey := D.gateKey (fun l : SourceStageShortLabel U => l.1) (fun _ => (μ : ℤ))
  roundSlope := D.roundLinear

theorem forcingSavedTerminalData_profile (U μ : ℕ)
    (hFinite : ∀ i, Finite (G ⧸ sourceRootTerminalBasePeriod (root i))) (x : G) :
    (D.forcingSavedTerminalData U μ hFinite).profile x = D.shortProfile U μ x := rfl


theorem forcingSavedTerminalData_bounded [FiniteDimensional ℝ E] (U μ : ℕ)
    (hFinite : ∀ i, Finite (G ⧸ sourceRootTerminalBasePeriod (root i)))
    (Y p rootCoeff : ℝ) (entryCap gateCap maskCap steps maxSlots : ℕ)
    (hRoot : ∀ i, (Nat.card (G ⧸ sourceRootTerminalBasePeriod (root i)) : ℝ) ≤ rootCoeff * Y ^ p)
    (hSaved : ∀ i, ((saved i).denominator : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ E) (Y ^ p))
    (hPeriods : Fintype.card P₀ + Fintype.card P₁ ≤ maskCap)
    (hEntry : roster.length ≤ entryCap)
    (hGates : ∀ j, (D j).certificate.shapes.length ≤ gateCap) :
    (D.forcingSavedTerminalData U μ hFinite).Bounded Y p rootCoeff entryCap gateCap maskCap steps maxSlots U := by
  have hterminal : (sourceStageTerminalRoster roster).length ≤ entryCap :=
    (List.length_filter_le _ _).trans hEntry
  have hShape (j : D.Index 1) : (D.shapes 1 j).length ≤ gateCap :=
    (D.shape_length_eq j).trans_le (hGates j.1)
  have hKey : Fintype.card (SourceStageTerminalShapeKey (D.shapes 1)) ≤ entryCap * gateCap :=
    (sourceStageTerminalShapeKey_card_le (D.shapes 1) hShape).trans
      (Nat.mul_le_mul_right _ ((D.card_index_le 1).trans hterminal))
  have hLabel : Fintype.card (D.Index 0 × SourceStageShortLabel U) +
      Fintype.card (D.Index 1 × SourceStageShortLabel U) ≤ (entryCap * 2 ^ (steps * maxSlots)) * U := by
    rw [Fintype.card_prod, Fintype.card_prod, card_sourceStageShortLabel, ← Nat.add_mul, D.card_indices]
    apply Nat.mul_le_mul_right
    exact hterminal.trans (Nat.le_mul_of_pos_right entryCap (by positivity))
  have hPeriods' : Fintype.card (P₀ ⊕ P₁) ≤ maskCap := by
    simpa only [Fintype.card_sum] using hPeriods
  exact ⟨hRoot, hSaved, hPeriods', hKey, hLabel,
    fun j => (D.family_gate_length (fun l : SourceStageShortLabel U => l.1) (fun _ => (μ : ℤ)) 0 j).trans_le
      (hGates j.1.1),
    fun j => (D.family_gate_length (fun l : SourceStageShortLabel U => l.1) (fun _ => (μ : ℤ)) 1 j).trans_le
      (hGates j.1.1)⟩

end SourceStageTerminalRosterData

end Erdos269Proof

end

/- Inlined local module SourceStageAnnotatedTerminalData. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Terminal data are built directly on the actual annotated roster and its saved masks. -/
namespace Erdos269Proof.SourceStageAnnotatedState

variable {r : ℕ} {P : Type} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W}
  (stage : SourceStageAnnotatedState W time direction hdir Y root arithmetic)

noncomputable def terminalRosterData :
    SourceStageTerminalRosterData (sourceStageLatticePoint W) root (fun j : stage.saved => j.1)
      (sourceStageJointTerminalRoster stage.state.roster) := by
  classical
  exact sourceStageJointTerminalRosterData_of_certified stage.state.roster (fun row t ht =>
    RecursiveSourceChart.HasProfileRegistry.terminal (stage.profile row t ht))

theorem terminalRosterData_gate_count
    (j : Fin (sourceStageTerminalRoster (sourceStageJointTerminalRoster stage.state.roster)).length) :
    (stage.terminalRosterData j).certificate.shapes.length ≤ stage.budget.gateCap := by
  let combined := sourceStageJointTerminalRoster stage.state.roster
  let terminal := sourceStageTerminalRoster combined
  let t := terminal.get j
  have ht : t ∈ combined := (List.mem_filter.mp (List.get_mem terminal j)).1
  obtain ⟨row, hrow⟩ := (mem_sourceStageJointTerminalRoster _ _).mp ht
  have h := stage.entries row t hrow
  let entry := stage.terminalRosterData j
  rw [show t.2 = .terminal entry.rank entry.small entry.table from entry.chart_eq] at h
  exact (entry.certificate.gates_match 0 0).length_eq.symm.trans_le h.2

variable [Fintype P] [DecidableEq P] [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]

noncomputable def forcingSavedTerminalData (U μ : ℕ)
    (hFinite : ∀ i, Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i))) :
    ForcingSavedTerminalData.{0} (sourceStageLatticePoint W) :=
  stage.terminalRosterData.forcingSavedTerminalData U μ hFinite

theorem forcingSavedTerminalData_profile (U μ : ℕ)
    (hFinite : ∀ i, Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i)))
    (x : witnessIntegerLattice W) :
    (stage.forcingSavedTerminalData U μ hFinite).profile x = stage.terminalRosterData.shortProfile U μ x := rfl

theorem forcingSavedTerminalData_bounded (U μ : ℕ)
    (hFinite : ∀ i, Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i)))
    (pExp rootCoeff : ℝ) (entryCap gateCap maskCap : ℕ)
    (hRoot : ∀ i, (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i)) : ℝ) ≤ rootCoeff * Y ^ pExp)
    (hSaved : ∀ b ∈ stage.saved, (b.denominator : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ W) (Y ^ pExp))
    (hMask : Fintype.card P + stage.saved.card ≤ maskCap)
    (hEntry : (sourceStageJointTerminalRoster stage.state.roster).length ≤ entryCap)
    (hGate : stage.budget.gateCap ≤ gateCap) :
    (stage.forcingSavedTerminalData U μ hFinite).Bounded Y pExp rootCoeff entryCap gateCap maskCap 0 0 U :=
  stage.terminalRosterData.forcingSavedTerminalData_bounded U μ hFinite Y pExp rootCoeff entryCap gateCap maskCap
    0 0 hRoot (fun j => hSaved j.1 j.2)
    (by simpa only [Fintype.card_coe] using hMask) hEntry (fun j => (stage.terminalRosterData_gate_count j).trans hGate)

end Erdos269Proof.SourceStageAnnotatedState

end

/- Inlined local module SourceStageAnnotatedOutputs. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The reached stages export their exact saved occurrences for the multiplier and terminal samplers. -/

namespace Erdos269Proof

open scoped BigOperators

namespace SourceStageAnnotatedState

variable {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W}
  (stage : SourceStageAnnotatedState W time direction hdir Y root arithmetic)

theorem terminal_gate_cap (row : Fin r) (entry : ℤ × RecursiveSourceChart (witnessIntegerLattice W))
    (he : entry ∈ stage.state.roster row)
    {k : ℕ} {small : k ≤ 1} {table : ℤ → ℤ → SourceStageRawChart (witnessIntegerLattice W) k}
    (hChart : entry.2 = .terminal k small table) :
    (table 0 0).gates.length ≤ stage.budget.gateCap := by
  have h := stage.entries row entry he
  rw [hChart] at h
  exact h.2

end SourceStageAnnotatedState

namespace SourceStageAnnotatedRun

variable {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W}
  {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  {period : Fin r → ℝ} {precision loss : ℕ → ℝ} {Dmax : ℝ} {slotCap : ℕ → ℕ}
  (run : SourceStageAnnotatedRun W time direction hdir Y root arithmetic steps M U arity scaleCap shiftCap
    ampCap stepCap period precision loss Dmax slotCap)

theorem saved_den_at {i : ℕ} (hi : 0 < i) (hb : i ≤ steps) :
    ∀ b ∈ (run.path i).saved, (b.denominator : ℝ) ≤ Dmax := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (run.certify ⟨j, Nat.lt_of_succ_le hb⟩).saved_den

theorem processed_eq {n : ℕ} (hn : n ≤ steps) :
    (run.path n).processed = (run.path 0).processed +
      ∑ i ∈ Finset.range n, (sourceStageJointTerminalRoster (run.path (i + 1)).state.roster).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcert := (run.certify ⟨n, Nat.lt_of_succ_le hn⟩).processed_eq
    have hstate := run.advance ⟨n, Nat.lt_of_succ_le hn⟩
    change (run.path (n + 1)).processed = (run.path n).processed +
      (sourceStageJointTerminalRoster (run.link ⟨n, Nat.lt_of_succ_le hn⟩).roster).length at hcert
    rw [hcert, ih (Nat.le_of_succ_le hn), Finset.sum_range_succ, hstate, SourceStageAdaptiveLink.next]
    simp only [add_assoc]

theorem saved_card_bound (hArity : 1 ≤ arity) {n : ℕ} (hn : n ≤ steps) :
    (run.path n).saved.card ≤ (run.path 0).processed +
      n * ((sourceStageJointTerminalRoster (run.path 0).state.roster).length * arity ^ n) := by
  classical
  apply (run.path n).saved_le_processed.trans
  rw [run.processed_eq hn]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ Finset.range n, ((sourceStageJointTerminalRoster (run.path 0).state.roster).length * arity ^ n) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := Nat.le_of_lt_succ (Nat.succ_lt_succ (Finset.mem_range.mp hi))
      have hBound := run.trace.joint_roster_length_le (hin.trans hn)
      exact hBound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (zero_lt_one.trans_le hArity) hin))
    _ = _ := by simp

end SourceStageAnnotatedRun

end Erdos269Proof

end

/- Inlined local module SourceStageActualTerminalBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual final roster and one common registry supply all short-label profiles uniformly in the multiplier. -/
namespace Erdos269Proof

open scoped BigOperators

section JointBounded

variable {E : Type*} {G R P : Type}
    [AddCommGroup G] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype R] [Fintype P] [DecidableEq P] [DecidableEq (SourceStageSavedMaskBase G)]
    {point : G →+ E} {root : P → Submodule ℤ ((G × ℤ) × ℤ)}

theorem exists_forcingSavedTerminalData_of_registry
    (roster : R → RecursiveSourceRoster G) (saved : Finset (SourceStageSavedMaskBase G))
    (hValid : ∀ row t, t ∈ roster row → t.2.HasProfileRegistry point root saved)
    (U entryCap gateCap maskCap steps maxSlots : ℕ) (Y p rootCoeff : ℝ)
    (hFinite : ∀ i, Finite (G ⧸ sourceRootTerminalBasePeriod (root i)))
    (hRoot : ∀ i, (Nat.card (G ⧸ sourceRootTerminalBasePeriod (root i)) : ℝ) ≤ rootCoeff * Y ^ p)
    (hSaved : ∀ b ∈ saved, (b.denominator : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ E) (Y ^ p))
    (hMasks : Fintype.card P + saved.card ≤ maskCap)
    (hEntry : (∑ row, (roster row).length) ≤ entryCap)
    (hGate : ∀ row t, t ∈ roster row → ∀ (k : ℕ) (small : k ≤ 1) (table : ℤ → ℤ → SourceStageRawChart G k),
      t.2 = .terminal k small table → (table 0 0).gates.length ≤ gateCap) :
    ∃ D : SourceStageTerminalRosterData point root (fun j : saved => j.1) (sourceStageJointTerminalRoster roster),
      ∀ μ : ℕ, (D.forcingSavedTerminalData U μ hFinite).Bounded Y p rootCoeff entryCap gateCap
        maskCap steps maxSlots U := by
  let D := sourceStageJointTerminalRosterData_of_certified roster (fun row t ht =>
    RecursiveSourceChart.HasProfileRegistry.terminal (hValid row t ht))
  refine ⟨D, fun μ => D.forcingSavedTerminalData_bounded U μ hFinite Y p rootCoeff entryCap
    gateCap maskCap steps maxSlots hRoot (fun i => hSaved i.1 i.2) ?_ ?_ ?_⟩
  · simpa only [Fintype.card_coe] using hMasks
  · rwa [sourceStageJointTerminalRoster_length]
  · intro j
    let l := sourceStageTerminalRoster (sourceStageJointTerminalRoster roster)
    let t := l.get j
    have ht : t ∈ sourceStageJointTerminalRoster roster :=
      (List.mem_filter.mp (List.get_mem l j)).1
    obtain ⟨row, hr⟩ := (mem_sourceStageJointTerminalRoster roster t).mp ht
    exact ((D j).certificate.gates_match 0 0).length_eq.symm.trans_le
      (hGate row t hr (D j).rank (D j).small (D j).table (D j).chart_eq)

end JointBounded

namespace SourceStageRealizedTrace

variable {R G ι : Type*} [Fintype R] [AddCommGroup G] [DecidableEq (SourceStageSavedMaskBase G)]
    {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace R G ι steps M U arity scaleCap shiftCap ampCap stepCap)

theorem joint_roster_capacity (B : SourceForcingPrefixCapacity) (r bands : ℕ)
    (hMaxArity : 0 < B.maxArity) (hArity : arity ≤ B.maxArity)
    (hRoot : (sourceStageJointTerminalRoster (run.level 0).roster).length ≤ sourceForcingRootCap r bands)
    {i : ℕ} (hi : i ≤ steps) :
    (sourceStageJointTerminalRoster (run.level i).roster).length ≤ sourceForcingRootCap r bands * B.maxArity ^ steps := by
  calc
    _ ≤ (sourceStageJointTerminalRoster (run.level 0).roster).length * arity ^ i :=
      run.joint_roster_length_le hi
    _ ≤ sourceForcingRootCap r bands * B.maxArity ^ i := Nat.mul_le_mul hRoot (Nat.pow_le_pow_left hArity i)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hMaxArity hi)

end SourceStageRealizedTrace

end Erdos269Proof

end

/- Inlined local module SourceStageProfileForecastBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Charge the common root and fitted registry to the original forecast mask capacity. -/
namespace Erdos269Proof

theorem SourceForcingPrefixCapacity.profile_mask_cap (B : SourceForcingPrefixCapacity)
    (r bands steps rootCount fitCount : ℕ)
    (hRoot : rootCount ≤ sourceForcingRootCap r bands)
    (hFits : fitCount ≤ steps * (sourceForcingRootCap r bands * B.maxArity ^ steps)) :
    rootCount + fitCount ≤ B.maskCap r bands steps := by
  unfold SourceForcingPrefixCapacity.maskCap SourceForcingPrefixCapacity.saved
  exact Nat.add_le_add hRoot (hFits.trans (Nat.mul_le_mul_right _ (Nat.le_succ steps)))

theorem sourceForcingPrefixCapacity_maxArity_pos (r bands : ℕ) (L W : List ℝ → ℝ)
    (pre stages : List ℝ) (B : SourceForcingPrefixCapacity) (hB : 0 < B.maxArity) :
    0 < (sourceForcingPrefixCapacity r bands L W pre stages B).maxArity := by
  induction stages generalizing pre B with
  | nil => exact hB
  | cons η more ih =>
    exact ih (pre ++ [η]) (B.extend r (sourceForcingWidthBands (L pre) (W pre) η))
      (hB.trans_le (le_max_left _ _))

theorem sourceForcingCapacity_maxArity_pos (r bands : ℕ) (L W : List ℝ → ℝ) (stages : List ℝ) :
    0 < (sourceForcingCapacity r bands L W stages).maxArity :=
  sourceForcingPrefixCapacity_maxArity_pos r bands L W [] stages (.root r bands) (by
    change 0 < (1 : ℕ)
    exact Nat.zero_lt_one)

theorem forcingTerminalProfileCoefficient_final_roster (d entryCap gateCap : ℕ) :
    forcingTerminalProfileCoefficient d entryCap gateCap 0 0 =
      let T := entryCap * (gateCap + gateCap ^ 2)
      let K := entryCap * gateCap
      (d + 2 : ℝ) * (2 * (T : ℝ) + 1) ^ (d + 1) * (8 * ((T : ℝ) + 2) ^ 2) ^ K := by
  simp [forcingTerminalProfileCoefficient]

theorem forcingTerminalIndexCoefficient_funded_root (d : ℕ) :
    forcingTerminalIndexCoefficient d ((2 + (d : ℝ)) ^ d * (2 : ℝ) ^ d) =
      (2 + (d : ℝ)) ^ d * (2 : ℝ) ^ d := by
  simp [forcingTerminalIndexCoefficient]

end Erdos269Proof

end

/- Inlined local module SpectralPrimeSourceFinalProfile. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The normalized startup and actual annotated run give one terminal profile at the chosen multiplier. -/
namespace Erdos269Proof.SpectralPrimeSourceStartup.NormalizedInitial

open scoped Classical

variable {r d : ℕ} {p : Fin r → ℕ} {S : SpectralPrimeFixedForcing p}
  {a pExp β Y X h H τ ℓ μ g : ℝ} {low high : List ℝ → ℝ}
  {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high} {ratioKeyCap : ℕ}
  {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
    S.ref X h H τ ℓ μ g S.cSpeed}
  {startup : SpectralPrimeSourceStartup S R pExp β ratioKeyCap Y frame}
  {A c₀ a₀ ν b : ℝ}
  {G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
    A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands} {cap : Finset ℤ} {B : ℤ} {F₀ : ℝ}
  (init : startup.NormalizedInitial G cap B F₀)
  {steps arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  {period : Fin r → ℝ} {precision stageLoss : ℕ → ℝ} {Dmax : ℝ} {slotCap : ℕ → ℕ}
  (run : SourceStageAnnotatedRun (integerColumnSpace frame.columns) frame.time frame.speed
    frame.reference_time_speed Y init.root (sourceStageRationalArithmetic (integerColumnSpace frame.columns))
    steps startup.M startup.setup.U arity scaleCap shiftCap ampCap stepCap period precision stageLoss Dmax slotCap)

noncomputable def actualForcingSavedTerminalData (multiplier : ℕ) :
    ForcingSavedTerminalData.{0} frame.terminalPoint :=
  (run.path (r + 1)).forcingSavedTerminalData startup.setup.U multiplier init.root_finite

theorem actualForcingSavedTerminalData_eq (multiplier : ℕ) :
    init.actualForcingSavedTerminalData run multiplier =
      (run.path (r + 1)).terminalRosterData.forcingSavedTerminalData startup.setup.U multiplier init.root_finite := rfl

theorem actualForcingSavedTerminalData_profile (multiplier : ℕ) (x : frame.lattice) :
    (init.actualForcingSavedTerminalData run multiplier).profile x =
      (run.path (r + 1)).terminalRosterData.shortProfile startup.setup.U multiplier x := rfl


theorem actualForcingSavedTerminalData_bounded
    (hInitial : run.path 0 = init.state)
    (hArity : 1 ≤ arity) (hArity_le : arity ≤ R.terminalCapacity.maxArity)
    (hDen : Dmax ≤ sourceStageIndexCap (Module.finrank ℝ (integerColumnSpace frame.columns)) (Y ^ pExp))
    (hGate : (run.path (r + 1)).budget.gateCap ≤ R.terminalCapacity.gateCap)
    (multiplier : ℕ) (hReached : r + 1 ≤ steps := by omega) :
    (init.actualForcingSavedTerminalData run multiplier).Bounded Y pExp
      ((2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r)
      (R.terminalCapacity.saved r R.bands (r + 1)) R.terminalCapacity.gateCap
      (R.terminalCapacity.maskCap r R.bands (r + 1)) 0 0 startup.setup.U := by
  have hRootLen : (sourceStageJointTerminalRoster (run.path 0).state.roster).length ≤
      sourceForcingRootCap r R.bands := by
    rw [hInitial]
    have h := init.state.roster_bound
    rw [init.budget_eq] at h
    exact h
  have hProcessed : (run.path 0).processed = 0 := by
    rw [hInitial]
    exact init.processed_zero
  have hSavedCard := run.saved_card_bound hArity hReached
  rw [hProcessed, zero_add] at hSavedCard
  have hSavedCard' : (run.path (r + 1)).saved.card ≤
      (r + 1) * (sourceForcingRootCap r R.bands * R.terminalCapacity.maxArity ^ (r + 1)) :=
    hSavedCard.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hRootLen (Nat.pow_le_pow_left hArity_le _)))
  have hMask := R.terminalCapacity.profile_mask_cap r R.bands (r + 1) _ _ init.root_count hSavedCard'
  have hEntry₀ := (run.trace.joint_roster_length_le hReached).trans
    (Nat.mul_le_mul hRootLen (Nat.pow_le_pow_left hArity_le (r + 1)))
  have hEntry : (sourceStageJointTerminalRoster (run.path (r + 1)).state.roster).length ≤
      R.terminalCapacity.saved r R.bands (r + 1) :=
    hEntry₀.trans (by
      unfold SourceForcingPrefixCapacity.saved
      simpa only [one_mul] using Nat.mul_le_mul_right
        (sourceForcingRootCap r R.bands * R.terminalCapacity.maxArity ^ (r + 1))
        (show 1 ≤ (r + 1) + 1 from by omega))
  exact (run.path (r + 1)).forcingSavedTerminalData_bounded startup.setup.U multiplier init.root_finite
    pExp _ _ _ _ init.root_index
    (fun c hc => (run.saved_den_at (i := r + 1) (Nat.zero_lt_succ r) hReached c hc).trans hDen)
    hMask hEntry hGate


theorem actualForcingSavedTerminalData_card_bound
    (hInitial : run.path 0 = init.state)
    (hArity : 1 ≤ arity) (hArity_le : arity ≤ R.terminalCapacity.maxArity)
    (hDen : Dmax ≤ sourceStageIndexCap (Module.finrank ℝ (integerColumnSpace frame.columns)) (Y ^ pExp))
    (hGate : (run.path (r + 1)).budget.gateCap ≤ R.terminalCapacity.gateCap)
    (hp : 0 ≤ pExp) (multiplier : ℕ) (hReached : r + 1 ≤ steps := by omega) :
    letI : Module.Finite ℤ frame.lattice := ZLattice.module_finite ℝ frame.lattice
    let data := init.actualForcingSavedTerminalData run multiplier
    let entryCap := R.terminalCapacity.saved r R.bands (r + 1)
    let gateCap := R.terminalCapacity.gateCap
    let maskCap := R.terminalCapacity.maskCap r R.bands (r + 1)
    (@Fintype.card data.Profile data.profileFintype : ℝ) ≤
      forcingTerminalProfileCoefficient r entryCap gateCap 0 0 *
        ((startup.setup.U : ℝ) + 1) ^ (r + 1 + 2 * (entryCap * gateCap)) *
        (((2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r) * Y ^ pExp) ^ (r * maskCap) := by
  letI : Module.Finite ℤ frame.lattice := ZLattice.module_finite ℝ frame.lattice
  have hr : 0 < r := (by decide : 0 < (3 : ℕ)).trans_le (frame.dimension_ge.trans frame.dimension_le)
  have hE : Module.finrank ℝ (integerColumnSpace frame.columns) ≤ r :=
    frame.ambient_rank.le.trans frame.dimension_le
  have hBound := init.actualForcingSavedTerminalData_bounded run hInitial hArity hArity_le hDen hGate multiplier hReached
  simpa only [forcingTerminalIndexCoefficient_funded_root] using
    (init.actualForcingSavedTerminalData run multiplier).card_profile_bound startup.large hp hr hE
      frame.integral_rank_le hBound

end Erdos269Proof.SpectralPrimeSourceStartup.NormalizedInitial

end

/- Inlined local module SourceStageAnnotatedRadiusLedger. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual chamber radii in the numbered recursion form the scheduled radius ledger. -/
namespace Erdos269Proof.SourceStageRadiusLedger

def of_annotated_run {r d : ℕ} {κ a Y : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high)
    {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    {M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    {period : Fin r → ℝ} {Dmax : ℝ} {slotCap : ℕ → ℕ}
    (run : SourceStageAnnotatedRun W time direction hdir Y root arithmetic (r + 1) M U arity
      scaleCap shiftCap ampCap stepCap period (fun i => R.stages[i]?.getD 0)
      (fun i => R.radiusCost (R.stages.take i) * R.stages[i]?.getD 0) Dmax slotCap)
    (hT : (run.path 0).timeRadius = Y) (hw : (run.path 0).phaseRadius = Y ^ (-a)) :
    SourceStageRadiusLedger R Y where
  time := fun i => (run.path i).timeRadius
  phase := fun i => (run.path i).phaseRadius
  time_start := hT
  phase_start := hw
  time_pos := fun i _ => (run.path i).time_pos
  phase_pos := fun i _ => (run.path i).phase_pos
  step := by
    intro j hj
    let i : Fin (r + 1) := ⟨j, by simpa only [R.stages_length] using hj⟩
    exact ⟨(run.certify i).time_step.1, (run.certify i).time_step.2,
      (run.certify i).phase_step.1, (run.certify i).phase_step.2⟩

end Erdos269Proof.SourceStageRadiusLedger

end

/- Inlined local module ForcingTraceSlotCap. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The reserved stage list bounds the number of actual long factors independently of scale. -/
namespace Erdos269Proof

theorem sourceStageLabelPlan_slots_eq (B : List ℝ → SourceForcingPrefixCapacity)
    (bands : List ℝ → ℝ → ℕ) (r : ℕ) {Y Z : ℝ} (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (history stages : List ℝ) (hη : ∀ η ∈ stages, 0 ≤ η) :
    (sourceStageLabelPlan B bands r Y hY history stages hη).map SourceStageStepBounds.slots =
    (sourceStageLabelPlan B bands r Z hZ history stages hη).map SourceStageStepBounds.slots := by
  induction stages generalizing history with
  | nil => rfl
  | cons η stages ih =>
    simp only [sourceStageLabelPlan, List.map_cons, SourceForcingPrefixCapacity.plannedStep, ih]

private theorem le_list_sum_of_mem {n : ℕ} {ns : List ℕ} (hn : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => simp at hn
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hn with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

namespace PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high)

noncomputable def longFactorCap : ℕ :=
  (r + 1) * (((R.labelPlan 1 le_rfl).map SourceStageStepBounds.slots).sum)

theorem labelPlan_slots_le {Y : ℝ} (hY : 1 ≤ Y) {i : ℕ}
    (hi : i < (R.labelPlan Y hY).length) :
    ((R.labelPlan Y hY)[i]).slots ≤ ((R.labelPlan 1 le_rfl).map SourceStageStepBounds.slots).sum := by
  have heq : ((R.labelPlan Y hY).map SourceStageStepBounds.slots) =
      ((R.labelPlan 1 le_rfl).map SourceStageStepBounds.slots) :=
    sourceStageLabelPlan_slots_eq (Y := Y) (Z := 1)
    (sourceForcingCapacity r R.bands low high)
    (fun history η => sourceForcingWidthBands (low history) (high history) η)
    r hY le_rfl [] R.stages (fun η hη => (R.precision_pos η hη).le)
  rw [← heq]
  exact le_list_sum_of_mem (List.mem_map_of_mem (f := SourceStageStepBounds.slots)
    (List.getElem_mem hi))

end PrimeForcingRankNumerics

end Erdos269Proof

end

/- Inlined local module ForcingTraceClockEnvelopes. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The planned suffix bounds control the exact numbered clock word of the realized trace. -/
namespace Erdos269Proof

open Filter

structure ForcingTraceClockEnvelopes {r : ℕ} {P : Finset ℕ}
    (labels : Fin r ≃ P) (ref : Fin r) {X ι : Type*}
    {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) X ι steps M U arity scaleCap shiftCap ampCap stepCap)
    (μ : ℤ) (spread : ℕ → ℝ) (maxLong : ℕ) (Y heightPower decay : ℝ) : Prop where
  amplifier_pos : ∀ k < steps, 0 < run.amplifier k
  multiplier_pos : 0 < μ
  initial_scale_pos : 0 < sourceStageInitialScale run.amplifier steps μ
  initial_scale : (sourceStageInitialScale run.amplifier steps μ : ℝ) ≤ Y ^ heightPower
  slot_count : ∑ k ∈ Finset.range steps, (run.slots k).card ≤ maxLong
  clock_negative : ∀ k < steps, ∀ j ∈ run.slots k, ∀ p : P, run.forcingPrimeClock labels k j p < 0
  clock_height : ∀ k < steps, ∀ j ∈ run.slots k, ∀ p : P,
    |(run.forcingPrimeClock labels k j p : ℝ)| ≤ (stepCap k : ℝ)
  clock_spread : ∀ k < steps, ∀ j ∈ run.slots k, ∀ p : P,
    |forcingClockRelativePhase (labels ref) (run.forcingPrimeClock labels k j) p| ≤ spread k
  factor_height : ∀ k < steps, (sourceStageFactorScale run.amplifier steps μ k : ℝ) *
    (stepCap k : ℝ) ≤ Y ^ heightPower
  factor_spread : ∀ k < steps, (sourceStageFactorScale run.amplifier steps μ k : ℝ) *
    spread k ≤ 2 * Y ^ (-decay)
  long_subset :
    let word := sourceStageScaledClocks run.slots (run.forcingPrimeClock labels) run.amplifier steps μ
    word.length ≤ maxLong ∧ ∀ V : Finset (Fin word.length), ∀ p : P,
      |((∑ i ∈ V, word.get i) p : ℝ)| ≤ (maxLong : ℝ) * Y ^ heightPower ∧
      |forcingClockRelativePhase (labels ref) (∑ i ∈ V, word.get i) p| ≤
        (maxLong : ℝ) * (2 * Y ^ (-decay))

namespace PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high)

noncomputable def forcingStageSpread (Y : ℝ) (k : ℕ) : ℝ :=
  2 * Y ^ (-(R.stages[k]?.getD 0))

private theorem stage_parts {A : Type*} (stages : List A) {k : ℕ} (hk : k < stages.length) :
    ∃ (pre post : List A), pre.length = k ∧ stages = pre ++ stages[k] :: post := by
  refine ⟨stages.take k, stages.drop (k + 1), ?_, ?_⟩
  · simp [List.length_take, min_eq_left hk.le]
  · rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]


theorem eventually_realized_clock_word_envelopes {p : ℝ}
    (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y,
      ∀ {P : Finset ℕ} (labels : Fin r ≃ P) (ref : Fin r)
        {X ι : Type*} {M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
        (run : SourceStageRealizedTrace (Fin r) X ι (r + 1) M U arity
          scaleCap shiftCap ampCap stepCap)
        {μ : ℕ},
      1 ≤ M → μ ∈ Finset.Ico M (2 * M) → (2 * M : ℝ) ≤ Y ^ p →
      (∀ i : Fin (r + 1),
        let f := (R.labelPlan Y hY)[i.val]'(by simpa only [R.labelPlan_length] using i.isLt)
        ampCap i ≤ f.amp ∧ stepCap i ≤ f.step ∧ (run.link i).slots.card ≤ f.slots) →
      (∀ i : Fin (r + 1), ∀ z ∈ (run.link i).slots, ∀ p : P,
        |forcingClockRelativePhase (labels ref) (fun j => (run.link i).clock z (labels.symm j)) p| ≤
          R.forcingStageSpread Y i) →
      ForcingTraceClockEnvelopes labels ref run μ (R.forcingStageSpread Y)
        R.longFactorCap Y (R.ε / 2) δ := by
  obtain ⟨hRate, δ, hδ, hRates⟩ := R.source_word_rates hp₀ hp
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [R.eventually_labelPlan_suffix] with Y hForecast
  intro hY P labels ref X ι M U arity scaleCap shiftCap ampCap stepCap run μ hM hμ hMpower hPlan hPhase
  let forecast := R.labelPlan Y hY
  let cost := fun pre => (sourceForcingCapacity r R.bands low high pre).stageCost r
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hlen : forecast.length = r + 1 := R.labelPlan_length Y hY
  have hμ₀ : (0 : ℤ) < μ := by exact_mod_cast (hM.trans (Finset.mem_Ico.mp hμ).1)
  have hμ₂ : (μ : ℤ) ≤ 2 * (M : ℤ) := by exact_mod_cast (Finset.mem_Ico.mp hμ).2.le
  have hamp (i : Fin forecast.length) :
      0 ≤ run.amplifier i ∧ run.amplifier i ≤ forecast[i].amp := by
    let j : Fin (r + 1) := ⟨i, by simpa only [hlen] using i.isLt⟩
    change 0 ≤ run.amplifier j ∧ run.amplifier j ≤ forecast[i].amp
    rw [run.amplifier_on j]
    exact ⟨(run.link j).amplifier_bounds.1.le,
      (run.link j).amplifier_bounds.2.trans (hPlan j).1⟩
  have hScale := sourceStage_scale_from_planned_suffix forecast run.amplifier M hμ₂ hamp
  have hSuffix := (hForecast hY).2
  have hbound (i : ℕ) (e : ℝ)
      (hs : (((sourceStageSuffixCaps (forecast.drop i)).1 +
        (sourceStageSuffixCaps (forecast.drop i)).2 : ℤ) : ℝ) ≤ Y ^ e) :
      (((2 * (M : ℤ) * (sourceStageSuffixCaps (forecast.drop i)).1 : ℤ) : ℝ)) ≤ Y ^ (p + e) := by
    let C := sourceStageSuffixCaps (forecast.drop i)
    have hc := sourceStage_suffix_caps_pos (forecast.drop i)
    have hc₀ : (0 : ℝ) ≤ (C.1 : ℝ) := by exact_mod_cast zero_le_one.trans hc.1
    have hCh : (0 : ℝ) ≤ (C.2 : ℝ) := by exact_mod_cast hc.2
    have hs' : (C.1 : ℝ) ≤ Y ^ e :=
      (le_add_of_nonneg_right hCh).trans (by simpa only [C, Int.cast_add] using hs)
    rw [Real.rpow_add hy]
    push_cast
    exact mul_le_mul hMpower hs' hc₀ (Real.rpow_nonneg hy.le _)
  have hfull := hSuffix [] R.stages rfl
  have hfull' : (((sourceStageSuffixCaps (forecast.drop 0)).1 +
        (sourceStageSuffixCaps (forecast.drop 0)).2 : ℤ) : ℝ) ≤
      Y ^ adaptiveScheduleCost cost [] R.stages := hfull
  have hInitInt : sourceStageInitialScale run.amplifier (r + 1) μ ≤
      2 * (M : ℤ) * (sourceStageSuffixCaps (forecast.drop 0)).1 :=
    (le_of_eq (congrArg (fun n => sourceStageInitialScale run.amplifier n (μ : ℤ)) hlen).symm).trans
      hScale.1
  have hInitReal : (sourceStageInitialScale run.amplifier (r + 1) μ : ℝ) ≤ Y ^ (R.ε / 2) := by
    have hInitCast : (sourceStageInitialScale run.amplifier (r + 1) μ : ℝ) ≤
        ((2 * (M : ℤ) * (sourceStageSuffixCaps (forecast.drop 0)).1 : ℤ) : ℝ) := Int.cast_le.mpr hInitInt
    apply hInitCast.trans
    refine (hbound 0 (adaptiveScheduleCost cost [] R.stages) hfull').trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY
    change adaptiveScheduleCost cost [] R.stages + p < R.ε / 2 at hRate
    linarith only [hRate]
  have hFactor (k : ℕ) (hk : k < r + 1) :
      (sourceStageFactorScale run.amplifier (r + 1) μ k : ℝ) * (stepCap k : ℝ) ≤
          Y ^ (R.ε / 2) ∧
      (sourceStageFactorScale run.amplifier (r + 1) μ k : ℝ) * R.forcingStageSpread Y k ≤
          2 * Y ^ (-δ) := by
    let j : Fin (r + 1) := ⟨k, hk⟩
    have hkR : k < R.stages.length := by rwa [R.stages_length]
    have hkF : k < forecast.length := by rwa [hlen]
    let η := R.stages[k]
    obtain ⟨pre, post, hpre, hstage⟩ := stage_parts R.stages hkR
    change R.stages = pre ++ η :: post at hstage
    let s := adaptiveScheduleCost cost (pre ++ [η]) post
    have hjoin : R.stages = (pre ++ [η]) ++ post := by simpa only [List.append_assoc,
      List.singleton_append] using hstage
    have hdrop : (pre ++ [η]).length = k + 1 := by simp only [List.length_append,
      List.length_singleton, hpre]
    have hcap : (((sourceStageSuffixCaps (forecast.drop (k + 1))).1 +
        (sourceStageSuffixCaps (forecast.drop (k + 1))).2 : ℤ) : ℝ) ≤ Y ^ s := by
      simpa only [hdrop] using hSuffix (pre ++ [η]) post hjoin
    have hFactorInt : sourceStageFactorScale run.amplifier (r + 1) μ k ≤
        2 * (M : ℤ) * (sourceStageSuffixCaps (forecast.drop (k + 1))).1 :=
      (le_of_eq (congrArg (fun n => sourceStageFactorScale run.amplifier n (μ : ℤ) k) hlen).symm).trans
        (hScale.2 k hkF)
    have hScalePower : (sourceStageFactorScale run.amplifier (r + 1) μ k : ℝ) ≤ Y ^ (p + s) :=
      (by exact_mod_cast hFactorInt : (_ : ℝ) ≤ _).trans (hbound (k + 1) s hcap)
    have hPlannedStep : (forecast[k].step : ℝ) ≤ Y ^ ((6 * (r : ℝ) + 1) * η) := by
      have hAt := R.labelPlan_at hY pre post hstage (by simpa only [hpre] using hkF)
      have hstepEq := congrArg (fun f : SourceStageStepBounds => (f.step : ℝ)) hAt
      have heq : (forecast[k].step : ℝ) = (⌊Y ^ ((6 * (r : ℝ) + 1) * η)⌋ : ℤ) := by
        simpa only [hpre, SourceForcingPrefixCapacity.plannedStep] using hstepEq
      rw [heq]
      exact Int.floor_le _
    have hstep : (stepCap k : ℝ) ≤ Y ^ ((6 * (r : ℝ) + 1) * η) :=
      (by exact_mod_cast (hPlan j).2.1 : (_ : ℝ) ≤ (forecast[k].step : ℝ)).trans hPlannedStep
    have hSC : (0 : ℝ) ≤ sourceStageFactorScale run.amplifier (r + 1) μ k := by
      exact_mod_cast (sourceStageFactorScale_pos run.amplifier
        (fun i _ => run.amplifier_pos i) hμ₀ k).le
    have hε := hRates pre η post hstage
    have hf : (6 * (r : ℝ) + 1) * η + s + p < R.ε / 2 := hε.1
    have hdecay : s + p - η ≤ -δ := hε.2
    constructor
    · calc
        _ ≤ Y ^ (p + s) * Y ^ ((6 * (r : ℝ) + 1) * η) :=
          (mul_le_mul_of_nonneg_left hstep hSC).trans
            (mul_le_mul_of_nonneg_right hScalePower (Real.rpow_nonneg hy.le _))
        _ = Y ^ (p + s + (6 * (r : ℝ) + 1) * η) := (Real.rpow_add hy _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hf])
    · have hSpread : R.forcingStageSpread Y k = 2 * Y ^ (-η) := by
        simp only [forcingStageSpread, getElem?_pos, hkR, Option.getD_some, η]
      rw [hSpread]
      calc
        _ ≤ Y ^ (p + s) * (2 * Y ^ (-η)) :=
          mul_le_mul_of_nonneg_right hScalePower (by positivity)
        _ = 2 * Y ^ (p + s + (-η)) := by rw [Real.rpow_add hy (p + s) (-η)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
          (by linarith only [hdecay])) (by norm_num)
  have hN : ∑ k ∈ Finset.range (r + 1), (run.slots k).card ≤ R.longFactorCap := by
    exact run.sum_slot_card_le _ (fun i => (hPlan i).2.2.trans
      (R.labelPlan_slots_le hY (by simpa only [R.labelPlan_length] using i.isLt)))
  have hClock (k : ℕ) (hk : k < r + 1) (z : ι) (hz : z ∈ run.slots k) (j : P) :
      run.forcingPrimeClock labels k z j < 0 ∧
      |(run.forcingPrimeClock labels k z j : ℝ)| ≤ (stepCap k : ℝ) := by
    let i : Fin (r + 1) := ⟨k, hk⟩
    have hz' : z ∈ (run.link i).slots := by simpa only [← run.slots_on i] using hz
    obtain ⟨hlo, hneg⟩ := (run.link i).clock_bounds z hz' (labels.symm j)
    change run.clock i z (labels.symm j) < 0 ∧ |(run.clock i z (labels.symm j) : ℝ)| ≤ (stepCap k : ℝ)
    rw [run.clock_on i]
    refine ⟨hneg, ?_⟩
    rw [abs_of_neg (by exact_mod_cast hneg), ← Int.cast_neg]
    exact_mod_cast (neg_le.mp hlo)
  have hSpread := run.forcing_clock_phase_of_links labels ref (R.forcingStageSpread Y) hPhase
  have hAmp (k : ℕ) (_ : k < r + 1) : 0 < run.amplifier k := run.amplifier_pos k
  refine ⟨hAmp, hμ₀, sourceStageInitialScale_pos run.amplifier hAmp hμ₀, hInitReal, hN,
    fun k hk z hz j => (hClock k hk z hz j).1, fun k hk z hz j => (hClock k hk z hz j).2,
    hSpread, fun k hk => (hFactor k hk).1, fun k hk => (hFactor k hk).2, ?_⟩
  exact sourceStageScaledClocks_subset_controls (labels ref) run.slots (run.forcingPrimeClock labels)
    run.amplifier (r + 1) μ hAmp hμ₀ (fun k => (stepCap k : ℝ)) (R.forcingStageSpread Y)
    (fun k hk z hz j => (hClock k hk z hz j).2) hSpread hN
    (by positivity) (by positivity) (fun k hk => (hFactor k hk).1) (fun k hk => (hFactor k hk).2)

end PrimeForcingRankNumerics
end Erdos269Proof

end

/- Inlined local module ForcingPlannedTraceClocks. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The planned trace can use its recorded stage lookup and numbered schedule directly. -/
namespace Erdos269Proof.PrimeForcingRankNumerics

open Filter

variable {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ}
  (R : PrimeForcingRankNumerics r d κ a low high)

theorem forcingStageSpread_of_split {Y η : ℝ} (pre post : List ℝ)
    (hstage : R.stages = pre ++ η :: post) :
    R.forcingStageSpread Y pre.length = 2 * Y ^ (-η) := by
  simp only [forcingStageSpread, hstage, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

theorem numbered_link_phase_at_stage {P : Finset ℕ} (labels : Fin r ≃ P) (ref : Fin r)
    {Y η : ℝ} (pre post : List ℝ) (hstage : R.stages = pre ++ η :: post)
    {X V ι : Type*} {old : SourceStageAdaptiveState (Fin r) X}
    {M U arity : ℕ} {A H A' H' ampCap stepCap : ℤ}
    (link : SourceStageAdaptiveLink (ι := ι) old M U arity A H A' H' ampCap stepCap)
    (slots : Finset V) (clock : V → Fin r → ℤ) (owner : V → Fin r) (encode : V ↪ ι)
    (hslots : link.slots = slots.map encode) (hclock : ∀ z, link.clock (encode z) = clock z)
    (hphase : ∀ z ∈ slots, ∀ j : Fin r,
      |Real.log (labels j : ℕ) * (clock z j : ℝ) -
        Real.log (labels (owner z) : ℕ) * (clock z (owner z) : ℝ)| < Y ^ (-η)) :
    ∀ z ∈ link.slots, ∀ p : P,
      |forcingClockRelativePhase (labels ref) (fun j => link.clock z (labels.symm j)) p| ≤
        R.forcingStageSpread Y pre.length := by
  rw [R.forcingStageSpread_of_split pre post hstage]
  exact link.forcing_clock_phase_of_numbering labels ref slots clock owner encode hslots hclock
    (fun z hz j => (hphase z hz j).le)

theorem eventually_planned_clock_word_envelopes {p : ℝ}
    (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y,
      let f := sourceStageStepAt (R.labelPlan Y hY)
      ∀ {P : Finset ℕ} (labels : Fin r ≃ P) (ref : Fin r)
        {X ι : Type*} {M U arity : ℕ} {scaleCap shiftCap : ℕ → ℤ}
        (run : SourceStageRealizedTrace (Fin r) X ι (r + 1) M U arity scaleCap shiftCap
          (fun i => (f i).amp) (fun i => (f i).step))
        {μ : ℕ},
      μ ∈ Finset.Ico M (2 * M) → (2 * M : ℝ) ≤ Y ^ p →
      (∀ i : Fin (r + 1), (run.link i).slots.card ≤ (f i).slots) →
      (∀ i : Fin (r + 1), ∀ z ∈ (run.link i).slots, ∀ j : P,
        |forcingClockRelativePhase (labels ref) (fun q => (run.link i).clock z (labels.symm q)) j| ≤
          R.forcingStageSpread Y i) →
      ForcingTraceClockEnvelopes labels ref run μ (R.forcingStageSpread Y)
        R.longFactorCap Y (R.ε / 2) δ := by
  obtain ⟨δ, hδ, h⟩ := R.eventually_realized_clock_word_envelopes hp₀ hp
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with Y hYword
  intro hY f P labels ref X ι M U arity scaleCap shiftCap run μ hμ hMp hslots hphase
  have hM : 1 ≤ M := by have hi := (Finset.mem_Ico.mp hμ).1; have hj := (Finset.mem_Ico.mp hμ).2; omega
  apply hYword hY labels ref run hM hμ hMp ?_ hphase
  intro i
  have hi : (i : ℕ) < (R.labelPlan Y hY).length := by simpa only [R.labelPlan_length] using i.isLt
  have hf : f i = (R.labelPlan Y hY)[i.val] := sourceStageStepAt_lt _ hi
  exact ⟨(congrArg SourceStageStepBounds.amp hf).le, (congrArg SourceStageStepBounds.step hf).le,
    (hslots i).trans (congrArg SourceStageStepBounds.slots hf).le⟩

end Erdos269Proof.PrimeForcingRankNumerics

end

/- Inlined local module ForcingReachedSuffix. -/
section



/-! Every reached label lies in the domain of the corresponding stage of the trace. -/
namespace Erdos269Proof

namespace SourceStageRealizedTrace

variable {X R ι : Type*} {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  (run : SourceStageRealizedTrace R X ι steps M U arity scaleCap shiftCap ampCap stepCap)

theorem forecast_at_actual_suffix (row : R) (x : X) (u μ : ℤ) {n i : ℕ}
    (hn : i + n ≤ steps)
    (hd : sourceStageForecastDomain (run.level (i + n)).outer M U
      (scaleCap (i + n)) (shiftCap (i + n)) x u μ)
    {L : SourceStageLongLabel}
    (hL : L ∈ sourceStageActualSuffixLabels run.slots (fun j a => run.clock j a row) run.amplifier n i) :
    sourceStageForecastDomain (run.level i).outer M U (scaleCap i) (shiftCap i)
      x (L.own u μ) (L.scale μ) := by
  induction n generalizing i L with
  | zero =>
    simp only [sourceStageActualSuffixLabels, Finset.mem_singleton] at hL
    subst L
    simpa only [Nat.add_zero, SourceStageLongLabel.own, SourceStageLongLabel.scale, mul_zero,
      (add_zero), one_mul] using hd
  | succ n ih =>
    classical
    simp only [sourceStageActualSuffixLabels, sourceStageActualLongLabels] at hL
    obtain ⟨⟨K, S⟩, hmem, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hK, hS⟩ := Finset.mem_product.mp hmem
    have hidx : i + 1 + n = i + (n + 1) := by omega
    have hAt := ih (i := i + 1) (by omega) (by simpa only [hidx] using hd) hK
    let j : Fin steps := ⟨i, by omega⟩
    let link := run.link j
    have hnext : run.level (i + 1) = link.next := run.advance j
    have hc : run.clock i = link.clock := run.clock_on j
    have ha : run.amplifier i = link.amplifier := run.amplifier_on j
    have hs : S ⊆ link.slots := by
      have heq : run.slots i = link.slots := run.slots_on j
      exact heq ▸ Finset.mem_powerset.mp hS
    have hf : sourceStageForecastDomain link.outer M U (scaleCap (i + 1))
        (shiftCap (i + 1)) x (K.own u μ) (K.scale μ) := by
      simpa only [hnext, SourceStageAdaptiveLink.next] using hAt
    rw [hc, ha, (K.prepend_labels link.amplifier
      (sourceStageOffset (fun a => link.clock a row) S) u μ).1,
      (K.prepend_labels link.amplifier (sourceStageOffset (fun a => link.clock a row) S) u μ).2]
    exact link.forecast_prepend row S hs x _ _ hf

theorem initial_forecast_at_actual_suffix (row : R) (x : X) (hx : x ∈ (run.level steps).outer)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2 * M)) (hscale : 1 ≤ scaleCap steps)
    (hshift : 0 ≤ shiftCap steps) {u : ℤ} (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1)
    {L : SourceStageLongLabel}
    (hL : L ∈ sourceStageActualSuffixLabels run.slots (fun j a => run.clock j a row)
      run.amplifier steps 0) :
    sourceStageForecastDomain (run.level 0).outer M U (scaleCap 0) (shiftCap 0)
      x (L.own u μ) (L.scale μ) := by
  let initial : SourceStageLongLabel := ⟨1, 0⟩
  have hi : initial.bounded (scaleCap steps) (shiftCap steps) := by
    simp [initial, SourceStageLongLabel.bounded, hscale, hshift]
  obtain ⟨hμlo, hμhi⟩ := Finset.mem_Ico.mp hμ
  have hd : sourceStageForecastDomain (run.level steps).outer M U
      (scaleCap steps) (shiftCap steps) x u μ :=
    ⟨hx, initial, u, μ, hi, hu, hu', hμlo, hμhi,
      by simp [initial, SourceStageLongLabel.own], by simp [initial, SourceStageLongLabel.scale]⟩
  exact run.forecast_at_actual_suffix row x u μ (i := 0) (n := steps) (by simp)
    (by simpa only [Nat.zero_add] using hd) hL

end SourceStageRealizedTrace
end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingLiteralSparse. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The sparse-root forecast removes the actual crossings of the original clock roster. -/

namespace Erdos269Proof

open scoped Classical

namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}

noncomputable def integralCoordinateMap (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (i : Fin r) : frame.lattice →ₗ[ℤ] ℤ :=
  (LinearMap.proj i).comp
    ((integerColumnSaturation frame.columns).subtype.comp (integerColumnLatticeEquiv frame.columns).symm.toLinearMap)

theorem integralCoordinateMap_apply (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (i : Fin r) (x : frame.lattice) : frame.integralCoordinateMap i x = frame.integralCoordinates x i :=
  rfl

end PrimeSpectralMeshFrame

noncomputable section


namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)

def literalSparseCrossingKeys (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (isSparse : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) → Prop) :
    Finset (LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :=
  (G.literalCrossingKeys events long short).filter isSparse

theorem mem_literalSparseCrossingKeys (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (isSparse : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) → Prop)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    key ∈ G.literalSparseCrossingKeys events long short isSparse ↔
      key ∈ G.literalCrossingKeys events long short ∧ isSparse key :=
  Finset.mem_filter

theorem literalSparseCrossingKeys_polylog (H L U : ℕ) (left middle right : ℝ)
    (long : List (P → ℤ)) (short : P → ℤ)
    (isSparse : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) → Prop)
    (hL : long.length ≤ L) (hU : ∀ q, (short q).natAbs ≤ U)
    {CH CU hPow uPow : ℝ} (hY : 1 < Y)
    (hHcap : 2 * (H : ℝ) + 1 ≤ CH * (Real.log Y) ^ hPow)
    (hUcap : (U : ℝ) ≤ CU * (Real.log Y) ^ uPow) :
    ((G.literalSparseCrossingKeys (forcingCommonLiteralEvents P H left middle right) long short isSparse).card : ℝ) ≤
      (forcingCommonArcRosterConstant r bands L * CH * CU) * (Real.log Y) ^ (hPow + uPow) := by
  have hsub : G.literalSparseCrossingKeys (forcingCommonLiteralEvents P H left middle right) long short isSparse ⊆
      G.literalAllKeys (forcingCommonLiteralEvents P H left middle right) long short :=
    (Finset.filter_subset _ _).trans (G.literalCrossingKeys_subset_all _ _ _)
  have hcount := Finset.card_le_card hsub
  exact le_trans (by exact_mod_cast hcount)
    (G.literalAllKeys_polylog H L U left middle right long short hL hU hY hHcap hUcap)

def literalSparseRootOccupied (bases : Finset frame.lattice) (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    Finset frame.lattice :=
  let i := p.symm key.1.1
  let period := mainRowPeriods (fun k => (p k : ℕ))
  let s := key.2.2.2.2.1
  let ret := G.returns i s
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  sourceRootFixedLabelOccupied bases (frame.integralCoordinateMap i)
    (fun j : MainComplement (Fin r) i => period j) s.box (period i) 0 ret.source (ret.clock i)
    (G.literalOffset m key) m

theorem mem_literalSparseRootOccupied (bases : Finset frame.lattice) (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (x : frame.lattice) :
    x ∈ G.literalSparseRootOccupied frame bases m key ↔
      x ∈ bases ∧ (G.literalCrossingSet frame m key x).Nonempty := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  simp only [literalSparseRootOccupied, mem_sourceRootFixedLabelOccupied,
    PrimeSpectralMeshFrame.integralCoordinateMap_apply, literalCrossingSet]

theorem literalCrossing_support_le (bases : Finset frame.lattice) (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    (bases.filter (fun x => G.literalCrossingAt frame m key x ≠ 0)).card ≤
      (G.literalSparseRootOccupied frame bases m key).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, hn⟩ := Finset.mem_filter.mp hx
  refine (G.mem_literalSparseRootOccupied frame bases m key x).mpr ⟨hx, ?_⟩
  by_contra h
  exact hn (G.literalCrossingAt_eq_zero_of_empty frame m key x (Set.not_nonempty_iff_eq_empty.mp h))

theorem add_actual_literal_sparse_roots
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (M : ℕ) (oldSurvives : ℕ → frame.lattice → Prop)
    (labels : ℕ → Finset (LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)))
    (multiplierValue : ℕ → ℤ) {loss ξ Cbad Croot : ℝ} (hY : 0 < Y)
    (hchosen : ∃ multiplier ∈ Finset.Ico M (2 * M), ∃ bad : Finset frame.lattice,
      bad ⊆ tube.bases ∧
        (bad.card : ℝ) ≤ Cbad * (tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume) *
          Y ^ (-loss + ξ) ∧
        ∀ x ∈ tube.bases, x ∉ bad → oldSurvives multiplier x)
    (hlabels : ∀ multiplier ∈ Finset.Ico M (2 * M), ((labels multiplier).card : ℝ) ≤ Croot * Y ^ ξ)
    (hsparse : ∀ multiplier ∈ Finset.Ico M (2 * M), ∀ key ∈ labels multiplier,
      ((G.literalSparseRootOccupied frame tube.bases (multiplierValue multiplier) key).card : ℝ) ≤
        tube.nominalPopulation / Y ^ loss) :
    ∃ multiplier ∈ Finset.Ico M (2 * M), ∃ bad : Finset frame.lattice,
      bad ⊆ tube.bases ∧
        (bad.card : ℝ) ≤ (Cbad + Croot) * (tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume) *
          Y ^ (-loss + ξ) ∧
        ∀ x ∈ tube.bases, x ∉ bad → oldSurvives multiplier x ∧
          ∀ key ∈ labels multiplier, G.literalCrossingAt frame (multiplierValue multiplier) key x = 0 := by
  apply frame.add_actual_original_sparse_roots tube M oldSurvives labels
    (fun multiplier => G.literalCrossingAt frame (multiplierValue multiplier)) hY hchosen hlabels
  intro multiplier hm key hk
  have h := G.literalCrossing_support_le frame tube.bases (multiplierValue multiplier) key
  exact le_trans (by exact_mod_cast h) (hsparse multiplier hm key hk)

end MainPrimeOrientedRoster

end

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingReachedRootLosses. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Cover the omitted initial terms at every reached negative own label. -/

namespace Erdos269Proof

open Filter
open scoped Classical

private theorem sourceStage_initialScale_prepend (amp : ℕ → ℤ) (n i : ℕ) (m : ℤ) :
    sourceStageInitialScale (fun j => amp (i + j)) (n + 1) m =
      amp i * sourceStageInitialScale (fun j => amp (i + 1 + j)) n m := by
  induction n generalizing m with
  | zero => simp [sourceStageInitialScale]
  | succ n ih =>
    change sourceStageInitialScale (fun j => amp (i + j)) (n + 1) (amp (i + (n + 1)) * m) =
      amp i * sourceStageInitialScale (fun j => amp (i + 1 + j)) n (amp (i + 1 + n) * m)
    rw [ih, show i + (n + 1) = i + 1 + n by omega]

theorem sourceStage_reached_suffix_scale {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (n i : ℕ) (μ : ℤ) {L : SourceStageLongLabel} (hL : L ∈ sourceStageActualSuffixLabels slots clock amp n i) :
    L.scale μ = sourceStageInitialScale (fun j => amp (i + j)) n μ := by
  induction n generalizing i L with
  | zero =>
    simp only [sourceStageActualSuffixLabels, Finset.mem_singleton] at hL
    subst L
    simp [SourceStageLongLabel.scale, sourceStageInitialScale]
  | succ n ih =>
    change L ∈ sourceStageActualLongLabels _ _ _ _ at hL
    obtain ⟨⟨later, S⟩, hy, rfl⟩ := Finset.mem_image.mp hL
    have hmem := (Finset.mem_product.mp hy).1
    rw [sourceStage_initialScale_prepend, show (later.prepend (amp i) (sourceStageOffset (clock i) S)).scale μ =
      amp i * later.scale μ by simp [SourceStageLongLabel.prepend, SourceStageLongLabel.scale, mul_assoc],
      ih _ hmem]

noncomputable def forcingReachedRootEvents {P : Finset ℕ} {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ) (steps U μ : ℕ) :
    Finset (P × ℤ) :=
  (Finset.univ : Finset P).biUnion fun q =>
    (sourceStageActualSuffixLabels slots (fun i j => clock i j q) amp steps 0 ×ˢ
      Finset.Icc (-(U : ℤ)) (-1)).image (fun key => (q, key.1.own key.2 μ))

theorem forcing_reached_event_mem {P : Finset ℕ} {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ) (steps U μ : ℕ)
    (q : P) {L : SourceStageLongLabel} (hL : L ∈ sourceStageActualSuffixLabels slots (fun i j => clock i j q) amp steps 0)
    {u : ℤ} (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1) :
    (q, L.own u μ) ∈ forcingReachedRootEvents slots clock amp steps U μ :=
  Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨(L,u), Finset.mem_product.mpr ⟨hL, Finset.mem_Icc.mpr ⟨hu,hu'⟩⟩, rfl⟩⟩

theorem forcing_reached_event_card {P : Finset ℕ} {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ) (steps U μ maxSlots : ℕ)
    (hslots : ∀ i, (slots i).card ≤ maxSlots) :
    (forcingReachedRootEvents slots clock amp steps U μ).card ≤ P.card * 2 ^ (steps * maxSlots) * U := by
  unfold forcingReachedRootEvents
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _q : P, 2 ^ (steps * maxSlots) * U := by
      apply Finset.sum_le_sum
      intro q _
      apply Finset.card_image_le.trans
      rw [Finset.card_product, show (Finset.Icc (-(U : ℤ)) (-1)).card = U by simp [Int.card_Icc]]
      apply Nat.mul_le_mul_right
      exact (sourceStage_actual_suffix_label_card slots (fun i j => clock i j q) amp steps 0).trans
        (Nat.pow_le_pow_right (by decide) (sourceStage_actual_suffix_slots_le slots maxSlots hslots steps 0))
    _ = _ := by simp [mul_assoc]

theorem eventually_forcing_union_label_power {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {K : Type*} (A B : Finset K),
      (A.card : ℝ) ≤ Y ^ (ξ / 2) → (B.card : ℝ) ≤ Y ^ (ξ / 2) →
      ((A ∪ B).card : ℝ) ≤ Y ^ ξ := by
  filter_upwards [eventually_const_mul_rpow_lt 2 (show ξ / 2 < ξ by linarith)] with Y hY
  intro K A B hA hB
  have hcard : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + B.card := by
    exact_mod_cast Finset.card_union_le A B
  exact hcard.trans ((by linarith only [hA,hB] : (A.card : ℝ) + B.card ≤ 2 * Y ^ (ξ / 2)).trans hY.le)

noncomputable section

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

theorem reachedRootKeys_card {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps U μ maxSlots : ℕ) (hslots : ∀ i, (slots i).card ≤ maxSlots) :
    let events := forcingReachedRootEvents slots clock amp steps U μ
    (G.literalAllKeys events [] (fun _ => -1)).card ≤
      (P.card * 2 ^ (steps * maxSlots) *
        (mainPrimeRosterBound r bands * 2 ^ (r * mainPrimeRosterBound r bands))) * U := by
  intro events
  have hh := G.literalAllKeys_card events [] (fun _ => -1) 1 (fun _ _ => by decide)
  simp only [List.length_nil, pow_zero, one_mul] at hh
  have he := forcing_reached_event_card slots clock amp steps U μ maxSlots hslots
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) G.clock_count
  exact hh.trans ((Nat.mul_le_mul he (Nat.mul_le_mul_left _ hm)).trans_eq (by ring))

theorem eventually_reached_root_keys_power {r maxSlots steps bands : ℕ}
    {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {CU power ξ : ℝ} (hCU : 0 ≤ CU) (hξ : 0 < ξ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {A Q γ ε c₀ a₀ ν b : ℝ}
        (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
        {ι : Type*} (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
        (U μ : ℕ), (∀ i, (slots i).card ≤ maxSlots) → (U : ℝ) ≤ CU * (Real.log Y) ^ power →
        ((G.literalAllKeys (forcingReachedRootEvents slots clock amp steps U μ) [] (fun _ => -1)).card : ℝ) ≤
          Y ^ ξ := by
  let K := P.card * 2 ^ (steps * maxSlots) * (mainPrimeRosterBound r bands * 2 ^ (r * mainPrimeRosterBound r bands))
  filter_upwards [sourceChamber_polylog_roster_absorbed (p := power)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hCU) hξ] with Y hY
  intro W A Q γ ε c₀ a₀ ν b G ι slots clock amp U μ hslots hU
  have hcount : ((G.literalAllKeys (forcingReachedRootEvents slots clock amp steps U μ) [] (fun _ => -1)).card : ℝ)
      ≤ (K : ℝ) * (U : ℝ) := by exact_mod_cast G.reachedRootKeys_card slots clock amp steps U μ maxSlots hslots
  exact hcount.trans ((mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)).trans (by
    rw [← mul_assoc]
    exact hY))

def reachedRootKey (q : P) (h : ℤ)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) (p.symm q)) :
    LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) :=
  ⟨(q,h), (1,0), 0, a⟩

theorem reachedRootKey_arc_mem (events : Finset (P × ℤ)) (q : P) (h : ℤ) (ha : (q,h) ∈ events)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) (p.symm q))
    (hm : a ∈ G.initialTerms (p.symm q)) (ht :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainRowTerminal a.2.1.band) :
    reachedRootKey q h a ∈ G.literalArcKeys events [] (fun _ => -1) := by
  apply (G.mem_literalArcKeys _ _ _ _).mpr
  exact ⟨ha, by simp [reachedRootKey, forcingPacketTerms], by change 0 < 1; decide, hm, ht⟩

theorem reachedRootKey_crossing_mem (events : Finset (P × ℤ)) (q : P) (h : ℤ) (ha : (q,h) ∈ events)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) (p.symm q))
    (hm : a ∈ G.initialTerms (p.symm q)) (ht :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      ¬ mainRowTerminal a.2.1.band) :
    reachedRootKey q h a ∈ G.literalCrossingKeys events [] (fun _ => -1) := by
  apply (G.mem_literalCrossingKeys _ _ _ _).mpr
  exact ⟨ha, by simp [reachedRootKey, forcingPacketTerms], by change 0 < 1; decide, hm, ht⟩

theorem reachedRootKey_crossing_exact {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)
    (q : P) (offset m : ℤ)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) (p.symm q))
    (x : frame.lattice) :
    G.literalCrossingSet frame m (reachedRootKey q offset a) x =
      G.initialTermCrossing (p.symm q) a m (frame.integralCoordinates x (p.symm q) + offset) := by
  simpa only [reachedRootKey, add_zero, Nat.cast_zero, sub_zero] using
    G.initialTermCrossing_literal frame m (reachedRootKey q offset a) x

theorem reachedRootKey_arc_exact {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)
    (q : P) (offset m : ℤ)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) (p.symm q))
    (x : frame.lattice) (ht :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainRowTerminal a.2.1.band) :
    frame.mainArcAt (mainRowPeriods (fun k => (p k : ℕ))) (fun i e => e i)
      (G.literalArc m (reachedRootKey q offset a)) x =
      G.initialTermResidual (p.symm q) a m (frame.integralCoordinates x (p.symm q) + offset) := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  rw [frame.mainArcAt_with_instances _ _ _ _ (inferInstanceAs (Fintype (MainComplement (Fin r) (p.symm q))))
    (inferInstanceAs (DecidableEq (MainComplement (Fin r) (p.symm q))))]
  simp only [literalArc, reachedRootKey, initialTermResidual, ite_eq_left ht, initialTermLogOffset,
    (add_zero), Nat.cast_zero, sub_zero, add_assoc]
  <;> first | rfl | congr 1 <;> apply Subsingleton.elim

theorem reachedRootKey_occupied_exact {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)
    (bases : Finset frame.lattice) (q : P) (offset m : ℤ)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) (p.symm q)) :
    G.literalSparseRootOccupied frame bases m (reachedRootKey q offset a) =
      bases.filter (fun x => (G.initialTermCrossing (p.symm q) a m
        (frame.integralCoordinates x (p.symm q) + offset)).Nonempty) := by
  ext x
  rw [G.mem_literalSparseRootOccupied, G.reachedRootKey_crossing_exact, Finset.mem_filter]
  exact Iff.rfl

end MainPrimeOrientedRoster
end

end Erdos269Proof

end

/- Inlined local module ForcingInitialPhysicalCounts. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Initial training counts use the exact copied word and physical base exponent. -/
namespace Erdos269Proof

noncomputable section

theorem PrimeSpectralMeshFrame.root_own_eq_integral_coordinates
    {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) (x : frame.lattice) (i : Fin r) :
    SourceRootOwnReal.integerOwn i (integerColumnSpace frame.columns) x = frame.integralCoordinates x i := by
  apply (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℝ)))
  rw [SourceRootOwnReal.integerOwn_cast, frame.integral_coordinates_apply]

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {labels : Fin r ≃ P} {ref : Fin r}
  {X h H τ ℓ μ g c A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ))) ref X h H τ ℓ μ g c)
  (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)

theorem initialSourceTrainingState_physical_exact_at_label (hP : ∀ q ∈ P, q.Prime)
    (hA : 0 ≤ A) (hY : 0 < Y) (domain : SourceStageDomain frame.lattice)
    (choices : ∀ i a, G.InitialChoice domain i a) (outer : Set frame.lattice)
    (i : Fin r) (x : frame.lattice) (u m : ℤ) (hm : 0 < m) (hx : domain x u m)
    (hsurvive : ∀ a ∈ G.initialTerms i, (choices i a).survives x u m) :
    let n := frame.integralCoordinates x i + u
    let period := mainRowPeriods (fun j => (labels j : ℕ))
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    (∀ a ∈ G.initialTerms i, mainRowCutoffReady (fun j : MainComplement (Fin r) i => period j)
      (period i) bands (mainFundedBandCap A Y γ ε bands) ((G.returns i a.2.1).clock i) m
      (n + m * G.initialTermLogOffset i a)) →
    (∀ a ∈ G.initialTerms i, mainRowTerminal a.2.1.band →
      (m : ℝ) * (4 * Y ^ (-b)) / period (G.literalArcFree i a.2.1) < 1) →
    ownClockPacket ((G.literalOrientedWord.map (forcingOwnClock (labels i))).map (fun e => m * e))
      (forcingSmoothOwnCount (P.erase (labels i : ℕ)) (labels i : ℕ)) n =
      recursiveSourceRosterCount ((G.initialSourceTrainingState domain choices outer).roster i) x u m +
        G.initialSourceDrift i m := by
  have hmatch := G.initialSourceTrainingState_exact_at_label domain choices hP hA hY outer i x u m hm hx hsurvive
  simpa only [frame.root_own_eq_integral_coordinates, literalOrientedWord, List.map_map, Function.comp_def,
    forcingOwnClock, Equiv.symm_apply_apply, mainRosterOperator, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using hmatch

end MainPrimeOrientedRoster

end
end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingReachedRootSurvival. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Restore the original initial counts at each reached left label after joint deletion. -/

namespace Erdos269Proof.MainPrimeOrientedRoster

open scoped Classical

noncomputable section


variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  {G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands}
  {domain : SourceStageDomain (witnessIntegerLattice W)}
  {i : Fin r} {a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i}

def InitialChoice.OmitsSparse (choice : G.InitialChoice domain i a) : Prop :=
  match choice with
  | .sparse _ => True
  | _ => False

def InitialChoice.OmitsRatio (choice : G.InitialChoice domain i a) : Prop :=
  match choice with
  | .ratio _ => True
  | _ => False

theorem initial_choice_sparse_bound [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    (allowed : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    (loss : ℝ) (M U : ℤ) (cap : Finset ℤ)
    (choice : G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a)
    (hc : G.InitialChoiceCertified time direction hdir allowed bases labels loss M U cap i a choice)
    (hs : choice.OmitsSparse)
    (tube : SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir)
    (htube : tube ∈ allowed) (l : ℤ × ℤ) (hl : l ∈ labels) :
    ((G.initialOccupied i a tube.bases l.1 l.2).card : ℝ) ≤ tube.nominalPopulation / loss := by
  cases choice with
  | sparse e => exact hc tube htube l hl
  | ratio e | originalTerminal e | retained e _ => exact False.elim hs

section Frame

variable {X h H τ ℓ μ g c : ℝ}
  (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)
  (G : MainPrimeOrientedRoster p ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)

theorem literal_sparse_occupied_eq_initial
    (bases : Finset frame.lattice) (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    G.literalSparseRootOccupied frame bases m key =
      G.initialOccupied (p.symm key.1.1) key.2.2.2 bases
        (key.1.2 + key.2.1.2 - (key.2.2.1 : ℤ)) m := by
  ext x
  rw [G.mem_literalSparseRootOccupied, G.initialTermCrossing_literal]
  simp only [initialOccupied, Finset.mem_filter, frame.root_own_eq_integral_coordinates]


theorem literal_sparse_bound_of_initial_choice
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (allowed : Set (SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed))
    (htube : tube ∈ allowed)
    (bases : Finset frame.lattice) (labels : Finset (ℤ × ℤ)) (loss : ℝ) (M U : ℤ) (cap : Finset ℤ)
    (choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a)
    (hChoices : ∀ i a, G.InitialChoiceCertified frame.time frame.speed frame.reference_time_speed
      allowed bases labels loss M U cap i a (choices i a))
    (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (hs : (choices (p.symm key.1.1) key.2.2.2).OmitsSparse)
    (hLabel : (key.1.2 + key.2.1.2 - (key.2.2.1 : ℤ), m) ∈ labels) :
    ((G.literalSparseRootOccupied frame tube.bases m key).card : ℝ) ≤ tube.nominalPopulation / loss := by
  rw [G.literal_sparse_occupied_eq_initial frame]
  exact initial_choice_sparse_bound (G := G) (i := p.symm key.1.1) (a := key.2.2.2)
    frame.time frame.speed frame.reference_time_speed allowed bases labels loss M U cap
    (choices (p.symm key.1.1) key.2.2.2) (hChoices (p.symm key.1.1) key.2.2.2) hs
    tube htube (key.1.2 + key.2.1.2 - (key.2.2.1 : ℤ), m) hLabel


theorem reached_initial_choice_survives
    (domain : SourceStageDomain frame.lattice) (choices : ∀ i a, G.InitialChoice domain i a)
    (events : Finset (P × ℤ)) (q : P) (offset m : ℤ) (hevent : (q,offset) ∈ events)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) (p.symm q))
    (ha : a ∈ G.initialTerms (p.symm q)) (x : frame.lattice)
    (hArc : ∀ key ∈ G.literalArcKeys events [] (fun _ => -1),
      frame.mainArcAt (mainRowPeriods (fun k => (p k : ℕ))) (fun i e => e i) (G.literalArc m key) x = 0)
    (hSparse : ∀ key ∈ G.literalSparseCrossingKeys events [] (fun _ => -1)
      (fun key => (choices (p.symm key.1.1) key.2.2.2).OmitsSparse),
      G.literalCrossingAt frame m key x = 0)
    (hRatio : (choices (p.symm q) a).OmitsRatio →
      G.initialTermCrossing (p.symm q) a m (frame.integralCoordinates x (p.symm q) + offset) = ∅) :
    (choices (p.symm q) a).survives x offset m := by
  let key := reachedRootKey q offset a
  cases hc : choices (p.symm q) a with
  | retained ht root =>
    simp only [InitialChoice.survives]
  | originalTerminal ht =>
    have hk := G.reachedRootKey_arc_mem events q offset hevent a ha ht
    have hzero := (G.reachedRootKey_arc_exact frame q offset m a x ht).symm.trans (hArc key hk)
    simpa only [hc, InitialChoice.survives, frame.root_own_eq_integral_coordinates] using hzero
  | sparse ht =>
    have hk := G.reachedRootKey_crossing_mem events q offset hevent a ha ht
    have hs : key ∈ G.literalSparseCrossingKeys events [] (fun _ => -1)
        (fun key => (choices (p.symm key.1.1) key.2.2.2).OmitsSparse) :=
      (G.mem_literalSparseCrossingKeys _ _ _ _ _).mpr
        ⟨hk, by simp only [key, reachedRootKey, hc, InitialChoice.OmitsSparse]⟩
    have hz := G.abs_literalCrossingAt frame m key x
    rw [hSparse key hs, Int.cast_zero, abs_zero, G.reachedRootKey_crossing_exact] at hz
    have hz' : (G.initialTermCrossing (p.symm q) a m
        (frame.integralCoordinates x (p.symm q) + offset)).ncard = 0 := by exact_mod_cast hz.symm
    simp only [InitialChoice.survives, initialTermResidual, ite_eq_right ht, frame.root_own_eq_integral_coordinates,
      hz', Int.natCast_zero, mul_zero]
  | ratio ht =>
    have he := hRatio (by simp only [hc, InitialChoice.OmitsRatio])
    simp only [InitialChoice.survives, initialTermResidual, ite_eq_right ht, frame.root_own_eq_integral_coordinates,
      he, Set.ncard_empty, Int.natCast_zero, mul_zero]

end Frame
end
end Erdos269Proof.MainPrimeOrientedRoster

end
