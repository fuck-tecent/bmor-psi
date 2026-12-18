import Conjectures.Erdos.P269.Part51
noncomputable section
/- Inlined local module ForcingPhysicalRootDrift. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The omitted initial terms and literal cutoffs recover the actual root up to the common drift. -/
namespace Erdos269Proof.MainPrimeOrientedRoster

open scoped Classical

noncomputable section


variable {r : ℕ} {P : Finset ℕ} {labels : Fin r ≃ P} {ref : Fin r}
  {X h H τ ℓ μFrame g c A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ))) ref X h H τ ℓ μFrame g c)
  (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)

def physicalInitialRoot (row : Fin r) (x : frame.lattice) (u m : ℤ) : ℤ :=
  let q := labels row
  ownClockPacket ((G.literalOrientedWord.map (forcingOwnClock q)).map (fun e => m * e))
    (forcingSmoothOwnCount (P.erase (q : ℕ)) (q : ℕ)) (frame.integralCoordinates x row + u)


theorem initial_roster_drift_at_reached_corners
    {ι : Type*} {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) frame.lattice ι steps M U arity scaleCap shiftCap ampCap stepCap)
    (bases : Finset frame.lattice) (outer : Set frame.lattice)
    (choices : ∀ i a, G.InitialChoice
      (fun x u m => x ∈ bases ∧ (u, m) ∈ forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0)) i a)
    (hinitCount : ∀ row x u m,
      (x ∈ bases ∧ (u, m) ∈ forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0)) →
      recursiveSourceRosterCount ((run.level 0).roster row) x u m =
        recursiveSourceRosterCount ((G.initialSourceTrainingState _ choices outer).roster row) x u m)
    (hP : ∀ q ∈ P, q.Prime) (hA : 0 ≤ A) (hY : 0 < Y)
    {boost : ℝ} (hπ : ∀ i, (mainRowPeriods (fun j => (labels j : ℕ)) i)⁻¹ ≤ Q)
    (hsmall : 4 * Q * Y ^ (-(b - boost)) < 1)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2 * M)) (hscale : 1 ≤ scaleCap steps) (hshift : 0 ≤ shiftCap steps)
    (x : Fin 4 → frame.lattice) (hbases : ∀ i, x i ∈ bases) (houter : ∀ i, x i ∈ (run.level steps).outer) :
    let domain : SourceStageDomain frame.lattice := fun x u m =>
      x ∈ bases ∧ (u, m) ∈ forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0)
    let m := sourceStageInitialScale run.amplifier steps μ
    let events := forcingReachedRootEvents run.slots (run.forcingPrimeClock labels) run.amplifier steps U μ
    let period := mainRowPeriods (fun j => (labels j : ℕ))
    (m : ℝ) ≤ Y ^ boost →
    (∀ i key, key ∈ G.literalAllKeys events [] (fun _ => -1) →
      let j := labels.symm key.1.1
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainRowCutoffReady (fun k : MainComplement (Fin r) j => period k) (period j)
        bands (mainFundedBandCap A Y γ ε bands) ((G.returns j key.2.2.2.2.1).clock j) m
        (frame.integralCoordinates (x i) j + G.literalOffset m key)) →
    (∀ i key, key ∈ G.literalArcKeys events [] (fun _ => -1) →
      frame.mainArcAt period (fun j e => e j) (G.literalArc m key) (x i) = 0) →
    (∀ i key, key ∈ G.literalSparseCrossingKeys events [] (fun _ => -1)
        (fun key => (choices (labels.symm key.1.1) key.2.2.2).OmitsSparse) →
      G.literalCrossingAt frame m key (x i) = 0) →
    (∀ i q u, (q, u) ∈ events → ∀ a ∈ G.initialTerms (labels.symm q),
      (choices (labels.symm q) a).OmitsRatio →
      G.initialTermCrossing (labels.symm q) a m
        (frame.integralCoordinates (x i) (labels.symm q) + u) = ∅) →
    ∀ row u, -(U : ℤ) ≤ u → u ≤ -1 →
      ∀ L ∈ sourceStageActualSuffixLabels run.slots (fun j a => run.clock j a row) run.amplifier steps 0,
      ∃ drift : ℤ, ∀ i, G.physicalInitialRoot frame row (x i) (L.own u μ) (L.scale μ) =
        recursiveSourceRosterCount ((run.level 0).roster row) (x i) (L.own u μ) (L.scale μ) + drift := by
  intro domain m events period hmCap hCut hArc hSparse hRatio
  have hM : 0 < M := by have h := (Finset.mem_Ico.mp hμ).2; omega
  have hm (i : Fin r) (L : SourceStageLongLabel)
      (hL : L ∈ sourceStageActualSuffixLabels run.slots (fun j a => run.clock j a i) run.amplifier steps 0) :
      L.scale μ = m := by
    simpa only [Nat.zero_add] using
      sourceStage_reached_suffix_scale run.slots (fun j a => run.clock j a i) run.amplifier steps 0 μ hL
  have hm₀ : 0 < m := sourceStageInitialScale_pos run.amplifier
    (fun j _ => run.amplifier_pos j) (by exact_mod_cast hM.trans_le (Finset.mem_Ico.mp hμ).1)
  have hmR : 0 ≤ (m : ℝ) := by exact_mod_cast hm₀.le
  have hwidth (j : Fin r) : (m : ℝ) * (4 * Y ^ (-b)) / period j < 1 := by
    have hp : 0 < period j := Real.log_pos (by exact_mod_cast (hP (labels j) (labels j).property).one_lt)
    have hb := forcing_main_terminal_scaled_width hY hp hmR
      (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa using hmCap) (show |4 * Y ^ (-b)| ≤ 4 * Y ^ (-b) by rw [abs_of_nonneg (by positivity)])
      (hπ j)
    exact (le_abs_self _).trans_lt ((by simpa only [one_mul] using hb :
      |(m : ℝ) * (4 * Y ^ (-b)) / period j| ≤ 4 * Q * Y ^ (-(b - boost))).trans_lt hsmall)
  have forPrime (q : P) (u : ℤ) (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1)
      (L : SourceStageLongLabel) (hL : L ∈ sourceStageActualSuffixLabels run.slots
        (fun j a => run.clock j a (labels.symm q)) run.amplifier steps 0) :
      ∃ drift : ℤ, ∀ i, G.physicalInitialRoot frame (labels.symm q) (x i) (L.own u μ) (L.scale μ) =
        recursiveSourceRosterCount ((run.level 0).roster (labels.symm q))
          (x i) (L.own u μ) (L.scale μ) + drift := by
    let row := labels.symm q
    let offset := L.own u μ
    have hScale := hm row L hL
    have hEvent : (q, offset) ∈ events :=
      forcing_reached_event_mem run.slots (run.forcingPrimeClock labels) run.amplifier steps U μ
        q hL hu hu'
    refine ⟨G.initialSourceDrift row m, fun i => ?_⟩
    have hf := run.initial_forecast_at_actual_suffix row (x i) (houter i) hμ hscale hshift hu hu' hL
    rw [hScale] at hf
    have hd : domain (x i) offset m := ⟨hbases i, forcing_initial_classification_of_forecast hM hf⟩
    have ha (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) row)
        (ha : a ∈ G.initialTerms row) :
        (choices row a).survives (x i) offset m :=
      G.reached_initial_choice_survives frame domain choices events q offset m hEvent a ha (x i)
        (hArc i) (hSparse i) (hRatio i q offset hEvent a ha)
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    have hc (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) row)
        (ha : a ∈ G.initialTerms row) :
        mainRowCutoffReady (fun k : MainComplement (Fin r) row => period k) (period row)
          bands (mainFundedBandCap A Y γ ε bands) ((G.returns row a.2.1).clock row) m
          (frame.integralCoordinates (x i) row + offset + m * G.initialTermLogOffset row a) := by
      let key := reachedRootKey q offset a
      have hk : key ∈ G.literalAllKeys events [] (fun _ => -1) := (G.mem_literalAllKeys _ _ _ _).mpr
        ⟨hEvent, by simp [key, reachedRootKey, forcingPacketTerms], by change 0 < 1; decide, ha⟩
      have hcut := hCut i key hk
      change mainRowCutoffReady (fun k : MainComplement (Fin r) row => period k) (period row)
        bands (mainFundedBandCap A Y γ ε bands) ((G.returns row a.2.1).clock row) m
        (frame.integralCoordinates (x i) row + G.literalOffset m key) at hcut
      have ho : G.literalOffset m key = offset + m * G.initialTermLogOffset row a := by
        simp only [key, reachedRootKey, initialTermLogOffset, literalOffset, add_zero, Nat.cast_zero, sub_zero, row]
      simpa only [ho, add_assoc] using hcut
    rw [hScale, hinitCount row (x i) offset m hd]
    exact G.initialSourceTrainingState_physical_exact_at_label frame hP hA hY domain choices outer
      row (x i) offset m hm₀ hd ha hc (fun a _ _ => hwidth _)
  intro row u hu hu' L hL
  have hL' : L ∈ sourceStageActualSuffixLabels run.slots
      (fun j a => run.clock j a (labels.symm (labels row))) run.amplifier steps 0 := by
    simpa only [Equiv.symm_apply_apply] using hL
  simpa only [Equiv.symm_apply_apply] using forPrime (labels row) u hu hu' L hL'

end

end Erdos269Proof.MainPrimeOrientedRoster

end

/- Inlined local module SourceStageActualWordCongruence. -/
section


/-! Equality to the physical root is needed only at the actual reached labels. -/
namespace Erdos269Proof

private theorem recursiveSourceWord_sub {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (f g : X → ℤ → ℤ → ℤ) (n : ℕ) :
    recursiveSourceWord slots clock amp (fun x h m => f x h m - g x h m) n =
      fun x h m => recursiveSourceWord slots clock amp f n x h m -
        recursiveSourceWord slots clock amp g n x h m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x h m
    simp only [recursiveSourceWord, ih, sourceStagePacketSum, mul_sub, Finset.sum_sub_distrib]

theorem recursiveSourceWord_eq_of_actual_suffixes {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (f g : X → ℤ → ℤ → ℤ) (n : ℕ) (x : X) (u μ : ℤ)
    (hroot : ∀ L ∈ sourceStageActualSuffixLabels slots clock amp n 0,
      f x (L.own u μ) (L.scale μ) = g x (L.own u μ) (L.scale μ)) :
    recursiveSourceWord slots clock amp f n x u μ = recursiveSourceWord slots clock amp g n x u μ := by
  have hzero := sourceStage_saved_chart_word_zero slots clock amp n 0
    (fun y h m => f y h m - g y h m) x u μ (fun L hL => sub_eq_zero.mpr (hroot L hL))
  simp only [Nat.zero_add, recursiveSourceWord_sub, sub_eq_zero] at hzero
  exact hzero

theorem recursiveSourceWord_balance_of_actual_suffixes {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (f g : X → ℤ → ℤ → ℤ) (n : ℕ) (x : Fin 4 → X) (u μ : ℤ)
    (hroot : ∀ i, ∀ L ∈ sourceStageActualSuffixLabels slots clock amp n 0,
      f (x i) (L.own u μ) (L.scale μ) = g (x i) (L.own u μ) (L.scale μ))
    (hbalance : recursiveSourceWord slots clock amp f n (x 0) u μ +
        recursiveSourceWord slots clock amp f n (x 3) u μ =
      recursiveSourceWord slots clock amp f n (x 1) u μ +
        recursiveSourceWord slots clock amp f n (x 2) u μ) :
    recursiveSourceWord slots clock amp g n (x 0) u μ +
        recursiveSourceWord slots clock amp g n (x 3) u μ =
      recursiveSourceWord slots clock amp g n (x 1) u μ +
        recursiveSourceWord slots clock amp g n (x 2) u μ := by
  have heq (i : Fin 4) := recursiveSourceWord_eq_of_actual_suffixes slots clock amp f g n (x i) u μ (hroot i)
  rw [← heq 0, ← heq 3, ← heq 1, ← heq 2]
  exact hbalance

end Erdos269Proof

end

/- Inlined local module ForcingRootDriftBalance. -/
section


/-! A common drift at each reached root label cancels across the four bases. -/

namespace Erdos269Proof

private theorem recursiveSourceWord_alternating {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (f : X → ℤ → ℤ → ℤ) (x : Fin 4 → X) (n : ℕ) (h m : ℤ) :
    recursiveSourceWord slots clock amp
        (fun (_ : Unit) j k => f (x 0) j k + f (x 3) j k - f (x 1) j k - f (x 2) j k) n () h m =
      recursiveSourceWord slots clock amp f n (x 0) h m +
        recursiveSourceWord slots clock amp f n (x 3) h m -
        recursiveSourceWord slots clock amp f n (x 1) h m -
        recursiveSourceWord slots clock amp f n (x 2) h m := by
  induction n generalizing h m with
  | zero => rfl
  | succ n ih =>
    simp only [recursiveSourceWord, ih, sourceStagePacketSum, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem recursiveSourceWord_balance_of_actual_root_drift {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (genuine certified : X → ℤ → ℤ → ℤ) (n : ℕ) (x : Fin 4 → X) (u μ : ℤ)
    (hroot : ∀ L ∈ sourceStageActualSuffixLabels slots clock amp n 0,
      ∃ d : ℤ, ∀ i, genuine (x i) (L.own u μ) (L.scale μ) = certified (x i) (L.own u μ) (L.scale μ) + d)
    (hbalance : recursiveSourceWord slots clock amp certified n (x 0) u μ +
        recursiveSourceWord slots clock amp certified n (x 3) u μ =
      recursiveSourceWord slots clock amp certified n (x 1) u μ +
        recursiveSourceWord slots clock amp certified n (x 2) u μ) :
    recursiveSourceWord slots clock amp genuine n (x 0) u μ +
        recursiveSourceWord slots clock amp genuine n (x 3) u μ =
      recursiveSourceWord slots clock amp genuine n (x 1) u μ +
        recursiveSourceWord slots clock amp genuine n (x 2) u μ := by
  let F (f : X → ℤ → ℤ → ℤ) (_ : Unit) (h m : ℤ) :=
    f (x 0) h m + f (x 3) h m - f (x 1) h m - f (x 2) h m
  have he := recursiveSourceWord_eq_of_actual_suffixes slots clock amp (F genuine) (F certified) n () u μ
    (fun L hL => by
      obtain ⟨d, hd⟩ := hroot L hL
      dsimp only [F]
      rw [hd 0, hd 3, hd 1, hd 2]
      ring)
  change recursiveSourceWord slots clock amp
      (fun (_ : Unit) h m => genuine (x 0) h m + genuine (x 3) h m - genuine (x 1) h m - genuine (x 2) h m)
        n () u μ =
    recursiveSourceWord slots clock amp
      (fun (_ : Unit) h m => certified (x 0) h m + certified (x 3) h m -
        certified (x 1) h m - certified (x 2) h m) n () u μ at he
  rw [recursiveSourceWord_alternating slots clock amp genuine x,
    recursiveSourceWord_alternating slots clock amp certified x] at he
  linarith only [he, hbalance]

end Erdos269Proof


end

/- Inlined local module ForcingAdaptiveSourceBalance. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The selected terminal counts balance the genuine word on every prime row. -/

namespace Erdos269Proof.SourceStageRealizedTrace

theorem genuine_word_balanced_at_selected_multiplier
    {R X E ι P₀ P₁ : Type*} [Fintype R] [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
    {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace R X ι steps M U arity scaleCap shiftCap ampCap stepCap)
    (hinit : (run.level 0).allGuards = (run.level 0).guard)
    {bound : ℕ} (hsteps : bound < steps)
    (hinitial : ∀ (row : R) (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k),
      (c, .continued k raw) ∈ (run.level 0).roster row → k ≤ bound)
    (hscale : 1 ≤ scaleCap steps) (hshift : 0 ≤ shiftCap steps)
    {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}
    (D : SourceStageTerminalRosterData point root saved (sourceStageJointTerminalRoster (run.level steps).roster))
    (genuine : R → X → ℤ → ℤ → ℤ) {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2 * M))
    (x : Fin 4 → X) (hx : x 0 + x 3 = x 1 + x 2)
    (hprofile : ∀ i, D.shortProfile U μ (x 0) = D.shortProfile U μ (x i))
    (houter : ∀ i, x i ∈ (run.level steps).outer)
    (hsurvives : ∀ i, sourceStageAncestorSurvives run.amplifier (fun j => (run.level j).guard) steps (x i) μ)
    (hzero : ∀ (row : R) (i : Fin 4) (u : ℤ), -(U : ℤ) ≤ u → u ≤ -1 →
      ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k),
        (c, .deferred k raw) ∈ (run.level steps).roster row → raw.count (x i) u μ = 0)
    (hroot : ∀ row, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
      ∀ L ∈ sourceStageActualSuffixLabels run.slots (fun j k => run.clock j k row) run.amplifier steps 0,
        ∃ d : ℤ, ∀ i, genuine row (x i) (L.own u μ) (L.scale μ) =
          recursiveSourceRosterCount ((run.level 0).roster row) (x i) (L.own u μ) (L.scale μ) + d) :
    ∀ row, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
      let value := fun i => recursiveSourceWord run.slots (fun j k => run.clock j k row) run.amplifier
        (genuine row) steps (x i) u μ
      value 0 + value 3 = value 1 + value 2 := by

  intro row u hlo hhi
  dsimp only
  have hnone (r : R) (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k) :
      (c, .continued k raw) ∉ (run.level steps).roster r := by
    intro hm
    have hr := run.continued_rank_le bound hinitial le_rfl r c k raw hm
    omega
  have hbalance := run.terminal_word_profile_balanced D hinit hscale hshift hnone hμ x hx hprofile
    houter hsurvives hzero row u hlo hhi
  exact recursiveSourceWord_balance_of_actual_root_drift run.slots (fun j k => run.clock j k row)
    run.amplifier (genuine row) (recursiveSourceRosterCount ((run.level 0).roster row)) steps x u μ
    (hroot row u hlo hhi) hbalance

end Erdos269Proof.SourceStageRealizedTrace


end

/- Inlined local module ForcingFinalTraceCertificates. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The arithmetic and survivor certificates at one point of the selected tube. -/
namespace Erdos269Proof.MainPrimeOrientedRoster

open scoped Classical

noncomputable section


variable {r : ℕ} {P : Finset ℕ} {labels : Fin r ≃ P} {ref : Fin r}
  {X h H τ ℓ μFrame g c A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ))) ref X h H τ ℓ μFrame g c)
  (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)

abbrev cutoffAt (m : ℤ) (key : LiteralArcKey (p := labels) (A := A) (Y := Y)
    (γ := γ) (ε := ε) (bands := bands)) (x : frame.lattice) : Prop :=
  let j := labels.symm key.1.1
  let period := mainRowPeriods (fun i => (labels i : ℕ))
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  mainRowCutoffReady (fun k : MainComplement (Fin r) j => period k) (period j)
    bands (mainFundedBandCap A Y γ ε bands) ((G.returns j key.2.2.2.2.1).clock j) m
    (frame.integralCoordinates x j + G.literalOffset m key)

abbrev terminalAt (m : ℤ) (key : LiteralArcKey (p := labels) (A := A) (Y := Y)
    (γ := γ) (ε := ε) (bands := bands)) (x : frame.lattice) : ℤ :=
  frame.mainArcAt (mainRowPeriods (fun i => (labels i : ℕ))) (fun j e => e j) (G.literalArc m key) x

variable {ι : Type*} {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  (run : SourceStageRealizedTrace (Fin r) frame.lattice ι steps M U arity scaleCap shiftCap ampCap stepCap)

noncomputable abbrev traceLongWord (μ : ℕ) : List (P → ℤ) :=
  sourceStageScaledClocks run.slots (run.forcingPrimeClock labels) run.amplifier steps (μ : ℤ)

noncomputable abbrev traceInitialScale (μ : ℕ) : ℤ :=
  sourceStageInitialScale run.amplifier steps (μ : ℤ)

noncomputable abbrev traceReachedEvents (μ : ℕ) : Finset (P × ℤ) :=
  forcingReachedRootEvents run.slots (run.forcingPrimeClock labels) run.amplifier steps U μ

structure FinalTraceBaseCertificate (trainingBases : Finset frame.lattice)
    (choices : ∀ i a, G.InitialChoice
      (fun x u m => x ∈ trainingBases ∧ (u, m) ∈ forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0))
      i a)
    (μ : ℕ) (short : P → ℤ) (events : Finset (P × ℤ))
    (sparse : Finset (LiteralArcKey (p := labels) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)))
    (crossingBound : ℝ) (x : frame.lattice) : Prop where
  training_base : x ∈ trainingBases
  final_outer : x ∈ (run.level steps).outer
  ancestor_guards : sourceStageAncestorSurvives run.amplifier (fun j => (run.level j).guard) steps x μ
  deferred_zero : ∀ (row : Fin r) (u : ℤ), -(U : ℤ) ≤ u → u ≤ -1 →
    ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart frame.lattice k),
      (c, .deferred k raw) ∈ (run.level steps).roster row → raw.count x u μ = 0
  reached_cutoff : ∀ key ∈ G.literalAllKeys (traceReachedEvents frame run μ) [] (fun _ => -1),
    G.cutoffAt frame (traceInitialScale frame run μ) key x
  reached_terminal : ∀ key ∈ G.literalArcKeys (traceReachedEvents frame run μ) [] (fun _ => -1),
    G.terminalAt frame (traceInitialScale frame run μ) key x = 0
  reached_sparse : ∀ key ∈ G.literalSparseCrossingKeys (traceReachedEvents frame run μ) [] (fun _ => -1)
    (fun key => (choices (labels.symm key.1.1) key.2.2.2).OmitsSparse),
    G.literalCrossingAt frame (traceInitialScale frame run μ) key x = 0
  reached_ratio : ∀ q u, (q, u) ∈ traceReachedEvents frame run μ →
    ∀ a ∈ G.initialTerms (labels.symm q), (choices (labels.symm q) a).OmitsRatio →
      G.initialTermCrossing (labels.symm q) a (traceInitialScale frame run μ)
        (frame.integralCoordinates x (labels.symm q) + u) = ∅
  literal_cutoff : ∀ key ∈ G.literalAllKeys events (traceLongWord frame run μ) short,
    G.cutoffAt frame (traceInitialScale frame run μ) key x
  literal_terminal : ∀ key ∈ G.literalArcKeys events (traceLongWord frame run μ) short,
    G.terminalAt frame (traceInitialScale frame run μ) key x = 0
  literal_sparse : ∀ key ∈ sparse, G.literalCrossingAt frame (traceInitialScale frame run μ) key x = 0
  literal_dense : ∀ key ∈ G.literalCrossingKeys events (traceLongWord frame run μ) short, key ∉ sparse →
    ((G.literalCrossingSet frame (traceInitialScale frame run μ) key x).ncard : ℝ) ≤ crossingBound


theorem final_trace_certificates_balance {P₀ P₁ : Type} [Fintype P₀] [Fintype P₁]
    [DecidableEq P₀] [DecidableEq P₁]
    (bases : Finset frame.lattice) (outer : Set frame.lattice)
    (choices : ∀ i a, G.InitialChoice
      (fun x u m => x ∈ bases ∧ (u, m) ∈ forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0)) i a)
    (hinitCount : ∀ row x u m,
      (x ∈ bases ∧ (u, m) ∈ forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0)) →
      recursiveSourceRosterCount ((run.level 0).roster row) x u m =
        recursiveSourceRosterCount ((G.initialSourceTrainingState _ choices outer).roster row) x u m)
    (hguard : (run.level 0).allGuards = (run.level 0).guard)
    (hinitial : ∀ (row : Fin r) (w : ℤ) (k : ℕ) (raw : SourceStageRawChart frame.lattice k),
      (w, .continued k raw) ∈ (run.level 0).roster row → k ≤ r)
    (hsteps : r < steps) (hscale : 1 ≤ scaleCap steps) (hshift : 0 ≤ shiftCap steps)
    {root : P₀ → Submodule ℤ ((frame.lattice × ℤ) × ℤ)}
    {saved : P₁ → SourceStageSavedMaskBase frame.lattice}
    (data : SourceStageTerminalRosterData frame.terminalPoint root saved
      (sourceStageJointTerminalRoster (run.level steps).roster))
    (hfinite : ∀ i, Finite (frame.lattice ⧸ sourceRootTerminalBasePeriod (root i)))
    (hP : ∀ q ∈ P, q.Prime) (hA : 0 ≤ A) (hY : 0 < Y)
    {boost : ℝ} (hπ : ∀ j, (mainRowPeriods (fun i => (labels i : ℕ)) j)⁻¹ ≤ Q)
    (hsmall : 4 * Q * Y ^ (-(b - boost)) < 1)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2 * M)) (hm : (traceInitialScale frame run μ : ℝ) ≤ Y ^ boost)
    (x : Fin 4 → frame.lattice) (hx : x 0 + x 3 = x 1 + x 2)
    (hprofile : ∀ i, (data.forcingSavedTerminalData U μ hfinite).profile (x i) =
      (data.forcingSavedTerminalData U μ hfinite).profile (x 0))
    (short : P → ℤ) (events : Finset (P × ℤ))
    (sparse : Finset (LiteralArcKey (p := labels) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)))
    (crossingBound : ℝ)
    (hcert : ∀ i, FinalTraceBaseCertificate frame G run bases choices μ short events sparse crossingBound (x i)) :
    ∀ row : Fin r, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
      let value := fun i => recursiveSourceWord run.slots (fun j a => run.clock j a row) run.amplifier
        (G.physicalInitialRoot frame row) steps (x i) u μ
      value 0 + value 3 = value 1 + value 2 := by
  have hroot := G.initial_roster_drift_at_reached_corners frame run bases outer choices hinitCount hP hA hY
    hπ hsmall hμ hscale hshift x (fun i => (hcert i).training_base) (fun i => (hcert i).final_outer) hm
    (fun i => (hcert i).reached_cutoff) (fun i => (hcert i).reached_terminal)
    (fun i => (hcert i).reached_sparse) (fun i => (hcert i).reached_ratio)
  exact run.genuine_word_balanced_at_selected_multiplier hguard hsteps hinitial hscale hshift data
    (G.physicalInitialRoot frame) hμ x hx (fun i => by exact (hprofile i).symm)
    (fun i => (hcert i).final_outer) (fun i => (hcert i).ancestor_guards)
    (fun row i => (hcert i).deferred_zero row) hroot

end
end Erdos269Proof.MainPrimeOrientedRoster

end

/- Inlined local module ForcingInitialCutoffs. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The cutoff holds for all reached negative short labels after every realized suffix. -/
namespace Erdos269Proof

noncomputable section

open Filter

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {labels : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster labels ref W A Q Y γ ε c₀ a₀ ν b bands)

theorem initial_log_offset_bound (hP : ∀ p ∈ P, p.Prime) (hQ : 0 ≤ Q) (hY : 0 < Y)
    (hπ : ∀ i, (mainRowPeriods (fun j => (labels j : ℕ)) i)⁻¹ ≤ Q)
    (hHigh : Y ^ (-c₀) ≤ Y ^ (1 - ε)) (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) (ha : a ∈ G.initialTerms i) :
    |(G.initialTermLogOffset i a : ℝ)| ≤ 4 * (r * mainPrimeRosterBound r bands : ℕ) * Q * Y ^ (1 - ε) := by
  let D := 2 * Q * Y ^ (1 - ε)
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hmain e he := G.original_own_bound hP hπ hHigh i e he
  have hu := forcingRosterActualTerms_offset_abs_le (fun e : Fin r → ℤ => e i)
    G.clocks (G.terms i) hD hmain (G.term_bounds i).2.2 a ha
  have hr := G.literalReflection_abs_le i hD hmain
  have hJ : (G.clocks.length : ℝ) ≤ (r * mainPrimeRosterBound r bands : ℕ) := by exact_mod_cast G.clock_count
  unfold initialTermLogOffset
  push_cast
  calc
    _ ≤ 2 * (G.clocks.length : ℝ) * D := (abs_sub _ _).trans (by linarith only [hu, hr])
    _ ≤ 2 * (r * mainPrimeRosterBound r bands : ℕ) * D := by gcongr
    _ = _ := by dsimp only [D]; push_cast; ring

end MainPrimeOrientedRoster

theorem eventually_forcing_initial_root_cutoffs
    {r : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) (labels : Fin r ≃ P) (ref : Fin r)
    {A Q γ ε c₀ a₀ ν b c θ ℓ₀ : ℝ} {bands : ℕ}
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hc : 0 < c) (hℓ₀ : 0 < ℓ₀)
    (hε : ε ≤ 1) (hθ : θ < ε / 2)
    (hperiod : ∀ i, ℓ₀ ≤ mainRowPeriods (fun j => (labels j : ℕ)) i)
    (hπ : ∀ i, (mainRowPeriods (fun j => (labels j : ℕ)) i)⁻¹ ≤ Q)
    (htop : mainRowBandExponent γ ε bands = 1 - ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ {X h H τ ℓ μ g : ℝ}
      (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ))) ref X h H τ ℓ μ g c)
      (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)
      (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
      (x : frame.lattice) (u m : ℤ),
      x ∈ tube.bases → 0 ≤ m → (m : ℝ) ≤ Y ^ (ε / 2) → |(u : ℝ)| ≤ 2 * Y ^ (ε / 2) →
      Y ^ (-c₀) ≤ Y ^ (1 - ε) →
      (1 / 2 : ℝ) * Y ^ (1 - θ) ≤ frame.time tube.center - tube.T →
      ‖sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center‖ = 0 →
      tube.P ≤ 1 →
      ∀ i (a : MainPrimeOrientedRoster.InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i), a ∈ G.initialTerms i →
        let period := mainRowPeriods (fun j => (labels j : ℕ))
        letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
        mainRowCutoffReady (fun j : MainComplement (Fin r) i => period j) (period i)
          bands (mainFundedBandCap A Y γ ε bands) ((G.returns i a.2.1).clock i) m
          (frame.integralCoordinates x i + u + m * G.initialTermLogOffset i a) := by
  let period := mainRowPeriods (fun j => (labels j : ℕ))
  let C := 3 + 4 * (r * mainPrimeRosterBound r bands : ℕ) * Q
  have hp (i : Fin r) : 0 ≤ period i := hℓ₀.le.trans (hperiod i)
  have hgap : 1 - ε + ε / 2 < 1 - θ := by linarith only [hθ]
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have hx := Filter.eventually_all.2 (fun i : Fin r =>
    main_eventually_funded_return_cutoff period hp ref i hA
      (mul_pos hℓ₀ (half_pos (half_pos hc))) hgap bands htop (sub_nonneg.mpr hε))
  have hf := eventually_forcing_shifted_cutoff_lower (C := C) (lower := c / 2)
    (half_pos hc) (show 1 - ε / 2 < 1 - θ by linarith only [hθ])
  filter_upwards [eventually_ge_atTop (1 : ℝ), hx, hf] with Y hY hx hf
  intro X h H τ ℓ μ g frame G tube x u m hxt hm hmCap hU hHigh hleft hcenter hwidth i a ha
  dsimp only
  let shift := u + m * G.initialTermLogOffset i a
  let J : ℝ := (r * mainPrimeRosterBound r bands : ℕ)
  have hYp := zero_lt_one.trans_le hY
  have hBase : 1 ≤ Y ^ (1 - ε / 2) :=
    Real.one_le_rpow hY (by linarith only [hε])
  have hU' : |(u : ℝ)| ≤ 2 * Y ^ (1 - ε / 2) :=
    hU.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hε])) (by norm_num))
  have hShift : |(shift : ℝ)| ≤ (2 + 4 * J * Q) * Y ^ (1 - ε / 2) := by
    have he := G.initial_log_offset_bound hP hQ hYp hπ hHigh i a ha
    have hm₀ : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have hprod : (m : ℝ) * |(G.initialTermLogOffset i a : ℝ)| ≤ 4 * J * Q * Y ^ (1 - ε / 2) := by
      calc
        _ ≤ Y ^ (ε / 2) * (4 * J * Q * Y ^ (1 - ε)) :=
          mul_le_mul hmCap he (abs_nonneg _) (Real.rpow_nonneg hYp.le _)
        _ = _ := by
          rw [show Y ^ (ε / 2) * (4 * J * Q * Y ^ (1 - ε)) = 4 * J * Q * (Y ^ (ε / 2) * Y ^ (1 - ε)) by ring,
            ← Real.rpow_add hYp]
          congr 2
          ring
    dsimp only [shift]
    rw [Int.cast_add, Int.cast_mul]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hm₀]; linarith only [hU', hprod])
  have herr : ‖sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center‖ +
      tube.P + |(shift : ℝ)| ≤ C * Y ^ (1 - ε / 2) := by
    rw [hcenter]
    change 0 + tube.P + |(shift : ℝ)| ≤ (3 + 4 * J * Q) * Y ^ (1 - ε / 2)
    linarith only [hwidth, hShift, hBase]
  have hlow := frame.own_index_lower_on_tube tube i shift hc
    ((mul_nonneg (by norm_num) (Real.rpow_nonneg hYp.le _)).trans hleft) x hxt
  have hs : (c / 2) * Y ^ (1 - θ) - C * Y ^ (1 - ε / 2) ≤ (frame.integralCoordinates x i : ℝ) + shift := by
    rw [show (c / 2) * Y ^ (1 - θ) = c * ((1 / 2 : ℝ) * Y ^ (1 - θ)) by ring]
    exact (sub_le_sub (mul_le_mul_of_nonneg_left hleft hc.le) herr).trans hlow
  have hfront := hf _ hs
  have hmul : (ℓ₀ * (c / 2 / 2)) * Y ^ (1 - θ) ≤
      period i * ((frame.integralCoordinates x i + shift : ℤ) : ℝ) := by
    rw [Int.cast_add, mul_assoc]
    exact mul_le_mul (hperiod i) hfront (by positivity) (hp i)
  have hcut := hx i _ _ _ _ m _ hHigh (G.returns_valid i a.2.1).1 hm hmCap hmul
  simpa only [shift, add_assoc] using hcut

end
end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingCompressedGuard. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Transfer each saved guard slab to the actual positive final tube. -/

namespace Erdos269Proof

open Filter
open scoped Classical

theorem eventually_forcing_guard_label_bound (guardCap suffixCap : ℕ) {labelCost : ℝ}
    (hlabelCost : 0 < labelCost) :
    ∀ᶠ Y : ℝ in atTop, ∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (guards : Finset (SourceChamberForm P)) (suffix : Finset SourceStageLongLabel) (multiplier : ℕ),
      guards.card ≤ guardCap → suffix.card ≤ suffixCap →
      (guards.card : ℝ) * (forcingGuardMultipliers suffix multiplier).card ≤ Y ^ labelCost := by
  filter_upwards [(tendsto_rpow_atTop hlabelCost).eventually
    (eventually_ge_atTop (((guardCap * suffixCap : ℕ) : ℝ)))] with Y hY
  intro P _ _ guards suffix multiplier hg hs
  exact (show (guards.card : ℝ) * (forcingGuardMultipliers suffix multiplier).card ≤
      ((guardCap * suffixCap : ℕ) : ℝ) by
    exact_mod_cast Nat.mul_le_mul hg ((forcing_guard_multiplier_card suffix multiplier).trans hs)).trans hY

namespace PrimeForcingBudget

variable {r heightDegree : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
variable (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)


theorem compressed_actual_guard_loss
    {v : Fin r → ℝ} {ref : Fin r} {h c : ℝ} {n : ℕ}
    (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
      budget.μ (h * heightDegree + budget.μ) c)
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (stage : ForcingActualGuardStage frame.time.toLinearMap.ker)
    (suffix : Finset SourceStageLongLabel) (multiplier : ℕ)
    {timeLoss phaseLoss suffixLoss η labelCost : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hη : 0 < η) (hηCap : η ≤ 2 * budget.a)
    (hPTime : stage.phaseRadius ≤ stage.timeRadius) (hV : 1 ≤ stage.ownCap)
    (htimeLoss : timeLoss ≤ suffixLoss) (hphaseLoss : phaseLoss ≤ suffixLoss)
    (hsuffix : suffixLoss < η / (100 * ((r : ℝ) + 1)))
    (hp : budget.p < η / (100 * ((r : ℝ) + 1))) (hlabelCost : labelCost ≤ η / 4)
    (hactual : stage.multipliers multiplier = forcingGuardMultipliers suffix multiplier) :
    let Y := spectralDyadic n ^ τ
    let spare := η / (100 * ((r : ℝ) + 1))
    let ε := latticeCoordinateConstantSum r / Y ^ (2 * budget.a)
    tube ∈ sourceStageCompressedTubes frame.lattice frame.time frame.speed frame.reference_time_speed
      Y stage.timeRadius stage.phaseRadius timeLoss phaseLoss ε →
    Y ^ (1 - 4 * budget.a) ≤ tube.T → Y ^ (-C * budget.a) ≤ tube.P →
    (r : ℝ) * latticeCoordinateConstantSum r ≤ Y ^ (2 * budget.a) →
    (4 : ℝ) ≤ Y ^ spare →
    (∀ f ∈ stage.guards, f.own ≠ 0 →
      (f.timeAmplitude stage.timeRadius ≤ |f.own| / 32 ∨
        64 * |f.own| * stage.ownCap * Y ^ η ≤ f.timeAmplitude stage.timeRadius) ∧
      (f.phaseAmplitude stage.phaseRadius ≤ |f.own| / 32 ∨
        64 * |f.own| * stage.ownCap * Y ^ η ≤ f.phaseAmplitude stage.phaseRadius)) →
    (stage.guards.card : ℝ) * (forcingGuardMultipliers suffix multiplier).card ≤ Y ^ labelCost →
    ((frame.guardBadOn tube stage multiplier).card : ℝ) ≤
      sourceChamberSlabConstant frame.phaseRank * (1 + (r : ℝ) * latticeCoordinateConstantSum r) *
        Y ^ (-budget.p) * tube.nominalPopulation := by
  dsimp only
  intro htube hTmesh hPmesh hmesh hfour hchoice hlabel
  obtain ⟨hc, hTlow, hTup, hPlow, hPup, _⟩ := htube
  let Y := spectralDyadic n ^ τ
  let spare := η / (100 * ((r : ℝ) + 1))
  have hY : 1 ≤ Y := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hτ.le
  have hY₀ := zero_lt_one.trans_le hY
  have hT₀ : 0 < stage.timeRadius := (mul_pos (by norm_num : (0 : ℝ) < 4) tube.Tpos).trans_le hTup
  have hP₀ : 0 < stage.phaseRadius := tube.Ppos.trans_le hPup
  have htime : tube.T + |frame.time (tube.center - 0)| ≤ stage.timeRadius := by
    rw [sub_zero, hc, map_smul, frame.reference_time_speed, smul_eq_mul, mul_one,
      abs_of_nonneg (mul_nonneg (by norm_num) tube.Tpos.le)]
    linarith only [hTup]
  have hphase : tube.P + ‖sourceChamberPhaseCoordinate frame.time frame.speed
      frame.reference_time_speed (tube.center - 0)‖ ≤ stage.phaseRadius := by
    rw [sub_zero, hc, map_smul, forcing_phase_coordinate_on_direction, smul_zero]
    change tube.P + ‖((0 : frame.time.toLinearMap.ker) : integerColumnSpace frame.columns)‖ ≤ stage.phaseRadius
    simpa only [Submodule.coe_zero, norm_zero, add_zero] using hPup
  have hTr : stage.timeRadius * Y ^ (-(suffixLoss + spare)) ≤ tube.T := by
    apply forcing_guard_radius_after_quarter hY₀ hT₀.le hfour
    have hb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
      (neg_le_neg htimeLoss)) hT₀.le
    linarith only [hb, hTlow]
  have hPr : stage.phaseRadius * Y ^ (-(suffixLoss + spare)) ≤ tube.P := by
    apply forcing_guard_radius_after_quarter hY₀ hP₀.le hfour
    have hb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY
      (neg_le_neg hphaseLoss)) hP₀.le
    linarith only [hb, hPlow, tube.Ppos]
  have hmargin := (forcing_stage_guard_reserve frame.phase_rank_le hη hsuffix hp hlabelCost).1.le
  unfold PrimeSpectralMeshFrame.guardBadOn
  rw [hactual]
  exact frame.guard_deletions_at_actual_multipliers budget tube 0 hτ.le hh hcap hη.le hηCap
    hV hPTime htime hphase stage.amplifier stage.guards (forcingGuardMultipliers suffix multiplier)
    hTmesh hPmesh hmesh hTr hPr hchoice hlabel hmargin

end PrimeForcingBudget

end Erdos269Proof

end

/- Inlined local module SourceStageRadiusObservation. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The positive final observation belongs to every saved stage's permitted tube family. -/
namespace Erdos269Proof

open Filter

namespace SourceStageRadiusLedger

variable {r d : ℕ} {κ a Y : ℝ} {low high : List ℝ → ℝ}
  {R : PrimeForcingRankNumerics r d κ a low high} (ledger : SourceStageRadiusLedger R Y)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : Submodule ℤ E} {time : E →L[ℝ] ℝ} {direction : E} {hdir : time direction = 1}

theorem observed_in_suffix_family (hY : 0 < Y) {i : ℕ} (hi : i ≤ R.stages.length)
    (tube : SourceStageProspectiveTube Γ time direction hdir) {ε : ℝ}
    (hc : tube.center = (3 * tube.T) • direction) (htime : tube.T = ledger.time R.stages.length / 4)
    (hphase : tube.P = ledger.phase R.stages.length) (hε : tube.ε = ε) :
    let loss := R.radiusLossFrom i
    tube ∈ sourceStageCompressedTubes Γ time direction hdir Y (ledger.time i) (ledger.phase i)
      loss loss ε := by
  obtain ⟨ht, htu, hp, hpu⟩ := ledger.suffix hY hi
  exact ⟨hc, by linarith only [ht, htime], by linarith only [htu, htime],
    hphase.symm ▸ hp, hphase.symm ▸ hpu, hε⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem observed_bases_in_center_tube (hY : 0 < Y) {i : ℕ} (hi : i ≤ R.stages.length)
    (tube : SourceStageProspectiveTube Γ time direction hdir)
    (hc : tube.center = (3 * tube.T) • direction) (htime : tube.T = ledger.time R.stages.length / 4)
    (hphase : tube.P = ledger.phase R.stages.length) :
    (tube.bases : Set Γ) ⊆ sourceStageTubeOuter Γ time direction hdir (ledger.time i) (ledger.phase i) :=
  sourceStageCompressedTubes_bases_subset_outer (ledger.observed_in_suffix_family hY hi tube hc htime hphase rfl)

theorem observed_difference_radii (hY : 1 ≤ Y) {i : ℕ} (hi : i ≤ R.stages.length)
    (tube : SourceStageProspectiveTube Γ time direction hdir)
    (hc : tube.center = (3 * tube.T) • direction) (htime : tube.T = ledger.time R.stages.length / 4)
    (hphase : tube.P = ledger.phase R.stages.length) :
    let K := 2 * Y ^ R.radiusLossFrom i
    ledger.time i ≤ 2 * K * tube.T ∧ ledger.phase i ≤ 2 * K * tube.P := by
  simpa only [max_self] using sourceStageCompressedTubes_difference_radii hY
    (ledger.observed_in_suffix_family (zero_lt_one.trans_le hY) hi tube hc htime hphase rfl)

end SourceStageRadiusLedger

theorem PrimeForcingRankNumerics.eventually_observation_guard_reserves
    {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high) (suffixCap : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ i : Fin R.stages.length,
      let η := R.stages[i.val]?.getD 0
      (4 : ℝ) ≤ Y ^ (η / (100 * ((r : ℝ) + 1))) ∧
      ∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
        (guards : Finset (SourceChamberForm P)) (suffix : Finset SourceStageLongLabel) (multiplier : ℕ),
        guards.card ≤ (sourceForcingCapacity r R.bands low high (R.stages.take i)).guards →
        suffix.card ≤ suffixCap →
        (guards.card : ℝ) * (forcingGuardMultipliers suffix multiplier).card ≤ Y ^ (η / 4) := by
  apply eventually_all.mpr
  intro i
  let η := R.stages[i.val]?.getD 0
  have hη : 0 < η := (R.radiusLoss_after_stage i.isLt (p := 0) le_rfl R.density_pos.le).1
  have hspare : 0 < η / (100 * ((r : ℝ) + 1)) := by positivity
  filter_upwards [(tendsto_rpow_atTop hspare).eventually (eventually_ge_atTop (4 : ℝ)),
    eventually_forcing_guard_label_bound
      (sourceForcingCapacity r R.bands low high (R.stages.take i)).guards suffixCap
      (labelCost := η / 4) (by positivity)] with Y hfour hlabels
  exact ⟨hfour, hlabels⟩

namespace PrimeForcingBudget

variable {r d heightDegree : ℕ} {C Cp L aCap H τ ℓ κ : ℝ} {pCap : ℝ → ℝ}
  (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
  {low high : List ℝ → ℝ} {R : PrimeForcingRankNumerics r d κ budget.a low high}


theorem guard_loss_on_observed_radius_ledger
    {v : Fin r → ℝ} {ref : Fin r} {h c : ℝ} {n : ℕ}
    (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ budget.μ (h * heightDegree + budget.μ) c)
    (ledger : SourceStageRadiusLedger R (spectralDyadic n ^ τ)) (i : Fin R.stages.length)
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (stage : ForcingActualGuardStage frame.time.toLinearMap.ker)
    (suffix : Finset SourceStageLongLabel) (multiplier : ℕ)
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hp : budget.p ≤ R.densityLimit) :
    let Y := spectralDyadic n ^ τ
    let η := R.stages[i.val]?.getD 0
    let spare := η / (100 * ((r : ℝ) + 1))
    tube.center = (3 * tube.T) • frame.speed →
    tube.T = ledger.time R.stages.length / 4 → tube.P = ledger.phase R.stages.length →
    tube.ε = latticeCoordinateConstantSum r / Y ^ (2 * budget.a) →
    stage.timeRadius = ledger.time (i.val + 1) → stage.phaseRadius = ledger.phase (i.val + 1) →
    1 ≤ stage.ownCap → stage.multipliers multiplier = forcingGuardMultipliers suffix multiplier →
    Y ^ (1 - 4 * budget.a) ≤ tube.T → Y ^ (-C * budget.a) ≤ tube.P →
    (r : ℝ) * latticeCoordinateConstantSum r ≤ Y ^ (2 * budget.a) →
    (4 : ℝ) ≤ Y ^ spare →
    (∀ f ∈ stage.guards, f.own ≠ 0 →
      (f.timeAmplitude stage.timeRadius ≤ |f.own| / 32 ∨
        64 * |f.own| * stage.ownCap * Y ^ η ≤ f.timeAmplitude stage.timeRadius) ∧
      (f.phaseAmplitude stage.phaseRadius ≤ |f.own| / 32 ∨
        64 * |f.own| * stage.ownCap * Y ^ η ≤ f.phaseAmplitude stage.phaseRadius)) →
    (stage.guards.card : ℝ) * (forcingGuardMultipliers suffix multiplier).card ≤ Y ^ (η / 4) →
    ((frame.guardBadOn tube stage multiplier).card : ℝ) ≤
      sourceChamberSlabConstant frame.phaseRank * (1 + (r : ℝ) * latticeCoordinateConstantSum r) *
        Y ^ (-budget.p) * tube.nominalPopulation := by
  intro Y η spare hc ht hpTube hε htStage hpStage hV hactual htMesh hpMesh hmesh hfour hchoices hlabels
  have hi : i.val + 1 ≤ R.stages.length := i.isLt
  have hY : 1 ≤ Y := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hτ.le
  obtain ⟨hη, hηA, _, hsuffix, hsmallp⟩ := R.radiusLoss_after_stage i.isLt budget.p_pos.le hp
  have hpTime : stage.phaseRadius ≤ stage.timeRadius := by
    rw [htStage, hpStage]
    exact ledger.phase_le_time hY budget.a_pos.le hi
  have hfamily := ledger.observed_in_suffix_family (zero_lt_one.trans_le hY) hi tube hc ht hpTube hε
  rw [← htStage, ← hpStage] at hfamily
  exact budget.compressed_actual_guard_loss frame tube stage suffix multiplier hτ hh hcap
    hη hηA hpTime hV le_rfl le_rfl hsuffix hsmallp le_rfl hactual hfamily htMesh hpMesh hmesh hfour hchoices hlabels

end PrimeForcingBudget
end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingRadiusLedgerTube. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Choose the actual observed tube uniformly after the source chambers have been fixed. -/
namespace Erdos269Proof

open Filter

theorem SourceStageRadiusLedger.observed_physical_tube_subset
    {r d : ℕ} {κ a Y : ℝ} {low high : List ℝ → ℝ}
    {R : PrimeForcingRankNumerics r d κ a low high} (ledger : SourceStageRadiusLedger R Y)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Γ : Submodule ℤ E} {time : E →L[ℝ] ℝ} {direction : E} {hdir : time direction = 1}
    (hY : 0 < Y) {i : ℕ} (hi : i ≤ R.stages.length)
    (tube : SourceStageProspectiveTube Γ time direction hdir)
    (hc : tube.center = (3 * tube.T) • direction) (htime : tube.T = ledger.time R.stages.length / 4)
    (hphase : tube.P = ledger.phase R.stages.length) :
    sourceChamberPhysicalTube time direction hdir tube.center tube.T tube.P ⊆
      sourceChamberPhysicalTube time direction hdir 0 (ledger.time i) (ledger.phase i) := by
  obtain ⟨_, _, hu, _, hp, _⟩ := ledger.observed_in_suffix_family hY hi tube hc htime hphase rfl
  apply sourceChamber_translated_final_tube_subset time direction hdir 0 tube.center
  · rw [sub_zero, hc, map_smul, hdir, smul_eq_mul, mul_one,
      abs_of_nonneg (mul_nonneg (by norm_num) tube.Tpos.le)]
    linarith only [hu]
  · rw [sub_zero, hc, map_smul, forcing_phase_coordinate_on_direction, smul_zero]
    simpa only [norm_zero, add_zero] using hp

namespace PrimeForcingBudget

variable {r d heightDegree : ℕ} {C Cp L aCap H τ ℓ κ : ℝ} {pCap : ℝ → ℝ}
  (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
  {low high : List ℝ → ℝ} {R : PrimeForcingRankNumerics r d κ budget.a low high}


theorem eventually_observed_radius_ledger_tube {v : Fin r → ℝ} {ref : Fin r} {h c : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hL : (r : ℝ) + 1 ≤ L) (hC : 10 < C) (hp : budget.p < 2 * budget.a) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
        budget.μ (h * heightDegree + budget.μ) c),
      let Y := spectralDyadic n ^ τ
      let ε := latticeCoordinateConstantSum r / Y ^ (2 * budget.a)
      ∀ ledger : SourceStageRadiusLedger R Y,
        ∃ tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed,
          tube.center = (3 * tube.T) • frame.speed ∧
          tube.T = ledger.time R.stages.length / 4 ∧ tube.P = ledger.phase R.stages.length ∧
          tube.ε = ε ∧ Y ^ (1 - 4 * budget.a) ≤ tube.T ∧ Y ^ (-C * budget.a) ≤ tube.P ∧
          (r : ℝ) * latticeCoordinateConstantSum r ≤ Y ^ (2 * budget.a) ∧
          ∀ i ≤ R.stages.length,
            tube ∈ sourceStageCompressedTubes frame.lattice frame.time frame.speed frame.reference_time_speed
              Y (ledger.time i) (ledger.phase i) (R.radiusLossFrom i) (R.radiusLossFrom i) ε := by
  have hPros := budget.eventually_dyadic_prospective_family (v := v) (ref := ref) (c := c)
    (cT := 1) (cP := 1) (Pupper := 1) hτ hh hcap hL hC zero_lt_one zero_lt_one hp
  have hWindow := (spectralDyadic_rpow_tendsto hτ).eventually
    (eventually_forcing_compressed_mesh_window (Pupper := 1) (cT := 1) (cP := 1)
      budget.a_pos budget.time_exponent_margin hC zero_lt_one zero_lt_one)
  have hMesh := spectralDyadic_tendsto.eventually
    (sourceChamber_spectral_mesh_small_eventually r hτ budget.a_pos)
  filter_upwards [hPros, hWindow, hMesh] with n hPros hWindow hMesh
  intro frame Y ε ledger
  let θ := R.radiusLossFrom 0
  let T := ledger.time R.stages.length
  let P := ledger.phase R.stages.length
  have hY : 1 ≤ Y := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hτ.le
  obtain ⟨hθ, _, htotal, _, hT, _, hP, hupper⟩ := ledger.final_bounds hY
  have hs : budget.a / (16 * ((r : ℝ) + 1)) ≤ budget.a := by
    apply div_le_self budget.a_pos.le
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hTslack : θ + 0 ≤ 3 * budget.a := by linarith only [hθ, htotal.trans_le hs, budget.a_pos]
  have hPslack : budget.a + θ + 0 ≤ 10 * budget.a := by linarith only [hθ, htotal.trans_le hs, budget.a_pos]
  have hP₁ : P ≤ 1 := hupper.trans (Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith [budget.a_pos]))
  have hT₀ : 1 * Y ^ (1 - θ) ≤ T := by simpa only [one_mul] using hT
  have hP₀ : 1 * Y ^ (-budget.a - θ) ≤ P := by simpa only [one_mul] using hP
  have hTZ : T * Y ^ (-(0 : ℝ)) ≤ T := by simp
  have hPZ : P * Y ^ (-(0 : ℝ)) ≤ P := by simp
  obtain ⟨tube, hmember, htime, hphase⟩ :=
    ((hPros frame).2 hT₀ hP₀ hP₁ hTslack hPslack).1 hTZ le_rfl hPZ le_rfl
  obtain ⟨hTimeMesh, hPhaseMesh, _⟩ :=
    hWindow hT₀ hP₀ hP₁ hTslack hPslack hTZ hPZ le_rfl
  obtain ⟨hc, _, _, _, _, hε⟩ := hmember
  refine ⟨tube, hc, htime, hphase, hε, htime.symm ▸ hTimeMesh, hphase.symm ▸ hPhaseMesh,
    hMesh, ?_⟩
  exact fun i hi => ledger.observed_in_suffix_family (zero_lt_one.trans_le hY) hi tube hc htime hphase hε

end PrimeForcingBudget
end Erdos269Proof

end

/- Inlined local module ForcingObservedInitialCutoffs. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The same final observation tube supplies all literal initial cutoff tests. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section



theorem PrimeForcingRankNumerics.eventually_observed_initial_cutoffs
    {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d κ a low high)
    {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) (labels : Fin r ≃ P) (ref : Fin r)
    {A Q c ell : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hc : 0 < c) (hell : 0 < ell)
    (hperiod : ∀ i, ell ≤ mainRowPeriods (fun j => (labels j : ℕ)) i)
    (hπ : ∀ i, (mainRowPeriods (fun j => (labels j : ℕ)) i)⁻¹ ≤ Q) :
    let η := a / (100 * (κ + 1))
    let c₀ := η / (100 * (r : ℝ))
    let a₀ := a - η / (4 * (d : ℝ))
    let ν := (d : ℝ) * a - η
    let b := ((d : ℝ) + 1) * a
    ∀ᶠ Y : ℝ in atTop,
      4 * Q * Y ^ (-(b - R.ε / 2)) < 1 ∧
      ∀ {X h H τ ℓ μ g : ℝ}
        (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun j => (labels j : ℕ))) ref X h H τ ℓ μ g c)
        (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns)
          A Q Y R.ε R.ε c₀ a₀ ν b R.bands)
        (ledger : SourceStageRadiusLedger R Y)
        (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed),
        tube.center = (3 * tube.T) • frame.speed →
        tube.T = ledger.time R.stages.length / 4 →
        tube.P = ledger.phase R.stages.length →
        ∀ x ∈ tube.bases, ∀ (m : ℤ), 0 ≤ m → (m : ℝ) ≤ Y ^ (R.ε / 2) →
        ∀ events long short, ∀ key ∈ G.literalAllKeys events long short,
          |(MainPrimeOrientedRoster.literalInitialOwn key : ℝ)| ≤ 2 * Y ^ (R.ε / 2) →
          let i := labels.symm key.1.1
          let period := mainRowPeriods (fun j => (labels j : ℕ))
          letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
          mainRowCutoffReady (fun j : MainComplement (Fin r) i => period j) (period i)
            R.bands (mainFundedBandCap A Y R.ε R.ε R.bands) ((G.returns i key.2.2.2.2.1).clock i) m
            (frame.integralCoordinates x i + G.literalOffset m key) := by
  intro η c₀ a₀ ν b
  obtain ⟨hc₀, _, hb, _, _, h2a, hε₀, hεc, _, _, hεa, _, _, _, hTop, _⟩ := R.main
  obtain ⟨hθ₀, _, hθ⟩ := R.radiusLoss_total
  have hε : R.ε ≤ 1 := by linarith only [h2a, hεa]
  have hgap : 0 < b - R.ε / 2 := by linarith only [hε₀, hεc, hb]
  have hMargin : ∀ᶠ Y : ℝ in atTop, 4 * Q < Y ^ (b - R.ε / 2) :=
    (tendsto_rpow_atTop hgap).eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hMargin,
    eventually_forcing_initial_root_cutoffs (γ := R.ε) (ε := R.ε) (c₀ := c₀)
      (a₀ := a₀) (ν := ν) (b := b) (θ := R.radiusLossFrom 0)
      hP labels ref hA hQ hc hell hε (by linarith only [hθ₀,hθ]) hperiod hπ hTop]
      with Y hY hmarg hcut
  have hYp := zero_lt_one.trans_le hY
  constructor
  · rw [Real.rpow_neg hYp.le, ← div_eq_mul_inv]
    exact (div_lt_one (Real.rpow_pos_of_pos hYp _)).mpr hmarg
  intro X h H τ ℓ μ g frame G ledger tube hcenter htime hphase x hx m hm hmCap events long short key hk hu
  obtain ⟨_, _, _, _, hT, _, _, hPtop⟩ := ledger.final_bounds hY
  have hcenterPhase :
      ‖sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center‖ = 0 := by
    rw [hcenter, map_smul, forcing_phase_coordinate_on_direction, smul_zero]
    simp
  have hleft : (1 / 2 : ℝ) * Y ^ (1 - R.radiusLossFrom 0) ≤ frame.time tube.center - tube.T := by
    rw [hcenter, map_smul, frame.reference_time_speed, smul_eq_mul, mul_one, htime]
    linarith only [hT]
  have hPone : tube.P ≤ 1 := by
    rw [hphase]
    exact hPtop.trans (Real.rpow_le_one_of_one_le_of_nonpos hY (neg_nonpos.mpr ha.le))
  have hhigh : Y ^ (-c₀) ≤ Y ^ (1 - R.ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hc₀,hε])
  let i := labels.symm key.1.1
  have ha' : key.2.2.2 ∈ G.initialTerms i :=
    ((G.mem_literalAllKeys events long short key).mp hk).2.2.2
  have hReady := hcut frame G tube x (MainPrimeOrientedRoster.literalInitialOwn key) m
    hx hm hmCap hu hhigh hleft hcenterPhase hPone i key.2.2.2 ha'
  simpa only [MainPrimeOrientedRoster.literalOffset, MainPrimeOrientedRoster.literalInitialOwn,
    MainPrimeOrientedRoster.initialTermLogOffset, add_assoc] using hReady

end
end Erdos269Proof

end

/- Inlined local module ForcingInitialLiteralFibers. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]








/-! The original root classifications bound the surviving literal copied fibers. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

def forcingInitialCrossingCoefficient (r : ℕ) (C : ℝ) : ℝ := (2*C+3)^r

theorem forcingInitialCrossingCoefficient_nonneg (r : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ forcingInitialCrossingCoefficient r C := by
  unfold forcingInitialCrossingCoefficient
  positivity

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {X h H τ ℓ μₛ g c A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μₛ g c)
    (G : MainPrimeOrientedRoster p ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)


theorem literal_ncard_bound_of_initial_fibers
    (bases : Finset frame.lattice) (labels : Finset (ℤ × ℤ))
    (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ) (x : frame.lattice)
    (hx : x ∈ bases) (m : ℤ) {C : ℝ} (hC : 0 ≤ C) (hY : 1 ≤ Y)
    (isSparse : ∀ i : Fin r, InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i → Prop)
    (hdense :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      ∀ i a, a ∈ G.initialTerms i → ¬ mainRowTerminal a.2.1.band → ¬isSparse i a →
      G.InitialDenseFiber i a bases labels (forcingInitialOrdinaryCap C Y))
    (hlabels : ∀ key ∈ G.literalCrossingKeys events long short, (literalInitialOwn key,m) ∈ labels)
    (hzero : ∀ key ∈ G.literalSparseCrossingKeys events long short
        (fun key => isSparse (p.symm key.1.1) key.2.2.2),
      G.literalCrossingAt frame m key x = 0) :
    ∀ key ∈ G.literalCrossingKeys events long short,
      ((G.literalCrossingSet frame m key x).ncard : ℝ) ≤
        forcingInitialCrossingCoefficient r C * Y ^ (r - Module.finrank ℝ (integerColumnSpace frame.columns)) := by
  intro key hk
  let i := p.symm key.1.1
  let a := key.2.2.2
  have ⟨_,_,_,hTerm,hEarly⟩ := (G.mem_literalCrossingKeys events long short key).mp hk
  let d := r - Module.finrank ℝ (integerColumnSpace frame.columns)
  have hd : d ≤ r := Nat.sub_le _ _
  let B := (2*C+3)
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hpow : ((forcingInitialOrdinaryCap C Y).card : ℝ)^d ≤
      (forcingInitialCrossingCoefficient r C) * Y^d := by
    calc
      _ ≤ (B * Y)^d := pow_le_pow_left₀ (by positivity) (forcingInitialOrdinaryCap_card hC hY).2 _
      _ = B^d * Y^d := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hd) (by positivity)
  by_cases hs : isSparse i a
  · have he := hzero key ((G.mem_literalSparseCrossingKeys events long short _ key).mpr ⟨hk,hs⟩)
    have hcard := G.abs_literalCrossingAt frame m key x
    rw [he, Int.cast_zero, abs_zero] at hcard
    rw [← hcard]
    exact mul_nonneg (forcingInitialCrossingCoefficient_nonneg r hC) (by positivity)
  · have hf := hdense i a hTerm hEarly hs x hx (literalInitialOwn key,m) (hlabels key hk)
    have hv : ((G.literalCrossingSet frame m key x).ncard : ℝ) ≤
        ((forcingInitialOrdinaryCap C Y).card : ℝ)^d := by
      rw [G.initialTermCrossing_literal frame m key x]
      rw [← frame.root_own_eq_integral_coordinates x i]
      exact_mod_cast hf
    exact hv.trans hpow

end MainPrimeOrientedRoster

theorem forcing_initial_digit_budget_power (r bands L U s : ℕ) {C Y slack : ℝ}
    (hC : 0 ≤ C) (hY : 0 < Y) (hs : s ≤ r) (hU : (U : ℝ) ≤ Y ^ slack) :
    forcingLiteralDigitBudget r bands L U (forcingInitialCrossingCoefficient r C * Y ^ (r-s)) ≤
      forcingLiteralDigitBudget r bands L 1 (forcingInitialCrossingCoefficient r C) *
        Y ^ ((r : ℝ) - s + slack) := by
  have hK := forcingInitialCrossingCoefficient_nonneg r hC
  have hCast : ((r-s : ℕ) : ℝ) = (r : ℝ) - s := Nat.cast_sub hs
  rw [← Real.rpow_natCast Y (r-s), Real.rpow_add hY, ← hCast, Real.rpow_natCast]
  unfold forcingLiteralDigitBudget
  have hmul := mul_le_mul_of_nonneg_left hU
    (show 0 ≤ (2 : ℝ)^L * (mainPrimeRosterBound r bands * (2 : ℝ)^(r*mainPrimeRosterBound r bands)) *
      (forcingInitialCrossingCoefficient r C * Y^(r-s)) by positivity)
  simp only [Nat.cast_one, mul_one]
  convert hmul using 1 <;> ring

theorem eventually_forcing_initial_digit_budget_power (r bands L s : ℕ) {C CU logPower slack : ℝ}
    (hC : 0 ≤ C) (hCU : 0 ≤ CU) (hslack : 0 < slack) (hs : s ≤ r) :
    ∀ᶠ Y : ℝ in atTop, ∀ U : ℕ, (U : ℝ) ≤ CU * (Real.log Y) ^ logPower →
      forcingLiteralDigitBudget r bands L U (forcingInitialCrossingCoefficient r C * Y ^ (r-s)) ≤
        forcingLiteralDigitBudget r bands L 1 (forcingInitialCrossingCoefficient r C) *
          Y ^ ((r : ℝ) - s + slack) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), sourceChamber_polylog_roster_absorbed hCU hslack]
    with Y hY hP
  intro U hU
  exact forcing_initial_digit_budget_power r bands L U s hC hY hs (hU.trans hP)

end
end Erdos269Proof

end

/- Inlined local module ForcingInitialCertifiedFibers. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Initialized choices supply the sparse deletion and dense digit bounds. -/
namespace Erdos269Proof.MainPrimeOrientedRoster

open scoped Classical

noncomputable section

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {X h H τ ℓ μₛ g c A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μₛ g c)
    (G : MainPrimeOrientedRoster p ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)

variable
    (allowed : Set (SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed))
    (bases : Finset frame.lattice) (labels : Finset (ℤ × ℤ)) (loss : ℝ) (M U : ℤ) {C : ℝ}
    (choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a)
    (hcert : ∀ i a, a ∈ G.initialTerms i →
      G.InitialChoiceCertified frame.time frame.speed frame.reference_time_speed
        allowed bases labels loss M U (forcingInitialOrdinaryCap C Y) i a (choices i a))

include hcert


theorem literal_initial_sparse_occupied_bound
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (htube : tube ∈ allowed) (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (m : ℤ)
    (hlabels : ∀ key ∈ G.literalCrossingKeys events long short, (literalInitialOwn key,m) ∈ labels)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (hk : key ∈ G.literalSparseCrossingKeys events long short
      (fun key => (choices (p.symm key.1.1) key.2.2.2).OmitsSparse)) :
    ((G.literalSparseRootOccupied frame tube.bases m key).card : ℝ) ≤ tube.nominalPopulation / loss := by
  obtain ⟨hk,hs⟩ := (G.mem_literalSparseCrossingKeys events long short _ key).mp hk
  obtain ⟨_,_,_,hTerm,_⟩ := (G.mem_literalCrossingKeys events long short key).mp hk
  let i := p.symm key.1.1
  let a := key.2.2.2
  rw [G.literal_sparse_occupied_eq_initial frame]
  exact initial_choice_sparse_bound (G := G) (i := i) (a := a)
    frame.time frame.speed frame.reference_time_speed allowed bases labels loss M U
    (forcingInitialOrdinaryCap C Y) (choices i a) (hcert i a hTerm) hs tube htube
    (literalInitialOwn key,m) (hlabels key hk)


theorem literal_initial_crossing_bound
    (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ) (x : frame.lattice) (hx : x ∈ bases)
    (m : ℤ) (hC : 0 ≤ C) (hY : 1 ≤ Y)
    (hlabels : ∀ key ∈ G.literalCrossingKeys events long short, (literalInitialOwn key,m) ∈ labels)
    (hzero : ∀ key ∈ G.literalSparseCrossingKeys events long short
        (fun key => (choices (p.symm key.1.1) key.2.2.2).OmitsSparse),
      G.literalCrossingAt frame m key x = 0) :
    ∀ key ∈ G.literalCrossingKeys events long short,
      |(G.literalCrossingAt frame m key x : ℝ)| ≤
        forcingInitialCrossingCoefficient r C * Y ^ (r - Module.finrank ℝ (integerColumnSpace frame.columns)) := by
  intro key hk
  rw [G.abs_literalCrossingAt frame m key x]
  apply G.literal_ncard_bound_of_initial_fibers frame bases labels events long short x hx m hC hY
    (fun i a => (choices i a).OmitsSparse) _ hlabels hzero key hk
  intro i a ha hEarly hs
  have h := hcert i a ha
  cases hc : choices i a with
  | sparse _ =>
    rw [hc] at hs
    exact False.elim (hs trivial)
  | originalTerminal ht => exact False.elim (hEarly ht)
  | ratio _ | retained _ _ =>
    rw [hc] at h
    exact h.1


theorem literal_classified_crossings_from_trace
    {ι : Type*} {steps M₀ U₀ arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) frame.lattice ι steps M₀ U₀ arity scaleCap shiftCap ampCap stepCap)
    {q : P} {Buf δ D sep κ : ℝ} (setup : ForcingClockPreband P q Y Buf δ D sep κ)
    (hU : setup.U ≤ U₀) (hM : 0 < M₀) (hscale : 1 ≤ scaleCap steps) (hshift : 0 ≤ shiftCap steps)
    (left middle right : ℝ) (x : frame.lattice) (hx : x ∈ bases) (hOuter : x ∈ (run.level steps).outer)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico M₀ (2*M₀)) (hC : 0 ≤ C) (hY : 1 ≤ Y)
    (hlabelEq : labels = forcingInitialClassificationLabels M₀ U₀ (scaleCap 0) (shiftCap 0)) :
    let H := ⌈(Buf * Real.log Y + 2) / δ⌉₊
    let events := forcingCommonLiteralEvents P H left middle right
    let long := sourceStageScaledClocks run.slots (run.forcingPrimeClock p) run.amplifier steps μ
    let m := sourceStageInitialScale run.amplifier steps μ
    (∀ key ∈ G.literalSparseCrossingKeys events long setup.short
        (fun key => (choices (p.symm key.1.1) key.2.2.2).OmitsSparse),
      G.literalCrossingAt frame m key x = 0) →
    ∀ key ∈ G.literalCrossingKeys events long setup.short,
      |(G.literalCrossingAt frame m key x : ℝ)| ≤
        forcingInitialCrossingCoefficient r C * Y ^ (r - Module.finrank ℝ (integerColumnSpace frame.columns)) := by
  intro H events long m hZero
  have hLabels : ∀ key ∈ G.literalCrossingKeys events long setup.short, (literalInitialOwn key,m) ∈ labels := by
    intro key hk
    rw [hlabelEq]
    exact G.literalClassificationLabel run setup hU hM hscale hshift left middle right x hOuter hμ key
      (G.literalCrossingKeys_subset_all events long setup.short hk)
  exact G.literal_initial_crossing_bound frame allowed bases labels loss M U choices hcert events
    long setup.short x hx m hC hY hLabels hZero

end
end Erdos269Proof.MainPrimeOrientedRoster

end

/- Inlined local module ForcingObservedLiteralDigits. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The selected corner digits use the observed cutoffs and the actual startd classification. -/
namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable section

namespace SpectralPrimeFixedForcing

variable {r : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p)

def observedOrdinaryCap (bands : ℕ) (A : ℝ) : ℝ :=
  let speedCap := ‖WithLp.toLp 2 (spectralReciprocals (fun i => (S.labels i : ℕ)))‖ +
    (r : ℝ) * S.cSpeed
  MainPrimeOrientedRoster.initialOrdinaryCoefficient r bands A S.Q S.Q S.Q⁻¹ (speedCap + 2)

theorem observedOrdinaryCap_nonneg (bands : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ S.observedOrdinaryCap bands A := by
  unfold observedOrdinaryCap
  have hc := S.speed_pos
  exact MainPrimeOrientedRoster.initialOrdinaryCoefficient_nonneg r bands hA S.Q_nonneg
    S.Q_nonneg S.ell_zero_pos (by positivity)

def observedCrossingCoefficient (bands : ℕ) (A : ℝ) : ℝ :=
  forcingInitialCrossingCoefficient r (S.observedOrdinaryCap bands A)

theorem observedCrossingCoefficient_nonneg (bands : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ S.observedCrossingCoefficient bands A :=
  forcingInitialCrossingCoefficient_nonneg r (S.observedOrdinaryCap_nonneg bands hA)

end SpectralPrimeFixedForcing

def forcingObservedCrossingPower (r d : ℕ) : ℝ := (r : ℝ) - (max 3 (d + 1) : ℕ)

theorem SpectralPrimeFixedForcing.observedCrossingPower_le
    {r : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p) (d : ℕ) :
    forcingObservedCrossingPower r d ≤ (S.P.card : ℝ) - 3 := by
  have h : (3 : ℝ) ≤ (max 3 (d+1) : ℕ) := by
    exact_mod_cast (le_max_left 3 (d+1))
  dsimp only [forcingObservedCrossingPower]
  rw [S.card]
  linarith only [h]

theorem SpectralPrimeFixedForcing.observedCrossingPower_sample_margin
    {r : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p) (d : ℕ) :
    forcingObservedCrossingPower r d < (S.P.card : ℝ) - 3 + 1 := by
  linarith only [S.observedCrossingPower_le d]

theorem PrimeSpectralMeshFrame.observedCrossingPower_eq {r d : ℕ} {v : Fin r → ℝ}
    {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (hrank : frame.phaseRank = d) :
    forcingObservedCrossingPower r d =
      ((r - Module.finrank ℝ (integerColumnSpace frame.columns) : ℕ) : ℝ) := by
  have hd : d + 1 = frame.dimension := hrank ▸ frame.phase_rank_succ
  have h3 : 3 ≤ d + 1 := hd.symm ▸ frame.dimension_ge
  have hmax : max 3 (d + 1) = frame.dimension :=
    (max_eq_right h3).trans hd
  rw [forcingObservedCrossingPower, hmax, frame.ambient_rank, Nat.cast_sub frame.dimension_le]

private theorem packetTerms_zero_offset (word : List ℤ) :
    ∃ t ∈ forcingPacketTerms word, t.2 = 0 := by
  induction word with
  | nil => exact ⟨(1,0), by simp [forcingPacketTerms], rfl⟩
  | cons a word ih =>
    obtain ⟨t,ht,h0⟩ := ih
    exact ⟨(-t.1,t.2), List.mem_append_right _ (List.mem_map_of_mem ht), h0⟩

namespace SpectralPrimeSourceStartup

variable {r d : ℕ} {p : Fin r → ℕ} {S : SpectralPrimeFixedForcing p}
    {a densityExp β Y X h H τ ℓ μFrame g : ℝ} {low high : List ℝ → ℝ}
    {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high} {ratioKeyCap : ℕ}
    {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
      S.ref X h H τ ℓ μFrame g S.cSpeed}
    (startup : SpectralPrimeSourceStartup S R densityExp β ratioKeyCap Y frame)

def observedLiteralEvents : Finset (S.P × ℤ) :=
  let Hword := ⌈(2 * Real.log Y + 2) / S.Q⁻¹⌉₊
  let width := (Real.log Y) ^ (-((S.κ : ℝ) + 2))
  forcingCommonLiteralEvents S.P Hword startup.setup.cuts.left (2*width) startup.setup.cuts.right

theorem initialScale_mem_labels {ι : Type*} {steps arity : ℕ}
    {ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) frame.lattice ι steps startup.M startup.setup.U arity
      (fun i => (startup.caps i).1) (fun i => (startup.caps i).2) ampCap stepCap)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico startup.M (2*startup.M))
    (x : frame.lattice) (hx : x ∈ (run.level steps).outer) :
    (0, sourceStageInitialScale run.amplifier steps μ) ∈ startup.labels := by
  obtain ⟨t,ht,hz⟩ := packetTerms_zero_offset
    (sourceStageScaledClocks run.slots (fun j k => run.clock j k S.ref) run.amplifier steps μ)
  have hU : (0 : ℤ) ≤ startup.setup.U := Int.natCast_nonneg _
  have h := run.classificationLabels_of_long_term S.ref x hx hμ startup.M_pos startup.short_pos
    (startup.caps_pos steps).1 (startup.caps_pos steps).2 t ht 0 ⟨neg_nonpos.mpr hU,hU⟩
  simpa only [zero_add, hz, SpectralPrimeSourceStartup.labels] using h

end SpectralPrimeSourceStartup


theorem SpectralPrimeFixedForcing.eventually_observed_literal_digits
    {r d : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p)
    {a : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high)
    {densityExp β A : ℝ} {ratioKeyCap : ℕ}
    (ha : 0 < a) (hA : 0 ≤ A) (hp₀ : 0 ≤ densityExp) (hp : densityExp ≤ R.densityLimit)
    (maxLong : ℕ) :
    let η := a / (100 * ((S.κ : ℝ) + 1))
    let c₀ := η / (100 * (r : ℝ))
    let a₀ := a - η / (4 * (d : ℝ))
    let ν := (d : ℝ) * a - η
    let b := ((d : ℝ) + 1) * a
    let C := S.observedOrdinaryCap R.bands A
    let Ccross := S.observedCrossingCoefficient R.bands A
    let crossPower := forcingObservedCrossingPower r d
    ∀ᶠ Y : ℝ in atTop,
      4 * S.Q * Y ^ (-(b - R.ε / 2)) < 1 ∧
      ∀ {X h H τ ℓ μFrame g : ℝ}
        (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
          S.ref X h H τ ℓ μFrame g S.cSpeed) (hrank : frame.phaseRank = d)
        (startup : SpectralPrimeSourceStartup S R densityExp β ratioKeyCap Y frame)
        (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
          A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands)
        (ledger : SourceStageRadiusLedger R Y)
        (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed),
        tube.center = (3 * tube.T) • frame.speed →
        tube.T = ledger.time R.stages.length / 4 → tube.P = ledger.phase R.stages.length →
        ∀ (choices : ∀ i a, G.InitialChoice startup.domain i a),
          (∀ i a, a ∈ G.initialTerms i →
            G.InitialChoiceCertified frame.time frame.speed frame.reference_time_speed
              startup.family startup.bases startup.labels (Y ^ densityExp) startup.M startup.setup.U
              (forcingInitialOrdinaryCap C Y) i a (choices i a)) →
        ∀ {ι : Type*} {steps arity : ℕ} {ampCap stepCap : ℕ → ℤ}
          (run : SourceStageRealizedTrace (Fin r) frame.lattice ι steps startup.M startup.setup.U arity
            (fun i => (startup.caps i).1) (fun i => (startup.caps i).2) ampCap stepCap)
          {μ : ℕ}, μ ∈ Finset.Ico startup.M (2*startup.M) →
        ∀ (x : Fin 4 → frame.lattice),
          (∀ i, x i ∈ tube.bases) → (∀ i, x i ∈ startup.bases) → (∀ i, x i ∈ (run.level steps).outer) →
        let events := startup.observedLiteralEvents
        let long := sourceStageScaledClocks run.slots (run.forcingPrimeClock S.labels) run.amplifier steps (μ : ℤ)
        let m := sourceStageInitialScale run.amplifier steps (μ : ℤ)
        let period := mainRowPeriods (fun k => (S.labels k : ℕ))
        let sparse := G.literalSparseCrossingKeys events long startup.setup.short
          (fun key => (choices (S.labels.symm key.1.1) key.2.2.2).OmitsSparse)
        let crossingBound := Ccross * Y ^ crossPower
        (∀ i key, key ∈ G.literalArcKeys events long startup.setup.short →
          frame.mainArcAt period (fun j e => e j) (G.literalArc m key) (x i) = 0) →
        (∀ i key, key ∈ sparse → G.literalCrossingAt frame m key (x i) = 0) →
        0 < m ∧ (m : ℝ) ≤ Y ^ (R.ε / 2) ∧
        0 ≤ crossingBound ∧
        crossingBound = Ccross * Y ^ (r - Module.finrank ℝ (integerColumnSpace frame.columns)) ∧
        forcingLiteralDigitBudget r R.bands maxLong startup.setup.U crossingBound ≤
          Y ^ (crossPower + 1) ∧
        forcingLiteralDigitBudget r R.bands maxLong startup.setup.U crossingBound ≤
          Y ^ ((S.P.card : ℝ) - 3 + 1) ∧
        (∀ i key, key ∈ G.literalAllKeys events long startup.setup.short →
          let j := S.labels.symm key.1.1
          letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
          mainRowCutoffReady (fun k : MainComplement (Fin r) j => period k) (period j)
            R.bands (mainFundedBandCap A Y R.ε R.ε R.bands) ((G.returns j key.2.2.2.2.1).clock j) m
            (frame.integralCoordinates (x i) j + G.literalOffset m key)) ∧
        (∀ i key, key ∈ G.literalArcKeys events long startup.setup.short →
          frame.mainArcAt period (fun j e => e j) (G.literalArc m key) (x i) = 0) ∧
        (∀ i key, key ∈ sparse → G.literalCrossingAt frame m key (x i) = 0) ∧
        ∀ i key, key ∈ G.literalCrossingKeys events long startup.setup.short → key ∉ sparse →
          ((G.literalCrossingSet frame m key (x i)).ncard : ℝ) ≤ crossingBound := by
  intro η c₀ a₀ ν b C Ccross crossPower
  have hπ (i : Fin r) : (mainRowPeriods (fun k => (S.labels k : ℕ)) i)⁻¹ ≤ S.Q :=
    (S.periodCaps i).1
  have hperiod (i : Fin r) : S.Q⁻¹ ≤ mainRowPeriods (fun k => (S.labels k : ℕ)) i :=
    (S.logCaps (S.labels i)).1
  have hCoeff : 0 ≤ Ccross := S.observedCrossingCoefficient_nonneg R.bands hA
  have hcut := R.eventually_observed_initial_cutoffs S.prime S.labels S.ref ha hA S.Q_nonneg
    S.speed_pos S.ell_zero_pos hperiod hπ
  have hbudget := eventually_forcing_literal_digit_budget
    (r := r) (bands := R.bands) (maxLong := maxLong) (CU := S.CU)
    (Ccross := Ccross) (d := (S.P.card : ℝ) * (((S.κ : ℝ) + 2) + 1))
    (crossingPower := crossPower) (budgetPower := crossPower + 1) S.CU_pos.le hCoeff (by linarith)
  filter_upwards [hcut,hbudget] with Y hCut hBudget
  refine ⟨hCut.1,?_⟩
  intro X h H τ ℓ μFrame g frame hrank startup G ledger tube hCenter hTime hPhase choices hChoices
    ι steps arity ampCap stepCap run μ hμ x htube hbases houter events long m period sparse
    crossingBound hTerminal hSparse
  have hPower := frame.observedCrossingPower_eq hrank
  have hY := startup.large
  have hY₀ : 0 ≤ Y := zero_le_one.trans hY
  have hBound : 0 ≤ crossingBound := mul_nonneg hCoeff (Real.rpow_nonneg hY₀ _)
  have hm := startup.label_bounds hp₀ hp (startup.initialScale_mem_labels run hμ (x 0) (houter 0))
  have hEq : crossingBound = Ccross * Y ^ (r - Module.finrank ℝ (integerColumnSpace frame.columns)) := by
    change Ccross * Y ^ forcingObservedCrossingPower r d = _
    rw [hPower,Real.rpow_natCast]
  have hDigitExact : forcingLiteralDigitBudget r R.bands maxLong startup.setup.U crossingBound ≤
      Y ^ (crossPower + 1) :=
    hBudget startup.setup.U crossingBound startup.short_polylog le_rfl
  have hDigit : forcingLiteralDigitBudget r R.bands maxLong startup.setup.U crossingBound ≤
      Y ^ ((S.P.card : ℝ) - 3 + 1) :=
    hDigitExact.trans
      (Real.rpow_le_rpow_of_exponent_le hY (add_le_add (S.observedCrossingPower_le d) (le_refl 1)))
  refine ⟨hm.2.1,hm.2.2,hBound,hEq,hDigitExact,hDigit,?_,hTerminal,hSparse,?_⟩
  · intro i key hk
    have hLabel :
        (MainPrimeOrientedRoster.literalInitialOwn key,m) ∈ startup.labels :=
      G.literalClassificationLabel run startup.setup le_rfl startup.M_pos
        (startup.caps_pos steps).1 (startup.caps_pos steps).2 startup.setup.cuts.left
        (2 * (Real.log Y) ^ (-((S.κ : ℝ) + 2))) startup.setup.cuts.right
        (x i) (houter i) hμ key hk
    have hh := (startup.label_bounds hp₀ hp hLabel).1
    have hh' : |(MainPrimeOrientedRoster.literalInitialOwn key : ℝ)| ≤ 2 * Y ^ (R.ε / 2) :=
      hh.trans (by linarith only [Real.rpow_nonneg hY₀ (R.ε / 2)])
    exact hCut.2 frame G ledger tube hCenter hTime hPhase (x i) (htube i) m hm.2.1.le hm.2.2
      events long startup.setup.short key hk hh'
  · intro i key hk _
    have habs := G.literal_classified_crossings_from_trace frame startup.family startup.bases
      startup.labels (Y ^ densityExp) startup.M startup.setup.U choices hChoices run startup.setup le_rfl
      startup.M_pos (startup.caps_pos steps).1 (startup.caps_pos steps).2 startup.setup.cuts.left
      (2 * (Real.log Y) ^ (-((S.κ : ℝ) + 2))) startup.setup.cuts.right (x i) (hbases i) (houter i)
      hμ (S.observedOrdinaryCap_nonneg R.bands hA) hY rfl (hSparse i) key hk
    rw [G.abs_literalCrossingAt] at habs
    rw [hEq]
    exact habs

namespace SpectralPrimeSourceStartup

variable {r d : ℕ} {p : Fin r → ℕ} {S : SpectralPrimeFixedForcing p}
    {a densityExp β Y X h H τ ℓ μFrame g : ℝ} {low high : List ℝ → ℝ}
    {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high} {ratioKeyCap : ℕ}
    {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
      S.ref X h H τ ℓ μFrame g S.cSpeed}
    (startup : SpectralPrimeSourceStartup S R densityExp β ratioKeyCap Y frame)


theorem observed_right_central_digits
    {A c₀ a₀ ν b : ℝ}
    (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
      A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands)
    {ι : Type*} {steps arity maxLong : ℕ} {ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) frame.lattice ι steps startup.M startup.setup.U arity
      (fun i => (startup.caps i).1) (fun i => (startup.caps i).2) ampCap stepCap)
    (μ : ℕ) (x : Fin 4 → frame.lattice)
    (hslots : ∑ k ∈ Finset.range steps, (run.slots k).card ≤ maxLong)
    (hA : 0 ≤ A) (hsmall : 4 * S.Q * Y ^ (-(b - R.ε / 2)) < 1)
    (word : List (S.P → ℤ))
    (hword : word = forcingSourcePhysicalFactors run.slots (run.forcingPrimeClock S.labels)
      run.amplifier steps (μ : ℤ) startup.setup.short G.literalOrientedWord)
    (sparse : Finset (MainPrimeOrientedRoster.LiteralArcKey (p := S.labels) (A := A)
      (Y := Y) (γ := R.ε) (ε := R.ε) (bands := R.bands)))
    {crossingBound : ℝ} (hBound : 0 ≤ crossingBound) :
    let events := startup.observedLiteralEvents
    let long := sourceStageScaledClocks run.slots (run.forcingPrimeClock S.labels) run.amplifier steps (μ : ℤ)
    let m := sourceStageInitialScale run.amplifier steps (μ : ℤ)
    let period := mainRowPeriods (fun k => (S.labels k : ℕ))
    let Hword := ⌈(2 * Real.log Y + 2) / S.Q⁻¹⌉₊
    let width := (Real.log Y) ^ (-((S.κ : ℝ) + 2))
    let D := Fin (forcingPacketTerms word).length
    let center (i : Fin 4 × D) (q : S.P) :=
      (fun q' => frame.integralCoordinates (x i.1) (S.labels.symm q')) q +
        forcingPacketShift word i.2 q
    let value (i : Fin 4) (a : S.P × ℤ) := forcingCopySum (forcingPacketSign word) (fun j =>
      (primeClockDigit S.P (clockCopyEvent (center (i,j)) a)).2)
    0 < m → (m : ℝ) ≤ Y ^ (R.ε / 2) →
    (∀ a ∈ events, ∀ i : Fin 4 × D, 0 ≤ center i a.1 + a.2) →
    (∀ i key, key ∈ G.literalAllKeys events long startup.setup.short →
      let j := S.labels.symm key.1.1
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainRowCutoffReady (fun k : MainComplement (Fin r) j => period k) (period j)
        R.bands (mainFundedBandCap A Y R.ε R.ε R.bands) ((G.returns j key.2.2.2.2.1).clock j) m
        (frame.integralCoordinates (x i) j + G.literalOffset m key)) →
    (∀ i key, key ∈ G.literalArcKeys events long startup.setup.short →
      frame.mainArcAt period (fun j e => e j) (G.literalArc m key) (x i) = 0) →
    (∀ i key, key ∈ sparse → G.literalCrossingAt frame m key (x i) = 0) →
    (∀ i key, key ∈ G.literalCrossingKeys events long startup.setup.short → key ∉ sparse →
      ((G.literalCrossingSet frame m key (x i)).ncard : ℝ) ≤ crossingBound) →
    forcingLiteralDigitBudget r R.bands maxLong startup.setup.U crossingBound ≤
      Y ^ ((S.P.card : ℝ) - 3 + 1) →
    (∀ a ∈ bareClockWord S.P Hword (2*width) startup.setup.cuts.right, ∀ i,
      |value i a - G.literalDigitDrift m long startup.setup.short a| ≤
        Y ^ ((S.P.card : ℝ) - 3 + 1)) ∧
    ∀ q : S.P, ∀ i,
      |value i (q,0) - G.literalDigitDrift m long startup.setup.short (q,0)| ≤
        Y ^ ((S.P.card : ℝ) - 3 + 1) := by
  intro events long m period Hword width D center value hm hmCap hLive hCut hArc hSparse hDense hBudget
  have hh := G.literal_packet_digits frame x S.prime events run.slots (run.forcingPrimeClock S.labels)
    run.amplifier steps (μ : ℤ) startup.setup.short startup.setup.negative maxLong startup.setup.U hslots
    (fun q => (Nat.le_add_left _ _).trans (startup.setup.height q)) (zero_lt_one.trans_le startup.large)
    hA hBound (fun j => (S.periodCaps j).1) hsmall word hword hm hmCap hLive hCut hArc
    (fun i => G.literal_crossing_bound_of_sparse_dense frame (x i) m events long startup.setup.short
      sparse hBound (hSparse i) (hDense i))
  have obs (a : S.P × ℤ) (ha : a ∈ events) (i : Fin 4) :
      |value i a - G.literalDigitDrift m long startup.setup.short a| ≤ Y ^ ((S.P.card : ℝ) - 3 + 1) :=
    (hh a ha i).trans hBudget
  refine ⟨fun a ha i => obs a ?_ i, fun q i => obs (q,0) ?_ i⟩
  · exact (mem_forcingCommonLiteralEvents a).mpr (Or.inr (Or.inr ha))
  · exact (mem_forcingCommonLiteralEvents (q,0)).mpr (Or.inr (Or.inl rfl))

end SpectralPrimeSourceStartup

end
end Erdos269Proof

end

/- Inlined local module SourceStageActualPlannedSuffix. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The literal clocks on the realized trace stay inside its declared suffix plan. -/
namespace Erdos269Proof.SourceStageRealizedTrace

theorem suffix_labels_within_plan {R X ι : Type*} {steps M U arity : ℕ}
    (plan : List SourceStageStepBounds) (hLength : plan.length = steps)
    (run : SourceStageRealizedTrace R X ι steps M U arity
      (fun i => (sourceStageSuffixCaps (plan.drop i)).1)
      (fun i => (sourceStageSuffixCaps (plan.drop i)).2)
      (fun i => (sourceStageStepAt plan i).amp)
      (fun i => (sourceStageStepAt plan i).step))
    (hSlots : ∀ i : Fin steps, (run.link i).slots.card ≤ (sourceStageStepAt plan i).slots)
    (row : R) (depth i : ℕ) (L : SourceStageLongLabel)
    (hL : L ∈ sourceStageActualSuffixLabels run.slots (fun j k => run.clock j k row) run.amplifier depth i) :
    L.bounded (sourceStageSuffixCaps (plan.drop i)).1 (sourceStageSuffixCaps (plan.drop i)).2 := by
  apply sourceStage_actual_suffix_within_plan plan run.slots (fun j k => run.clock j k row)
    run.amplifier ?_ ?_ ?_ depth i L hL
  · intro i
    by_cases hi : i < steps
    · simpa only [SourceStageRealizedTrace.amplifier, dite_eq_left hi] using
        (run.link ⟨i, hi⟩).amplifier_bounds
    · have hi' : ¬ i < plan.length := by simpa only [hLength] using hi
      simp only [SourceStageRealizedTrace.amplifier, sourceStageStepAt, dite_eq_right hi, dite_eq_right hi']
      exact ⟨by norm_num, le_rfl⟩
  · intro i
    by_cases hi : i < steps
    · simpa only [SourceStageRealizedTrace.slots, dite_eq_left hi] using hSlots ⟨i, hi⟩
    · simp only [SourceStageRealizedTrace.slots, dite_eq_right hi, Finset.card_empty, Nat.zero_le]
  · intro i k hk
    by_cases hi : i < steps
    · let j : Fin steps := ⟨i, hi⟩
      have hSlot : k ∈ (run.link j).slots := by
        simpa only [SourceStageRealizedTrace.slots, dite_eq_left hi] using hk
      have h := (run.link j).clock_bounds k hSlot row
      rw [show run.clock i = (run.link j).clock from run.clock_on j]
      exact ⟨h.1, h.2.le⟩
    · simp only [SourceStageRealizedTrace.slots, dite_eq_right hi, Finset.notMem_empty] at hk

end Erdos269Proof.SourceStageRealizedTrace

end

/- Inlined local module SpectralPrimeForcingReachedRootScope. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Every added left exclusion is inside the same pre-multiplier root forecast. -/

namespace Erdos269Proof

open scoped Classical

theorem mem_forcingReachedRootEvents {P : Finset ℕ} {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ) (steps U μ : ℕ)
    (q : P) (h : ℤ) :
    (q,h) ∈ forcingReachedRootEvents slots clock amp steps U μ ↔
      ∃ L ∈ sourceStageActualSuffixLabels slots (fun i j => clock i j q) amp steps 0,
        ∃ u : ℤ, -(U : ℤ) ≤ u ∧ u ≤ -1 ∧ h = L.own u μ := by
  constructor
  · intro hh
    obtain ⟨q', _, hq⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨⟨L,u⟩, hprod, he⟩ := Finset.mem_image.mp hq
    obtain ⟨hL, hu⟩ := Finset.mem_product.mp hprod
    have hqq : q' = q := congrArg Prod.fst he
    subst q'
    exact ⟨L, hL, u, (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2, (congrArg Prod.snd he).symm⟩
  · rintro ⟨L,hL,u,hlo,hhi,rfl⟩
    exact forcing_reached_event_mem slots clock amp steps U μ q hL hlo hhi

namespace MainPrimeOrientedRoster

noncomputable section

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

theorem reached_root_literal_forecast_label {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ) (steps M U μ : ℕ)
    (hμ : μ ∈ Finset.Ico M (2 * M)) {scaleCap shiftCap : ℤ}
    (hbound : ∀ q : P, ∀ L ∈ sourceStageActualSuffixLabels slots (fun i j => clock i j q) amp steps 0,
      L.bounded scaleCap shiftCap)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (hk : key ∈ G.literalAllKeys (forcingReachedRootEvents slots clock amp steps U μ) [] (fun _ => -1)) :
    sourceStageForecastLabelAt M U scaleCap shiftCap (key.1.2 + key.2.1.2 - (key.2.2.1 : ℤ))
      (sourceStageInitialScale amp steps μ) := by
  obtain ⟨hevent, hpacket, hshort, _⟩ := (G.mem_literalAllKeys _ _ _ _).mp hk
  obtain ⟨L,hL,u,hlo,hhi,ho⟩ := (mem_forcingReachedRootEvents slots clock amp steps U μ key.1.1 key.1.2).mp hevent
  have hpacket' : key.2.1 = (1, 0) := by simpa [forcingPacketTerms] using hpacket
  have hshort' : key.2.2.1 = 0 := by norm_num at hshort; omega
  have hscale : L.scale μ = sourceStageInitialScale amp steps μ := by
    simpa only [Nat.zero_add] using sourceStage_reached_suffix_scale slots (fun i j => clock i j key.1.1)
      amp steps 0 μ hL
  have hown : key.1.2 + key.2.1.2 - (key.2.2.1 : ℤ) = L.own u μ := by
    rw [hpacket', hshort']
    simpa only [add_zero, Nat.cast_zero, sub_zero] using ho
  obtain ⟨hμ₁,hμ₂⟩ := Finset.mem_Ico.mp hμ
  exact ⟨Set.mem_univ _, L, u, μ, hbound _ _ hL, hlo, hhi, hμ₁, hμ₂, hown, hscale.symm⟩

theorem reached_root_literal_classification_label {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ) (steps M U μ : ℕ)
    (hM : 0 < M) (hμ : μ ∈ Finset.Ico M (2 * M)) {scaleCap shiftCap : ℤ}
    (hbound : ∀ q : P, ∀ L ∈ sourceStageActualSuffixLabels slots (fun i j => clock i j q) amp steps 0,
      L.bounded scaleCap shiftCap)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
    (hk : key ∈ G.literalAllKeys (forcingReachedRootEvents slots clock amp steps U μ) [] (fun _ => -1)) :
    (key.1.2 + key.2.1.2 - (key.2.2.1 : ℤ), sourceStageInitialScale amp steps μ) ∈
      forcingInitialClassificationLabels M U scaleCap shiftCap :=
  forcing_initial_classification_of_forecast hM
    (G.reached_root_literal_forecast_label slots clock amp steps M U μ hμ hbound key hk)

end
end MainPrimeOrientedRoster
end Erdos269Proof

end

/- Inlined local module ForcingPlannedRootLabels. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The exact left and right cutoff keys use the common classification envelope. -/
namespace Erdos269Proof.SpectralPrimeSourceStartup

open scoped Classical

noncomputable section


theorem actual_cutoff_label_bounds
    {r d : ℕ} {p : Fin r → ℕ} {S : SpectralPrimeFixedForcing p}
    {a densityExp β Y X h H τ ℓ μFrame g : ℝ} {low high : List ℝ → ℝ}
    {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a low high} {ratioKeyCap : ℕ}
    {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
      S.ref X h H τ ℓ μFrame g S.cSpeed}
    (startup : SpectralPrimeSourceStartup S R densityExp β ratioKeyCap Y frame)
    {A c₀ a₀ ν b : ℝ}
    (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
      A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands)
    {arity : ℕ}
    (run : SourceStageRealizedTrace (Fin r) frame.lattice ℕ (r + 1) startup.M startup.setup.U arity
      (fun i => (startup.caps i).1) (fun i => (startup.caps i).2)
      (fun i => (sourceStageStepAt startup.plan i).amp) (fun i => (sourceStageStepAt startup.plan i).step))
    (hSlots : ∀ i : Fin (r + 1), (run.link i).slots.card ≤ (sourceStageStepAt startup.plan i).slots)
    (hp₀ : 0 ≤ densityExp) (hp : densityExp ≤ R.densityLimit)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico startup.M (2 * startup.M))
    (x : frame.lattice) (hx : x ∈ (run.level (r + 1)).outer)
    (left middle right : ℝ) :
    let n := r + 1
    let clock := run.forcingPrimeClock S.labels
    let leftEvents := forcingReachedRootEvents run.slots clock run.amplifier n startup.setup.U μ
    let J := ⌈(2 * Real.log Y + 2) / S.Q⁻¹⌉₊
    let events := forcingCommonLiteralEvents S.P J left middle right
    let long := sourceStageScaledClocks run.slots clock run.amplifier n μ
    (∀ key ∈ G.literalAllKeys leftEvents [] (fun _ => -1),
      |(MainPrimeOrientedRoster.literalInitialOwn key : ℝ)| ≤ Y ^ (R.ε / 2)) ∧
    (∀ key ∈ G.literalAllKeys events long startup.setup.short,
      |(MainPrimeOrientedRoster.literalInitialOwn key : ℝ)| ≤ Y ^ (R.ε / 2)) := by
  intro n clock leftEvents J events long
  have hBound (q : S.P) (L : SourceStageLongLabel)
      (hL : L ∈ sourceStageActualSuffixLabels run.slots (fun i j => clock i j q) run.amplifier n 0) :
      L.bounded (startup.caps 0).1 (startup.caps 0).2 :=
    run.suffix_labels_within_plan startup.plan startup.plan_length hSlots (S.labels.symm q) n 0 L hL
  have hCap := startup.caps_pos n
  constructor
  · intro key hk
    have hl := G.reached_root_literal_classification_label run.slots clock run.amplifier n
      startup.M startup.setup.U μ startup.M_pos hμ hBound key hk
    exact (startup.label_bounds hp₀ hp hl).1
  · intro key hk
    have hl := G.literalClassificationLabel run startup.setup le_rfl startup.M_pos hCap.1 hCap.2
      left middle right x hx hμ key hk
    exact (startup.label_bounds hp₀ hp hl).1

end
end Erdos269Proof.SpectralPrimeSourceStartup

end

/- Inlined local module ForcingCertifiedTraceSample. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]








/-! One final trace, multiplier, and signed corner tuple supply the fixed-prime sample. -/
namespace Erdos269Proof.SpectralPrimeFixedForcing

open Filter
open scoped Classical

noncomputable section





theorem eventually_dyadic_sample_of_certified_trace
    {r : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes) (denominator : ℤ)
    {Cprofile H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cprofile S.L (S.aCap denominator) pCap H τ ℓ)
    {d : ℕ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a low high)
    (hd : 1 ≤ d) (hdr : d ≤ r) (hOrb : R.ε < sourceForcingOrbitalCap r (S.κ : ℝ) budget.a)
    (hpd : budget.p ≤ R.densityLimit)
    {h : ℝ} (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {cq : ℝ}, 0 < cq →
      ∀ᶠ n : ℕ in atTop,
        let X := spectralDyadic n
        let Y := X ^ τ
        let g := h * (S.degree : ℝ) + budget.μ
        let grid := budget.a / (100 * ((S.κ : ℝ) + 1))
        let c₀ := grid / (100 * (r : ℝ))
        let a₀ := budget.a - grid / (4 * (d : ℝ))
        let ν := (d : ℝ) * budget.a - grid
        let b₀ := ((d : ℝ) + 1) * budget.a
        let crossingBound := S.observedCrossingCoefficient R.bands S.A * Y ^ forcingObservedCrossingPower r d
        ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
          S.ref X h H τ ℓ budget.μ g S.cSpeed) (p q : Fin r)
          (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
            (frame.speed : EuclideanSpace ℝ (Fin r)) S.ref p q ≠ 0)
          {ratioKeyCap : ℕ}
          (startup : SpectralPrimeSourceStartup S R budget.p budget.β ratioKeyCap Y frame)
          (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
            S.A S.Q Y R.ε R.ε c₀ a₀ ν b₀ R.bands),
        let setup := startup.setup
        let caps := startup.caps
        let step := sourceStageStepAt startup.plan
        let M := startup.M
        ∀ {initialCap : Finset ℤ} {initialBox : ℤ} {F₀ : ℝ}
          (initial : startup.NormalizedInitial G initialCap initialBox F₀)
          {arity : ℕ} {Dmax : ℝ}
          (annotated : SourceStageAnnotatedRun (integerColumnSpace frame.columns)
            frame.time frame.speed frame.reference_time_speed Y initial.root
            (sourceStageRationalArithmetic (integerColumnSpace frame.columns)) (r + 1) M setup.U arity
            (fun i => (caps i).1) (fun i => (caps i).2) (fun i => (step i).amp) (fun i => (step i).step)
            (mainRowPeriods (fun i => (S.labels i : ℕ))) (fun i => R.stages[i]?.getD 0)
            (fun i => R.radiusCost (R.stages.take i) * R.stages[i]?.getD 0) Dmax
            (fun i => (step i).slots))
          (hinit : annotated.path 0 = initial.state),
        let run := annotated.trace
        let trainingBases := startup.bases
        let choices := initial.choices
        let ledger := SourceStageRadiusLedger.of_annotated_run R annotated
          (by rw [hinit, initial.time_eq]) (by rw [hinit, initial.phase_eq])
        ∀ {μ : ℕ},
        μ ∈ Finset.Ico M (2 * M) →
        ∀ (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed),
        tube.center = (3 * tube.T) • frame.speed →
        tube.T = ledger.time R.stages.length / 4 →
        tube.P = ledger.phase R.stages.length →
        ∀ (bad : Finset frame.lattice) {radius : ℝ},
        let T := ledger.time R.stages.length
        let w := ledger.phase R.stages.length
        let T₀ := Y ^ (1 - 2 * budget.a)
        let q₀ := cq * w * Y ^ (-budget.β) * T ^ (S.P.card - 3)
        let W := integerColumnSpace frame.columns
        let u : EuclideanSpace ℝ (Fin r) := frame.speed
        let chart := @forcingClockProductChart r S.P (clockWallTargetBase W u S.ref p q) _
          (clockReferenceWallNormedSpace W u S.ref p q) S.labels W u S.ref
          (clockWallTargetSplit W u S.ref p q hwall)
        let long := MainPrimeOrientedRoster.traceLongWord frame run μ
        let m := MainPrimeOrientedRoster.traceInitialScale frame run μ
        let mainClock := spectralClockOrientedMainClock G m
        let mainPoint := spectralClockOrientedMainPoint S.labels frame p q hwall G S.speed_pos m
        let word := forcingClockRosterWord mainClock long.get setup.short
        let Copies := ForcingClockRosterIndex mainClock long.get setup.short
        let phase (j : Copies) (z : frame.time.toLinearMap.ker) :=
          @forcingClockRosterPhase _ _ _ mainClock long.get setup.short
            (clockWallTargetBase W u S.ref p q × ℝ) _
            (@Prod.normedSpace ℝ (clockWallTargetBase W u S.ref p q) ℝ _ _ _
              (clockReferenceWallNormedSpace W u S.ref p q) _) S.order (S.labels S.ref) chart mainPoint j
            (frame.clockCurvaturePhaseSplit S.speed_pos p q hwall z)
        let shift (j : Copies) := forcingClockTime (S.labels S.ref) (forcingPacketShift word j)
        let events := startup.observedLiteralEvents
        let sparse := G.literalSparseCrossingKeys events long setup.short
          (fun key => (choices (S.labels.symm key.1.1) key.2.2.2).OmitsSparse)
        (∃ (block : Fin ⌊T / (2 * T₀)⌋₊) (phaseCenter : frame.time.toLinearMap.ker) (x : Fin 4 → frame.lattice),
          ForcingSelectedCorners frame.time frame.speed frame.reference_time_speed bad
            (initial.actualForcingSavedTerminalData annotated μ).profile
            (forcingFullBlock T T₀ block) phaseCenter
            (forcingProjectedCurvature S.P shift (forcingPacketSign word) phase) T T₀
            (T / 2 + ((block.val : ℝ) + 1 / 2) * T₀) radius
            (Y ^ (-10 * budget.a)) (Y ^ (1 - 3 * budget.a)) q₀ x ∧
          (∀ i, x i ∈ tube.bases ∧ x i ∉ bad) ∧ ‖phaseCenter‖ + radius ≤ w ∧
          (∀ i,
            (∀ key ∈ G.literalAllKeys (MainPrimeOrientedRoster.traceReachedEvents frame run μ) [] (fun _ => -1),
              G.cutoffAt frame m key (x i)) →
            (∀ key ∈ G.literalAllKeys events long setup.short, G.cutoffAt frame m key (x i)) →
            MainPrimeOrientedRoster.FinalTraceBaseCertificate frame G run trainingBases choices μ
              setup.short events sparse crossingBound (x i))) →
        ∃ (I : Type) (inst : Fintype I), Nonempty (@PrefixForcingSample (S.P : Set ℕ) I inst denominator) := by
  obtain ⟨δ, hδ, hEnvelopes⟩ := R.eventually_planned_clock_word_envelopes budget.p_pos.le hpd
  refine ⟨δ, hδ, ?_⟩
  intro cq hcq
  let θ := R.radiusLossFrom 0
  obtain ⟨hθ, hSuffix, hθε⟩ := R.radiusLoss_total
  have hε : 0 < R.ε := (R.orbital_band_margins hd hdr S.kappa_nonneg budget.a_pos hOrb).2.2.1
  have hA : 0 ≤ S.A := by unfold SpectralPrimeFixedForcing.A; positivity
  have hCcross := S.observedCrossingCoefficient_nonneg R.bands hA
  have hCrossPower := S.observedCrossingPower_sample_margin d
  have hcut := R.eventually_observed_initial_cutoffs S.prime S.labels S.ref budget.a_pos
    hA S.Q_nonneg S.speed_pos S.ell_zero_pos (fun i => (S.logCaps (S.labels i)).1)
    (fun i => (S.periodCaps i).1)
  have hsample := S.actualSample denominator budget R R.longFactorCap
    (boost := R.ε / 2) (eLong := R.ε / 2) (longDecay := δ) (CH := 1) (CA := 2)
    (θ := θ) (ω := θ) (cT := 1) (cW := 1)
    hd hdr hOrb (S.aCap_funded denominator) hτ hh hcap S.ten_lt_C hθ hθ hSuffix.le hθε.le le_rfl
    (by linarith only [hε]) hδ zero_lt_one zero_lt_one hcq zero_le_one (by norm_num) hCcross hCrossPower
  have htend := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hsample, htend.eventually hEnvelopes, htend.eventually hcut] with n hsample henv hcut
  intro X Y g grid c₀ a₀ ν b₀ crossingBound frame p q hwall ratioKeyCap startup G setup caps step M
    initialCap initialBox F₀ initial arity Dmax annotated hinit run trainingBases
    choices ledger μ hμ tube hTubeCenter hTubeTime hTubePhase
    bad radius T w T₀ q₀ W u chart long m mainClock mainPoint word
    Copies phase shift events sparse corners
  let initialOuter := startup.outer
  let width := (Real.log Y) ^ (-((S.κ : ℝ) + 2))
  obtain ⟨block, phaseCenter, x, selected, hmem, hball, certificates⟩ := corners
  have hTubeBases (i : Fin 4) : x i ∈ tube.bases := (hmem i).1
  have hphaseRef (i : Fin (r + 1)) (z : ℕ) (hz : z ∈ (run.link i).slots) (j : S.P) :
      |forcingClockRelativePhase (S.labels S.ref) (fun q => (run.link i).clock z (S.labels.symm q)) j| ≤
        R.forcingStageSpread Y i := by
    obtain ⟨origin, h⟩ := (annotated.certify i).clock_reference z hz
    unfold PrimeForcingRankNumerics.forcingStageSpread
    apply forcingClockRelativePhase_of_owner (S.labels origin) (S.labels S.ref)
    intro q
    rw [forcingClockRelativePhase_apply]
    simpa only [run, SourceStageAnnotatedRun.trace, mainRowPeriods, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, mul_comm] using (h (S.labels.symm q)).le
  have e := henv startup.large S.labels S.ref run hμ startup.band_power
    (fun i => (annotated.certify i).slots_bound) hphaseRef
  have hY₀ : 0 < Y := zero_lt_one.trans_le startup.large
  have hCrossing : 0 ≤ crossingBound :=
    mul_nonneg hCcross (Real.rpow_nonneg hY₀.le _)
  have hOuter (i : Fin 4) : x i ∈ (run.level (r + 1)).outer := by
    have hsub := ledger.observed_physical_tube_subset hY₀
      (show R.stages.length ≤ R.stages.length from le_rfl) tube hTubeCenter hTubeTime hTubePhase
    have hx := hsub ((tube.physical (x i)).mp (hTubeBases i))
    change x i ∈ (annotated.path (r + 1)).state.outer
    rw [(annotated.path (r + 1)).outer_eq]
    change (x i : integerColumnSpace frame.columns) ∈ sourceChamberPhysicalTube frame.time frame.speed
      frame.reference_time_speed 0 (annotated.path (r + 1)).timeRadius (annotated.path (r + 1)).phaseRadius
    simpa only [ledger, SourceStageRadiusLedger.of_annotated_run, R.stages_length] using hx
  obtain ⟨_, _, _, _, hT, hTupper, hw, hwupper⟩ := ledger.final_bounds startup.large
  have hfinal : 1 ≤ (caps (r + 1)).1 ∧ 0 ≤ (caps (r + 1)).2 := startup.caps_pos _
  have hm₀ : 0 ≤ m := e.initial_scale_pos.le
  have cert (i : Fin 4) :
      MainPrimeOrientedRoster.FinalTraceBaseCertificate frame G run trainingBases choices μ
        setup.short events sparse crossingBound (x i) := by
    have hLabel := startup.actual_cutoff_label_bounds G run (fun k => (annotated.certify k).slots_bound)
      budget.p_pos.le hpd hμ (x i) (hOuter i) setup.cuts.left (2 * width) setup.cuts.right
    have hmult : Y ^ (R.ε / 2) ≤ 2 * Y ^ (R.ε / 2) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hY₀.le _) (by norm_num)
    apply certificates i
    · intro key hk
      exact hcut.2 frame G ledger tube hTubeCenter hTubeTime hTubePhase (x i) (hTubeBases i)
        m hm₀ e.initial_scale _ _ _ key hk ((hLabel.1 key hk).trans hmult)
    · intro key hk
      exact hcut.2 frame G ledger tube hTubeCenter hTubeTime hTubePhase (x i) (hTubeBases i)
        m hm₀ e.initial_scale _ _ _ key hk ((hLabel.2 key hk).trans hmult)
  have hinitCount (row : Fin r) (z : frame.lattice) (v m : ℤ)
      (hz : z ∈ trainingBases ∧ (v, m) ∈ forcingInitialClassificationLabels M setup.U (caps 0).1 (caps 0).2) :
      recursiveSourceRosterCount ((run.level 0).roster row) z v m =
        recursiveSourceRosterCount ((G.initialSourceTrainingState _ choices initialOuter).roster row) z v m := by
    change recursiveSourceRosterCount ((annotated.path 0).state.roster row) z v m = _
    rw [hinit]
    exact (initial.signed_count row z v m hz).symm
  have hguard : (run.level 0).allGuards = (run.level 0).guard := by
    change (annotated.path 0).state.allGuards = (annotated.path 0).state.guard
    rw [hinit, initial.allGuards_true, initial.guard_true]
  have hinitial (row : Fin r) (v : ℤ) (k : ℕ) (raw : SourceStageRawChart frame.lattice k)
      (hk : (v, .continued k raw) ∈ (run.level 0).roster row) : k ≤ r := by
    change (v, .continued k raw) ∈ (annotated.path 0).state.roster row at hk
    rw [hinit] at hk
    exact (initial.continued_rank row v k raw hk).trans (by omega)
  letI decFin : (n : ℕ) → DecidableEq (Fin n) := fun _ a b => Classical.propDecidable (a = b)
  let data := (annotated.path (r + 1)).terminalRosterData
  have hprofile (i : Fin 4) :
      (data.forcingSavedTerminalData setup.U μ initial.root_finite).profile (x i) =
        (data.forcingSavedTerminalData setup.U μ initial.root_finite).profile (x 0) := by
    have h := selected.same_profile i
    rw [initial.actualForcingSavedTerminalData_eq annotated μ] at h
    exact h
  have hbalance := G.final_trace_certificates_balance frame run trainingBases initialOuter choices hinitCount hguard
    hinitial (Nat.lt_succ_self r) hfinal.1 hfinal.2 data initial.root_finite S.prime hA hY₀
    (fun j => (S.periodCaps j).1) hcut.1 hμ e.initial_scale x selected.parallelogram hprofile
    setup.short events sparse crossingBound cert
  have hout := hsample frame p q hwall setup startup.short_polylog G hA run (μ : ℤ) (R.forcingStageSpread Y)
    e.multiplier_pos e.clock_spread e.slot_count
    (fun j hj => by simpa only [one_mul, step, SpectralPrimeSourceStartup.plan, Y, X] using e.factor_height j hj) e.factor_spread e.initial_scale
    bad (initial.actualForcingSavedTerminalData annotated μ).profile
    (by simpa only [one_mul] using hT) hTupper (by simpa only [one_mul] using hw) hwupper block phaseCenter x
    (crossingBound := crossingBound) hball hCrossing le_rfl selected
    (fun row v hlo hhi => by
      have hroot : G.physicalInitialRoot frame row = (fun z j m =>
          ownClockPacket ((G.literalOrientedWord.map (forcingOwnClock (S.labels row))).map (fun e => m * e))
            (forcingSmoothOwnCount (S.P.erase (S.labels row : ℕ)) (S.labels row : ℕ))
            (frame.integralCoordinates z row + j)) := by
        funext z j m
        rfl
      simpa only [hroot, Equiv.symm_apply_apply] using hbalance row v hlo hhi)
    (fun i => (cert i).literal_cutoff) (fun i => (cert i).literal_terminal) sparse
    (fun i => (cert i).literal_sparse) (fun i => (cert i).literal_dense)
  exact ⟨Fin 4 × Copies, inferInstance, hout⟩

end
end Erdos269Proof.SpectralPrimeFixedForcing

end

/- Inlined local module SpectralPrimePlannedSignedBlocks. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Fix the signed block constants from the exact radius losses and clock envelopes. -/
namespace Erdos269Proof

noncomputable section



def SpectralPrimeFixedForcing.planned_signedBlocks
    {r d : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p) {denominator : ℤ}
    {Cprofile H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cprofile S.L (S.aCap denominator) pCap H τ ℓ)
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a low high)
    (hd : 1 ≤ d) (hdr : d ≤ r) (hOrb : R.ε < sourceForcingOrbitalCap r (S.κ : ℝ) budget.a)
    {h decay : ℝ} (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hμ : h ≤ budget.μ) (hDecay : 0 < decay) :=
  let hε : 0 < R.ε := by obtain ⟨_, _, _, _, _, _, he, _⟩ := R.main; exact he
  let loss := R.radiusLossFrom 0
  let hLoss : 0 ≤ loss ∧ loss + loss < budget.a / (16 * ((r : ℝ) + 1)) ∧ loss + loss < R.ε / 4 :=
    R.radiusLoss_total
  let hShort : S.Q⁻¹ ≤ S.Q := (inv_le_one_of_one_le₀ S.Q_ge).trans S.Q_ge
  S.signedBlocks budget R
    (Q := S.Q) (θ := loss) (ω := loss) (boost := R.ε / 2) (eLong := R.ε / 2) (longDecay := decay)
    (cT := 1) (cW := 1) (CW := 1) (V := 1) (Bs := 2) (ℓs := S.Q⁻¹) (D := (S.κ : ℝ) + 2)
    (M := S.Q) (CU := S.CU) (CH := 1) (CA := 2)
    R.longFactorCap hd hdr hOrb hτ hℓ hh hcap hμ S.ten_lt_C S.depth_le_L S.pair_le_L S.roster_le_L
    S.Q_nonneg hLoss.1 hLoss.1 hLoss.2.1.le hLoss.2.2.le le_rfl (half_pos hε).le
    (by linarith only [hε]) hDecay zero_lt_one zero_lt_one zero_le_one S.Q_ge S.ref_log_abs_le hShort
    S.CU_pos zero_le_one (by norm_num)

end
end Erdos269Proof

end

/- Inlined local module SpectralPrimeAnnotatedSignedBlocks. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The annotated recursion clocks give the actual signed blocks after multiplier selection. -/
namespace Erdos269Proof.SpectralPrimeFixedForcing

open Filter
open scoped Classical

noncomputable section



theorem eventually_dyadic_signedBlocks_of_annotated
    {r d : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p) {denominator : ℤ}
    {Cprofile H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cprofile S.L (S.aCap denominator) pCap H τ ℓ)
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a low high)
    (hd : 1 ≤ d) (hdr : d ≤ r) (hOrb : R.ε < sourceForcingOrbitalCap r (S.κ : ℝ) budget.a)
    (hpd : budget.p ≤ R.densityLimit)
    {h : ℝ} (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hμBudget : h ≤ budget.μ) :
    ∃ δ cB cq : ℝ, 0 < δ ∧ 0 < cB ∧ 0 < cq ∧ ∀ᶠ n : ℕ in atTop,
      let X := spectralDyadic n
      let Y := X ^ τ
      let g := h * (S.degree : ℝ) + budget.μ
      let grid := budget.a / (100 * ((S.κ : ℝ) + 1))
      let c₀ := grid / (100 * (r : ℝ))
      let a₀ := budget.a - grid / (4 * (d : ℝ))
      let ν := (d : ℝ) * budget.a - grid
      let b₀ := ((d : ℝ) + 1) * budget.a
      ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
        X h H τ ℓ budget.μ g S.cSpeed),
      let W := integerColumnSpace frame.columns
      let u : EuclideanSpace ℝ (Fin r) := frame.speed
      ∃ p q : Fin r, p ≠ q ∧ ∃ hwall : clockWallTargetForm W u S.ref p q ≠ 0,
      ∀ {ratioKeyCap : ℕ}
        (startup : SpectralPrimeSourceStartup S R budget.p budget.β ratioKeyCap Y frame)
        (G : MainPrimeOrientedRoster S.labels S.ref W S.A S.Q Y R.ε R.ε c₀ a₀ ν b₀ R.bands),
      let setup := startup.setup
      let step := sourceStageStepAt startup.plan
      let M := startup.M
      ∀ {RootIndex : Type}
        {root : RootIndex → Submodule ℤ ((frame.lattice × ℤ) × ℤ)}
        {arithmetic : SourceStageLiveArithmetic W}
        {arity : ℕ} {stageLoss : ℕ → ℝ} {Dmax : ℝ}
        (annotated : SourceStageAnnotatedRun W frame.time frame.speed frame.reference_time_speed Y
          root arithmetic (r + 1) M setup.U arity (fun i => (startup.caps i).1) (fun i => (startup.caps i).2)
          (fun i => (step i).amp) (fun i => (step i).step) (mainRowPeriods (fun i => (S.labels i : ℕ)))
          (fun i => R.stages[i]?.getD 0) stageLoss Dmax (fun i => (step i).slots))
        {μ : ℕ}, μ ∈ Finset.Ico M (2 * M) →
      ∀ ledger : SourceStageRadiusLedger R Y,
      let T := ledger.time R.stages.length
      let w := ledger.phase R.stages.length
      let T₀ := Y ^ (1 - 2 * budget.a)
      let radius := cB * w * Y ^ (-budget.β)
      let q₀ := cq * w * Y ^ (-budget.β) * T ^ (S.P.card - 3)
      let run := annotated.trace
      let long := MainPrimeOrientedRoster.traceLongWord frame run μ
      let m := MainPrimeOrientedRoster.traceInitialScale frame run μ
      let mainClock := spectralClockOrientedMainClock G m
      let word := forcingClockRosterWord mainClock long.get setup.short
      let chart := @forcingClockProductChart r S.P (clockWallTargetBase W u S.ref p q) _
        (clockReferenceWallNormedSpace W u S.ref p q) S.labels W u S.ref
        (clockWallTargetSplit W u S.ref p q hwall)
      let mainPoint := spectralClockOrientedMainPoint S.labels frame p q hwall G S.speed_pos m
      let phase (j : ForcingClockRosterIndex mainClock long.get setup.short) (z : frame.time.toLinearMap.ker) :=
        @forcingClockRosterPhase _ _ _ mainClock long.get setup.short
          (clockWallTargetBase W u S.ref p q × ℝ) _
          (@Prod.normedSpace ℝ (clockWallTargetBase W u S.ref p q) ℝ _ _ _
            (clockReferenceWallNormedSpace W u S.ref p q) _) S.order (S.labels S.ref) chart mainPoint j
          (frame.clockCurvaturePhaseSplit S.speed_pos p q hwall z)
      word = forcingSourcePhysicalFactors run.slots (run.forcingPrimeClock S.labels) run.amplifier
        (r + 1) μ setup.short (G.physical.word.map (fun z j => z (S.labels.symm j))) ∧
      0 < radius ∧ radius ≤ w ∧ 0 < q₀ ∧
      ∃ center : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker, ∀ i,
        ‖center i‖ + radius ≤ w ∧
        ForcingBlockCurvature
          (forcingProjectedCurvature S.P
            (fun j => forcingClockTime (S.labels S.ref) (forcingPacketShift word j))
            (forcingPacketSign word) phase)
          (forcingFullBlock T T₀ i) (center i) radius q₀ := by
  obtain ⟨δ, hδ, hEnvelope⟩ := R.eventually_planned_clock_word_envelopes budget.p_pos.le hpd
  obtain ⟨cB, cq, hcB, hcq, hBlocks⟩ :=
    S.planned_signedBlocks budget R hd hdr hOrb hτ hℓ hh hcap hμBudget hδ
  refine ⟨δ, cB, cq, hδ, hcB, hcq, ?_⟩
  have hDyadic := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hBlocks, hDyadic.eventually hEnvelope] with n hBlocks hEnvelope
  intro X Y g grid c₀ a₀ ν b₀ frame W u
  obtain ⟨p, q, hpq, hwall, hBlocks⟩ := hBlocks frame
  refine ⟨p, q, hpq, hwall, ?_⟩
  intro ratioKeyCap startup G setup step M RootIndex root arithmetic arity stageLoss Dmax annotated μ hμ ledger
  let run := annotated.trace
  have hPhase (i : Fin (r + 1)) (z : ℕ) (hz : z ∈ (run.link i).slots) (j : S.P) :
      |forcingClockRelativePhase (S.labels S.ref) (fun q => (run.link i).clock z (S.labels.symm q)) j| ≤
        R.forcingStageSpread Y i := by
    obtain ⟨owner, hReference⟩ := (annotated.certify i).clock_reference z hz
    unfold PrimeForcingRankNumerics.forcingStageSpread
    apply forcingClockRelativePhase_of_owner (S.labels owner) (S.labels S.ref)
    intro q
    rw [forcingClockRelativePhase_apply]
    simpa only [run, SourceStageAnnotatedRun.trace, mainRowPeriods, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, mul_comm] using
      (hReference (S.labels.symm q)).le
  have bounds := hEnvelope startup.large S.labels S.ref run hμ startup.band_power
    (fun i => (annotated.certify i).slots_bound) hPhase
  obtain ⟨hLoss, _, _, _, hT, hTupper, hw, hwupper⟩ := ledger.final_bounds startup.large
  have hwWide : ledger.phase R.stages.length ≤ Y ^ (-budget.a + R.radiusLossFrom 0) :=
    hwupper.trans (Real.rpow_le_rpow_of_exponent_le startup.large (le_add_of_nonneg_right hLoss))
  refine hBlocks setup startup.short_polylog G run.slots (run.forcingPrimeClock S.labels) run.amplifier
    (r + 1) (μ : ℤ) (fun k => ((step k).step : ℝ)) (R.forcingStageSpread Y)
    (ledger.time R.stages.length) (ledger.phase R.stages.length)
    bounds.amplifier_pos bounds.multiplier_pos bounds.initial_scale bounds.slot_count
    bounds.clock_negative bounds.clock_height bounds.clock_spread
    (fun k hk => by
      simpa only [one_mul, step, SpectralPrimeSourceStartup.plan, Y, X] using bounds.factor_height k hk)
    bounds.factor_spread ?_ ?_ ?_ ?_
  · simpa only [one_mul] using hT
  · simpa only [one_mul] using hTupper
  · simpa only [one_mul] using hw
  · simpa only [one_mul] using hwWide

end
end Erdos269Proof.SpectralPrimeFixedForcing

end

/- Inlined local module SourceStageAnnotatedDeferred. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The annotated numbered run supplies the saved birth data and final passive lineage. -/

namespace Erdos269Proof.SourceStageAnnotatedRun

variable {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W}
  {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  {period : Fin r → ℝ} {precision loss : ℕ → ℝ} {Dmax : ℝ} {slotCap : ℕ → ℕ}
  (run : SourceStageAnnotatedRun W time direction hdir Y root arithmetic steps M U arity scaleCap shiftCap
    ampCap stepCap period precision loss Dmax slotCap)

structure DeferredRegistry where
  births : SourceStageDeferredBirthRegistry W time direction hdir M U (fun i => (run.trace.level i).roster) steps
  scope : ∀ j : births.entries, run.birthScope (births.depth j) (births.born j)
  lineage : ∀ row (pos : Fin ((run.trace.level steps).roster row).length),
    (((run.trace.level steps).roster row).get pos).2.IsDeferred →
    ∃ j ∈ births.entries, j.1 = row ∧ j.depth ≤ steps ∧
      SourceStagePassiveTransport run.trace.slots (fun i k => run.trace.clock i k row) run.trace.amplifier j.depth
        (steps - j.depth) j.term.2 (((run.trace.level steps).roster row).get pos).2

theorem exists_deferred_registry (hArity : 1 ≤ arity)
    (hInitial : ∀ row t, t ∈ (run.path 0).state.roster row → ¬ t.2.IsDeferred) :
    Nonempty run.DeferredRegistry := by
  obtain ⟨B, hScope, _, hLineage⟩ := run.trace.deferred_birth_registry run.birthScope hArity
    (fun row t ht hd => (hInitial row t ht hd).elim) run.deferred_step
  exact ⟨⟨B, hScope, hLineage⟩⟩

namespace DeferredRegistry

variable {run} (B : run.DeferredRegistry)

theorem depth_le (j : B.births.entries) : B.births.depth j ≤ steps :=
  Nat.le_of_lt_succ j.1.2.1.isLt

theorem forecast_scope
    (tube : SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir)
    {D : ℝ}
    (hTube : ∀ i ≤ steps, tube ∈ (run.path i).family)
    (hOuter : ∀ i ≤ steps, (tube.bases : Set (witnessIntegerLattice W)) ⊆ (run.path i).state.outer)
    (hDensity : ∀ i ≤ steps, D ≤ (run.path i).density) :
    (∀ j : B.births.entries, (tube.bases : Set (witnessIntegerLattice W)) ⊆ (B.births.born j).outer) ∧
    (∀ j : B.births.entries, tube ∈ (B.births.born j).family) ∧
    (∀ j : B.births.entries, D ≤ (B.births.born j).density) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [(B.scope j).1]
    exact hOuter _ (B.depth_le j)
  · intro j
    rw [(B.scope j).2.2.2.1]
    exact hTube _ (B.depth_le j)
  · intro j
    rw [(B.scope j).2.2.2.2]
    exact hDensity _ (B.depth_le j)

theorem forecast_caps (j : B.births.entries) :
    (B.births.born j).scaleCap = scaleCap (B.births.depth j) ∧
      (B.births.born j).shiftCap = shiftCap (B.births.depth j) :=
  ⟨(B.scope j).2.1, (B.scope j).2.2.1⟩

theorem joint_ratio_key_capacity {primes : Finset ℕ} {p : Fin r ≃ primes} {ref : Fin r}
    {A Q γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    (choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a)
    (capacity : SourceForcingPrefixCapacity) (hArity : 1 ≤ arity) (hArityCap : arity ≤ capacity.maxArity)
    (hSlots : ∀ i : Fin steps, slotCap i ≤ capacity.maxSlots)
    (hInitial : ∀ row, ((run.path 0).state.roster row).length ≤
      (G.initialSourceRoster (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) choices row).length) :
    let saved := B.births.keys B.births.ratioEntries run.trace.slots
      (fun row i j => run.trace.clock i j row) run.trace.amplifier
    let original := G.initialRatioKeys run.trace.slots run.trace.clock run.trace.amplifier steps bases labels choices
    saved.card + original.card ≤ capacity.ratioKeyCap r bands steps ∧
      (saved.card + original.card) * (U + 1) < sourceStagePreMuBand (capacity.ratioKeyCap r bands steps) U :=
  G.actual_joint_ratio_key_capacity run.trace B.births bases labels choices capacity hArity hArityCap
    (fun i => (run.certify i).slots_bound.trans (hSlots i)) hInitial

open scoped Classical in
theorem terminal_roster_exact
    (x : witnessIntegerLattice W) {μ : ℕ} {u : ℤ} (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1)
    (hzero : ∀ key ∈ B.births.keys B.births.ratioEntries run.trace.slots (fun row i j => run.trace.clock i j row)
        run.trace.amplifier ∪ B.births.keys B.births.sparseEntries run.trace.slots
        (fun row i j => run.trace.clock i j row) run.trace.amplifier,
      ∀ l : ℤ, -(U : ℤ) ≤ l → l ≤ -1 →
      (B.births.born key.1).ambient.count (x : W) (key.2.own l μ) (key.2.scale μ) = 0)
    (row : Fin r)
    (hNoContinued : ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart (witnessIntegerLattice W) k),
      (c, .continued k raw) ∉ (run.trace.level steps).roster row) :
    recursiveSourceRosterCount ((run.trace.level steps).roster row) x u μ =
      recursiveSourceRosterCount (sourceStageTerminalRoster ((run.trace.level steps).roster row)) x u μ := by
  refine B.births.terminal_roster_exact_of_birth_deletion run.trace.slots (fun row i j => run.trace.clock i j row)
    run.trace.amplifier x (μ := μ) hu hu' ?_ row hNoContinued (B.lineage row)
  intro key hk l hlo hhi
  apply hzero key ?_ l hlo hhi
  simpa only [Finset.mem_union] using hk

end DeferredRegistry

end Erdos269Proof.SourceStageAnnotatedRun

end
