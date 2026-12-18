import Conjectures.Erdos.P269.Part30
noncomputable section
/- Inlined local module SourceStageVectorSchedule. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! One genuine backward vector per live chart, square active basis and nominal width tuple. -/
namespace Erdos269Proof

open Filter
open scoped BigOperators

section VectorSchedule

variable {X F P J : Type*} [Fintype J] [DecidableEq J]
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {rows : J → Type*} [∀ j, Fintype (rows j)] [∀ j, DecidableEq (rows j)] {rank : J → ℕ}

abbrev SourceStageVectorSlot (D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j)) (top : ℕ) :=
  Σ j : J, (D j).Basis × (Fin (rank j) → Fin (top + 1))

noncomputable def sourceStageVectorSlots (D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j)) (top : ℕ) :
    Finset (SourceStageVectorSlot D top) := Finset.univ

theorem sourceStage_vector_slots_card (D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j))
    (top rowCap rankCap : ℕ) (hrows : ∀ j, Fintype.card (rows j) ≤ rowCap) (hrank : ∀ j, rank j ≤ rankCap) :
    (sourceStageVectorSlots D top).card ≤ Fintype.card J * (2 ^ rowCap * (top + 1) ^ rankCap) := by
  classical
  simp only [sourceStageVectorSlots, Finset.card_univ, SourceStageVectorSlot, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_coe, sourceStage_width_tuple_card]
  calc
    _ ≤ ∑ _j : J, 2 ^ rowCap * (top + 1) ^ rankCap := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul ((sourceActiveRowBases_card (D j).normals).trans
        (Nat.pow_le_pow_right (by decide) (hrows j)))
        (Nat.pow_le_pow_right (Nat.zero_lt_succ top) (hrank j))
    _ = _ := by simp

private def sourceStageVectorSlotAt {D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j)} {top : ℕ}
    (j : J) (I : (D j).Basis) (t : Fin (rank j) → ℕ) : SourceStageVectorSlot D top :=
  ⟨j, I, fun i => ⟨min (t i) top, Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

private theorem sourceStageVectorSlotAt_injective
    {D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j)} {top : ℕ}
    (j : J) (I : (D j).Basis) (cap : Fin (rank j) → Fin (top + 1)) :
    Set.InjOn (sourceStageVectorSlotAt j I : (Fin (rank j) → ℕ) → SourceStageVectorSlot D top)
      {t | ∀ i, t i ≤ (cap i).val} := by
  intro t ht u hu he
  have htu : (fun i => (⟨min (t i) top, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (top + 1))) =
      (fun i => ⟨min (u i) top, Nat.lt_succ_of_le (min_le_right _ _)⟩) := by
    simpa [sourceStageVectorSlotAt] using he
  funext i
  have hv := congrArg Fin.val (congrFun htu i)
  exact (min_eq_left ((ht i).trans (Nat.le_of_lt_succ (cap i).isLt))).symm.trans
    (hv.trans (min_eq_left ((hu i).trans (Nat.le_of_lt_succ (cap i).isLt))))

structure SourceStageVectorSchedule {r : ℕ} (owner : J → Fin r) (period : Fin r → ℝ)
    (D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j)) (Q : J → ℕ)
    (Y η L s : ℝ) (top : ℕ) (grid : ∀ j, (D j).PreclockGrid Y η L (Y ^ s) top) where
  clock : SourceStageVectorSlot D top → Fin r → ℤ
  localReindex : ∀ a : SourceStageVectorSlot D top, Fin (rank a.1) → ℤ
  negative : ∀ a i, clock a i < 0
  divisibility : ∀ a i, (Q a.1 : ℤ) ∣ clock a i
  phase_error : ∀ a i, |period i * clock a i - period (owner a.1) * clock a (owner a.1)| < Y ^ (-η)
  own_height : ∀ a, ((-clock a (owner a.1) : ℤ) : ℝ) ≤
    (Q a.1 : ℝ) ^ r * Y ^ ((5 * r + 1) * η)
  nonshort_zero : ∀ a, ¬ (grid a.1).short a.2.1 (fun j => (a.2.2 j).val) → localReindex a = 0
  contracts : ∀ a, (grid a.1).short a.2.1 (fun j => (a.2.2 j).val) →
    ∀ (m : ℤ), 0 ≤ m → (m : ℝ) ≤ Y ^ s → ∀ j,
      |(m : ℝ) * ((D a.1).polarRows a.2.1 (fun _ _ => ∅)).increment
        (clock a (owner a.1)) (localReindex a) j| <
        (grid a.1).width (a.2.2 j).val * Y ^ (-2 * η)

theorem sourceStage_vector_schedule_of_returns {r : ℕ} (owner : J → Fin r)
    (period : Fin r → ℝ) {Y η s L : ℝ} {top : ℕ} (h1 : 1 < Y)
    (hrank : ∀ j, rank j ≤ r) (hY : SourceStageGridReturns period Y η s)
    (D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j)) (Q : J → ℕ) (hQ : ∀ j, 0 < Q j)
    (grid : ∀ j, (D j).PreclockGrid Y η L (Y ^ s) top) :
    Nonempty (SourceStageVectorSchedule owner period D Q Y η L s top grid) := by
  classical
  have hchoose (j : J) (I : (D j).Basis) :=
    let R := (D j).polarRows I (fun _ _ => ∅)
    let U : SourceStageRows Unit (rank j) (rank j) := ⟨R.row, fun _ _ => 0, R.own, fun _ _ => ∅⟩
    hY (owner j) (rank j) (hrank j) U (Q j) (hQ j) ((D j).ownSource I)
      ((D j).ownSource_rows I (fun _ _ => ∅)) top (fun _ b => (grid j).width b.val)
      (fun _ b => sourceStageWidth_positive (zero_lt_one.trans h1) b.val)
  choose clock localStep hclock using hchoose
  let reindex (a : SourceStageVectorSlot D top) : Fin (rank a.1) → ℤ :=
    if (grid a.1).short a.2.1 (fun j => (a.2.2 j).val) then localStep a.1 a.2.1 a.2.2 else 0
  refine ⟨⟨fun a => clock a.1 a.2.1 a.2.2, reindex, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun a => (hclock a.1 a.2.1 a.2.2).1
  · exact fun a => (hclock a.1 a.2.1 a.2.2).2.1
  · exact fun a => (hclock a.1 a.2.1 a.2.2).2.2.1
  · exact fun a => (hclock a.1 a.2.1 a.2.2).2.2.2.1
  · intro a ha
    simp only [reindex, ite_eq_right ha]
  · intro a ha
    simpa only [reindex, ite_eq_left ha, SourceStageRows.increment] using
      (hclock a.1 a.2.1 a.2.2).2.2.2.2 ha

theorem eventually_sourceStage_vector_schedule {r : ℕ} (owner : J → Fin r)
    (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    {η s : ℝ} (hη : 0 < η) (hs : s < η / 20) (hrank : ∀ j, rank j ≤ r) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j)) (Q : J → ℕ), (∀ j, 0 < Q j) →
      ∀ (L : ℝ) (top : ℕ) (grid : ∀ j, (D j).PreclockGrid Y η L (Y ^ s) top),
        Nonempty (SourceStageVectorSchedule owner period D Q Y η L s top grid) := by
  filter_upwards [eventually_sourceStage_grid_returns period hperiod hη hs, eventually_gt_atTop (1 : ℝ)]
    with Y hY h1
  exact fun D Q hQ _ _ grid => sourceStage_vector_schedule_of_returns owner period h1 hrank hY D Q hQ grid

namespace SourceStageVectorSchedule

variable {r top : ℕ} {owner : J → Fin r} {period : Fin r → ℝ}
  {D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j)} {Q : J → ℕ}
  {Y η L s : ℝ} {grid : ∀ j, (D j).PreclockGrid Y η L (Y ^ s) top}
  (schedule : SourceStageVectorSchedule owner period D Q Y η L s top grid)

def reindex (j : J) (a : SourceStageVectorSlot D top) : Fin (rank j) → ℤ :=
  if h : a.1 = j then cast (congrArg (fun j => Fin (rank j) → ℤ) h) (schedule.localReindex a) else 0

theorem reindex_outerWord (j : J) (a : SourceStageVectorSlot D top) (h : a.1 ≠ j) :
    schedule.reindex j a = 0 := by simp [reindex, h]

theorem reindex_own (a : SourceStageVectorSlot D top) : schedule.reindex a.1 a = schedule.localReindex a := by
  simp [reindex]

theorem height_at_row (hperiod : ∀ i, 0 < period i) (a : SourceStageVectorSlot D top) (i : Fin r) :
    |(schedule.clock a i : ℝ)| ≤
      (period (owner a.1) * ((Q a.1 : ℝ) ^ r * Y ^ ((5 * r + 1) * η)) + Y ^ (-η)) / period i := by
  apply clock_height_from_reference period hperiod (schedule.clock a) (owner a.1)
    ?_ (fun _ => Y ^ (-η)) (fun j => (schedule.phase_error a j).le) i
  have hn : (schedule.clock a (owner a.1) : ℝ) < 0 := by exact_mod_cast schedule.negative a (owner a.1)
  rw [abs_of_neg hn, ← Int.cast_neg]
  exact schedule.own_height a

theorem backward_bounds (hperiod : ∀ i, 0 < period i) (stepCap : ℤ)
    (hbudget : ∀ j : J, ∀ i : Fin r,
      (period (owner j) * ((Q j : ℝ) ^ r * Y ^ ((5 * r + 1) * η)) + Y ^ (-η)) / period i ≤
        (stepCap : ℝ)) :
    ∀ a ∈ sourceStageVectorSlots D top, ∀ i, -stepCap ≤ schedule.clock a i ∧ schedule.clock a i < 0 := by
  intro a ha i
  refine ⟨?_, schedule.negative a i⟩
  have hb := (schedule.height_at_row hperiod a i).trans (hbudget a.1 i)
  have hcast : -(stepCap : ℝ) ≤ (schedule.clock a i : ℝ) := (abs_le.mp hb).1
  exact_mod_cast hcast


/-- Use only this chart's own slots for width descent. All other vectors remain outerWord. -/
noncomputable def clockSlots (j : J) (allowed : ℤ → Prop)
    (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ Y ^ s)
    (hfloor : ∀ I t, (∀ i, t i ≤ (grid j).initial I i) → (grid j).short I t →
      ∀ i, Y ^ (-L) ≤ (grid j).width (t i) * Y ^ η) :
    (grid j).ClockSlots allowed (sourceStageVectorSlots D top)
      (fun a => schedule.clock a (owner j)) (schedule.reindex j) (Q j) where
  slot := sourceStageVectorSlotAt (D := D) (top := top) j
  injectiveOn I := sourceStageVectorSlotAt_injective (D := D) (top := top) j I ((grid j).tuple I)
  available _ _ _ _ := Finset.mem_univ _
  modulus I t _ _ := schedule.divisibility
    (sourceStageVectorSlotAt (D := D) (top := top) j I t) (owner j)
  floor := hfloor
  contracts I t ht hs m hma i := by
    let a : SourceStageVectorSlot D top := sourceStageVectorSlotAt j I t
    have hvals : (fun l => (a.2.2 l).val) = t := by
      funext l
      exact min_eq_left ((ht l).trans (Nat.le_of_lt_succ ((grid j).tuple I l).isLt))
    have hshort : (grid j).short I (fun l => (a.2.2 l).val) := hvals.symm ▸ hs
    have h := schedule.contracts a hshort m (hm m hma).1 (hm m hma).2 i
    change |(m : ℝ) * ((D a.1).polarRows a.2.1 (fun _ _ => ∅)).increment
      (schedule.clock a (owner a.1)) (schedule.reindex a.1 a) i| ≤ (grid j).width (t i) * Y ^ (-2 * η)
    rw [schedule.reindex_own a]
    have hi := congrFun hvals i
    exact h.le.trans_eq (congrArg (fun b : ℕ => (grid j).width b * Y ^ (-2 * η)) hi)

end SourceStageVectorSchedule
end VectorSchedule

end Erdos269Proof

end

/- Inlined local module ForcingClockStageSchedule. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The stage schedule's actual vectors, reindexed by the primes of the common word. -/
namespace Erdos269Proof.SourceStageVectorSchedule

variable {X F E J : Type*} [Fintype J] [DecidableEq J]
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {rows : J → Type*} [∀ j, Fintype (rows j)] [∀ j, DecidableEq (rows j)] {rank : J → ℕ}
  {r top : ℕ} {P : Finset ℕ} (labels : Fin r ≃ P) {owner : J → Fin r}
  {D : ∀ j, SourceFrozenPolarData X F E (rows j) (rank j)} {Q : J → ℕ}
  {Y η L s : ℝ} {grid : ∀ j, (D j).PreclockGrid Y η L (Y ^ s) top}
  (schedule : SourceStageVectorSchedule owner (fun i => Real.log (labels i : ℕ)) D Q Y η L s top grid)

def forcingClock (a : SourceStageVectorSlot D top) (p : P) : ℤ :=
  schedule.clock a (labels.symm p)

theorem forcingClock_bounds (ref : Fin r) (hperiod : ∀ i, 0 < Real.log (labels i : ℕ))
    (stepCap : ℤ)
    (hbudget : ∀ (j : J) (i : Fin r),
      (Real.log (labels (owner j) : ℕ) * ((Q j : ℝ) ^ r * Y ^ ((5 * r + 1) * η)) + Y ^ (-η)) /
        Real.log (labels i : ℕ) ≤ (stepCap : ℝ))
    (a : SourceStageVectorSlot D top) (ha : a ∈ sourceStageVectorSlots D top) (p : P) :
    schedule.forcingClock labels a p < 0 ∧
      |(schedule.forcingClock labels a p : ℝ)| ≤ (stepCap : ℝ) ∧
      |forcingClockRelativePhase (labels ref) (schedule.forcingClock labels a) p| ≤ 2 * Y ^ (-η) := by
  have h := schedule.backward_bounds hperiod stepCap hbudget a ha (labels.symm p)
  have hn : schedule.forcingClock labels a p < 0 := h.2
  refine ⟨hn, ?_, ?_⟩
  · rw [abs_of_neg (by exact_mod_cast hn), ← Int.cast_neg]
    exact_mod_cast (neg_le.mp h.1)
  · apply forcingClockRelativePhase_of_owner (labels (owner a.1)) (labels ref)
    intro j
    rw [forcingClockRelativePhase_apply]
    simp only [forcingClock, Equiv.symm_apply_apply]
    simpa only [Equiv.apply_symm_apply, mul_comm] using (schedule.phase_error a (labels.symm j)).le

end Erdos269Proof.SourceStageVectorSchedule

end

/- Inlined local module ForcingNumberedClockPhase. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Slot numbering preserves the common-reference phase of every actual long clock. -/
namespace Erdos269Proof

namespace SourceStageAdaptiveLink

theorem forcing_clock_phase_of_numbering
    {r : ℕ} {P : Finset ℕ} (labels : Fin r ≃ P) (ref : Fin r)
    {X ι jType : Type*} {old : SourceStageAdaptiveState (Fin r) X}
    {M U arity : ℕ} {A H A' H' ampCap stepCap : ℤ}
    (link : SourceStageAdaptiveLink (ι := jType) old M U arity A H A' H' ampCap stepCap)
    (slots : Finset ι) (clock : ι → Fin r → ℤ) (owner : ι → Fin r)
    (encode : ι ↪ jType) (hslots : link.slots = slots.map encode)
    (hclock : ∀ z, link.clock (encode z) = clock z)
    {spread : ℝ} (hspread : ∀ z ∈ slots, ∀ j : Fin r,
      |Real.log (labels j : ℕ) * (clock z j : ℝ) -
        Real.log (labels (owner z) : ℕ) * (clock z (owner z) : ℝ)| ≤ spread) :
    ∀ z ∈ link.slots, ∀ p : P,
      |forcingClockRelativePhase (labels ref) (fun j => link.clock z (labels.symm j)) p| ≤
        2 * spread := by
  intro z hz p
  rw [hslots] at hz
  obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hz
  subst z
  simp only [hclock]
  apply forcingClockRelativePhase_of_owner (labels (owner a)) (labels ref)
  intro p
  rw [forcingClockRelativePhase_apply]
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, mul_comm] using
    hspread a ha (labels.symm p)

end SourceStageAdaptiveLink

namespace SourceStageRealizedTrace

theorem forcing_clock_phase_of_links
    {r : ℕ} {P : Finset ℕ} (labels : Fin r ≃ P) (ref : Fin r)
    {X ι : Type*} {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) X ι steps M U arity scaleCap shiftCap ampCap stepCap)
    (spread : ℕ → ℝ)
    (hphase : ∀ i : Fin steps, ∀ z ∈ (run.link i).slots, ∀ p : P,
      |forcingClockRelativePhase (labels ref) (fun j => (run.link i).clock z (labels.symm j)) p| ≤
        spread i) :
    ∀ k < steps, ∀ z ∈ run.slots k, ∀ p : P,
      |forcingClockRelativePhase (labels ref) (run.forcingPrimeClock labels k z) p| ≤ spread k := by
  intro k hk z hz p
  change |forcingClockRelativePhase (labels ref) (fun j => run.clock k z (labels.symm j)) p| ≤ spread k
  rw [show run.clock k = (run.link ⟨k, hk⟩).clock from run.clock_on ⟨k, hk⟩]
  exact hphase ⟨k, hk⟩ z (by simpa only [run.slots_on ⟨k, hk⟩] using hz) p

end SourceStageRealizedTrace

end Erdos269Proof

end

/- Inlined local module ForcingInitialLiteralLabels. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]







/-! One pre-multiplier label envelope includes the training and observed root labels. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

def forcingInitialClassificationLabels (M U : ℕ) (A H : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(U : ℤ) - 2 * M * H) (U : ℤ) ×ˢ Finset.Icc 1 (2 * M * A)

theorem mem_forcingInitialClassificationLabels (M U : ℕ) (A H h m : ℤ) :
    (h,m) ∈ forcingInitialClassificationLabels M U A H ↔
      -(U : ℤ) - 2 * M * H ≤ h ∧ h ≤ U ∧ 0 < m ∧ m ≤ 2 * M * A := by
  simp only [forcingInitialClassificationLabels, Finset.mem_product, Finset.mem_Icc, and_assoc]
  omega

theorem forcing_initial_classification_of_forecast {X : Type*} {outer : Set X}
    {M U : ℕ} {A H : ℤ} (hM : 0 < M) {x : X} {h m : ℤ}
    (hm : sourceStageForecastDomain outer M U A H x h m) :
    (h,m) ∈ forcingInitialClassificationLabels M U A H := by
  obtain ⟨hl,hu,hm,hm'⟩ := sourceStageForecastDomain_bounds hM hm
  exact (mem_forcingInitialClassificationLabels M U A H h m).mpr ⟨hl, by omega, hm,hm'⟩

private theorem packetTerm_append_offsets (x y : List ℤ) (t : ℤ × ℤ)
    (ht : t ∈ forcingPacketTerms (x ++ y)) :
    ∃ a ∈ forcingPacketTerms x, ∃ b ∈ forcingPacketTerms y, t.2 = a.2 + b.2 := by
  induction x generalizing t with
  | nil => exact ⟨(1,0), by simp [forcingPacketTerms], t, ht, by simp⟩
  | cons e x ih =>
    simp only [List.cons_append, forcingPacketTerms, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨c,hc,rfl⟩ | ⟨c,hc,rfl⟩
    · obtain ⟨a,ha,b,hb,he⟩ := ih c hc
      refine ⟨(a.1,e+a.2), ?_, b,hb, by simp only [he,add_assoc]⟩
      exact List.mem_append_left _ (List.mem_map_of_mem ha)
    · obtain ⟨a,ha,b,hb,he⟩ := ih c hc
      exact ⟨(-a.1,a.2), List.mem_append_right _ (List.mem_map_of_mem ha), b,hb,he⟩

namespace SourceStageRealizedTrace

variable {X R ι : Type*} {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace R X ι steps M U arity scaleCap shiftCap ampCap stepCap)


theorem long_term_forecast (row : R) {n : ℕ} (hn : n ≤ steps)
    (x : X) (h m : ℤ)
    (hBase : sourceStageForecastDomain (run.level n).outer M U (scaleCap n) (shiftCap n) x h m)
    (t : ℤ × ℤ) (ht : t ∈ forcingPacketTerms
      (sourceStageScaledClocks run.slots (fun j a => run.clock j a row) run.amplifier n m)) :
    sourceStageForecastDomain (run.level 0).outer M U (scaleCap 0) (shiftCap 0) x
      (h+t.2) (sourceStageInitialScale run.amplifier n m) := by
  induction n generalizing h m t with
  | zero =>
    have he : t = (1,0) := by simpa [sourceStageScaledClocks, forcingPacketTerms] using ht
    subst t
    simpa only [add_zero, sourceStageInitialScale] using hBase
  | succ n ih =>
    let j : Fin steps := ⟨n,hn⟩
    let e := run.link j
    have hnext : run.level (n+1) = e.next := run.advance j
    have hAmp : run.amplifier n = e.amplifier := run.amplifier_on j
    have hSlots : run.slots n = e.slots := run.slots_on j
    have hClock : run.clock n = e.clock := run.clock_on j
    rw [sourceStageScaledClocks, hSlots, hClock, hAmp] at ht
    obtain ⟨a,ha,b,hb,hab⟩ := packetTerm_append_offsets _ _ t ht
    let f : ι → ℤ := fun z => m • e.clock z row
    have ha' : a ∈ (forcingClockCopies f e.slots.toList).map (fun t => (t.sign,t.shift)) := by
      rw [forcingClockCopies_forget]
      exact ha
    obtain ⟨u,hu,heq⟩ := List.mem_map.mp ha'
    obtain ⟨hsub,_,hsum⟩ := forcingClockCopies_spec f (Finset.nodup_toList _) hu
    rw [Finset.toList_toFinset] at hsub
    have hshift : a.2 = m * sourceStageOffset (fun z => e.clock z row) u.selected := by
      rw [← heq, hsum]
      simp only [f, zsmul_eq_mul, Int.cast_id, sourceStageOffset, Finset.mul_sum]
    have hNew : sourceStageForecastDomain e.outer M U (scaleCap (n+1)) (shiftCap (n+1)) x h m := by
      simpa only [hnext, SourceStageAdaptiveLink.next] using hBase
    have hPre := e.forecast_prepend row u.selected hsub x h m hNew
    rw [← hshift] at hPre
    have h := ih (by omega) (h+a.2) (e.amplifier*m) hPre b hb
    simpa only [sourceStageInitialScale, hAmp, hab, add_assoc] using h

theorem classificationLabels_of_long_term (row : R) (x : X) (hx : x ∈ (run.level steps).outer)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2*M)) (hM : 0 < M) (hU : 1 ≤ U)
    (hscale : 1 ≤ scaleCap steps) (hcap : 0 ≤ shiftCap steps)
    (t : ℤ × ℤ) (ht : t ∈ forcingPacketTerms
      (sourceStageScaledClocks run.slots (fun j a => run.clock j a row) run.amplifier steps μ))
    (u : ℤ) (hu : -(U : ℤ) ≤ u ∧ u ≤ (U : ℤ)) :
    (u+t.2,sourceStageInitialScale run.amplifier steps μ) ∈
      forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0) := by
  let L : SourceStageLongLabel := ⟨1,0⟩
  have hL : L.bounded (scaleCap steps) (shiftCap steps) := by
    simp [L, SourceStageLongLabel.bounded, hscale, hcap]
  obtain ⟨hμ₀, hμ₁⟩ := Finset.mem_Ico.mp hμ
  have start (v : ℤ) (hv : -(U : ℤ) ≤ v) (hv' : v ≤ -1) :
      sourceStageForecastDomain (run.level steps).outer M U (scaleCap steps) (shiftCap steps) x v μ :=
    ⟨hx,L,v,μ,hL,hv,hv',hμ₀,hμ₁,by simp [L,SourceStageLongLabel.own],
      by simp [L,SourceStageLongLabel.scale]⟩
  have hU' : (1 : ℤ) ≤ U := by exact_mod_cast hU
  have hLo := sourceStageForecastDomain_bounds hM
    (run.long_term_forecast row le_rfl x (-(U : ℤ)) μ (start _ le_rfl (by omega)) t ht)
  have hHi := sourceStageForecastDomain_bounds hM
    (run.long_term_forecast row le_rfl x (-1) μ (start _ (by omega) le_rfl) t ht)
  apply (mem_forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0) _ _).mpr
  exact ⟨by linarith only [hLo.1,hu.1], by linarith only [hHi.2.1,hu.2],hLo.2.2⟩

end SourceStageRealizedTrace

namespace MainPrimeOrientedRoster


variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

def literalInitialOwn (k : LiteralArcKey (p := p) (A := A) (Y := Y)
    (γ := γ) (ε := ε) (bands := bands)) : ℤ :=
  k.1.2 + k.2.1.2 - (k.2.2.1 : ℤ)

theorem literalInitialOwn_at (k : LiteralArcKey (p := p) (A := A) (Y := Y)
    (γ := γ) (ε := ε) (bands := bands)) (μ : ℤ) :
    literalInitialOwn (literalKeyAt μ k) = (k.1.2 - (k.2.2.1 : ℤ)) + μ * k.2.1.2 := by
  dsimp only [literalInitialOwn, literalKeyAt]
  ring


theorem literalClassificationLabel {X ι : Type*} {steps M U arity : ℕ}
    {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) X ι steps M U arity scaleCap shiftCap ampCap stepCap)
    {q : P} {Buf δ D sep κ : ℝ} (setup : ForcingClockPreband P q Y Buf δ D sep κ)
    (hU : setup.U ≤ U) (hM : 0 < M)
    (hscale : 1 ≤ scaleCap steps) (hshift : 0 ≤ shiftCap steps)
    (left middle right : ℝ) (x : X) (hx : x ∈ (run.level steps).outer)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2*M))
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    let H := ⌈(Buf * Real.log Y + 2) / δ⌉₊
    let events := forcingCommonLiteralEvents P H left middle right
    let long := sourceStageScaledClocks run.slots (run.forcingPrimeClock p) run.amplifier steps μ
    key ∈ G.literalAllKeys events long setup.short →
    (literalInitialOwn key, sourceStageInitialScale run.amplifier steps μ) ∈
      forcingInitialClassificationLabels M U (scaleCap 0) (shiftCap 0) := by
  intro H events long hk
  obtain ⟨ha,ht,hj,_⟩ := (G.mem_literalAllKeys events long setup.short key).mp hk
  have he := mem_clockOffsetRoster.mp (forcingCommonLiteralEvents_subset P H left middle right ha)
  have he' : -(H : ℤ) ≤ key.1.2 ∧ key.1.2 ≤ (H : ℤ) := by exact_mod_cast abs_le.mp he
  have hcur := (setup.height key.1.1).trans hU
  have hshift' : -(U : ℤ) ≤ key.1.2 - (key.2.2.1 : ℤ) ∧
      key.1.2 - (key.2.2.1 : ℤ) ≤ (U : ℤ) := by omega
  have hU' : 1 ≤ U := setup.H_pos.trans_le ((Nat.le_add_right _ _).trans hcur)
  have hlong :
      long.map (forcingOwnClock key.1.1) =
        sourceStageScaledClocks run.slots (fun j a => run.clock j a (p.symm key.1.1))
          run.amplifier steps μ := by
    dsimp only [long]
    simpa only [SourceStageRealizedTrace.forcingPrimeClock, forcingOwnClock,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
      sourceStageScaledClocks_map run.slots (run.forcingPrimeClock p) run.amplifier
        (forcingOwnClock key.1.1) steps μ
  rw [hlong] at ht
  have heq : literalInitialOwn key = key.1.2 - (key.2.2.1 : ℤ) + key.2.1.2 := by
    dsimp only [literalInitialOwn]
    ring
  rw [heq]
  exact run.classificationLabels_of_long_term _ x hx hμ hM hU' hscale hshift key.2.1 ht _ hshift'

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module SourceRootCommonLabel. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A root family tests each actual label separately on every prospective final tube. -/
namespace Erdos269Proof

open MeasureTheory
open scoped Classical

theorem sourceRoot_outer_base_clip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (outer : Set E) (hOuter : Bornology.IsBounded outer) :
    ∃ bases : Finset Γ, ∀ x : Γ, x ∈ bases ↔ (x : E) ∈ outer := by
  let : DiscreteTopology Γ.toAddSubgroup := inferInstanceAs (DiscreteTopology Γ)
  have hFinite : (outer ∩ (Γ.toAddSubgroup : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hOuter inferInstance
  have hf : ((fun x : Γ => (x : E)) ⁻¹' (outer ∩ (Γ.toAddSubgroup : Set E))).Finite :=
    hFinite.preimage Subtype.coe_injective.injOn
  refine ⟨hf.toFinset, fun x => ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, x.property⟩⟩

theorem sourceRoot_simultaneous_label_cases {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (direction : E) (ht : t direction = 1)
    (allowed : Set (SourceStageProspectiveTube Γ t direction ht))
    (own : Γ →ₗ[ℤ] ℤ) (period : ι → ℝ) (box : ι → MainFilterAxis)
    (ownPeriod θ : ℝ) (d : ι → ℤ) (e : ℤ) (labels : Finset (ℤ × ℤ))
    (isActual : SourceStageProspectiveTube Γ t direction ht → (ℤ × ℤ) → Prop)
    {A : ℝ} :
    let occupied := fun tube (a : ℤ × ℤ) =>
      sourceRootFixedLabelOccupied tube.bases own period box ownPeriod θ d e a.1 a.2
    (∃ tube ∈ allowed, ∃ label ∈ labels, isActual tube label ∧
      tube.nominalPopulation / A ≤ (occupied tube label).card) ∨
    (∀ tube ∈ allowed,
      (((labels.filter (isActual tube)).biUnion (occupied tube)).card : ℝ) ≤
        (labels.filter (isActual tube)).card * (tube.nominalPopulation / A)) := by
  classical
  dsimp only
  let occupied := fun (tube : SourceStageProspectiveTube Γ t direction ht) (a : ℤ × ℤ) =>
    sourceRootFixedLabelOccupied tube.bases own period box ownPeriod θ d e a.1 a.2
  by_cases hdense : ∃ tube ∈ allowed, ∃ label ∈ labels, isActual tube label ∧
      tube.nominalPopulation / A ≤ (occupied tube label).card
  · exact Or.inl hdense
  · refine Or.inr (fun tube hTube => sourceRoot_sparse_union_bound _ _ _ ?_)
    intro label hLabel
    obtain ⟨hIn, hActual⟩ := Finset.mem_filter.mp hLabel
    exact (lt_of_not_ge (fun h => hdense ⟨tube, hTube, label, hIn, hActual, h⟩)).le

theorem sourceRoot_outside_sparse_crossings {ι X : Type*} [Fintype ι] [AddCommGroup X]
    (bases : Finset X) (own : X →ₗ[ℤ] ℤ) (period : ι → ℝ) (box : ι → MainFilterAxis)
    (ownPeriod θ : ℝ) (d : ι → ℤ) (e : ℤ) (actualLabels : Finset (ℤ × ℤ))
    {x : X} (hx : x ∈ bases)
    (hout : x ∉ actualLabels.biUnion (fun a =>
      sourceRootFixedLabelOccupied bases own period box ownPeriod θ d e a.1 a.2)) :
    ∀ a ∈ actualLabels, mainCrossingSet period box ownPeriod θ d e a.2 (own x + a.1) = ∅ := by
  classical
  intro label hlabel
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hNonempty
  exact hout (Finset.mem_biUnion.mpr ⟨label, hlabel, mem_sourceRootFixedLabelOccupied.mpr ⟨hx, hNonempty⟩⟩)

end Erdos269Proof

end

/- Inlined local module MainFilterRowScaleBudget. -/
section


/-! A finite fitted band ladder with a strict margin for the main clock partition. -/
namespace Erdos269Proof

open Filter

theorem main_funded_row_exponents (r : ℕ) {d a η upper : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hη : 0 < η) (hηa : η < d * a)
    (hda : d * a < 1) (hupper : 0 < upper) :
    let ν := d * a - η
    let a₀ := a - η / (4 * d)
    ∃ bands : ℕ, ∃ ε : ℝ,
      0 < ε ∧ ε < upper ∧ ε < a₀ ∧ ε < 2 * a ∧
      0 < ν ∧ ν < 1 ∧ 0 < 1 - d * a₀ ∧
      mainRowBandExponent ε ε bands = 1 - ε ∧
      ε + (r : ℝ) * (ε + ε) + (r : ℝ) * ε < d * a₀ - ν := by
  dsimp only
  let a₀ := a - η / (4 * d)
  let ν := d * a - η
  have heq : η / (4 * d) * d = η / 4 := by field_simp
  have ha₀ : 0 < a₀ := by
    dsimp [a₀]
    apply sub_pos.mpr
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  let u := min upper (min a₀ (min (2 * a) (η / (100 * ((r : ℝ) + 1)))))
  have hu : 0 < u := by
    dsimp [u]
    exact lt_min hupper (lt_min ha₀ (lt_min (by positivity) (by positivity)))
  obtain ⟨bands,hbands⟩ := exists_nat_gt (1 / u)
  let ε := 1 / ((bands : ℝ) + 2)
  have hden : 0 < (bands : ℝ) + 2 := by positivity
  have hε : 0 < ε := one_div_pos.mpr hden
  have hbelow : ε < u := by
    dsimp [ε]
    apply (div_lt_iff₀ hden).mpr
    have h := (div_lt_iff₀ hu).mp hbands
    nlinarith
  have hupper' : ε < upper := hbelow.trans_le (min_le_left _ _)
  have ha₀' : ε < a₀ := hbelow.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ha' : ε < 2 * a :=
    hbelow.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbudget : ε < η / (100 * ((r : ℝ) + 1)) :=
    hbelow.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hν : 0 < ν ∧ ν < 1 := ⟨by dsimp [ν]; linarith, by dsimp [ν]; linarith⟩
  have hgap : d * a₀ - ν = 3 * η / 4 := by
    dsimp [a₀,ν]
    nlinarith
  have hrem : 0 < 1 - d * a₀ := by
    dsimp [a₀]
    nlinarith
  refine ⟨bands,ε,hε,hupper',ha₀',ha',hν.1,hν.2,hrem,?_,?_⟩
  · simp only [mainRowBandExponent, ε]
    field_simp
    ring
  · rw [show d * (a - η / (4 * d)) - (d * a - η) = 3 * η / 4 from hgap]
    have h := (lt_div_iff₀ (show 0 < 100 * ((r : ℝ) + 1) by positivity)).mp hbudget
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) r)]

theorem main_funded_row_cap_constants {ι : Type*} [Fintype ι] (period : ι → ℝ)
    (hπ : ∀ j, 0 < period j) :
    ∃ Q A : ℝ, 1 ≤ Q ∧ 16 * ((Fintype.card ι : ℝ) + 1) * Q ^ 2 ≤ A ∧
      ∀ j, (period j)⁻¹ ≤ Q ∧ period j ≤ Q := by
  let Q := 1 + ∑ k, (period k + (period k)⁻¹)
  let A := 16 * ((Fintype.card ι : ℝ) + 1) * Q ^ 2
  have hpos (k : ι) : 0 ≤ period k + (period k)⁻¹ :=
    (add_nonneg) (hπ k).le (inv_nonneg.mpr (hπ k).le)
  refine ⟨Q,A,?_,le_rfl,?_⟩
  · dsimp [Q]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset ι)) (fun k _ => hpos k)]
  · intro j
    have h := Finset.single_le_sum (fun k _ => hpos k) (Finset.mem_univ j)
    dsimp [Q]
    constructor <;> linarith [(hπ j).le, inv_nonneg.mpr (hπ j).le]

theorem main_eventual_funded_terminal_scales {ε a a₀ c : ℝ}
    (hεa : ε < 2 * a)
    (ha : 2 * a < 1 + ε) (ha₀ : ε < a₀) (hc : ε < c) :
    ∀ᶠ Y : ℝ in atTop,
      let high := Y ^ (-ε)
      let ρ := high / 2
      let T := Y ^ (1 - 2 * a)
      let P := Y ^ (-c)
      Y ^ (-a₀) ≤ ρ / 2 ∧ 3 * ρ / 2 ≤ high ∧ high ≤ Y ^ (1 - ε) ∧
        5 * T ≤ Y ^ (1 - ε) ∧ 3 * ρ < T ∧ P ≤ ρ / 4 := by
  have hlo := main_eventual_power_margin (C := 1) (D := 1 / 4) (a := -a₀) (b := -ε)
    (by norm_num) (by linarith)
  have ht := main_eventual_power_margin (C := 5) (D := 1)
    (a := 1 - 2 * a) (b := 1 - ε) zero_lt_one (by linarith)
  have hρ := main_eventual_power_margin (C := 3 / 2) (D := 1)
    (a := -ε) (b := 1 - 2 * a) zero_lt_one (by linarith)
  have hp := main_eventual_power_margin (C := 1) (D := 1 / 8) (a := -c) (b := -ε)
    (by norm_num) (by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlo, ht, hρ, hp] with Y hY h₁ h₂ h₃ h₄
  dsimp only
  refine ⟨?_,?_,Real.rpow_le_rpow_of_exponent_le hY (by linarith),?_,?_,?_⟩
  · linarith
  · linarith [Real.rpow_nonneg (zero_le_one.trans hY) (-ε)]
  · linarith
  · linarith
  · linarith

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingMainScales. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Rankwise band scales and their compatibility with the reserved spectral heights. -/
namespace Erdos269Proof

/-- Fit the band grid while retaining separate time and physical phase exponents. -/
theorem exists_forcing_main_band_scales {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r)
    {a κ upper : ℝ} (ha : 0 < a) (hκ : 0 ≤ κ) (hu : 0 < upper)
    (hsmall : 100 * (10 * (r : ℝ) + 3) * a < 1) :
    let η := a / (100 * (κ + 1))
    let c₀ := η / (100 * (r : ℝ))
    let a₀ := a - η / (4 * (d : ℝ))
    let ν := (d : ℝ) * a - η
    let b := ((d : ℝ) + 1) * a
    0 < c₀ ∧ c₀ < a₀ ∧ c₀ < b ∧ a₀ ≤ a ∧ (κ + 1) * η < a / 8 ∧ 2 * a < 1 ∧
      ∃ bands : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < upper ∧ ε < c₀ ∧
        ε < a / (16 * ((r : ℝ) + 1)) ∧ ε < a₀ ∧ ε < 2 * a ∧
        0 < ν ∧ ν < 1 ∧ 0 < 1 - (d : ℝ) * a₀ ∧
        mainRowBandExponent ε ε bands = 1 - ε ∧
        ε + (r : ℝ) * (ε + ε) + (r : ℝ) * ε < (d : ℝ) * a₀ - ν := by
  intro η c₀ a₀ ν b
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdrR : (d : ℝ) ≤ r := by exact_mod_cast hdr
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : η ≤ a / 100 := by
    exact div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith : 100 ≤ 100 * (κ + 1))
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₀small : c₀ ≤ η / 100 :=
    div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith : 100 ≤ 100 * (r : ℝ))
  have hbound : η / (4 * (d : ℝ)) ≤ η / 4 :=
    div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith : 4 ≤ 4 * (d : ℝ))
  have hηd : η < (d : ℝ) * a := by
    have h := mul_le_mul_of_nonneg_right hdR ha.le
    linarith
  have hda : (d : ℝ) * a < 1 :=
    (mul_le_mul_of_nonneg_right (show (d : ℝ) ≤ 100 * (10 * (r : ℝ) + 3) by linarith) ha.le).trans_lt hsmall
  have ha₂ : 2 * a < 1 :=
    (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 100 * (10 * (r : ℝ) + 3) by linarith) ha.le).trans_lt hsmall
  have hηeq : (κ + 1) * η = a / 100 := by
    dsimp [η]
    field_simp [show κ + 1 ≠ 0 by linarith] <;> ring
  let room := min upper (min c₀ (a / (16 * ((r : ℝ) + 1))))
  have hroom : 0 < room := lt_min hu (lt_min hc₀ (by positivity))
  obtain ⟨bands, ε, hε, hεRoom, hεa₀, hε₂, hν, hν₁, hrem, htop, hmargin⟩ :=
    main_funded_row_exponents r (d := (d : ℝ)) (by linarith) ha hη hηd hda hroom
  have hb : a ≤ b := by
    dsimp [b]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (d : ℝ) + 1 by linarith) ha.le
  refine ⟨hc₀, by dsimp [a₀]; linarith, by linarith, ?_, by linarith, ha₂,
    bands, ε, hε, hεRoom.trans_le (min_le_left _ _),
    hεRoom.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    hεRoom.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
    hεa₀, hε₂, hν, hν₁, hrem, htop, hmargin⟩
  exact sub_le_self _ (div_nonneg hη.le (by positivity))

namespace PrimeForcingBudget

variable {r n : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
  (budget : PrimeForcingBudget r n C Cp L aCap pCap H τ ℓ)

/-- The two wide and tight physical scales fit the speed error and the lower mode height. -/
theorem main_mode_width_margins {h a₀ b c₀ : ℝ} (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hτ : 0 < τ) (hmode : h < τ * budget.p) (hp : budget.p ≤ c₀)
    (ha₀ : a₀ ≤ C * budget.a) (hb : b ≤ C * budget.a) :
    let g := h * (n : ℝ) + budget.μ
    h < τ * c₀ ∧ g + τ * a₀ < ℓ ∧ g + τ * b < ℓ ∧
      g + τ * (C + 2) * budget.a + budget.μ < H := by
  intro g
  obtain ⟨_, hheight, _, _, hwidth, _⟩ := budget.margins h hh hcap
  have h₁ := mul_le_mul_of_nonneg_left ha₀ hτ.le
  have h₂ := mul_le_mul_of_nonneg_left hb hτ.le
  exact ⟨hmode.trans_le (mul_le_mul_of_nonneg_left hp hτ.le),
    by nlinarith only [h₁, hwidth], by nlinarith only [h₂, hwidth], hheight⟩

end PrimeForcingBudget

end Erdos269Proof

end

/- Inlined local module SpectralPrimeAdaptiveForecast. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Forecast the profile cost and the density limit before reserving the lower height. -/

namespace Erdos269Proof

open Filter

structure PrimeForcingForecast (r heightDegree : ℕ) (C L aCap H τ ℓ : ℝ)
    (ready : ℝ → ℝ → ℝ → Prop) where
  profileCost : ℝ
  densityLimit : ℝ
  profileCost_nonneg : 0 ≤ profileCost
  densityLimit_pos : 0 < densityLimit
  budget : PrimeForcingBudget r heightDegree C profileCost L aCap (fun _ => densityLimit) H τ ℓ
  ready_at_a : ready budget.a profileCost densityLimit

theorem exists_prime_forcing_forecast (r n : ℕ) {C L aCap H τ ℓ : ℝ}
    {ready : ℝ → ℝ → ℝ → Prop}
    (hready : ∀ a > 0, ∃ Cp pLimit : ℝ, 0 ≤ Cp ∧ 0 < pLimit ∧ ready a Cp pLimit)
    (hC : 10 < C) (hL : 0 ≤ L) (haCap : 0 < aCap)
    (hH : 0 < H) (hℓ : 0 < ℓ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    Nonempty (PrimeForcingForecast r n C L aCap H τ ℓ ready) := by
  obtain ⟨a, ha, haCap', hdim, haH, haℓ⟩ :=
    choose_forcing_mesh_exponent r hH hℓ hC haCap
  obtain ⟨Cp, pLimit, hCp, hpLimit, hdata⟩ := hready a ha
  obtain ⟨p, β, ξ, k, hp, hpCap', _, hβ, hξ, hk, hβξ, happ, henergy, hcell⟩ :=
    choose_forcing_population_exponents (d := r) (r := r) le_rfl ha hdim hCp hpLimit
      (θ := a / 16) (ω := a / 16) (by linarith)
  obtain ⟨xCap, μCap, hxCap, hμCap, hmargins⟩ :=
    reserve_forcing_lower_spectral_height ha hH hℓ hτ hτ₁ hC hβ hL haH haℓ
  let hCap := xCap / ((n : ℝ) + 1)
  have hnp : 0 < (n : ℝ) + 1 := by positivity
  have hhCap : 0 < hCap := div_pos hxCap hnp
  refine ⟨⟨Cp, pLimit, hCp, hpLimit,
    ⟨a, ha, haCap', hdim, p, hp, hpCap', β, hβ, ξ, hξ, k, hk, hβξ, by linarith,
      henergy, hcell, μCap, hμCap, hCap, hhCap, ?_⟩, hdata⟩⟩
  intro h hh hle
  have hmul : h * ((n : ℝ) + 1) ≤ xCap := (le_div_iff₀ hnp).mp hle
  have hx : h * (n : ℝ) ≤ xCap := by linarith only [hmul, hh]
  exact hmargins (h * n) μCap (by positivity) hx hμCap le_rfl

theorem prime_spectral_forcing_selection_of_forecasts {r : ℕ} (hr : 3 ≤ r) (p : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (htriple : r = 3 → LinearIndependent ℚ (spectralReciprocals p)) (ref : Fin r)
    {C L aCap : ℝ} (hC : 10 < C) (hL : 0 ≤ L) (haCap : 0 < aCap)
    (ready : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hready : ∀ H > 0, ∀ j : Fin (r * r + 1), ∀ a > 0, ∃ Cp pLimit : ℝ,
      0 ≤ Cp ∧ 0 < pLimit ∧ ready H (spectralGridCenter r j) (spectralGridHalfWidth r) a Cp pLimit) :
    ∃ (cLog κ cSpeed : ℝ) (d : ℕ) (h H : ℝ) (j : Fin (r * r + 1)),
      let τ := spectralGridCenter r j
      let ℓ := spectralGridHalfWidth r
      0 < cLog ∧ 2 ≤ κ ∧ PrimeLogSeparation p cLog κ ∧ 0 < cSpeed ∧
      0 < h ∧ h < H ∧ 1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
      ∃ run : PrimeForcingForecast r d C L aCap H τ ℓ (ready H τ ℓ),
        h ≤ run.budget.lowerHeightCap ∧
        ∃ᶠ n : ℕ in atTop,
          Nonempty (PrimeSpectralMeshFrame (spectralReciprocals p) ref
            (spectralDyadic n) h H τ ℓ run.budget.μ (h * d + run.budget.μ) cSpeed) := by
  classical
  obtain ⟨cLog, κ, cSpeed, d, hc, hκ, hsep, hcSpeed, hreserve⟩ :=
    prime_spectral_reserved_mesh hr p hp hinj htriple ref
  have hchoice (H : ℝ) (hH : 0 < H) (j : Fin (r * r + 1)) :
      Nonempty (PrimeForcingForecast r d C L aCap H (spectralGridCenter r j)
        (spectralGridHalfWidth r) (ready H (spectralGridCenter r j) (spectralGridHalfWidth r))) := by
    have hℓ := spectralGridHalfWidth_pos r
    obtain ⟨hτlo, hτhi⟩ := spectralGridCenter_bounds r j
    exact exists_prime_forcing_forecast r d (hready H hH j) hC hL haCap hH hℓ
      (by linarith) (by linarith)
  let pick (H : ℝ) (hH : 0 < H) (j : Fin (r * r + 1)) := Classical.choice (hchoice H hH j)
  let cap (H : ℝ) (j : Fin (r * r + 1)) :=
    if hH : 0 < H then (pick H hH j).budget.lowerHeightCap else 1
  have hcap (H : ℝ) (hH : 0 < H) (j : Fin (r * r + 1)) : 0 < cap H j := by
    simpa only [cap, dite_eq_left hH] using (pick H hH j).budget.lowerHeightCap_pos
  obtain ⟨height, i, j, hmono, hfirst, hbud, hτlo, hτhi, hmesh⟩ := hreserve cap hcap
  let h := height i
  let H := height (i + 1)
  have hh : 0 < h := hfirst.trans_le (hmono.monotone (Nat.zero_le _))
  have hhH : h < H := hmono (Nat.lt_succ_self i.val)
  have hH := hh.trans hhH
  let run := pick H hH j
  have hbound : h ≤ run.budget.lowerHeightCap := by
    have hbud' := hbud i i.isLt j
    change h ≤ cap H j at hbud'
    simpa only [cap, dite_eq_left hH, run] using hbud'
  refine ⟨cLog, κ, cSpeed, d, h, H, j, hc, hκ, hsep, hcSpeed, hh, hhH, hτlo, hτhi,
    run, hbound, ?_⟩
  exact hmesh run.budget.μ run.budget.μ_pos (run.budget.margins h hh.le hbound).1

end Erdos269Proof


end

/- Inlined local module SpectralPrimeForcingForecastScales. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Run the adaptive spectral ladder with stage budgets constructed only in the valid aperture range. -/
namespace Erdos269Proof

open Filter

/-- Keep all rankwise forecasts by taking a common cost bound and a smaller positive density cap. -/
theorem exists_common_forcing_forecast_cost {I : Type*} [Fintype I]
    (ready : I → ℝ → ℝ → Prop)
    (hready : ∀ i, ∃ C p : ℝ, 0 ≤ C ∧ 0 < p ∧ ready i C p) :
    ∃ C p : ℝ, 0 ≤ C ∧ 0 < p ∧
      ∀ i, ∃ Ci pi : ℝ, 0 ≤ Ci ∧ 0 < pi ∧ ready i Ci pi ∧ Ci ≤ C ∧ p ≤ pi := by
  classical
  choose C p hC hp hdata using hready
  let caps := insert (1 : ℝ) ((Finset.univ : Finset I).image p)
  have hcaps : caps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let cap := caps.min' hcaps
  have hcap : 0 < cap := by
    rcases Finset.mem_insert.mp (Finset.min'_mem caps hcaps) with h | h
    · change 0 < caps.min' hcaps
      rw [h]
      exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      change 0 < caps.min' hcaps
      rw [← hi]
      exact hp i
  refine ⟨∑ i, C i, cap, Finset.sum_nonneg (fun i _ => hC i), hcap, ?_⟩
  intro i
  exact ⟨C i, p i, hC i, hp i, hdata i, Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i),
    Finset.min'_le caps _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p (Finset.mem_univ i)))⟩

theorem prime_spectral_forcing_selection_under_numerical_caps {r : ℕ} (hr : 3 ≤ r)
    (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (htriple : r = 3 → LinearIndependent ℚ (spectralReciprocals p)) (ref : Fin r)
    {C L aCap : ℝ} (hC : 10 < C) (hL : 0 ≤ L) (haCap : 0 < aCap)
    (ready : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hready : ∀ H > 0, ∀ j : Fin (r * r + 1), ∀ a > 0, a ≤ aCap →
      100 * (10 * (r : ℝ) + 3) * a < 1 →
      ∃ Cp pLimit : ℝ, 0 ≤ Cp ∧ 0 < pLimit ∧ pLimit ≤ a / 8 ∧
        ready H (spectralGridCenter r j) (spectralGridHalfWidth r) a Cp pLimit) :
    ∃ (cLog κ cSpeed : ℝ) (d : ℕ) (h H : ℝ) (j : Fin (r * r + 1)),
      let τ := spectralGridCenter r j
      let ℓ := spectralGridHalfWidth r
      0 < cLog ∧ 2 ≤ κ ∧ PrimeLogSeparation p cLog κ ∧ 0 < cSpeed ∧
      0 < h ∧ h < H ∧ 1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
      ∃ run : PrimeForcingForecast r d C L aCap H τ ℓ (ready H τ ℓ),
        run.budget.p ≤ run.budget.a / 8 ∧ h ≤ run.budget.lowerHeightCap ∧ h < τ * run.budget.p ∧
        ∃ᶠ n : ℕ in atTop, Nonempty (PrimeSpectralMeshFrame (spectralReciprocals p) ref
          (spectralDyadic n) h H τ ℓ run.budget.μ (h * d + run.budget.μ) cSpeed) := by
  classical
  let guarded (H τ ℓ a Cp pLimit : ℝ) : Prop :=
    a ≤ aCap → 100 * (10 * (r : ℝ) + 3) * a < 1 →
      pLimit ≤ a / 8 ∧ ready H τ ℓ a Cp pLimit
  have hguarded (H : ℝ) (hH : 0 < H) (j : Fin (r * r + 1)) (a : ℝ) (ha : 0 < a) :
      ∃ Cp pLimit : ℝ, 0 ≤ Cp ∧ 0 < pLimit ∧
        guarded H (spectralGridCenter r j) (spectralGridHalfWidth r) a Cp pLimit := by
    by_cases h : a ≤ aCap ∧ 100 * (10 * (r : ℝ) + 3) * a < 1
    · obtain ⟨Cp, pLimit, hCp, hpos, hcap, hdata⟩ := hready H hH j a ha h.1 h.2
      exact ⟨Cp, pLimit, hCp, hpos, fun _ _ => ⟨hcap, hdata⟩⟩
    · exact ⟨0, 1, le_rfl, zero_lt_one, fun hcap hdim => (h ⟨hcap, hdim⟩).elim⟩
  obtain ⟨cLog, κ, cSpeed, d, hc, hκ, hsep, hcSpeed, hreserve⟩ :=
    prime_spectral_reserved_mesh hr p hp hinj htriple ref
  have hτpos (j : Fin (r * r + 1)) : 0 < spectralGridCenter r j := by
    have h₁ := (spectralGridCenter_bounds r j).1
    linarith [spectralGridHalfWidth_pos r]
  have hτle (j : Fin (r * r + 1)) : spectralGridCenter r j ≤ 1 := by
    have h₁ := (spectralGridCenter_bounds r j).2
    linarith [spectralGridHalfWidth_pos r]
  let forecast (H : ℝ) (hH : 0 < H) (j : Fin (r * r + 1)) :=
    Classical.choice (exists_prime_forcing_forecast r d (hguarded H hH j) hC hL haCap hH
      (spectralGridHalfWidth_pos r) (hτpos j) (hτle j))
  let lower (H : ℝ) (j : Fin (r * r + 1)) := if hH : 0 < H then
    min (forecast H hH j).budget.lowerHeightCap (spectralGridCenter r j * (forecast H hH j).budget.p / 2)
    else 1
  have hlower (H : ℝ) (hH : 0 < H) (j : Fin (r * r + 1)) : 0 < lower H j := by
    simpa only [lower, dite_eq_left hH] using
      lt_min (forecast H hH j).budget.lowerHeightCap_pos
        (half_pos (mul_pos (hτpos j) (forecast H hH j).budget.p_pos))
  obtain ⟨height, i, j, hmono, hfirst, hbud, hτlo, hτhi, hmesh⟩ := hreserve lower hlower
  let h := height i
  let H := height (i + 1)
  have hh : 0 < h := hfirst.trans_le (hmono.monotone (Nat.zero_le _))
  have hhH : h < H := hmono (Nat.lt_succ_self i.val)
  have hH := hh.trans hhH
  let τ := spectralGridCenter r j
  let ℓ := spectralGridHalfWidth r
  let run := forecast H hH j
  have hcap : h ≤ min run.budget.lowerHeightCap (τ * run.budget.p / 2) := by
    have hh' := hbud i i.isLt j
    change h ≤ lower H j at hh'
    simpa only [lower, dite_eq_left hH, run, τ] using hh'
  have hhBudget := hcap.trans (min_le_left _ _)
  have hhMode : h < τ * run.budget.p :=
    (hcap.trans (min_le_right _ _)).trans_lt (half_lt_self (mul_pos (hτpos j) run.budget.p_pos))
  obtain ⟨hpLimit, hdata⟩ := run.ready_at_a run.budget.a_cap run.budget.dimension_margin
  let verified : PrimeForcingForecast r d C L aCap H τ ℓ (ready H τ ℓ) :=
    ⟨run.profileCost, run.densityLimit, run.profileCost_nonneg, run.densityLimit_pos, run.budget, hdata⟩
  exact ⟨cLog, κ, cSpeed, d, h, H, j, hc, hκ, hsep, hcSpeed, hh, hhH, hτlo, hτhi,
    verified, run.budget.p_cap.trans hpLimit, hhBudget, hhMode,
    hmesh run.budget.μ run.budget.μ_pos (run.budget.margins h hh.le hhBudget).1⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeReservedForecastScales. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Fix the spectral and curvature certificates before reserving the lower height. -/
namespace Erdos269Proof

open Filter

/-- The reserve capability returned by `prime_spectral_reserved_mesh`. -/
def PrimeSpectralReservation {r : ℕ} (p : Fin r → ℕ) (ref : Fin r)
    (cSpeed : ℝ) (degree : ℕ) : Prop :=
  ∀ cap : ℝ → Fin (r * r + 1) → ℝ, (∀ H > 0, ∀ j, 0 < cap H j) →
    ∃ (height : ℕ → ℝ) (i : Fin (r - 1)) (j : Fin (r * r + 1)),
      StrictMono height ∧ 0 < height 0 ∧
      (∀ k < r - 1, ∀ j', height k ≤ cap (height (k + 1)) j') ∧
      let h := height i
      let H := height (i + 1)
      let τ := spectralGridCenter r j
      let ℓ := spectralGridHalfWidth r
      1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
      ∀ μ : ℝ, 0 < μ → h * degree + μ - τ - ℓ < 0 →
        ∃ᶠ n : ℕ in atTop,
          Nonempty (PrimeSpectralMeshFrame (spectralReciprocals p) ref
            (spectralDyadic n) h H τ ℓ μ (h * degree + μ) cSpeed)

theorem prime_spectral_forcing_selection_of_numerical_reservation {r degree : ℕ}
    (p : Fin r → ℕ) (ref : Fin r) {cSpeed C L aCap : ℝ}
    (hreserve : PrimeSpectralReservation p ref cSpeed degree)
    (hC : 10 < C) (hL : 0 ≤ L) (haCap : 0 < aCap)
    (ready : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hready : ∀ H > 0, ∀ j : Fin (r * r + 1), ∀ a > 0, a ≤ aCap →
      100 * (10 * (r : ℝ) + 3) * a < 1 →
      ∃ Cp pLimit : ℝ, 0 ≤ Cp ∧ 0 < pLimit ∧ pLimit ≤ a / 8 ∧
        ready H (spectralGridCenter r j) (spectralGridHalfWidth r) a Cp pLimit) :
    ∃ (h H : ℝ) (j : Fin (r * r + 1)),
      let τ := spectralGridCenter r j
      let ℓ := spectralGridHalfWidth r
      0 < h ∧ h < H ∧ 1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
      ∃ run : PrimeForcingForecast r degree C L aCap H τ ℓ (ready H τ ℓ),
        run.budget.p ≤ run.budget.a / 8 ∧
        h ≤ run.budget.lowerHeightCap ∧ h ≤ run.budget.μ ∧ h < τ * run.budget.p ∧
        ∃ᶠ n : ℕ in atTop,
          Nonempty (PrimeSpectralMeshFrame (spectralReciprocals p) ref
            (spectralDyadic n) h H τ ℓ run.budget.μ (h * degree + run.budget.μ) cSpeed) := by
  classical
  let guarded (H τ ℓ a Cp pLimit : ℝ) : Prop :=
    a ≤ aCap → 100 * (10 * (r : ℝ) + 3) * a < 1 →
      pLimit ≤ a / 8 ∧ ready H τ ℓ a Cp pLimit
  have hguarded (H : ℝ) (hH : 0 < H) (j : Fin (r * r + 1)) (a : ℝ) (ha : 0 < a) :
      ∃ Cp pLimit : ℝ, 0 ≤ Cp ∧ 0 < pLimit ∧
        guarded H (spectralGridCenter r j) (spectralGridHalfWidth r) a Cp pLimit := by
    by_cases h : a ≤ aCap ∧ 100 * (10 * (r : ℝ) + 3) * a < 1
    · obtain ⟨Cp, pLimit, hCp, hpos, hcap, hdata⟩ := hready H hH j a ha h.1 h.2
      exact ⟨Cp, pLimit, hCp, hpos, fun _ _ => ⟨hcap, hdata⟩⟩
    · exact ⟨0, 1, le_rfl, zero_lt_one, fun hcap hdim => (h ⟨hcap, hdim⟩).elim⟩
  have hτpos (j : Fin (r * r + 1)) : 0 < spectralGridCenter r j := by
    linarith [(spectralGridCenter_bounds r j).1, spectralGridHalfWidth_pos r]
  have hτle (j : Fin (r * r + 1)) : spectralGridCenter r j ≤ 1 := by
    linarith [(spectralGridCenter_bounds r j).2, spectralGridHalfWidth_pos r]
  let forecast (H : ℝ) (hH : 0 < H) (j : Fin (r * r + 1)) :=
    Classical.choice (exists_prime_forcing_forecast r degree (hguarded H hH j) hC hL haCap hH
      (spectralGridHalfWidth_pos r) (hτpos j) (hτle j))
  let lower (H : ℝ) (j : Fin (r * r + 1)) := if hH : 0 < H then
    min (forecast H hH j).budget.lowerHeightCap
      (min (forecast H hH j).budget.μ (spectralGridCenter r j * (forecast H hH j).budget.p / 2))
    else 1
  have hlower (H : ℝ) (hH : 0 < H) (j : Fin (r * r + 1)) : 0 < lower H j := by
    simpa only [lower, dite_eq_left hH] using lt_min (forecast H hH j).budget.lowerHeightCap_pos
      (lt_min (forecast H hH j).budget.μ_pos (half_pos (mul_pos (hτpos j) (forecast H hH j).budget.p_pos)))
  obtain ⟨height, i, j, hmono, hfirst, hbud, hτlo, hτhi, hmesh⟩ := hreserve lower hlower
  let h := height i
  let H := height (i + 1)
  have hh : 0 < h := hfirst.trans_le (hmono.monotone (Nat.zero_le _))
  have hhH : h < H := hmono (Nat.lt_succ_self i.val)
  have hH := hh.trans hhH
  let τ := spectralGridCenter r j
  let ℓ := spectralGridHalfWidth r
  let run := forecast H hH j
  have hcap : h ≤ min run.budget.lowerHeightCap (min run.budget.μ (τ * run.budget.p / 2)) := by
    have hh' := hbud i i.isLt j
    change h ≤ lower H j at hh'
    simpa only [lower, dite_eq_left hH, run, τ] using hh'
  have hhBudget := hcap.trans (min_le_left _ _)
  have hhμ := (hcap.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hhMode : h < τ * run.budget.p :=
    ((hcap.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
      (half_lt_self (mul_pos (hτpos j) run.budget.p_pos))
  obtain ⟨hpLimit, hdata⟩ := run.ready_at_a run.budget.a_cap run.budget.dimension_margin
  let verified : PrimeForcingForecast r degree C L aCap H τ ℓ (ready H τ ℓ) :=
    ⟨run.profileCost, run.densityLimit, run.profileCost_nonneg, run.densityLimit_pos, run.budget, hdata⟩
  exact ⟨h, H, j, hh, hhH, hτlo, hτhi, verified, run.budget.p_cap.trans hpLimit, hhBudget, hhμ, hhMode,
    hmesh run.budget.μ run.budget.μ_pos (run.budget.margins h hh.le hhBudget).1⟩

end Erdos269Proof

end

/- Inlined local module AdaptiveSchedule. -/
section


/-! Finite parameter schedules whose stage costs depend on all earlier choices. -/

namespace Erdos269Proof

def adaptiveScheduleCost (cost : List ℝ → ℝ) : List ℝ → List ℝ → ℝ
  | _, [] => 0
  | history, precision :: rest =>
      cost history * precision + adaptiveScheduleCost cost (history ++ [precision]) rest

def adaptiveScheduleFits (cost : List ℝ → ℝ) (factor : ℝ) :
    List ℝ → List ℝ → Prop
  | _, [] => True
  | history, precision :: rest =>
      0 < precision ∧
      adaptiveScheduleCost cost (history ++ [precision]) rest < precision / factor ∧
      adaptiveScheduleFits cost factor (history ++ [precision]) rest

theorem exists_adaptive_budget_schedule (n : ℕ) (cost : List ℝ → ℝ)
    (hcost : ∀ history, 0 < cost history) {factor : ℝ} (hfactor : 0 < factor)
    (history : List ℝ) {budget : ℝ} (hbudget : 0 < budget) :
    ∃ schedule : List ℝ, schedule.length = n ∧
      adaptiveScheduleFits cost factor history schedule ∧
      adaptiveScheduleCost cost history schedule < budget := by
  induction n generalizing history budget with
  | zero =>
      exact ⟨[], rfl, trivial, hbudget⟩
  | succ n ih =>
      let first := budget / (2 * cost history)
      have hfirst : 0 < first := div_pos hbudget (mul_pos (by norm_num) (hcost history))
      let tailBudget := min (budget / 2) (first / (2 * factor))
      have htailBudget : 0 < tailBudget :=
        lt_min (half_pos hbudget) (div_pos hfirst (mul_pos (by norm_num) hfactor))
      obtain ⟨rest, hlength, hfits, hsum⟩ := ih (history ++ [first]) htailBudget
      refine ⟨first :: rest, by simp [hlength], ?_, ?_⟩
      · refine ⟨hfirst, ?_, hfits⟩
        have hsmall := lt_of_lt_of_le hsum
          (min_le_right (budget / 2) (first / (2 * factor)))
        have hhalf : first / (2 * factor) < first / factor := by
          apply div_lt_div_of_pos_left hfirst hfactor
          linarith
        exact hsmall.trans hhalf
      · change cost history * first + adaptiveScheduleCost cost (history ++ [first]) rest < budget
        have hfirstCost : cost history * first = budget / 2 := by
          dsimp [first]
          field_simp [ne_of_gt (hcost history)]
        have hsmall := lt_of_lt_of_le hsum
          (min_le_left (budget / 2) (first / (2 * factor)))
        linarith

end Erdos269Proof

end

/- Inlined local module SourceJointPrecisionBudget. -/
section


/-! Source deadlines and all future costs are reserved before later clock choices. -/

namespace Erdos269Proof

theorem adaptiveScheduleCost_append (cost : List ℝ → ℝ) (history pre post : List ℝ) :
    adaptiveScheduleCost cost history (pre ++ post) =
      adaptiveScheduleCost cost history pre + adaptiveScheduleCost cost (history ++ pre) post := by
  induction pre generalizing history with
  | nil => simp [adaptiveScheduleCost]
  | cons x pre ih =>
    simp only [List.cons_append, adaptiveScheduleCost, ih]
    rw [show (history ++ [x]) ++ pre = history ++ x :: pre by simp [List.append_assoc]]
    ring

theorem adaptiveScheduleFits_drop_prefix (cost : List ℝ → ℝ) (F : ℝ)
    (history pre post : List ℝ) (h : adaptiveScheduleFits cost F history (pre ++ post)) :
    adaptiveScheduleFits cost F (history ++ pre) post := by
  induction pre generalizing history with
  | nil => simpa only [List.nil_append, List.append_nil] using h
  | cons x pre ih =>
    have ht : adaptiveScheduleFits cost F (history ++ [x]) (pre ++ post) := h.2.2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (history ++ [x]) ht

theorem adaptiveScheduleCost_prefix_nonneg (cost : List ℝ → ℝ) (F : ℝ)
    (hcost : ∀ pre, 0 ≤ cost pre) (history pre post : List ℝ)
    (h : adaptiveScheduleFits cost F history (pre ++ post)) :
    0 ≤ adaptiveScheduleCost cost history pre := by
  induction pre generalizing history with
  | nil => simp [adaptiveScheduleCost]
  | cons x pre ih =>
    exact add_nonneg (mul_nonneg (hcost _) h.1.le) (ih _ h.2.2)

theorem exists_source_joint_precision_budget_with_total (r n : ℕ) (cost : List ℝ → ℝ)
    (hcost : ∀ pre, 1 ≤ cost pre) {ε pCap : ℝ} (hε : 0 < ε) (hpCap : 0 < pCap) :
    ∃ (stages : List ℝ) (p : ℝ),
      stages.length = n ∧ 0 < p ∧ p ≤ pCap ∧
      adaptiveScheduleCost cost [] stages < ε / (100 * ((r : ℝ) + 1)) ∧
      ∀ q ≤ p, ∀ (pre : List ℝ) (η : ℝ) (post : List ℝ), stages = pre ++ η :: post →
        let suffix := adaptiveScheduleCost cost (pre ++ [η]) post
        0 < η ∧ suffix < min ε η / (100 * ((r : ℝ) + 1)) ∧
        q < η / (100 * ((r : ℝ) + 1)) ∧
        ∃ upperMultiplierExponent : ℝ,
          0 < upperMultiplierExponent ∧ upperMultiplierExponent < η / 20 ∧
          suffix + q < upperMultiplierExponent ∧ -η / 2 + q + 4 * suffix < 0 := by
  classical
  let F := 100 * ((r : ℝ) + 1)
  have hF : 0 < F := by dsimp only [F]; positivity
  have hF100 : 100 ≤ F := by dsimp only [F]; linarith [Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨stages, hlen, hfits, hsum⟩ :=
    exists_adaptive_budget_schedule n cost (fun h => zero_lt_one.trans_le (hcost h))
      hF [] (div_pos hε hF)
  have hsplit (pre : List ℝ) (η : ℝ) (post : List ℝ) (heq : stages = pre ++ η :: post) :
      0 < η ∧ adaptiveScheduleCost cost (pre ++ [η]) post < min ε η / F := by
    have hfull : adaptiveScheduleFits cost F [] (pre ++ η :: post) := heq ▸ hfits
    have htail : adaptiveScheduleFits cost F pre (η :: post) := by
      simpa only [List.nil_append] using adaptiveScheduleFits_drop_prefix cost F [] pre (η :: post) hfull
    have hpre := adaptiveScheduleCost_prefix_nonneg cost F
      (fun h => zero_le_one.trans (hcost h)) [] pre (η :: post) hfull
    have hupper := hsum
    rw [heq, adaptiveScheduleCost_append, List.nil_append, adaptiveScheduleCost] at hupper
    have hη : 0 < η := htail.1
    have hpow : 0 ≤ cost pre * η := mul_nonneg (zero_le_one.trans (hcost pre)) hη.le
    rw [← min_div_div_right hF.le]
    exact ⟨hη, lt_min (by linarith) htail.2.1⟩
  have hpos (η : ℝ) (hη : η ∈ stages) : 0 < η := by
    obtain ⟨pre, post, heq⟩ := List.append_of_mem hη
    exact (hsplit pre η post heq).1
  let choices := insert ε stages.toFinset
  have hchoices : choices.Nonempty := ⟨ε, Finset.mem_insert_self _ _⟩
  let least := choices.min' hchoices
  have hleast : 0 < least := by
    rcases Finset.mem_insert.mp (Finset.min'_mem choices hchoices) with he | hin
    · change 0 < choices.min' hchoices
      rwa [he]
    · exact hpos least (List.mem_toFinset.mp hin)
  let p := min pCap (least / (2 * F))
  have hp : 0 < p := lt_min hpCap (div_pos hleast (by positivity))
  refine ⟨stages, p, hlen, hp, min_le_left _ _, hsum, ?_⟩
  intro q hqp pre η post heq
  obtain ⟨hη, hs⟩ := hsplit pre η post heq
  have hmem : η ∈ stages := by rw [heq]; simp
  have hleastEta : least ≤ η := Finset.min'_le choices _ <| Finset.mem_insert_of_mem <|
    List.mem_toFinset.mpr hmem
  have hps : p < η / F := by
    calc
      p ≤ least / (2 * F) := min_le_right _ _
      _ < least / F := div_lt_div_of_pos_left hleast hF (by linarith)
      _ ≤ η / F := div_le_div_of_nonneg_right hleastEta hF.le
  have hsη := hs.trans_le (div_le_div_of_nonneg_right (min_le_right ε η) hF.le)
  have hsmall : η / F ≤ η / 100 := div_le_div_of_nonneg_left hη.le (by norm_num) hF100
  have hqs := lt_of_le_of_lt hqp hps
  exact ⟨hη, hs, hqs, η / 40, by positivity, by linarith, by linarith, by linarith⟩

theorem exists_source_joint_precision_budget (r n : ℕ) (cost : List ℝ → ℝ)
    (hcost : ∀ pre, 1 ≤ cost pre) {ε pCap : ℝ} (hε : 0 < ε) (hpCap : 0 < pCap) :
    ∃ (stages : List ℝ) (p : ℝ),
      stages.length = n ∧ 0 < p ∧ p ≤ pCap ∧
      ∀ (pre : List ℝ) (η : ℝ) (post : List ℝ), stages = pre ++ η :: post →
        let suffix := adaptiveScheduleCost cost (pre ++ [η]) post
        0 < η ∧ suffix < min ε η / (100 * ((r : ℝ) + 1)) ∧
        p < η / (100 * ((r : ℝ) + 1)) ∧
        ∃ upperMultiplierExponent : ℝ,
          0 < upperMultiplierExponent ∧ upperMultiplierExponent < η / 20 ∧
          suffix + p < upperMultiplierExponent ∧ -η / 2 + p + 4 * suffix < 0 := by
  obtain ⟨stages, p, hlen, hp, hpc, _, hfits⟩ :=
    exists_source_joint_precision_budget_with_total r n cost hcost hε hpCap
  exact ⟨stages, p, hlen, hp, hpc, hfits p le_rfl⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingSourceScales. -/
section



/-! Fit the source schedule into the aperture and preserve a reserve for final tube normalization. -/
namespace Erdos269Proof

open Filter

private theorem source_scale_schedule_nonneg (cost : List ℝ → ℝ) (hcost : ∀ pre, 0 ≤ cost pre)
    (history steps : List ℝ) (hsteps : ∀ x ∈ steps, 0 ≤ x) :
    0 ≤ adaptiveScheduleCost cost history steps := by
  induction steps generalizing history with
  | nil => simp [adaptiveScheduleCost]
  | cons x steps ih =>
    exact add_nonneg (mul_nonneg (hcost _) (hsteps x List.mem_cons_self))
      (ih _ (fun y hy => hsteps y (List.mem_cons_of_mem x hy)))

/-- Reserve both loss contributions at each stage of the same adaptive schedule. -/
theorem forcing_schedule_time_phase_cost_le (cost timeCost phaseCost : List ℝ → ℝ)
    (hcost : ∀ pre, timeCost pre + phaseCost pre ≤ cost pre)
    (history stages : List ℝ) (hstage : ∀ η ∈ stages, 0 ≤ η) :
    adaptiveScheduleCost timeCost history stages + adaptiveScheduleCost phaseCost history stages ≤
      adaptiveScheduleCost cost history stages := by
  induction stages generalizing history with
  | nil => simp [adaptiveScheduleCost]
  | cons η stages ih =>
    have hhead := mul_le_mul_of_nonneg_right (hcost history) (hstage η List.mem_cons_self)
    have htail := ih (history ++ [η]) (fun x hx => hstage x (List.mem_cons_of_mem η hx))
    simp only [adaptiveScheduleCost]
    rw [add_mul] at hhead
    linarith only [hhead, htail]

/-- Reserve total source cost before choosing `p` and bound every guard width by the aperture. -/
theorem exists_forcing_source_numerical_reserve (r depth : ℕ) (cost : List ℝ → ℝ)
    (hcost : ∀ pre, 1 ≤ cost pre) {a ε c₀ pLimit : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hc₀ : 0 < c₀) (hpLimit : 0 < pLimit) :
    ∃ (stages : List ℝ) (cap : ℝ), stages.length = depth ∧
      0 < cap ∧ cap ≤ a / 8 ∧ cap ≤ c₀ ∧ cap ≤ pLimit ∧
      adaptiveScheduleCost cost [] stages < a / (16 * ((r : ℝ) + 1)) ∧
      adaptiveScheduleCost cost [] stages < ε / 4 ∧
      ∀ p ≤ cap, ∀ (pre : List ℝ) (η : ℝ) (post : List ℝ), stages = pre ++ η :: post →
        let suffix := adaptiveScheduleCost cost (pre ++ [η]) post
        0 < η ∧ η ≤ 2 * a ∧ 0 ≤ suffix ∧ suffix < min (min a ε) η / (100 * ((r : ℝ) + 1)) ∧
        p < η / (100 * ((r : ℝ) + 1)) ∧
        ∃ upperMultiplierExponent : ℝ,
          0 < upperMultiplierExponent ∧ upperMultiplierExponent < η / 20 ∧
          suffix + p < upperMultiplierExponent ∧ -η / 2 + p + 4 * suffix < 0 := by
  let small := min a ε
  let density := min (a / 8) (min c₀ pLimit)
  let F := 100 * ((r : ℝ) + 1)
  have hsmall : 0 < small := lt_min ha hε
  have hdensity : 0 < density := lt_min (by positivity) (lt_min hc₀ hpLimit)
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < (r : ℝ) + 1 := by positivity
  obtain ⟨stages, cap, hlen, hcap, hcapDensity, htotal, hstage⟩ :=
    exists_source_joint_precision_budget_with_total r depth cost hcost hsmall hdensity
  have hupper : adaptiveScheduleCost cost [] stages < a / (16 * ((r : ℝ) + 1)) := by
    apply htotal.trans_le
    exact (div_le_div_of_nonneg_right (min_le_left a ε) hF.le).trans
      (div_le_div_of_nonneg_left ha.le (mul_pos (by norm_num) hR) (by dsimp [F]; linarith))
  have hupperTime : adaptiveScheduleCost cost [] stages < ε / 4 := by
    apply htotal.trans_le
    exact (div_le_div_of_nonneg_right (min_le_right a ε) hF.le).trans
      (div_le_div_of_nonneg_left hε.le (by norm_num) (by dsimp [F]; linarith [Nat.cast_nonneg (α := ℝ) r]))
  refine ⟨stages, cap, hlen, hcap, hcapDensity.trans (min_le_left _ _),
    hcapDensity.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hcapDensity.trans ((min_le_right _ _).trans (min_le_right _ _)), hupper, hupperTime, ?_⟩
  have hpos (η : ℝ) (hη : η ∈ stages) : 0 < η := by
    obtain ⟨pre, post, heq⟩ := List.append_of_mem hη
    exact (hstage cap le_rfl pre η post heq).1
  intro p hp pre η post heq suffix
  obtain ⟨hη, hsuffix, hpη, hrest⟩ := hstage p hp pre η post heq
  have hpreMem (x : ℝ) (hx : x ∈ pre) : x ∈ stages := by
    rw [heq]
    exact List.mem_append.mpr (Or.inl hx)
  have hpostMem (x : ℝ) (hx : x ∈ post) : x ∈ stages := by
    rw [heq]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem η hx))
  have hpre := source_scale_schedule_nonneg cost (fun h => zero_le_one.trans (hcost h)) [] pre
    (fun x hx => (hpos x (hpreMem x hx)).le)
  have hsuffix₀ : 0 ≤ suffix := source_scale_schedule_nonneg cost (fun h => zero_le_one.trans (hcost h))
    (pre ++ [η]) post (fun x hx => (hpos x (hpostMem x hx)).le)
  have hηcost := mul_le_mul_of_nonneg_right (hcost pre) hη.le
  have htotal' := hupper
  rw [heq, adaptiveScheduleCost_append, List.nil_append, adaptiveScheduleCost] at htotal'
  have hscale : a / (16 * ((r : ℝ) + 1)) ≤ a := by
    apply div_le_self ha.le
    linarith [Nat.cast_nonneg (α := ℝ) r]
  refine ⟨hη, ?_, hsuffix₀, hsuffix, hpη, hrest⟩
  dsimp only [suffix] at hsuffix₀
  linarith only [htotal', hpre, hsuffix₀, hηcost, hscale, ha]

/-- The final radius loss has room for a fixed-factor loss at every guard depth. -/
theorem forcing_stage_guard_reserve {r d : ℕ} (hd : d ≤ r) {η p suffix labelCost : ℝ}
    (hη : 0 < η) (hSuffix : suffix < η / (100 * ((r : ℝ) + 1)))
    (hp : p < η / (100 * ((r : ℝ) + 1))) (hlabel : labelCost ≤ η / 4) :
    let spare := η / (100 * ((r : ℝ) + 1))
    let suffixLoss := suffix + spare
    p + ((d : ℝ) + 1) * suffixLoss + labelCost < η ∧
      ∀ᶠ Y : ℝ in atTop, (4 : ℝ) ≤ Y ^ spare := by
  intro spare suffixLoss
  have hR : 0 < (r : ℝ) + 1 := by positivity
  have hdR : (d : ℝ) ≤ r := by exact_mod_cast hd
  have hspare : 0 < spare := div_pos hη (mul_pos (by norm_num) hR)
  have hspareEq : ((r : ℝ) + 1) * spare = η / 100 := by
    dsimp [spare]
    field_simp [hR.ne']
  have hSpareCap : spare ≤ η / 100 := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (r : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) r])
      hspare.le
    linarith
  refine ⟨?_, tendsto_atTop.mp (tendsto_rpow_atTop hspare) 4⟩
  change suffix < spare at hSuffix
  have hwide : ((d : ℝ) + 1) * suffixLoss ≤ η / 50 := by
    calc
      _ ≤ ((d : ℝ) + 1) * (2 * spare) := mul_le_mul_of_nonneg_left (by dsimp [suffixLoss]; linarith) (by positivity)
      _ ≤ ((r : ℝ) + 1) * (2 * spare) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by nlinarith only [hspareEq]
  linarith only [hwide, hp, hSpareCap, hlabel, hη]

theorem forcing_main_shifted_cutoff_margin {ε θ ω boost : ℝ} (hε : 0 < ε) (hω : 0 ≤ ω)
    (htime : θ + ω ≤ ε / 4) (hboost : boost ≤ ε / 4) :
    1 - ε + boost < 1 - θ := by linarith

theorem forcing_main_suffix_caps {r : ℕ} {a ε total θ ω boost : ℝ} (hε : 0 < ε) (hω : 0 ≤ ω)
    (hband : ε ≤ a / (16 * ((r : ℝ) + 1)))
    (htotalA : total ≤ a / (16 * ((r : ℝ) + 1))) (htotalTime : total ≤ ε / 4)
    (htime : θ + ω ≤ total) (hboost : boost ≤ total) :
    θ + ω ≤ a / (16 * ((r : ℝ) + 1)) ∧ boost + ε ≤ a / (8 * ((r : ℝ) + 1)) ∧
      1 - ε + boost < 1 - θ := by
  refine ⟨htime.trans htotalA, ?_,
    forcing_main_shifted_cutoff_margin hε hω (htime.trans htotalTime) (hboost.trans htotalTime)⟩
  have heq : a / (8 * ((r : ℝ) + 1)) = a / (16 * ((r : ℝ) + 1)) + a / (16 * ((r : ℝ) + 1)) := by
    have hR : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hR] <;> ring
  rw [heq]
  exact add_le_add (hboost.trans htotalA) hband

theorem forcing_guard_radius_after_quarter {Y oldRadius finalRadius suffix spare : ℝ}
    (hY : 0 < Y) (hold : 0 ≤ oldRadius) (hfour : 4 ≤ Y ^ spare)
    (hfinal : oldRadius * Y ^ (-suffix) / 4 ≤ finalRadius) :
    oldRadius * Y ^ (-(suffix + spare)) ≤ finalRadius := by
  have hinv : Y ^ (-spare) ≤ (4 : ℝ)⁻¹ := by
    rw [Real.rpow_neg hY.le]
    exact inv_anti₀ (by norm_num) hfour
  rw [neg_add, Real.rpow_add hY, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hinv (mul_nonneg hold (Real.rpow_nonneg hY.le _))).trans
    (by simpa only [div_eq_mul_inv] using hfinal)

end Erdos269Proof

end

/- Inlined local module SourceForcingForecastReserve. -/
section


/-! The remaining stages pay for the amplifier of each earlier, already sized guard roster. -/
namespace Erdos269Proof

open scoped BigOperators

private def sourceForcingHistoryWeight (factor : List ℝ → ℝ) (history : List ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.range history.length, factor (history.take i)

private theorem sourceForcingHistoryWeight_one_le (factor : List ℝ → ℝ) (hf : ∀ h, 1 ≤ factor h)
    (history : List ℝ) : 1 ≤ sourceForcingHistoryWeight factor history := by
  unfold sourceForcingHistoryWeight
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hf _))

private theorem sourceForcingHistoryWeight_dominates (factor : List ℝ → ℝ) (hf : ∀ h, 1 ≤ factor h)
    (pre : List ℝ) (η : ℝ) (post : List ℝ) :
    factor pre ≤ sourceForcingHistoryWeight factor (pre ++ η :: post) := by
  have hm : pre.length ∈ Finset.range (pre ++ η :: post).length := by simp
  have htake : (pre ++ η :: post).take pre.length = pre := by
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  have h := Finset.single_le_sum
    (f := fun i => factor ((pre ++ η :: post).take i))
    (fun i _ => zero_le_one.trans (hf _)) hm
  rw [htake] at h
  unfold sourceForcingHistoryWeight
  linarith

private theorem sourceForcingSchedule_mul_le (cost funded : List ℝ → ℝ) (factor : ℝ)
    (history steps : List ℝ) (hη : ∀ η ∈ steps, 0 ≤ η)
    (hfunded : ∀ more, factor * cost (history ++ more) ≤ funded (history ++ more)) :
    factor * adaptiveScheduleCost cost history steps ≤ adaptiveScheduleCost funded history steps := by
  induction steps generalizing history with
  | nil => simp [adaptiveScheduleCost]
  | cons η more ih =>
    have hcurrent := hfunded []
    simp only [List.append_nil] at hcurrent
    have hhead := mul_le_mul_of_nonneg_right hcurrent (hη η List.mem_cons_self)
    have htail := ih (history ++ [η]) (fun x hx => hη x (List.mem_cons_of_mem η hx))
      (fun rest => by simpa only [List.append_assoc, List.singleton_append] using hfunded ([η] ++ rest))
    simpa only [adaptiveScheduleCost, mul_add, mul_assoc] using add_le_add hhead htail

theorem exists_forcing_source_prefix_reserve (r depth : ℕ) (cost factor : List ℝ → ℝ)
    (hcost : ∀ pre, 1 ≤ cost pre) (hfactor : ∀ pre, 1 ≤ factor pre) {a ε c₀ pLimit : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hc₀ : 0 < c₀) (hpLimit : 0 < pLimit) :
    ∃ (stages : List ℝ) (cap : ℝ), stages.length = depth ∧
      0 < cap ∧ cap ≤ a / 8 ∧ cap ≤ c₀ ∧ cap ≤ pLimit ∧
      adaptiveScheduleCost cost [] stages < a / (16 * ((r : ℝ) + 1)) ∧
      adaptiveScheduleCost cost [] stages < ε / 4 ∧
      ∀ p ≤ cap, ∀ (pre : List ℝ) (η : ℝ) (post : List ℝ), stages = pre ++ η :: post →
        let suffix := adaptiveScheduleCost cost (pre ++ [η]) post
        0 < η ∧ η ≤ 2 * a ∧ 0 ≤ suffix ∧
        factor pre * suffix < min (min a ε) η / (100 * ((r : ℝ) + 1)) ∧
        factor pre * p < η / (100 * ((r : ℝ) + 1)) := by
  let weight := sourceForcingHistoryWeight factor
  let funded := fun pre => weight pre * cost pre
  have hw (pre : List ℝ) : 1 ≤ weight pre := sourceForcingHistoryWeight_one_le factor hfactor pre
  have hfunded (pre : List ℝ) : 1 ≤ funded pre := one_le_mul_of_one_le_of_one_le (hw pre) (hcost pre)
  obtain ⟨stages, preliminary, hlen, hp₀, hpA, hpC, hpLimit', htA, htE, hstage⟩ :=
    exists_forcing_source_numerical_reserve r depth funded hfunded ha hε hc₀ hpLimit
  let cap := preliminary / weight stages
  have hpCap : 0 < cap := div_pos hp₀ (zero_lt_one.trans_le (hw stages))
  have hcpre : cap ≤ preliminary := div_le_self hp₀.le (hw stages)
  have hpositive (x : ℝ) (hx : x ∈ stages) : 0 < x := by
    obtain ⟨pre, post, heq⟩ := List.append_of_mem hx
    exact (hstage preliminary le_rfl pre x post heq).1
  have htotal : adaptiveScheduleCost cost [] stages ≤ adaptiveScheduleCost funded [] stages := by
    simpa only [one_mul] using sourceForcingSchedule_mul_le cost funded 1 [] stages
      (fun x hx => (hpositive x hx).le) (fun more => mul_le_mul_of_nonneg_right
        (hw ([] ++ more)) (zero_le_one.trans (hcost ([] ++ more))))
  refine ⟨stages, cap, hlen, hpCap, hcpre.trans hpA, hcpre.trans hpC, hcpre.trans hpLimit',
    htotal.trans_lt htA, htotal.trans_lt htE, ?_⟩
  intro p hp pre η post heq suffix
  have hfactorStage : factor pre ≤ weight stages := by
    rw [heq]
    exact sourceForcingHistoryWeight_dominates factor hfactor pre η post
  have hpweighted : factor pre * p ≤ preliminary := by
    calc
      _ ≤ factor pre * cap := mul_le_mul_of_nonneg_left hp (zero_le_one.trans (hfactor pre))
      _ ≤ weight stages * cap := mul_le_mul_of_nonneg_right hfactorStage hpCap.le
      _ = _ := by
        dsimp [cap]
        rw [mul_comm, div_mul_cancel₀ _ (zero_lt_one.trans_le (hw stages)).ne']
  obtain ⟨hη, hηa, _, htail, hsmall, _⟩ := hstage preliminary le_rfl pre η post heq
  have hpost (x : ℝ) (hx : x ∈ post) : 0 ≤ x := by
    apply (hpositive x ?_).le
    rw [heq]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem η hx))
  have hsf : factor pre * suffix ≤ adaptiveScheduleCost funded (pre ++ [η]) post := by
    apply sourceForcingSchedule_mul_le cost funded (factor pre) _ _ hpost
    intro more
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (hcost _))
    simpa only [List.append_assoc, List.singleton_append] using
      sourceForcingHistoryWeight_dominates factor hfactor pre η more
  have hsuffix : 0 ≤ suffix := by
    have hzero (history stages : List ℝ) : adaptiveScheduleCost (fun _ => 0) history stages = 0 := by
      induction stages generalizing history with
      | nil => rfl
      | cons x xs ih => simp [adaptiveScheduleCost, ih]
    have h := sourceForcingSchedule_mul_le (fun _ => 0) cost 1 (pre ++ [η]) post hpost
      (fun more => by simpa only [one_mul] using zero_le_one.trans (hcost ((pre ++ [η]) ++ more)))
    simpa only [hzero, one_mul] using h
  exact ⟨hη, hηa, hsuffix, hsf.trans_lt htail, hpweighted.trans_lt hsmall⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeSourceForecast. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The ready payload for the actual main word, recursive source schedule and terminal profile. -/
namespace Erdos269Proof

open Filter

def SourceForcingPrefixCapacity.radiusCost (B : SourceForcingPrefixCapacity) (r : ℕ) : ℝ :=
  16 * ((r : ℝ) + 1) * ((B.guards : ℝ) + 1)

def SourceForcingPrefixCapacity.stageCost (B : SourceForcingPrefixCapacity) (r : ℕ) : ℝ :=
  4 * B.radiusCost r + 16 * ((r : ℝ) + 1)

def SourceForcingPrefixCapacity.suffixFactor (B : SourceForcingPrefixCapacity) : ℝ :=
  256 * ((B.guards : ℝ) + 1)

theorem SourceForcingPrefixCapacity.stageCost_one_le (B : SourceForcingPrefixCapacity) (r : ℕ) :
    1 ≤ B.stageCost r := by
  unfold SourceForcingPrefixCapacity.stageCost SourceForcingPrefixCapacity.radiusCost
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) B.guards) (Nat.cast_nonneg (α := ℝ) r)
  nlinarith [Nat.cast_nonneg (α := ℝ) B.guards, Nat.cast_nonneg (α := ℝ) r]

theorem SourceForcingPrefixCapacity.suffixFactor_one_le (B : SourceForcingPrefixCapacity) :
    1 ≤ B.suffixFactor := by
  unfold SourceForcingPrefixCapacity.suffixFactor
  linarith [Nat.cast_nonneg (α := ℝ) B.guards]

structure PrimeForcingRankNumerics (r d : ℕ) (κ a : ℝ) (L W : List ℝ → ℝ) where
  bands : ℕ
  ε : ℝ
  main :
    let η := a / (100 * (κ + 1))
    let c₀ := η / (100 * (r : ℝ))
    let a₀ := a - η / (4 * (d : ℝ))
    let ν := (d : ℝ) * a - η
    let b := ((d : ℝ) + 1) * a
    0 < c₀ ∧ c₀ < a₀ ∧ c₀ < b ∧ a₀ ≤ a ∧ (κ + 1) * η < a / 8 ∧ 2 * a < 1 ∧
    0 < ε ∧ ε < c₀ ∧ ε < a / (16 * ((r : ℝ) + 1)) ∧ ε < a₀ ∧ ε < 2 * a ∧
    0 < ν ∧ ν < 1 ∧ 0 < 1 - (d : ℝ) * a₀ ∧ mainRowBandExponent ε ε bands = 1 - ε ∧
    ε + (r : ℝ) * (ε + ε) + (r : ℝ) * ε < (d : ℝ) * a₀ - ν
  stages : List ℝ
  stages_length : stages.length = r + 1
  densityLimit : ℝ
  density_pos : 0 < densityLimit
  density_aperture : densityLimit ≤ a / 8
  density_mode : densityLimit ≤ (a / (100 * (κ + 1))) / (100 * (r : ℝ))
  source :
    let B := sourceForcingCapacity r bands L W
    let cost := fun pre => (B pre).stageCost r
    adaptiveScheduleCost cost [] stages < a / (16 * ((r : ℝ) + 1)) ∧
    adaptiveScheduleCost cost [] stages < ε / 4 ∧
    ∀ p ≤ densityLimit, ∀ (pre : List ℝ) (η : ℝ) (post : List ℝ), stages = pre ++ η :: post →
      let suffix := adaptiveScheduleCost cost (pre ++ [η]) post
      0 < η ∧ η ≤ 2 * a ∧ 0 ≤ suffix ∧
      (B pre).suffixFactor * suffix < min (min a ε) η / (100 * ((r : ℝ) + 1)) ∧
      (B pre).suffixFactor * p < η / (100 * ((r : ℝ) + 1))

namespace PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {L W : List ℝ → ℝ}

noncomputable def terminalCapacity (R : PrimeForcingRankNumerics r d κ a L W) :
    SourceForcingPrefixCapacity := sourceForcingCapacity r R.bands L W R.stages

noncomputable def profileCost (R : PrimeForcingRankNumerics r d κ a L W) : ℝ :=
  ((r * R.terminalCapacity.maskCap r R.bands (r + 1) : ℕ) : ℝ)

theorem profileCost_nonneg (R : PrimeForcingRankNumerics r d κ a L W) : 0 ≤ R.profileCost :=
  Nat.cast_nonneg _

theorem terminal_profile_margin (R : PrimeForcingRankNumerics r d κ a L W)
    {Cp p exponent : ℝ} (hp : 0 ≤ p) (hcost : R.profileCost ≤ Cp) (hexp : Cp * p < exponent) :
    ((r * R.terminalCapacity.maskCap r R.bands (r + 1) : ℕ) : ℝ) * p < exponent :=
  (mul_le_mul_of_nonneg_right hcost hp).trans_lt hexp

end PrimeForcingRankNumerics

theorem exists_prime_forcing_rank_numerics {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r)
    (L W : List ℝ → ℝ) {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a)
    (hsmall : 100 * (10 * (r : ℝ) + 3) * a < 1) :
    Nonempty (PrimeForcingRankNumerics r d κ a L W) := by
  obtain ⟨hc₀, hca₀, hcb, ha₀, hgap, ha₂, bands, ε, hε, _, hεc, hεloss, hεa₀, hεa,
    hν, hν₁, hrem, htop, hmargin⟩ :=
    exists_forcing_main_band_scales hr hd hdr ha hκ (show (0 : ℝ) < 1 by norm_num) hsmall
  let B := sourceForcingCapacity r bands L W
  obtain ⟨stages, cap, hdepth, hcap, hcapA, hcapC, _, hsum, hsumE, hstage⟩ :=
    exists_forcing_source_prefix_reserve r (r + 1)
      (fun pre => (B pre).stageCost r) (fun pre => (B pre).suffixFactor)
      (fun pre => (B pre).stageCost_one_le r) (fun pre => (B pre).suffixFactor_one_le)
      ha hε hc₀ (show (0 : ℝ) < 1 by norm_num)
  exact ⟨⟨bands, ε, ⟨hc₀, hca₀, hcb, ha₀, hgap, ha₂, hε, hεc, hεloss, hεa₀, hεa, hν, hν₁, hrem, htop,
    hmargin⟩, stages, hdepth, cap, hcap, hcapA, hcapC, hsum, hsumE, hstage⟩⟩

/-- Every phase rank uses the same bound on profile cost and the same positive density limit. -/
def PrimeForcingSourceReady (r : ℕ) (L W : List ℝ → ℝ) (κ a Cp pLimit : ℝ) : Prop :=
  ∀ i : Fin r, ∃ R : PrimeForcingRankNumerics r (i.val + 1) κ a L W,
    R.profileCost ≤ Cp ∧ pLimit ≤ R.densityLimit

theorem exists_prime_forcing_source_ready {r : ℕ} (hr : 1 ≤ r) (L W : List ℝ → ℝ)
    {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hsmall : 100 * (10 * (r : ℝ) + 3) * a < 1) :
    ∃ Cp pLimit : ℝ, 0 ≤ Cp ∧ 0 < pLimit ∧ pLimit ≤ a / 8 ∧
      PrimeForcingSourceReady r L W κ a Cp pLimit := by
  let ready (i : Fin r) (Ci pi : ℝ) : Prop :=
    ∃ R : PrimeForcingRankNumerics r (i.val + 1) κ a L W, R.profileCost = Ci ∧ R.densityLimit = pi
  have hready (i : Fin r) : ∃ Ci pi : ℝ, 0 ≤ Ci ∧ 0 < pi ∧ ready i Ci pi := by
    obtain ⟨R⟩ := exists_prime_forcing_rank_numerics hr (by omega : 1 ≤ i.val + 1)
      (Nat.succ_le_of_lt i.isLt) L W hκ ha hsmall
    exact ⟨R.profileCost, R.densityLimit, R.profileCost_nonneg, R.density_pos, R, rfl, rfl⟩
  obtain ⟨Cp, pLimit, hCp, hp, hR⟩ := exists_common_forcing_forecast_cost ready hready
  refine ⟨Cp, min pLimit (a / 8), hCp, lt_min hp (by positivity), min_le_right _ _, ?_⟩
  intro i
  obtain ⟨Ci, pi, _, _, ⟨R, rfl, rfl⟩, hCost, hDensity⟩ := hR i
  exact ⟨R, hCost, (min_le_left _ _).trans hDensity⟩

/-- Select a recurring mesh after the log certificate and curvature exponents have been fixed. -/
theorem prime_spectral_forcing_selection_of_source_ready {r degree : ℕ} (hr : 1 ≤ r)
    (p : Fin r → ℕ) (ref : Fin r) {cSpeed cLog κ C L aCap : ℝ}
    (hreserve : PrimeSpectralReservation p ref cSpeed degree)
    (hsep : PrimeLogSeparation p cLog κ) (hκ : 0 ≤ κ)
    (hC : 10 < C) (hL : 0 ≤ L) (haCap : 0 < aCap)
    (low high : List ℝ → ℝ) :
    ∃ (h H : ℝ) (j : Fin (r * r + 1)),
      let τ := spectralGridCenter r j
      let ℓ := spectralGridHalfWidth r
      0 < h ∧ h < H ∧ 1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
      ∃ run : PrimeForcingForecast r degree C L aCap H τ ℓ
          (fun a Cp pLimit => PrimeLogSeparation p cLog κ ∧ PrimeForcingSourceReady r low high κ a Cp pLimit),
        run.budget.p ≤ run.budget.a / 8 ∧
        h ≤ run.budget.lowerHeightCap ∧ h ≤ run.budget.μ ∧ h < τ * run.budget.p ∧
        ∃ᶠ n : ℕ in atTop,
          Nonempty (PrimeSpectralMeshFrame (spectralReciprocals p) ref
            (spectralDyadic n) h H τ ℓ run.budget.μ (h * degree + run.budget.μ) cSpeed) := by
  apply prime_spectral_forcing_selection_of_numerical_reservation p ref hreserve hC hL haCap
    (fun _ _ _ a Cp pLimit => PrimeLogSeparation p cLog κ ∧ PrimeForcingSourceReady r low high κ a Cp pLimit)
  intro H hH j a ha haCap hsmall
  obtain ⟨Cp,pLimit,hCp,hp,hpA,hready⟩ := exists_prime_forcing_source_ready hr low high hκ ha hsmall
  exact ⟨Cp,pLimit,hCp,hp,hpA,hsep,hready⟩

end Erdos269Proof

end

/- Inlined local module SourceForcingForecastStageScales. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Scalar bounds for the clock, guard radii, amplification and stopped-chart labels. -/
namespace Erdos269Proof

/-- The parent guard sees the current clock offsets as well as the future suffix. -/
theorem sourceForcing_parent_shift_power (r : ℕ) {Y η U M scale shift slots step : ℝ}
    (hY : 1 ≤ Y) (hη : 0 ≤ η) (hfive : 5 ≤ Y ^ η)
    (hM : 0 ≤ M) (hscale : 0 ≤ scale) (hshift : 0 ≤ shift) (hslots : 0 ≤ slots) (hstep : 0 ≤ step)
    (hU : U ≤ Y ^ η) (hMb : M ≤ Y ^ η) (hscaleb : scale ≤ Y ^ η)
    (hshiftb : shift ≤ Y ^ η) (hslotsb : slots ≤ Y ^ η)
    (hstepb : step ≤ Y ^ ((6 * (r : ℝ) + 1) * η)) :
    U + 2 * M * (shift + scale * slots * step) ≤ Y ^ (8 * ((r : ℝ) + 1) * η) := by
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  let A := Y ^ ((6 * (r : ℝ) + 3) * η)
  have hA : Y ^ η ≤ A := Real.rpow_le_rpow_of_exponent_le hY (by nlinarith only [hr, hη, mul_nonneg hr hη])
  have hproduct : scale * slots * step ≤ A := by
    calc
      _ ≤ (Y ^ η * Y ^ η) * Y ^ ((6 * (r : ℝ) + 1) * η) := by gcongr
      _ = A := by
        unfold A
        rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]
        congr 1
        ring
  have hsum : shift + scale * slots * step ≤ 2 * A := by linarith only [hshiftb.trans hA, hproduct]
  have hsum₀ : 0 ≤ shift + scale * slots * step := by positivity
  let B := Y ^ ((6 * (r : ℝ) + 4) * η)
  have hB : Y ^ η ≤ B := Real.rpow_le_rpow_of_exponent_le hY (by nlinarith only [hr, hη, mul_nonneg hr hη])
  have hBmul : Y ^ η * A = B := by
    unfold A B
    rw [← Real.rpow_add hYp]
    congr 1
    ring
  have hV : 2 * M * (shift + scale * slots * step) ≤ 4 * B := by
    have h := mul_le_mul hMb hsum hsum₀ (Real.rpow_nonneg hYp.le _)
    nlinarith only [h, hBmul]
  calc
    _ ≤ 5 * B := by linarith only [hU.trans hB, hV]
    _ ≤ Y ^ η * B := mul_le_mul_of_nonneg_right hfive (Real.rpow_nonneg hYp.le _)
    _ ≤ _ := by
      unfold B
      rw [← Real.rpow_add hYp]
      exact Real.rpow_le_rpow_of_exponent_le hY (by nlinarith only [hη, mul_nonneg hr hη])

namespace SourceForcingPrefixCapacity

theorem guard_rung_power (B : SourceForcingPrefixCapacity) (r count : ℕ)
    (hcount : count ≤ B.guards) {Y η offsetTerm V K : ℝ}
    (hY : 1 ≤ Y) (hη : 0 ≤ η) (hc : 0 ≤ offsetTerm) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hconstant : offsetTerm ≤ Y ^ η) (hVbound : V ≤ Y ^ (8 * ((r : ℝ) + 1) * η))
    (hKbound : K ≤ Y ^ η) :
    (offsetTerm * V * K) ^ count ≤ Y ^ (B.radiusCost r * η) := by
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hmul : offsetTerm * V * K ≤ Y ^ ((8 * ((r : ℝ) + 1) + 2) * η) := by
    calc
      _ ≤ (Y ^ η * Y ^ (8 * ((r : ℝ) + 1) * η)) * Y ^ η := by gcongr
      _ = _ := by rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]; congr 1 <;> ring
  apply (pow_le_pow_left₀ (by positivity) hmul count).trans
  rw [← Real.rpow_mul_natCast hYp.le]
  apply Real.rpow_le_rpow_of_exponent_le hY
  have hF : (count : ℝ) ≤ (B.guards : ℝ) + 1 := by exact_mod_cast hcount.trans (Nat.le_succ _)
  have hr : 8 * ((r : ℝ) + 1) + 2 ≤ 16 * ((r : ℝ) + 1) := by
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hbound := mul_le_mul hr hF (Nat.cast_nonneg (α := ℝ) count)
    (show 0 ≤ 16 * ((r : ℝ) + 1) by positivity)
  have hmul := mul_le_mul_of_nonneg_right hbound hη
  unfold radiusCost
  nlinarith only [hmul]

theorem clock_and_guard_cost_le (B : SourceForcingPrefixCapacity) (r : ℕ) :
    B.radiusCost r + B.radiusCost r + B.radiusCost r + (8 * ((r : ℝ) + 1)) ≤ B.stageCost r := by
  have hrad : 0 ≤ B.radiusCost r := by unfold radiusCost; positivity
  unfold stageCost
  linarith [Nat.cast_nonneg (α := ℝ) r]

end SourceForcingPrefixCapacity

namespace PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {L W : List ℝ → ℝ}

/-- The leaf labels fit the small return multiplier and the Cramer training margin. -/
theorem stopped_label_exponents (R : PrimeForcingRankNumerics r d κ a L W) {p η : ℝ}
    (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit) (pre post : List ℝ)
    (hstage : R.stages = pre ++ η :: post) :
    let B := sourceForcingCapacity r R.bands L W
    let suffix := adaptiveScheduleCost (fun pre => (B pre).stageCost r) (pre ++ [η]) post
    0 < η ∧ 0 ≤ suffix ∧ p < η / (100 * ((r : ℝ) + 1)) ∧ suffix < η / (100 * ((r : ℝ) + 1)) ∧
      suffix + p < η / 40 ∧ -η / 2 + p + 4 * suffix < 0 ∧
      (r : ℝ) * ((r : ℝ) + 1) * (2 * p) + (5 * (r : ℝ) + 1) * η ≤ (6 * (r : ℝ) + 1) * η := by
  intro B suffix
  obtain ⟨hη, _, hs₀, hweighted, hweightedp⟩ := R.source.2.2 p hp pre η post hstage
  have hfactor := (B pre).suffixFactor_one_le
  have hF : 0 < 100 * ((r : ℝ) + 1) := by positivity
  have hs : suffix < η / (100 * ((r : ℝ) + 1)) :=
    (le_mul_of_one_le_left hs₀ hfactor).trans_lt
      (hweighted.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) hF.le))
  have hplt : p < η / (100 * ((r : ℝ) + 1)) :=
    (le_mul_of_one_le_left hp₀ hfactor).trans_lt hweightedp
  have hsmall : η / (100 * ((r : ℝ) + 1)) ≤ η / 100 :=
    div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hc : 100 * ((r : ℝ) + 1) * p < η := by
    simpa only [mul_comm p (100 * ((r : ℝ) + 1))] using (lt_div_iff₀ hF).mp hplt
  have hc' : ((r : ℝ) + 1) * (2 * p) ≤ η := by
    have hn := mul_nonneg (show 0 ≤ (r : ℝ) + 1 by positivity) hp₀
    nlinarith only [hc, hn]
  have hclock := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℝ) r)
  exact ⟨hη, hs₀, hplt, hs, by linarith, by linarith, by nlinarith only [hclock]⟩

end PrimeForcingRankNumerics

end Erdos269Proof

end

/- Inlined local module SourceStageSuffixCaps. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Bound every prospective label before any of the corresponding clocks are chosen. -/
namespace Erdos269Proof

structure SourceStageStepBounds where
  amp : ℤ
  slots : ℕ
  step : ℤ
  amp_pos : 0 < amp
  step_nonneg : 0 ≤ step

def sourceStageSuffixCaps : List SourceStageStepBounds → ℤ × ℤ
  | [] => (1, 0)
  | f :: tail =>
    let C := sourceStageSuffixCaps tail
    (f.amp * C.1, C.2 + C.1 * ((f.slots : ℤ) * f.step))

theorem sourceStage_suffix_caps_pos (forecast : List SourceStageStepBounds) :
    1 ≤ (sourceStageSuffixCaps forecast).1 ∧ 0 ≤ (sourceStageSuffixCaps forecast).2 := by
  induction forecast with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons f tail ih =>
    refine ⟨?_, ?_⟩
    · change 1 ≤ f.amp * (sourceStageSuffixCaps tail).1
      exact one_le_mul_of_one_le_of_one_le (by have h := f.amp_pos; omega) ih.1
    · change 0 ≤ (sourceStageSuffixCaps tail).2 +
        (sourceStageSuffixCaps tail).1 * ((f.slots : ℤ) * f.step)
      exact add_nonneg ih.2 (mul_nonneg (by omega) (mul_nonneg (Int.natCast_nonneg f.slots) f.step_nonneg))

theorem sourceStage_suffix_caps_step (forecast : List SourceStageStepBounds) {i : ℕ}
    (hi : i < forecast.length) :
    let f := forecast[i]
    let old := sourceStageSuffixCaps (forecast.drop i)
    let later := sourceStageSuffixCaps (forecast.drop (i + 1))
    f.amp * later.1 = old.1 ∧ later.2 + later.1 * ((f.slots : ℤ) * f.step) = old.2 := by
  dsimp only
  rw [List.drop_eq_getElem_cons hi]
  exact ⟨rfl, rfl⟩

theorem sourceStage_suffix_caps_subset_step (forecast : List SourceStageStepBounds) {i actual : ℕ}
    (hi : i < forecast.length) (ha : actual ≤ forecast[i].slots) :
    let f := forecast[i]
    let old := sourceStageSuffixCaps (forecast.drop i)
    let later := sourceStageSuffixCaps (forecast.drop (i + 1))
    later.2 + later.1 * ((actual : ℤ) * f.step) ≤ old.2 := by
  intro f old later
  rw [← (sourceStage_suffix_caps_step forecast hi).2]
  have hpos : 1 ≤ later.1 := (sourceStage_suffix_caps_pos (forecast.drop (i + 1))).1
  have hac : (actual : ℤ) ≤ f.slots := by exact_mod_cast ha
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hac f.step_nonneg) (zero_le_one.trans hpos))

theorem sourceStage_suffix_caps_cons_sum (f : SourceStageStepBounds)
    (tail : List SourceStageStepBounds) :
    (((sourceStageSuffixCaps (f :: tail)).1 + (sourceStageSuffixCaps (f :: tail)).2 : ℤ) : ℝ) ≤
      (1 + (f.amp : ℝ) + (f.slots : ℝ) * (f.step : ℝ)) *
        (((sourceStageSuffixCaps tail).1 + (sourceStageSuffixCaps tail).2 : ℤ) : ℝ) := by
  have h := sourceStage_suffix_caps_pos tail
  let A : ℝ := (sourceStageSuffixCaps tail).1
  let H : ℝ := (sourceStageSuffixCaps tail).2
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact_mod_cast (zero_le_one.trans h.1)
  have hH : 0 ≤ H := by
    dsimp only [H]
    exact_mod_cast h.2
  have ha : 0 ≤ (f.amp : ℝ) := by exact_mod_cast f.amp_pos.le
  have he : 0 ≤ (f.slots : ℝ) * (f.step : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast f.step_nonneg)
  simp only [sourceStageSuffixCaps, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  change (f.amp : ℝ) * A + (H + A * ((f.slots : ℝ) * (f.step : ℝ))) ≤
    (1 + (f.amp : ℝ) + (f.slots : ℝ) * (f.step : ℝ)) * (A + H)
  nlinarith only [hA, mul_nonneg ha hH, mul_nonneg he hH]

theorem sourceStage_suffix_caps_power {Y : ℝ} (hY : 0 < Y)
    (forecast : List SourceStageStepBounds) (cost : SourceStageStepBounds → ℝ)
    (hcost : ∀ f ∈ forecast, 1 + (f.amp : ℝ) + (f.slots : ℝ) * (f.step : ℝ) ≤ Y ^ cost f) :
    let C := sourceStageSuffixCaps forecast
    ((C.1 + C.2 : ℤ) : ℝ) ≤ Y ^ (forecast.map cost).sum := by
  dsimp only
  induction forecast with
  | nil => simp [sourceStageSuffixCaps]
  | cons f tail ih =>
    have ht := ih (fun e he => hcost e (List.mem_cons_of_mem f he))
    have hf := hcost f List.mem_cons_self
    have hpos := sourceStage_suffix_caps_pos tail
    have hsum : 0 ≤ (((sourceStageSuffixCaps tail).1 + (sourceStageSuffixCaps tail).2 : ℤ) : ℝ) :=
      by exact_mod_cast (show 0 ≤ (sourceStageSuffixCaps tail).1 + (sourceStageSuffixCaps tail).2 by omega)
    refine (sourceStage_suffix_caps_cons_sum f tail).trans ?_
    simp only [List.map_cons, List.sum_cons, Real.rpow_add hY]
    exact mul_le_mul hf ht hsum (Real.rpow_nonneg hY.le _)

end Erdos269Proof

end

/- Inlined local module SourceStageCommonChamber. -/
section


/-! A single shortened tube and amplifier for every active chart in a source stage. -/
namespace Erdos269Proof

open scoped BigOperators

section CommonChamber

variable {J R : Type*} [Fintype J] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {rows : J → Type*} [∀ j, Fintype (rows j)] [∀ j, DecidableEq (rows j)]
  {rank : J → ℕ}

noncomputable def sourceStageRosterGuards
    (normal : ∀ j, rows j → (Fin (rank j) → ℝ) →L[ℝ] ℝ)
    (forms : ∀ j, rows j → SourceChamberForm P) : Finset (SourceChamberForm P) := by
  classical
  exact (Finset.univ : Finset J).biUnion fun j => sourceVertexGuards (normal j) (forms j)

theorem sourceStage_roster_guards_contains
    (normal : ∀ j, rows j → (Fin (rank j) → ℝ) →L[ℝ] ℝ)
    (forms : ∀ j, rows j → SourceChamberForm P) (j : J) :
    sourceVertexGuards (normal j) (forms j) ⊆ sourceStageRosterGuards normal forms := by
  classical
  intro g hg
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩

theorem sourceStage_roster_guards_card
    (normal : ∀ j, rows j → (Fin (rank j) → ℝ) →L[ℝ] ℝ)
    (forms : ∀ j, rows j → SourceChamberForm P) (rowCap : ℕ)
    (hrows : ∀ j, Fintype.card (rows j) ≤ rowCap) :
    (sourceStageRosterGuards normal forms).card ≤ Fintype.card J * (2 ^ rowCap * rowCap) := by
  classical
  unfold sourceStageRosterGuards
  apply Finset.card_biUnion_le_card_mul
  intro j _
  exact (sourceVertexGuards_card (normal j) (forms j)).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hrows j)) (hrows j))

structure SourceStageCommonChamber (guards : Finset (SourceChamberForm P))
    (timeCap phaseCap V M K : ℝ) where
  timeRadius : ℝ
  phaseRadius : ℝ
  amplifier : ℕ
  time_pos : 0 < timeRadius
  phase_pos : 0 < phaseRadius
  time_bounds : timeCap / (2048 * V * K) ^ guards.card ≤ timeRadius ∧ timeRadius ≤ timeCap
  phase_bounds : phaseCap / (2048 * V * K) ^ guards.card ≤ phaseRadius ∧ phaseRadius ≤ phaseCap
  amplifier_bounds : 1 ≤ amplifier ∧ (amplifier : ℝ) ≤ (129 * M * V) ^ guards.card
  choices : ∀ g ∈ guards, g.own ≠ 0 →
    (g.timeAmplitude timeRadius ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.timeAmplitude timeRadius) ∧
    (g.phaseAmplitude phaseRadius ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.phaseAmplitude phaseRadius) ∧
    ((amplifier : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨
      4 * |g.own| * V ≤ (amplifier : ℝ) * |g.scale|)

theorem sourceStage_choose_common_chamber (guards : Finset (SourceChamberForm P))
    {T W V M K : ℝ} (hT : 0 < T) (hW : 0 < W) (hV : 1 ≤ V) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    Nonempty (SourceStageCommonChamber guards T W V M K) := by
  obtain ⟨t, w, a, ht, hw, ha, hc⟩ := sourceChamber_forms_choices_bounded guards hT hW hV hM hK
  have hq : 0 < 2048 * V * K := by positivity
  exact ⟨⟨t, w, a, (div_pos hT (pow_pos hq _)).trans_le ht.1,
    (div_pos hW (pow_pos hq _)).trans_le hw.1, ht, hw, ha, hc⟩⟩

theorem sourceStage_choose_roster_chamber
    (normal : ∀ j, rows j → (Fin (rank j) → ℝ) →L[ℝ] ℝ)
    (forms : ∀ j, rows j → SourceChamberForm P)
    {T W V M K : ℝ} (hT : 0 < T) (hW : 0 < W) (hV : 1 ≤ V) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    Nonempty (SourceStageCommonChamber (sourceStageRosterGuards normal forms) T W V M K) :=
  sourceStage_choose_common_chamber _ hT hW hV hM hK

namespace SourceStageCommonChamber

variable {guards : Finset (SourceChamberForm P)} {T W V M K : ℝ}
  (chamber : SourceStageCommonChamber guards T W V M K)
  {X : Type*} (time : X → ℝ) (phase : X → P)

def tube : Set X := {x | |time x| ≤ chamber.timeRadius ∧ ‖phase x‖ ≤ chamber.phaseRadius}

def survives (x : X) (m : ℤ) : Prop :=
  ∀ g ∈ guards, g.clear chamber.timeRadius chamber.phaseRadius V chamber.amplifier (time x) (phase x) (m : ℝ)

theorem tube_subset :
    chamber.tube time phase ⊆ {x | |time x| ≤ T ∧ ‖phase x‖ ≤ W} := by
  intro x hx
  exact ⟨hx.1.trans chamber.time_bounds.2, hx.2.trans chamber.phase_bounds.2⟩

theorem scale_choice {g : SourceChamberForm P} (hg : g ∈ guards) (hn : g.own ≠ 0) :
    (chamber.amplifier : ℝ) * |g.scale| ≤ |g.own| / (8 * M) ∨
      4 * |g.own| * V ≤ (chamber.amplifier : ℝ) * |g.scale| :=
  (chamber.choices g hg hn).2.2

theorem clear_or_slab (hV : 1 ≤ V) (hK : 1 ≤ K)
    {g : SourceChamberForm P} (hg : g ∈ guards) (x : X) (m : ℤ) :
    g.clear chamber.timeRadius chamber.phaseRadius V chamber.amplifier (time x) (phase x) (m : ℝ) ∨
      (|g.horizontal (time x) (phase x) + g.scale * ((chamber.amplifier : ℝ) * (m : ℝ))| ≤
        2 * |g.own| * V ∧
        0 < max (g.timeAmplitude chamber.timeRadius) (g.phaseAmplitude chamber.phaseRadius) ∧
        2 * |g.own| * V / max (g.timeAmplitude chamber.timeRadius) (g.phaseAmplitude chamber.phaseRadius) ≤
          1 / (32 * K)) :=
  sourceChamber_clear_or_thin_slab g hV hK (fun h => ⟨(chamber.choices g hg h).1, (chamber.choices g hg h).2.1⟩)

end SourceStageCommonChamber
end CommonChamber

end Erdos269Proof

end

/- Inlined local module SourceStagePlannedBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! One stage's numerical bounds are chosen before its guards or clocks. -/
namespace Erdos269Proof.SourceForcingPrefixCapacity

noncomputable def plannedStep (B : SourceForcingPrefixCapacity) (r bands : ℕ) (Y η : ℝ)
    (hY : 1 ≤ Y) (hη : 0 ≤ η) : SourceStageStepBounds where
  amp := ⌈Y ^ (B.radiusCost r * η)⌉
  slots := B.slots r bands
  step := ⌊Y ^ ((6 * (r : ℝ) + 1) * η)⌋
  amp_pos := by
    have hR : 0 ≤ B.radiusCost r := by unfold radiusCost; positivity
    have hpow := Real.one_le_rpow hY (mul_nonneg hR hη)
    have hpos : (0 : ℝ) < (⌈Y ^ (B.radiusCost r * η)⌉ : ℤ) :=
      zero_lt_one.trans_le (hpow.trans (Int.le_ceil _))
    exact_mod_cast hpos
  step_nonneg := Int.floor_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans hY) _)

theorem plannedStep_label_cost (B : SourceForcingPrefixCapacity) (r bands : ℕ) {Y η : ℝ}
    (hY : 1 ≤ Y) (hη : 0 ≤ η) (hfour : 4 ≤ Y ^ η)
    (hslots : (B.slots r bands : ℝ) ≤ Y ^ η) :
    let f := B.plannedStep r bands Y η hY hη
    1 + (f.amp : ℝ) + (f.slots : ℝ) * (f.step : ℝ) ≤ Y ^ (B.stageCost r * η) := by
  intro f
  let R := B.radiusCost r
  have hYp := zero_lt_one.trans_le hY
  have hR : 0 ≤ R := by dsimp only [R]; unfold radiusCost; positivity
  have hrcap : 6 * (r : ℝ) + 2 ≤ R := by
    dsimp only [R]
    unfold radiusCost
    have hg : 0 ≤ (B.guards : ℝ) := Nat.cast_nonneg _
    nlinarith only [hg, Nat.cast_nonneg (α := ℝ) r, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hg]
  have hRstage : R + 1 ≤ B.stageCost r := by
    dsimp only [R]
    unfold stageCost
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hone : 1 ≤ Y ^ (R * η) := Real.one_le_rpow hY (mul_nonneg hR hη)
  have hamp : (f.amp : ℝ) ≤ Y ^ (R * η) + 1 := (Int.ceil_lt_add_one _).le
  have hstep : (f.step : ℝ) ≤ Y ^ ((6 * (r : ℝ) + 1) * η) := Int.floor_le _
  have hslotStep : (f.slots : ℝ) * (f.step : ℝ) ≤ Y ^ (R * η) := by
    calc
      _ ≤ Y ^ η * Y ^ ((6 * (r : ℝ) + 1) * η) :=
        mul_le_mul hslots hstep (by exact_mod_cast f.step_nonneg) (Real.rpow_nonneg hYp.le _)
      _ = Y ^ ((6 * (r : ℝ) + 2) * η) := by rw [← Real.rpow_add hYp]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (mul_le_mul_of_nonneg_right hrcap hη)
  calc
    _ ≤ 4 * Y ^ (R * η) := by linarith only [hone, hamp, hslotStep]
    _ ≤ Y ^ η * Y ^ (R * η) := mul_le_mul_of_nonneg_right hfour (Real.rpow_nonneg hYp.le _)
    _ = Y ^ ((R + 1) * η) := by rw [← Real.rpow_add hYp]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (mul_le_mul_of_nonneg_right hRstage hη)

theorem plannedStep_guard_parameters (B : SourceForcingPrefixCapacity) (r bands : ℕ)
    {Y η s p : ℝ} (hY : 1 ≤ Y) (hη : 0 ≤ η) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hsmall : s + p ≤ η) (hlarge : 2048 ≤ Y ^ η)
    {M U : ℕ} (hM : 1 ≤ M) (hU : 1 ≤ U)
    (hMY : (2 * M : ℝ) ≤ Y ^ p) (hUY : (U : ℝ) ≤ Y ^ p)
    (later : ℤ × ℤ) (hA : 1 ≤ later.1) (hH : 0 ≤ later.2)
    (hLater : ((later.1 + later.2 : ℤ) : ℝ) ≤ Y ^ s)
    (hslots : (B.slots r bands : ℝ) ≤ Y ^ η)
    {n : ℕ} (hn : n ≤ B.guards) :
    let f := B.plannedStep r bands Y η hY hη
    let V := (U : ℝ) + 2 * M * ((later.2 : ℝ) + (later.1 : ℝ) * f.slots * f.step)
    let E := 2 * (M : ℝ) * (later.1 : ℝ)
    1 ≤ V ∧ 1 ≤ E ∧ E ≤ Y ^ (s + p) ∧
      (129 * E * V) ^ n ≤ (f.amp : ℝ) ∧
      (2048 * V * Y ^ η) ^ n ≤ Y ^ (B.radiusCost r * η) := by
  intro f V E
  have hYp := zero_lt_one.trans_le hY
  have hA1 : 1 ≤ (later.1 : ℝ) := by exact_mod_cast hA
  have hA₀ := zero_le_one.trans hA1
  have hH₀ : 0 ≤ (later.2 : ℝ) := by exact_mod_cast hH
  have hM₁ : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hU₁ : 1 ≤ (U : ℝ) := by exact_mod_cast hU
  have hstep₀ : 0 ≤ (f.step : ℝ) := by exact_mod_cast f.step_nonneg
  have hLater' : (later.1 : ℝ) + (later.2 : ℝ) ≤ Y ^ s := by simpa only [Int.cast_add] using hLater
  have hAe : (later.1 : ℝ) ≤ Y ^ s := (le_add_of_nonneg_right hH₀).trans hLater'
  have hHe : (later.2 : ℝ) ≤ Y ^ s := (le_add_of_nonneg_left hA₀).trans hLater'
  have hpe : Y ^ p ≤ Y ^ η :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hsmall, hs])
  have hse : Y ^ s ≤ Y ^ η :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hsmall, hp])
  have hMb : (M : ℝ) ≤ Y ^ η := by linarith only [hMY.trans hpe, hM₁]
  have hV : 1 ≤ V := by
    have hn : 0 ≤ (2 * M : ℝ) * ((later.2 : ℝ) + (later.1 : ℝ) * f.slots * f.step) := by positivity
    dsimp only [V]
    linarith only [hU₁, hn]
  have hVb : V ≤ Y ^ (8 * ((r : ℝ) + 1) * η) :=
    sourceForcing_parent_shift_power r hY hη (by linarith only [hlarge])
      (Nat.cast_nonneg M) hA₀ hH₀ (Nat.cast_nonneg f.slots) hstep₀ (hUY.trans hpe)
      hMb (hAe.trans hse) (hHe.trans hse) hslots (Int.floor_le _)
  have hE : 1 ≤ E := by
    dsimp only [E]
    nlinarith only [hA1, hM₁, mul_nonneg (sub_nonneg.mpr hA1) (sub_nonneg.mpr hM₁)]
  have hEb : E ≤ Y ^ (s + p) := by
    dsimp only [E]
    rw [Real.rpow_add hYp, mul_comm (Y ^ s)]
    exact mul_le_mul hMY hAe hA₀ (Real.rpow_nonneg hYp.le _)
  have hAmpV : (129 * E * V) ^ n ≤ Y ^ (B.radiusCost r * η) := by
    rw [mul_right_comm]
    exact B.guard_rung_power r n hn hY hη (by norm_num) (zero_le_one.trans hV)
      (zero_le_one.trans hE) (by linarith only [hlarge]) hVb
      (hEb.trans (Real.rpow_le_rpow_of_exponent_le hY hsmall))
  refine ⟨hV, hE, hEb, hAmpV.trans (Int.le_ceil _), ?_⟩
  exact B.guard_rung_power r n hn hY hη (by norm_num) (zero_le_one.trans hV)
    (Real.rpow_nonneg hYp.le _) hlarge hVb le_rfl

end Erdos269Proof.SourceForcingPrefixCapacity

end

/- Inlined local module SourceStagePriorLabelForecast. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Label caps depend on the reserved precisions and their earlier capacities. -/
namespace Erdos269Proof

open Filter

noncomputable def sourceStageLabelPlan (B : List ℝ → SourceForcingPrefixCapacity)
    (bands : List ℝ → ℝ → ℕ) (r : ℕ) (Y : ℝ) (hY : 1 ≤ Y) :
    (history stages : List ℝ) → (∀ η ∈ stages, 0 ≤ η) → List SourceStageStepBounds
  | _, [], _ => []
  | history, η :: stages, hη =>
    (B history).plannedStep r (bands history η) Y η hY (hη η List.mem_cons_self) ::
      sourceStageLabelPlan B bands r Y hY (history ++ [η]) stages
        (fun x hx => hη x (List.mem_cons_of_mem η hx))

theorem sourceStage_labelPlan_length (B : List ℝ → SourceForcingPrefixCapacity)
    (bands : List ℝ → ℝ → ℕ) (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    (history stages : List ℝ) (hη : ∀ η ∈ stages, 0 ≤ η) :
    (sourceStageLabelPlan B bands r Y hY history stages hη).length = stages.length := by
  induction stages generalizing history with
  | nil => rfl
  | cons η tail ih => simp only [sourceStageLabelPlan, List.length_cons, ih]

theorem sourceStage_labelPlan_drop (B : List ℝ → SourceForcingPrefixCapacity)
    (bands : List ℝ → ℝ → ℕ) (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) (history pre post stages : List ℝ)
    (hs : stages = pre ++ post) (hη : ∀ η ∈ stages, 0 ≤ η) (hPost : ∀ η ∈ post, 0 ≤ η) :
    (sourceStageLabelPlan B bands r Y hY history stages hη).drop pre.length =
      sourceStageLabelPlan B bands r Y hY (history ++ pre) post hPost := by
  subst stages
  induction pre generalizing history with
  | nil => simp
  | cons η pre ih =>
    have hEq : (history ++ [η]) ++ pre = history ++ η :: pre := by simp
    simp only [List.cons_append, sourceStageLabelPlan, List.length_cons, List.drop_succ_cons]
    rw [ih, hEq]

theorem eventually_sourceStage_label_plan_local (B : List ℝ → SourceForcingPrefixCapacity)
    (bands : List ℝ → ℝ → ℕ) (r : ℕ) (history stages : List ℝ)
    (hη : ∀ η ∈ stages, 0 < η) :
    ∀ᶠ Y : ℝ in atTop, ∀ (pre : List ℝ) (η : ℝ) (post : List ℝ), stages = pre ++ η :: post →
      2048 ≤ Y ^ η ∧ ((B (history ++ pre)).slots r (bands (history ++ pre) η) : ℝ) ≤ Y ^ η := by
  induction stages generalizing history with
  | nil =>
    exact Eventually.of_forall (by intro Y pre η post h; have := congrArg List.length h; simp at this)
  | cons x tail ih =>
    have hx := hη x List.mem_cons_self
    have hhead := (tendsto_rpow_atTop hx).eventually
      (eventually_ge_atTop (max 2048 (((B history).slots r (bands history x) : ℕ) : ℝ)))
    have htail := ih (history ++ [x]) (fun η h => hη η (List.mem_cons_of_mem x h))
    filter_upwards [hhead, htail] with Y hhead htail
    intro pre η post h
    cases pre with
    | nil =>
      have he := List.cons.inj h
      have he' := he.1
      subst η
      simp only [List.append_nil]
      exact ⟨(le_max_left _ _).trans hhead, (le_max_right _ _).trans hhead⟩
    | cons y pre =>
      have he := List.cons.inj h
      simpa only [← he.1, List.append_assoc, List.singleton_append] using htail pre η post he.2

theorem sourceStage_label_plan_power (B : List ℝ → SourceForcingPrefixCapacity)
    (bands : List ℝ → ℝ → ℕ) (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    (history stages : List ℝ) (hη : ∀ η ∈ stages, 0 ≤ η)
    (hlocal : ∀ (pre : List ℝ) (η : ℝ) (post : List ℝ), stages = pre ++ η :: post →
      4 ≤ Y ^ η ∧ ((B (history ++ pre)).slots r (bands (history ++ pre) η) : ℝ) ≤ Y ^ η) :
    let C := sourceStageSuffixCaps (sourceStageLabelPlan B bands r Y hY history stages hη)
    ((C.1 + C.2 : ℤ) : ℝ) ≤ Y ^ adaptiveScheduleCost (fun pre => (B pre).stageCost r) history stages := by
  dsimp only
  have hYp := zero_lt_one.trans_le hY
  induction stages generalizing history with
  | nil => simp [sourceStageLabelPlan, sourceStageSuffixCaps, adaptiveScheduleCost]
  | cons η stages ih =>
    let H := history ++ [η]
    let f := (B history).plannedStep r (bands history η) Y η hY (hη η List.mem_cons_self)
    let tail := sourceStageLabelPlan B bands r Y hY H stages
      (fun x hx => hη x (List.mem_cons_of_mem η hx))
    have hhead := hlocal [] η stages rfl
    simp only [List.append_nil] at hhead
    have hf := (B history).plannedStep_label_cost r (bands history η) hY
      (hη η List.mem_cons_self) hhead.1 hhead.2
    have ht := ih H (fun x hx => hη x (List.mem_cons_of_mem η hx)) (by
      intro pre x post h
      simpa only [H, List.append_assoc, List.singleton_append] using
        hlocal (η :: pre) x post (by rw [List.cons_append, ← h]))
    change (((sourceStageSuffixCaps (f :: tail)).1 + (sourceStageSuffixCaps (f :: tail)).2 : ℤ) : ℝ) ≤ _
    have hC := sourceStage_suffix_caps_pos tail
    have hC₀ : 0 ≤ (((sourceStageSuffixCaps tail).1 + (sourceStageSuffixCaps tail).2 : ℤ) : ℝ) := by
      exact_mod_cast (add_nonneg (zero_le_one.trans hC.1) hC.2)
    refine (sourceStage_suffix_caps_cons_sum f tail).trans ?_
    rw [adaptiveScheduleCost, Real.rpow_add hYp]
    exact mul_le_mul hf ht hC₀ (Real.rpow_nonneg hYp.le _)

end Erdos269Proof

end

/- Inlined local module SourceStageRankLabelPlan. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Actual suffix caps and selected amplifier products use the same reserved list. -/
namespace Erdos269Proof

open Filter

namespace PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high)

theorem precision_pos (η : ℝ) (hη : η ∈ R.stages) : 0 < η := by
  obtain ⟨pre, post, heq⟩ := List.append_of_mem hη
  exact (R.source.2.2 0 R.density_pos.le pre η post heq).1

noncomputable def labelPlan (Y : ℝ) (hY : 1 ≤ Y) : List SourceStageStepBounds :=
  sourceStageLabelPlan (sourceForcingCapacity r R.bands low high)
    (fun history η => sourceForcingWidthBands (low history) (high history) η)
    r Y hY [] R.stages (fun η hη => (R.precision_pos η hη).le)

theorem labelPlan_length (Y : ℝ) (hY : 1 ≤ Y) : (R.labelPlan Y hY).length = r + 1 := by
  rw [labelPlan, sourceStage_labelPlan_length, R.stages_length]

theorem labelPlan_at {Y : ℝ} (hY : 1 ≤ Y) (pre post : List ℝ) {η : ℝ}
    (hstage : R.stages = pre ++ η :: post) (hi : pre.length < (R.labelPlan Y hY).length) :
    let B := sourceForcingCapacity r R.bands low high pre
    let hη := R.precision_pos η (by rw [hstage]; exact List.mem_append.mpr (Or.inr List.mem_cons_self))
    (R.labelPlan Y hY)[pre.length] =
      B.plannedStep r (sourceForcingWidthBands (low pre) (high pre) η) Y η hY hη.le := by
  intro B hη
  have hPos : ∀ x ∈ η :: post, 0 ≤ x := fun x hx =>
    (R.precision_pos x (by rw [hstage]; exact List.mem_append.mpr (Or.inr hx))).le
  have hD := sourceStage_labelPlan_drop (sourceForcingCapacity r R.bands low high)
    (fun history η => sourceForcingWidthBands (low history) (high history) η)
    r hY [] pre (η :: post) R.stages hstage (fun x hx => (R.precision_pos x hx).le) hPos
  have hEq := congrArg (fun xs : List SourceStageStepBounds => xs[0]?) hD
  simp only [List.getElem?_drop, Nat.add_zero, List.nil_append,
    sourceStageLabelPlan, List.getElem?_cons_zero] at hEq
  change (R.labelPlan Y hY)[pre.length]? =
    some (B.plannedStep r (sourceForcingWidthBands (low pre) (high pre) η) Y η hY hη.le) at hEq
  simpa only [getElem?_pos, hi, Option.some.injEq] using hEq

theorem eventually_labelPlan_suffix :
    ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y,
      let B := sourceForcingCapacity r R.bands low high
      (∀ (pre : List ℝ) (η : ℝ) (post : List ℝ), R.stages = pre ++ η :: post →
        2048 ≤ Y ^ η ∧ ((B pre).slots r (sourceForcingWidthBands (low pre) (high pre) η) : ℝ) ≤ Y ^ η) ∧
      ∀ pre post : List ℝ, R.stages = pre ++ post →
        let C := sourceStageSuffixCaps ((R.labelPlan Y hY).drop pre.length)
        ((C.1 + C.2 : ℤ) : ℝ) ≤ Y ^ adaptiveScheduleCost (fun pre => (B pre).stageCost r) pre post := by
  let B := sourceForcingCapacity r R.bands low high
  let bands := fun pre η => sourceForcingWidthBands (low pre) (high pre) η
  filter_upwards [eventually_sourceStage_label_plan_local B bands r [] R.stages R.precision_pos] with Y hLocal
  intro hY
  dsimp only
  refine ⟨?_, ?_⟩
  · intro pre η post heq
    simpa only [List.nil_append] using hLocal pre η post heq
  · intro pre post heq
    dsimp only [labelPlan]
    have hη : ∀ x ∈ post, 0 ≤ x := fun x hx =>
      (R.precision_pos x (by rw [heq]; exact List.mem_append.mpr (Or.inr hx))).le
    rw [sourceStage_labelPlan_drop _ _ _ _ [] pre post R.stages heq _ hη, List.nil_append]
    apply sourceStage_label_plan_power B bands r hY pre post hη
    intro bef η aft ht
    have he : R.stages = (pre ++ bef) ++ η :: aft := by rw [heq, ht, List.append_assoc]
    obtain ⟨hlarge, hslots⟩ := hLocal (pre ++ bef) η aft he
    exact ⟨by linarith only [hlarge], by simpa only [List.nil_append] using hslots⟩

end PrimeForcingRankNumerics

theorem sourceStage_scale_from_planned_suffix (forecast : List SourceStageStepBounds)
    (amp : ℕ → ℤ) (M : ℕ) {μ : ℤ} (hμ : μ ≤ 2 * M)
    (ha : ∀ i : Fin forecast.length, 0 ≤ amp i ∧ amp i ≤ forecast[i].amp) :
    let stages := forecast.length
    let scale (i : ℕ) := 2 * (M : ℤ) * (sourceStageSuffixCaps (forecast.drop i)).1
    sourceStageInitialScale amp stages μ ≤ scale 0 ∧
      ∀ i < stages, sourceStageFactorScale amp stages μ i ≤ scale (i + 1) := by
  intro stages scale
  have hnonneg (i : ℕ) (hi : i < stages) : 0 ≤ amp i := (ha ⟨i, hi⟩).1
  have hstep (i : ℕ) (hi : i < stages) : amp i * scale (i + 1) ≤ scale i := by
    have hpos := (sourceStage_suffix_caps_pos (forecast.drop (i + 1))).1
    have hf := (sourceStage_suffix_caps_step forecast hi).1
    dsimp only [scale]
    calc
      _ = (2 * (M : ℤ)) * (amp i * (sourceStageSuffixCaps (forecast.drop (i + 1))).1) := by ring
      _ ≤ (2 * (M : ℤ)) * (forecast[i].amp * (sourceStageSuffixCaps (forecast.drop (i + 1))).1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha ⟨i, hi⟩).2 (zero_le_one.trans hpos))
          (by positivity)
      _ = _ := by rw [hf]
  have hCap : μ ≤ scale stages := by
    dsimp only [scale, stages]
    simpa only [List.drop_length, sourceStageSuffixCaps, mul_one] using hμ
  exact ⟨sourceStageInitialScale_le_of_caps amp scale hnonneg hstep hCap,
    fun i hi => sourceStageFactorScale_le_of_caps amp scale hnonneg hstep hCap hi⟩

end Erdos269Proof

end

/- Inlined local module SourceForcingForecastProfilePower. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The forecast density cost funds the terminal profile uniformly in the short labels. -/
namespace Erdos269Proof

open Filter

private theorem sourceForcingPrefixCapacity_bounds (r mainBands : ℕ) (L W : List ℝ → ℝ)
    (history more : List ℝ) (B : SourceForcingPrefixCapacity) :
    let after := sourceForcingPrefixCapacity r mainBands L W history more B
    B.rows ≤ after.rows ∧ B.frozen ≤ after.frozen ∧
      B.maxSlots ≤ after.maxSlots ∧ B.maxArity ≤ after.maxArity := by
  induction more generalizing history B with
  | nil => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons η more ih =>
    let next := B.extend r (sourceForcingWidthBands (L history) (W history) η)
    obtain ⟨hrows, hfrozen, hslots, harity⟩ := ih (history ++ [η]) next
    exact ⟨(show B.rows ≤ next.rows by dsimp [next, SourceForcingPrefixCapacity.extend]; omega).trans hrows,
      (show B.frozen ≤ next.frozen by dsimp [next, SourceForcingPrefixCapacity.extend]; omega).trans hfrozen,
      (le_max_left B.maxSlots _).trans hslots, (le_max_left B.maxArity _).trans harity⟩

theorem sourceForcingCapacity_stage_bounds (r mainBands : ℕ) (L W : List ℝ → ℝ)
    (pre post : List ℝ) (η : ℝ) :
    let B := sourceForcingCapacity r mainBands L W pre
    let C := sourceForcingCapacity r mainBands L W (pre ++ η :: post)
    let top := sourceForcingWidthBands (L pre) (W pre) η
    (B.extend r top).gateCap ≤ C.gateCap ∧ B.slots r top ≤ C.maxSlots ∧ B.arity r top ≤ C.maxArity := by
  intro B C top
  have hC : C = sourceForcingPrefixCapacity r mainBands L W (pre ++ [η]) post (B.extend r top) := by
    simp only [C, B, top, sourceForcingCapacity, sourceForcingPrefixCapacity_append,
      List.nil_append, sourceForcingPrefixCapacity]
  obtain ⟨hrows, hfrozen, hslots, harity⟩ :=
    sourceForcingPrefixCapacity_bounds r mainBands L W (pre ++ [η]) post (B.extend r top)
  rw [hC]
  exact ⟨Nat.add_le_add hrows hfrozen, (le_max_right B.maxSlots _).trans hslots,
    (le_max_right B.maxArity _).trans harity⟩

theorem PrimeForcingSourceReady.at_rank {r d : ℕ} {low high : List ℝ → ℝ} {κ a Cp pLimit : ℝ}
    (ready : PrimeForcingSourceReady r low high κ a Cp pLimit) (hd : 1 ≤ d) (hdr : d ≤ r) :
    ∃ R : PrimeForcingRankNumerics r d κ a low high, R.profileCost ≤ Cp ∧ pLimit ≤ R.densityLimit := by
  let i : Fin r := ⟨d - 1, by omega⟩
  have heq : i.val + 1 = d := by dsimp [i]; omega
  let payload (k : ℕ) : Prop := ∃ R : PrimeForcingRankNumerics r k κ a low high,
    R.profileCost ≤ Cp ∧ pLimit ≤ R.densityLimit
  exact Eq.mp (congrArg payload heq) (ready i)

theorem PrimeForcingRankNumerics.eventually_terminal_profile_power {r d n : ℕ}
    {κ C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ} {low high : List ℝ → ℝ}
    (budget : PrimeForcingBudget r n C Cp L aCap pCap H τ ℓ)
    (R : PrimeForcingRankNumerics r d κ budget.a low high) (hcost : R.profileCost ≤ Cp)
    {Cshort shortPower : ℝ} (hShort : 0 ≤ Cshort) :
    let B := R.terminalCapacity
    let entryCap := B.saved r R.bands (r + 1)
    let gateCap := B.gateCap
    let T : ℕ := entryCap * (gateCap + gateCap ^ 2)
    let K := B.keyCap r R.bands (r + 1)
    let Ccount : ℝ := (r + 2) * (2 * (T : ℝ) + 1) ^ (r + 1) * (8 * ((T : ℝ) + 2) ^ 2) ^ K
    let CD : ℝ := (2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r
    ∃ Cprofile : ℝ, 0 < Cprofile ∧ ∀ᶠ Y : ℝ in atTop, ∀ (N : ℝ) (U : ℕ),
      (U : ℝ) + 1 ≤ Cshort * (Real.log Y) ^ shortPower →
      N ≤ Ccount * ((U : ℝ) + 1) ^ (r + 1 + 2 * K) *
        (CD * Y ^ budget.p) ^ (r * B.maskCap r R.bands (r + 1)) →
      N ≤ Cprofile * Y ^ budget.profileExponent := by
  intro B entryCap gateCap T K Ccount CD
  have hc : 0 ≤ Ccount := by dsimp [Ccount]; positivity
  have hd : 0 ≤ CD := by dsimp [CD]; positivity
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [eventually_sourceStageTerminalProfile_absorb_short_labels
    (r + 1 + 2 * K) (r * B.maskCap r R.bands (r + 1)) hc hShort hd
    (R.terminal_profile_margin budget.p_pos.le hcost budget.profile_bound)] with Y hY
  intro N U hU hN
  simpa only [one_mul] using hY N ((U : ℝ) + 1) (by positivity) hU hN

end Erdos269Proof

end
