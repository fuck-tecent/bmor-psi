import Conjectures.Erdos.P269.Part24
noncomputable section
/- Inlined local module SourceStageRosterDomain. -/
section


/-! Polar row data restricts to the pure lattice and its surviving forecast domain. -/

namespace Erdos269Proof

def SourceStageRows.restrictBase {X Y : Type*} {k n : ℕ} (rows : SourceStageRows X k n)
    (embed : Y → X) : SourceStageRows Y k n :=
  ⟨rows.row, fun j => rows.base j ∘ embed, rows.own, rows.clip ∘ embed⟩

theorem SourceStageRows.restrictBase_hasWidth {X Y : Type*} {k n : ℕ} (rows : SourceStageRows X k n)
    (embed : Y → X) {allowed : ℤ → Prop} {i : Fin n} {B : List SourceStageEndpoint} {width : ℝ}
    (hw : rows.hasWidth allowed i B width) :
    (rows.restrictBase embed).hasWidth allowed i B width := by
  rcases hw with ⟨center, c, h⟩ | h
  · exact Or.inl ⟨center ∘ embed, c, fun x m hm z hz => h (embed x) m hm z hz⟩
  · exact Or.inr h

theorem SourceStageRows.restrictBase_endpointGates {X Y : Type*} {k n : ℕ}
    (rows : SourceStageRows X k n) (embed : Y → X) (bands : SourceStageBands n) :
    (rows.restrictBase embed).endpointGates bands = (rows.endpointGates bands).map (fun g =>
      ⟨g.row, g.base ∘ embed, g.own, g.scale, g.boundary⟩) := by
  simp only [SourceStageRows.endpointGates, List.map_flatMap, List.map_map, Function.comp_def]
  apply congrArg (fun gates => (List.finRange n).flatMap gates)
  funext j
  apply List.map_congr_left
  intro a _
  cases hl : a.lower <;> simp [SourceStageRows.endpointGate, hl, restrictBase, Function.comp_def]

theorem SourceStageRows.restrictBase_raw_leaf {X Y : Type*} {k n : ℕ}
    (rows : SourceStageRows X k n) (embed : Y → X) (bands : SourceStageBands n)
    (masks : SourceStageMasks X) :
    let real : SourceStageRawChart X k := ⟨rows.endpointGates bands, masks, fun x _ m => rows.clip x m⟩
    real.restrictBase embed =
      ⟨(rows.restrictBase embed).endpointGates bands, masks.map (· ∘ embed),
        fun y _ m => (rows.restrictBase embed).clip y m⟩ := by
  dsimp only [SourceStageRawChart.restrictBase]
  rw [rows.restrictBase_endpointGates embed bands]
  rfl

def SourceStageAffineFit.restrictDomain {X : Type*} {k : ℕ} {chart : SourceStageRawChart X k}
    {outer inner : SourceStageDomain X} (fit : SourceStageAffineFit chart outer)
    (hsub : ∀ x h m, inner x h m → outer x h m) : SourceStageAffineFit chart inner where
  rank := fit.rank
  fewer := fit.fewer
  q := fit.q
  quotientMap := fit.quotientMap
  sectionMap := fit.sectionMap
  sectionRight := fit.sectionRight
  basis := fit.basis
  base := fit.base
  own := fit.own
  scale := fit.scale
  exactGraph x h m hdom := fit.exactGraph x h m (hsub x h m hdom)

def SourceStageTerminalFit.restrictDomain {X : Type*} {k : ℕ} {chart : SourceStageRawChart X k}
    {outer inner : SourceStageDomain X} (fit : SourceStageTerminalFit chart outer)
    (hsub : ∀ x h m, inner x h m → outer x h m) : SourceStageTerminalFit chart inner where
  rank := fit.rank
  small := fit.small
  q := fit.q
  quotientMap := fit.quotientMap
  sectionMap := fit.sectionMap
  sectionRight := fit.sectionRight
  basis := fit.basis
  base := fit.base
  intercept := fit.intercept
  exactGraph x h m hdom := fit.exactGraph x h m (hsub x h m hdom)

end Erdos269Proof

end

/- Inlined local module SourceStagePrepareStopped. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Turn the prospective resolution of a stopped real leaf into a certified saved lattice chart. -/

namespace Erdos269Proof

open Filter

theorem SourceStageRows.endpointGates_linear_base {X F : Type*}
    [AddCommGroup F] [Module ℝ F] {k n : ℕ}
    (R : SourceStageRows X k n) (bands : SourceStageBands n) (embed : X → F)
    (base : Fin n → F →ₗ[ℝ] ℝ) (hbase : ∀ x i, base i (embed x) = R.base i x) :
    ∀ g ∈ R.endpointGates bands, g.HasLinearBase embed := by
  intro g hg
  obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases h : a.lower
  · exact ⟨base i, by simpa only [SourceStageRows.endpointGate, h, Bool.false_eq_true, ite_false] using
      fun x => (hbase x i).symm⟩
  · exact ⟨-base i, by simpa only [SourceStageRows.endpointGate, h, ite_true, LinearMap.neg_apply] using
      fun x => congrArg Neg.neg (hbase x i).symm⟩

noncomputable def sourceStageExtendMasks {X F : Type*} [Nonempty X]
    (embed : X → F) (masks : SourceStageMasks X) : SourceStageMasks F :=
  masks.map (fun f x => f (Function.invFun embed x))

theorem sourceStage_extend_masks_restrict {X F : Type*} [Nonempty X]
    (embed : X → F) (hinj : Function.Injective embed) (masks : SourceStageMasks X) :
    (sourceStageExtendMasks embed masks).map (· ∘ embed) = masks := by
  rw [sourceStageExtendMasks, List.map_map]
  induction masks with
  | nil => rfl
  | cons f rest ih =>
    change (fun x => f (Function.invFun embed (embed x))) :: _ = f :: rest
    rw [ih]
    congr
    funext x
    rw [Function.leftInverse_invFun hinj x]


theorem eventually_sourceStage_prepare_stopped_leaf {r k : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (R : SourceStageRows W k k) (allowed : ℤ → Prop) (bands : SourceStageBands k)
        (width : Fin k → ℝ),
      (∀ j, 0 < width j) →
      ∀ centerTwice : Fin k → ℤ,
      (∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m) →
      ∀ base : Fin k → W →ₗ[ℝ] ℝ, (∀ x i, base i x = R.base i x) →
      ∀ normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ), (∀ z i, normal z i = R.row i z) →
      (∀ i, R.hasWidth allowed i (bands i) (width i)) → ¬ SourceStageShort R Y η width →
      ∀ B : ℝ, 0 ≤ B → (∀ i j, |R.row i (Pi.single j 1)| ≤ width i * B) →
      ∀ (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
        (M U : ℕ) (A H : ℤ) (density T₀ P₀ K : ℝ),
      0 < M → 0 ≤ A → 0 ≤ H → 0 < density → 0 < K →
      (∀ h m, sourceStageForecastLabelAt M U A H h m → allowed m) →
      (∀ v ∈ family, T₀ ≤ 2 * K * v.T ∧ P₀ ≤ 2 * K * v.P) →
      (∀ v ∈ family, v.ε *
        (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
          Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) * density < 1) →
      let σ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * k
      (∀ q : ℕ, 0 < q → q ≤ k →
        let error := sourceStageIndexCap (Module.finrank ℝ W) density * σ +
          K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ
        4 * (2 * (q : ℝ) * σ) ≤ 1 ∧
          (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
            ((2 : ℝ) ^ Module.finrank ℝ W * density) < 1 ∧
          error < 1 / 2 ∧
          6 * error * ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) * (2 * (M : ℝ) * (A : ℝ)) < 1) →
      let embed := fun x : witnessIntegerLattice W => (x : W)
      let outer := {x : witnessIntegerLattice W |
        embed x ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀}
      let domain := sourceStageForecastDomain outer M U A H
      ∀ (cap : List (SourceStageGate (witnessIntegerLattice W) k)) (box : ℤ)
        (integrality : SourceStageMasks (witnessIntegerLattice W))
        (frozen : List (SourceStageFrozenGuard W)) (Q : ℕ),
      0 < Q → integrality.HasOwnPeriod Q →
      (∀ g ∈ cap, g.HasLinearBase embed) →
      (∀ x h m, domain x h m →
        (∀ z, z ∈ R.clip (embed x) m ↔ ∀ g ∈ cap, g.holds x z h m) ∧
        R.clip (embed x) m ⊆ sourceStageIntegerBox (fun _ => -box) (fun _ => box) m) →
      let masks := sourceStageSeparateMasks embed integrality frozen
      let chart : SourceStageRawChart (witnessIntegerLattice W) k :=
        ⟨(R.restrictBase embed).endpointGates bands, masks, fun x _ m => R.clip (embed x) m⟩
      let ambient : SourceStageRawChart W k := ⟨R.endpointGates bands, [], fun x _ m => R.clip x m⟩
      let sparse := ∀ v ∈ family, ∀ h m, sourceStageForecastLabelAt M U A H h m →
        ((sourceStageFixedLabelOccupied W ambient v.bases h m).card : ℝ) < v.nominalPopulation / density
      ∃ out : RecursiveSourceChart (witnessIntegerLattice W), out.continuedRanksBelow k ∧
        SourceStagePreparedLeaf chart outer M U A H embed cap box integrality frozen Q
          (sourceStageIndexCap (Module.finrank ℝ W) density) sparse out ∧
        ∀ x h m, domain x h m → chart.count x h m = out.count x h m := by
  filter_upwards [eventually_sourceStage_resolve_lifted_stopped_forecast (k := k) W time direction hdir hη]
    with Y hY
  intro R allowed bands width hwidth centerTwice hreflect base hbase normal hnormal hwide hstop
    B hB hcoeff family M U A H density T₀ P₀ K hM hA hH hdensity hK hallowed hradii hmesh
  dsimp only
  intro hmargins cap box integrality frozen Q hQ hperiod hcapRow hcap
  let embed := fun x : witnessIntegerLattice W => (x : W)
  let masks := sourceStageSeparateMasks embed integrality frozen
  let lifted := sourceStageExtendMasks embed masks
  let outer := {x : witnessIntegerLattice W |
    embed x ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀}
  let chart : SourceStageRawChart (witnessIntegerLattice W) k :=
    ⟨(R.restrictBase embed).endpointGates bands, masks, fun x _ m => R.clip (embed x) m⟩
  let realChart : SourceStageRawChart W k := ⟨R.endpointGates bands, lifted, fun x _ m => R.clip x m⟩
  let ambient : SourceStageRawChart W k := ⟨R.endpointGates bands, [], fun x _ m => R.clip x m⟩
  let sparse := ∀ v ∈ family, ∀ h m, sourceStageForecastLabelAt M U A H h m →
    ((sourceStageFixedLabelOccupied W ambient v.bases h m).card : ℝ) < v.nominalPopulation / density
  have hrestrict : realChart.restrictBase embed = chart := by
    rw [show realChart.restrictBase embed = _ from R.restrictBase_raw_leaf embed bands lifted,
      sourceStage_extend_masks_restrict embed Subtype.val_injective masks]
    rfl
  have hforecast := hY R allowed bands width lifted hwidth centerTwice hreflect base hbase normal hnormal
    hwide hstop B hB hcoeff family M U A H density T₀ P₀ K hM hA hH hdensity hK hallowed hradii hmesh hmargins
  change sparse ∨ ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ _ ∧ _ at hforecast
  change ∃ out, out.continuedRanksBelow k ∧
    SourceStagePreparedLeaf chart outer M U A H embed cap box integrality frozen Q _ sparse out ∧ _
  have hlinear : ∀ g ∈ chart.gates ++ cap, g.HasLinearBase embed := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact (R.restrictBase embed).endpointGates_linear_base bands embed base (fun x i => hbase (embed x) i) g hg
    · exact hcapRow g hg
  apply sourceStage_prepare_lifted_forecast_leaf chart outer M U A H embed cap box
    integrality frozen Q hQ hperiod _ sparse rfl hlinear hcap
  rwa [hrestrict] at hforecast

end Erdos269Proof

end

/- Inlined local module SourceStagePolarLeafGeometry. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Real row lifts and exact homogeneous caps for a frozen cone's stopped width leaf. -/

namespace Erdos269Proof

theorem sourceStageClipCell_nonempty_actual {ι : Type*} {U : Finset ι}
    (C : SourceStageClipCell U) : C.val.Nonempty := by
  classical
  exact (Finset.mem_filter.mp C.property).2

theorem sourceStageClipCell_subset {ι : Type*} {U : Finset ι}
    (C : SourceStageClipCell U) {S : Finset ι} (hS : S ∈ C.val) : S ⊆ U := by
  classical
  exact Finset.mem_powerset.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp C.property).1) hS)

namespace SourceFrozenPolarData

variable {X F P R ι : Type*} {k : ℕ}
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype R] [DecidableEq R]
  (D : SourceFrozenPolarData X F P R k) {U : Finset ι}

noncomputable def realClippedRows (I : D.Basis) (C : SourceStageClipCell U)
    (d : ι → Fin k → ℤ) : SourceStageRows F k k :=
  sourceStagePolarRows (D.basisIndex I) (fun j => (D.normals j).toLinearMap) (fun j x => D.baseLinear j x)
    (fun j => (D.forms j).own) (fun _ m => sourceStageAlignedBoxCell C D.lowScaled D.highScaled d m)

theorem realClippedRows_restrict (I : D.Basis) (C : SourceStageClipCell U)
    (d : ι → Fin k → ℤ) : (D.realClippedRows I C d).restrictBase D.embed = D.clippedRows I C d := rfl

omit [DecidableEq R] in
theorem realClippedRows_width (I : D.Basis) (C : SourceStageClipCell U)
    (d : ι → Fin k → ℤ) {allowed : ℤ → Prop} {j : Fin k} {B : List SourceStageEndpoint} {width : ℝ}
    [Nonempty X] (hw : (D.clippedRows I C d).hasWidth allowed j B width) :
    (D.realClippedRows I C d).hasWidth allowed j B width := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases hw with ⟨center, c, hc⟩ | hband
  · exact Or.inl ⟨fun _ => center x₀, c, fun _ m hm z hz => hc x₀ m hm z hz⟩
  · exact Or.inr hband

-- The cap depends on the selected released cell and the actual reindexing clocks.
noncomputable def leafCap (C : SourceStageClipCell U) (d : ι → Fin k → ℤ) : List (SourceStageGate X k) :=
  sourceStageCellGates C.val (fun S => D.lowScaled - sourceStageOffset d S)
    (fun S => D.highScaled - sourceStageOffset d S)

theorem leafCap_mem (I : D.Basis) (C : SourceStageClipCell U)
    (d : ι → Fin k → ℤ) (x : X) (h m : ℤ) (z : Fin k → ℤ) :
    z ∈ (D.realClippedRows I C d).clip (D.embed x) m ↔
      ∀ g ∈ D.leafCap C d, g.holds x z h m :=
  (sourceStage_aligned_cell_gates_hold C.val (sourceStageClipCell_nonempty_actual C) D.lowScaled
    D.highScaled z (sourceStageOffset d) x h m).symm

omit [Fintype R] [DecidableEq R] in
theorem leafCap_linear_base (C : SourceStageClipCell U) (d : ι → Fin k → ℤ) :
    ∀ g ∈ D.leafCap C d, g.HasLinearBase D.embed := by
  intro g hg
  obtain ⟨S, _, hs⟩ := List.mem_flatMap.mp hg
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hs
  rcases List.mem_cons.mp hi with rfl | h
  · exact ⟨0, fun _ => rfl⟩
  · have heq := List.mem_singleton.mp h
    subst g
    exact ⟨0, fun _ => rfl⟩

theorem leafCap_box (I : D.Basis) (C : SourceStageClipCell U) (d : ι → Fin k → ℤ) (B : ℤ)
    (hbox : ∀ S ∈ C.val, ∀ j,
      -B ≤ D.lowScaled j - sourceStageOffset d S j ∧
        D.highScaled j - sourceStageOffset d S j ≤ B)
    (x : F) {m : ℤ} (hm : 0 ≤ m) :
    (D.realClippedRows I C d).clip x m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m := by
  intro z hz
  obtain ⟨S, hS⟩ := sourceStageClipCell_nonempty_actual C
  have h := (sourceStage_aligned_box_cell_mem C D.lowScaled D.highScaled z d m).mp hz S hS
  exact (mem_sourceStageIntegerBox _ _ _ _).mpr (fun j =>
    ⟨(mul_le_mul_of_nonneg_left (hbox S hS j).1 hm).trans (h j).1,
      (h j).2.trans (mul_le_mul_of_nonneg_left (hbox S hS j).2 hm)⟩)

theorem polarMasks_shift (I : D.Basis) (e : ℤ) :
    sourceStageShiftMasks (D.polarMasks I) e =
      sourceStageSeparateMasks D.embed (sourceStageShiftMasks D.amplifiedIntegrality e) (D.polarGuards I) := by
  unfold polarMasks sourceStageShiftMasks sourceStageSeparateMasks
  simp only [List.map_append, List.map_map, Function.comp_def]

omit [Fintype R] [DecidableEq R] in
theorem shifted_amplified_integrality_period {Q : ℕ} (hQ : D.integrality.HasOwnPeriod Q) (e : ℤ) :
    (sourceStageShiftMasks D.amplifiedIntegrality e).HasOwnPeriod Q := by
  apply SourceStageMasks.HasOwnPeriod.shift
  simpa only [amplifiedIntegrality, mul_zero, add_zero] using hQ.translate 0 (D.amplifier : ℤ)

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStagePreparedSize. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The geometric classes in a prepared packet have literal gate and mask size bounds. -/

namespace Erdos269Proof

open scoped BigOperators

theorem SourceStageRows.endpointGates_length {X : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (bands : SourceStageBands n) :
    (R.endpointGates bands).length = sourceStageEndpointCount bands := by
  unfold SourceStageRows.endpointGates sourceStageEndpointCount
  simp only [List.length_flatMap, List.length_map]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem sourceStageBoxGates_length {X : Type*} {k : ℕ}
    (low high : Fin k → ℤ) : (sourceStageBoxGates (X := X) low high).length = 2 * k := by
  simp [sourceStageBoxGates, List.length_flatMap, Nat.mul_comm]

theorem sourceStageCellGates_length {X T : Type*} {k : ℕ} (cells : Finset T)
    (low high : T → Fin k → ℤ) :
    (sourceStageCellGates (X := X) cells low high).length = (2 * k) * cells.card := by
  simp [sourceStageCellGates, List.length_flatMap, sourceStageBoxGates_length, Nat.mul_comm]

namespace SourceFrozenPolarData

variable {X F P R ι : Type*} {k : ℕ}
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype R] [DecidableEq R] (D : SourceFrozenPolarData X F P R k)

omit [Fintype R] [DecidableEq R] in
theorem leafCap_length_le {U : Finset ι} (C : SourceStageClipCell U) (d : ι → Fin k → ℤ) :
    (D.leafCap C d).length ≤ 2 * k * 2 ^ U.card := by
  classical
  unfold leafCap
  rw [sourceStageCellGates_length]
  apply Nat.mul_le_mul_left
  simpa only [Finset.card_powerset] using Finset.card_le_card (fun S hS =>
    Finset.mem_powerset.mpr (sourceStageClipCell_subset C hS))

theorem polarGuards_length_le (I : D.Basis) :
    (D.polarGuards I).length ≤ D.inherited.length + Fintype.card R := by
  simpa only [polarGuards, vertexGuards, List.length_append, List.length_map] using
    Nat.add_le_add_left
      (sourceFrozenVertexGuards_length D.normals D.time D.phase D.forms D.amplifier D.shift I.val)
      D.inherited.length

end SourceFrozenPolarData

theorem SourceStagePreparedLeaf.continued_gate_length {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l : ℕ} {chart : SourceStageRawChart X k} {outer : Set X} {M U : ℕ} {A H : ℤ}
    {embed : X → F} {cap : List (SourceStageGate X k)} {B : ℤ}
    {integrality : SourceStageMasks X} {frozen : List (SourceStageFrozenGuard F)}
    {Q : ℕ} {Dmax : ℝ} {sparse : Prop} {child : SourceStageRawChart X l}
    (leaf : SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse
      (.continued l child)) :
    child.gates.length = chart.gates.length + cap.length := by
  cases leaf
  simp only [SourceStageAffineFit.clippedChild, SourceStageAffineFit.child,
    SourceStageRawChart.quotient, List.length_append, List.length_map]

theorem SourceStagePreparedLeaf.terminal_lengths {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l : ℕ} {chart : SourceStageRawChart X k} {outer : Set X} {M U : ℕ} {A H : ℤ}
    {embed : X → F} {cap : List (SourceStageGate X k)} {B : ℤ}
    {integrality : SourceStageMasks X} {frozen : List (SourceStageFrozenGuard F)}
    {Q : ℕ} {Dmax : ℝ} {sparse : Prop} {small : l ≤ 1} {table : ℤ → ℤ → SourceStageRawChart X l}
    (leaf : SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse
      (.terminal l small table)) (h m : ℤ) :
    (table h m).gates.length = chart.gates.length + cap.length + 2 * l + frozen.length ∧
    (table h m).masks.length = integrality.length + 1 := by
  cases leaf with
  | terminal fit =>
    constructor
    · change ((fit.clippedChildAt cap B h m).gates ++ frozen.map (fun g => SourceStageFrozenGuard.toGate (k := fit.rank) g embed)).length = _
      rw [List.length_append, List.length_map, fit.clippedChildAt_gate_length, sourceStageBoxGates_length]
    · rfl

end Erdos269Proof

end

/- Inlined local module SourceStageCornerCap. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Literal coordinate gates make the continued chart compact without changing its count. -/
namespace Erdos269Proof

structure SourceStageCapAxes {X : Type*} {k : ℕ} (chart : SourceStageRawChart X k)
    (low high : Fin k → ℤ) where
  lower : Fin k → Fin chart.gates.length
  upper : Fin k → Fin chart.gates.length
  lower_gate : ∀ i, chart.gates.get (lower i) = sourceStageBoxLower low i
  upper_gate : ∀ i, chart.gates.get (upper i) = sourceStageBoxUpper high i

namespace SourceStageContinuedData

section Box

variable {X E : Type*} [AddCommGroup E] [Module ℝ E]
  {k : ℕ} {chart : SourceStageRawChart X k} {embed : X → E}
  (data : SourceStageContinuedData chart embed)

def boxedChart : SourceStageRawChart X k :=
  ⟨chart.gates ++ sourceStageBoxGates data.low data.high, chart.masks, chart.points⟩

def boxedData : SourceStageContinuedData data.boxedChart embed where
  low := data.low
  high := data.high
  points := data.points
  linear := by
    intro g hg
    rcases List.mem_append.mp hg with hold | hbox
    · exact data.linear g hold
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hbox
      rcases List.mem_cons.mp h with hl | hh
      · subst g
        exact ⟨0, fun _ => rfl⟩
      · have he : g = sourceStageBoxUpper data.high i := List.mem_singleton.mp hh
        subst g
        exact ⟨0, fun _ => rfl⟩
  integrality := data.integrality
  frozen := data.frozen
  masks := data.masks
  period := data.period
  positive_period := data.positive_period
  own_period := data.own_period

theorem boxedChart_count (x : X) (h m : ℤ) : data.boxedChart.count x h m = chart.count x h m := by
  have hbox : chart.points = fun _ _ m => sourceStageIntegerBox data.low data.high m :=
    funext fun x => funext fun h => funext fun m => data.points x h m
  have horiginal : chart = ⟨chart.gates, chart.masks, fun _ _ m => sourceStageIntegerBox data.low data.high m⟩ := by
    cases chart
    congr
  conv_rhs => rw [horiginal]
  unfold boxedChart
  rw [hbox]
  exact sourceStage_count_append_box_gates chart.gates chart.masks data.low data.high x h m

theorem boxedChart_gates_length : data.boxedChart.gates.length = chart.gates.length + 2 * k := by
  simp only [boxedChart, List.length_append, sourceStageBoxGates_length]

noncomputable def boxedAxes : SourceStageCapAxes data.boxedChart data.boxedData.low data.boxedData.high := by
  classical
  have hlo (i : Fin k) : sourceStageBoxLower (X := X) data.low i ∈ data.boxedChart.gates :=
    List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, by simp⟩))
  have hhi (i : Fin k) : sourceStageBoxUpper (X := X) data.high i ∈ data.boxedChart.gates :=
    List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, by simp⟩))
  have lows (i : Fin k) := List.mem_iff_get.mp (hlo i)
  have highs (i : Fin k) := List.mem_iff_get.mp (hhi i)
  exact ⟨fun i => (lows i).choose, fun i => (highs i).choose,
    fun i => (lows i).choose_spec, fun i => (highs i).choose_spec⟩

end Box

section Polar

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {chart : SourceStageRawChart X k} {embed : X → E}
  (data : SourceStageContinuedData chart embed)
  (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1)
  (amp : ℕ) (shift : Fin chart.gates.length → ℝ) (height : (Fin k → ℝ) →L[ℝ] ℝ)

theorem polarData_isCompact (axes : SourceStageCapAxes chart data.low data.high)
    (bound : Fin chart.gates.length → ℝ) :
    IsCompact (sourceRegion (data.polarData time direction hdir amp shift height).normals bound) := by
  apply sourceRegion_isCompact_of_coordinate_rows _ _ axes.upper axes.lower
  · intro i v
    change (chart.gates.get (axes.upper i)).row v = v i
    rw [axes.upper_gate]
    rfl
  · intro i v
    change (chart.gates.get (axes.lower i)).row v = -v i
    rw [axes.lower_gate]
    rfl

theorem polarData_gate_holds (x : X) (h a : ℤ) (z : Fin k → ℤ) (j : Fin chart.gates.length) :
    let D := data.polarData time direction hdir amp shift height
    upperCondition (D.tag j)
      ((D.forms j).value (time (embed x)) (sourceChamberPhaseCoordinate time direction hdir (embed x))
        (h : ℝ) (a : ℝ)) (D.normals j (fun i => (z i : ℝ))) ↔ (chart.gates.get j).holds x z h a := by
  let g := chart.gates.get j
  change upperCondition g.boundary
    ((g.physicalForm (data.gateLinear j) time direction).value (time (embed x))
      (sourceChamberPhaseCoordinate time direction hdir (embed x)) (h : ℝ) (a : ℝ))
    (g.row (fun i => (z i : ℝ))) ↔ g.holds x z h a
  unfold SourceChamberForm.value SourceStageGate.holds sourceRowValue
  rw [g.physicalForm_horizontal _ _ _ hdir, data.gateLinear_apply]
  change upperCondition g.boundary (g.base x + g.own * (h : ℝ) + g.scale * (a : ℝ))
    (g.row (fun i => (z i : ℝ))) ↔ _
  cases g.boundary <;> simp only [upperCondition] <;> constructor <;> intro hg <;> linarith

theorem polarData_raw_support (axes : SourceStageCapAxes chart data.low data.high)
    (x : X) (h m : ℤ) (z : Fin k → ℤ) :
    let D := data.polarData time direction hdir amp shift height
    (∀ j, upperCondition (D.tag j)
      ((D.forms j).value (time (embed x)) (sourceChamberPhaseCoordinate time direction hdir (embed x))
        (h : ℝ) ((amp : ℝ) * (m : ℝ))) (D.normals j (fun i => (z i : ℝ)))) →
      z ∈ sourceStageIntegerBox D.lowScaled D.highScaled m := by
  dsimp only
  intro hg
  change z ∈ sourceStageIntegerBox ((amp : ℤ) • data.low) ((amp : ℤ) • data.high) m
  rw [← sourceStage_integer_box_scaled, mem_sourceStageIntegerBox]
  intro i
  have hg' (j : Fin chart.gates.length) := (data.polarData_gate_holds time direction hdir amp shift height
    x h (amp * m) z j).mp (by simpa only [Int.cast_mul, Int.cast_natCast] using hg j)
  have hlo := hg' (axes.lower i)
  have hhi := hg' (axes.upper i)
  rw [axes.lower_gate] at hlo
  rw [axes.upper_gate] at hhi
  exact ⟨(sourceStageBoxLower_holds _ _ _ _ _ _).mp hlo, (sourceStageBoxUpper_holds _ _ _ _ _ _).mp hhi⟩

end Polar
end SourceStageContinuedData

end Erdos269Proof

end

/- Inlined local module SourceRootTerminalProfilePeriod. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The original augmented source mask uses the same horizontal index as the dense root slice. -/
namespace Erdos269Proof

variable {X : Type*} [AddCommGroup X]

def sourceRootTerminalBasePeriod (H : Submodule ℤ ((X × ℤ) × ℤ)) : AddSubgroup X :=
  (H.comap ((LinearMap.inl ℤ (X × ℤ) ℤ).comp (LinearMap.inl ℤ X ℤ))).toAddSubgroup

theorem sourceRootTerminalBasePeriod_preserves (H : Submodule ℤ ((X × ℤ) × ℤ))
    {x y : X} (h m : ℤ) (hxy : x - y ∈ sourceRootTerminalBasePeriod H) :
    ((x, h), m) ∈ H ↔ ((y, h), m) ∈ H := by
  change ((x - y, (0 : ℤ)), (0 : ℤ)) ∈ H at hxy
  have he : ((x, h), m) = ((y, h), m) + ((x - y, 0), 0) := by
    have hx : y + (x - y) = x := by abel
    simp only [Prod.mk_add_mk, hx, add_zero]
  rw [he]
  exact H.add_mem_iff_left hxy

section Root

variable {Z E : Type*} [AddCommGroup Z] [AddCommGroup E] [Module ℝ E]

theorem sourceRootTerminalBasePeriod_eq_horizontal
    (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E) (reference : E) (pureOwn : Z →ₗ[ℤ] (X × ℤ)) :
    sourceRootTerminalBasePeriod (sourceRootAugmentProjection (sourceRootAffineLattice V j reference) pureOwn).range =
      ((((V.restrictScalars ℤ).comap j).map pureOwn).comap (LinearMap.inl ℤ X ℤ)).toAddSubgroup := by
  ext x
  change ((x, (0 : ℤ)), (0 : ℤ)) ∈ (sourceRootAugmentProjection (sourceRootAffineLattice V j reference) pureOwn).range ↔
    (x, (0 : ℤ)) ∈ ((V.restrictScalars ℤ).comap j).map pureOwn
  constructor
  · rintro ⟨a, ha⟩
    rw [sourceRootAugmentProjection_apply] at ha
    obtain ⟨hown, hm⟩ := Prod.mk.inj ha
    have hv := (sourceRootAffineLattice_mem V j reference _ _).mp a.property
    simp only [hm, zero_smul, sub_zero] at hv
    exact ⟨(a : Z × ℤ).1, hv, hown⟩
  · rintro ⟨z, hz, hOwn⟩
    have hm : (z, (0 : ℤ)) ∈ sourceRootAffineLattice V j reference := by
      rw [sourceRootAffineLattice_mem, zero_smul, sub_zero]
      exact hz
    exact ⟨⟨(z, 0), hm⟩, by simp only [sourceRootAugmentProjection_apply, hOwn]⟩

theorem sourceRootTerminalBasePeriod_card
    (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E) (reference : E) (pureOwn : Z →ₗ[ℤ] (X × ℤ))
    {D : ℕ} (hD : D = ((((V.restrictScalars ℤ).comap j).map pureOwn).comap
      (LinearMap.inl ℤ X ℤ)).toAddSubgroup.index) (hD0 : 0 < D) :
    let period := sourceRootTerminalBasePeriod
      (sourceRootAugmentProjection (sourceRootAffineLattice V j reference) pureOwn).range
    Finite (X ⧸ period) ∧ Nat.card (X ⧸ period) = D := by
  dsimp only
  rw [sourceRootTerminalBasePeriod_eq_horizontal]
  refine ⟨AddSubgroup.finiteIndex_iff_finite_quotient.mp ?_, ?_⟩
  · apply AddSubgroup.finiteIndex_iff.mpr
    rw [← hD]
    exact hD0.ne'
  · simpa only [AddSubgroup.index_eq_card] using hD.symm

end Root

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalMixedPeriods. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Joint indexing for root range periods and fitted integrality periods. -/
namespace Erdos269Proof

variable {X : Type*} [AddCommGroup X]

/-- The only periodic coordinates are the original root range masks and fitted lattice masks. -/
noncomputable def sourceStageTerminalMixedPeriods {P₀ P₁ : Type*}
    (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)) (saved : P₁ → SourceStageSavedMaskBase X) :
    P₀ ⊕ P₁ → AddSubgroup X :=
  Sum.elim (fun p => sourceRootTerminalBasePeriod (root p)) (fun p => (saved p).period)

theorem sourceStageTerminalFamily_has_mixed_periods {E I P₀ P₁ : Type*}
    [AddCommGroup E] [Module ℝ E] {point : X →+ E} {rank : ℕ}
    (F : SourceStageTerminalFamily I point rank)
    (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)) (saved : P₁ → SourceStageSavedMaskBase X)
    (hmasks : ∀ l f, f ∈ (F.chart l).masks →
      (∃ p : P₀, ∃ h m : ℤ, ∀ x, f x (F.ownLabel l) (F.scaleLabel l) ↔ ((x, h), m) ∈ root p) ∨
      (∃ p : P₁, ∃ offset : Fin (saved p).coordinates → ℚ,
        ∀ x, f x (F.ownLabel l) (F.scaleLabel l) ↔ integralRationalVector ((saved p).base x + offset))) :
    F.HasPeriods (sourceStageTerminalMixedPeriods root saved) := by
  intro l x y hxy f hf
  rcases hmasks l f hf with ⟨p, h, m, he⟩ | ⟨p, offset, he⟩
  · exact (he x).trans ((sourceRootTerminalBasePeriod_preserves (root p) h m (hxy (.inl p))).trans (he y).symm)
  · exact (he x).trans (((saved p).period_preserves offset (hxy (.inr p))).trans (he y).symm)

noncomputable def sourceStageTerminalMixedPeriods_quotientFintype {P₀ P₁ : Type*}
    [Module.Free ℤ X] [Module.Finite ℤ X]
    (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)) (saved : P₁ → SourceStageSavedMaskBase X)
    (hRoot : ∀ p, Finite (X ⧸ sourceRootTerminalBasePeriod (root p))) :
    ∀ p, Fintype (X ⧸ sourceStageTerminalMixedPeriods root saved p)
  | .inl p => @Fintype.ofFinite _ (hRoot p)
  | .inr p => (saved p).quotientFintype

theorem sourceStageTerminalMixedPeriods_coset_bound {P₀ P₁ : Type*}
    [Module.Free ℤ X] [Module.Finite ℤ X]
    (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)) (saved : P₁ → SourceStageSavedMaskBase X)
    [periodFintype : ∀ p, Fintype (X ⧸ sourceStageTerminalMixedPeriods root saved p)]
    {d : ℕ} {Dmax : ℝ} (hd : Module.finrank ℤ X ≤ d) (hdpos : 0 < d) (hDmax : 1 ≤ Dmax)
    (hRoot : ∀ p, (Nat.card (X ⧸ sourceRootTerminalBasePeriod (root p)) : ℝ) ≤ Dmax)
    (hSaved : ∀ p, ((saved p).denominator : ℝ) ≤ Dmax)
    (p : P₀ ⊕ P₁) : (Fintype.card (X ⧸ sourceStageTerminalMixedPeriods root saved p) : ℝ) ≤ Dmax ^ d := by
  cases p with
  | inl p =>
    letI : Fintype (X ⧸ sourceRootTerminalBasePeriod (root p)) := periodFintype (.inl p)
    change (Fintype.card (X ⧸ sourceRootTerminalBasePeriod (root p)) : ℝ) ≤ Dmax ^ d
    rw [← Nat.card_eq_fintype_card]
    exact (hRoot p).trans (by simpa only [pow_one] using pow_le_pow_right₀ hDmax hdpos)
  | inr p =>
    letI : Fintype (X ⧸ (saved p).period) := periodFintype (.inr p)
    exact (saved p).quotient_card_bound hd hDmax (hSaved p)

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalMaskProvenance. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual label operations preserve the horizontal form of each integrality mask. -/
namespace Erdos269Proof

variable {X P₀ P₁ : Type*} [AddCommGroup X]
variable (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)) (saved : P₁ → SourceStageSavedMaskBase X)

/-- A mask has a root range or fitted rational-base form at each fixed label. -/
def SourceStageMasks.HasTerminalForms (masks : SourceStageMasks X) : Prop :=
  ∀ f ∈ masks, ∀ h m : ℤ,
    (∃ p : P₀, ∃ h' m' : ℤ, ∀ x, f x h m ↔ ((x, h'), m') ∈ root p) ∨
    (∃ p : P₁, ∃ offset : Fin (saved p).coordinates → ℚ,
      ∀ x, f x h m ↔ integralRationalVector ((saved p).base x + offset))

theorem SourceStageMasks.root_hasTerminalForms (p : P₀) :
    SourceStageMasks.HasTerminalForms root saved [fun x h m => ((x, h), m) ∈ root p] := by
  intro f hf h m
  rw [List.mem_singleton] at hf
  subst f
  exact Or.inl ⟨p, h, m, fun _ => Iff.rfl⟩

variable {root saved}

theorem SourceStageMasks.HasTerminalForms.relabel {masks : SourceStageMasks X}
    (hmasks : masks.HasTerminalForms root saved) (own scale : ℤ → ℤ → ℤ) :
    SourceStageMasks.HasTerminalForms root saved (masks.map (fun f x h m => f x (own h m) (scale h m))) := by
  intro f hf h m
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  exact hmasks g hg _ _

theorem SourceStageMasks.HasTerminalForms.shift {masks : SourceStageMasks X}
    (hmasks : masks.HasTerminalForms root saved) (e : ℤ) :
    (sourceStageShiftMasks masks e).HasTerminalForms root saved :=
  SourceStageMasks.HasTerminalForms.relabel hmasks (fun h m => h + m * e) (fun _ m => m)

theorem SourceStageMasks.HasTerminalForms.consIntegral {masks : SourceStageMasks X}
    (hmasks : masks.HasTerminalForms root saved) (p : P₁) (f : X → ℤ → ℤ → Prop)
    (hf : ∀ h m, ∃ offset : Fin (saved p).coordinates → ℚ,
      ∀ x, f x h m ↔ integralRationalVector ((saved p).base x + offset)) :
    SourceStageMasks.HasTerminalForms root saved (f :: masks) := by
  intro g hg h m
  rcases List.mem_cons.mp hg with rfl | hg
  · obtain ⟨offset, he⟩ := hf h m
    exact Or.inr ⟨p, offset, he⟩
  · exact hmasks g hg h m

theorem SourceStageMasks.HasTerminalForms.ofChartFamily {E I : Type*}
    [AddCommGroup E] [Module ℝ E] {point : X →+ E} {rank : ℕ}
    (F : SourceStageTerminalFamily I point rank)
    (hforms : ∀ l, (F.chart l).masks.HasTerminalForms root saved) :
    F.HasPeriods (sourceStageTerminalMixedPeriods root saved) :=
  sourceStageTerminalFamily_has_mixed_periods F root saved
    (fun l f hf => hforms l f hf (F.ownLabel l) (F.scaleLabel l))

section FittedMasks

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}

def SourceStageAffineFit.savedMaskBase (fit : SourceStageAffineFit chart domain) (point : X →+ E)
    (P : E →ₗ[ℝ] (Fin fit.q → ℝ)) (hP : ∀ x j, (fit.base x j : ℝ) = P (point x) j)
    (D : ℕ) (hD : 0 < D) (hden : ∀ x j, (fit.base x j).den ∣ D) : SourceStageSavedMaskBase X :=
  ⟨fit.q, sourceStageTerminalRationalBase point fit.base P hP, D, hD, hden⟩

theorem SourceStageAffineFit.clippedChild_hasTerminalForms (fit : SourceStageAffineFit chart domain)
    (point : X →+ E) (P : E →ₗ[ℝ] (Fin fit.q → ℝ))
    (hP : ∀ x j, (fit.base x j : ℝ) = P (point x) j)
    (D : ℕ) (hD : 0 < D) (hden : ∀ x j, (fit.base x j).den ∣ D)
    (cap : List (SourceStageGate X k)) (B : ℤ) (p : P₁)
    (hSaved : saved p = fit.savedMaskBase point P hP D hD hden)
    (hmasks : chart.masks.HasTerminalForms root saved) :
    (fit.clippedChild cap B).masks.HasTerminalForms root saved := by
  change SourceStageMasks.HasTerminalForms root saved
    ((fun x (h m : ℤ) => integralRationalVector (fit.base x + h • fit.own + m • fit.scale)) :: chart.masks)
  apply SourceStageMasks.HasTerminalForms.consIntegral hmasks p
  intro h m
  rw [hSaved]
  refine ⟨h • fit.own + m • fit.scale, fun x => ?_⟩
  change integralRationalVector (fit.base x + h • fit.own + m • fit.scale) ↔
    integralRationalVector (fit.base x + (h • fit.own + m • fit.scale))
  rw [add_assoc]

theorem SourceStageTerminalFit.clippedChildAt_hasTerminalForms (fit : SourceStageTerminalFit chart domain)
    (point : X →+ E) (P : E →ₗ[ℝ] (Fin fit.q → ℝ))
    (hP : ∀ x j, (fit.base x j : ℝ) = P (point x) j)
    (D : ℕ) (hD : 0 < D) (hden : ∀ x j, (fit.base x j).den ∣ D)
    (cap : List (SourceStageGate X k)) (B h m : ℤ) (p : P₁)
    (hSaved : saved p = fit.savedMaskBase point P hP D hD hden)
    (hmasks : chart.masks.HasTerminalForms root saved) :
    (fit.clippedChildAt cap B h m).masks.HasTerminalForms root saved := by
  rw [fit.clippedChildAt_masks]
  apply SourceStageMasks.HasTerminalForms.consIntegral hmasks p
  intro _ _
  rw [hSaved]
  exact ⟨fit.intercept h m, fun _ => Iff.rfl⟩

end FittedMasks

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalTableCertificate. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Terminal tables retain stable affine gate and arithmetic mask certificates under actual label shifts. -/
namespace Erdos269Proof

variable {X E P₀ P₁ : Type*} [AddCommGroup X] [AddCommGroup E] [Module ℝ E]

structure SourceStageTerminalTableCertificate (point : X →+ E)
    (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)) (saved : P₁ → SourceStageSavedMaskBase X)
    {rank : ℕ} (table : ℤ → ℤ → SourceStageRawChart X rank) where
  shapes : List (SourceStageTerminalGateShape E rank)
  gates_match : ∀ h m, List.Forall₂ (SourceStageTerminalGateShape.Matches point) (table h m).gates shapes
  masks : ∀ h m, (table h m).masks.HasTerminalForms root saved
  gated : ∀ x h m z, (∀ g ∈ (table h m).gates, g.holds x z h m) → z ∈ (table h m).points x h m
  lower : rank = 1 → ∀ h m, ∃ g ∈ (table h m).gates, g.row (fun _ => 1) < 0
  upper : rank = 1 → ∀ h m, ∃ g ∈ (table h m).gates, 0 < g.row (fun _ => 1)

namespace SourceStageTerminalTableCertificate

variable {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}
    {rank : ℕ} {table : ℤ → ℤ → SourceStageRawChart X rank}

def translateLabels (C : SourceStageTerminalTableCertificate point root saved table) (e A : ℤ) :
    SourceStageTerminalTableCertificate point root saved
      (fun h m => (table (h + m * e) (A * m)).translateLabels e A) where
  shapes := C.shapes
  gates_match h m := by
    change List.Forall₂ (SourceStageTerminalGateShape.Matches point)
      ((table (h + m * e) (A * m)).gates.map (·.translateLabels e A)) C.shapes
    rw [List.forall₂_map_left_iff]
    exact (C.gates_match (h + m * e) (A * m)).imp (fun g s hs => hs)
  masks h m :=
    SourceStageMasks.HasTerminalForms.relabel (C.masks (h + m * e) (A * m))
      (fun h' m' => h' + m' * e) (fun _ m' => A * m')
  gated x h m z hg := by
    change z ∈ (table (h + m * e) (A * m)).points x (h + m * e) (A * m)
    apply C.gated
    intro g hmem
    apply (g.translateLabels_holds e A x z h m).mp
    exact hg _ (List.mem_map_of_mem hmem)
  lower hr h m := by
    obtain ⟨g, hg, hrow⟩ := C.lower hr (h + m * e) (A * m)
    exact ⟨g.translateLabels e A, List.mem_map_of_mem hg, hrow⟩
  upper hr h m := by
    obtain ⟨g, hg, hrow⟩ := C.upper hr (h + m * e) (A * m)
    exact ⟨g.translateLabels e A, List.mem_map_of_mem hg, hrow⟩

end SourceStageTerminalTableCertificate

def RecursiveSourceChart.HasTerminalProfileCertificate (chart : RecursiveSourceChart X)
    (point : X →+ E) (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ))
    (saved : P₁ → SourceStageSavedMaskBase X) : Prop :=
  match chart with
  | .terminal _ _ table => Nonempty (SourceStageTerminalTableCertificate point root saved table)
  | .continued .. | .deferred .. => True

theorem RecursiveSourceChart.HasTerminalProfileCertificate.translateLabels
    {chart : RecursiveSourceChart X} {point : X →+ E}
    {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}
    (hcert : chart.HasTerminalProfileCertificate point root saved) (e A : ℤ) :
    (chart.translateLabels e A).HasTerminalProfileCertificate point root saved := by
  cases chart with
  | continued => trivial
  | deferred => trivial
  | terminal k hk table =>
    obtain ⟨C⟩ := hcert
    exact ⟨C.translateLabels e A⟩

end Erdos269Proof

end

/- Inlined local module SourceStageFrozenTerminalCertificate. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A prepared frozen leaf supplies the exact stable terminal table certificate. -/
namespace Erdos269Proof

variable {X E P₀ P₁ : Type*} [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
variable {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}
variable {k : ℕ} {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}

namespace SourceStageTerminalFit

noncomputable def frozenChildAt_certificate (fit : SourceStageTerminalFit chart domain)
    (cap : List (SourceStageGate X k)) (B : ℤ)
    (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard E))
    (P : E →ₗ[ℝ] (Fin fit.q → ℝ)) (hP : ∀ x j, (fit.base x j : ℝ) = P (point x) j)
    (D : ℕ) (hD : 0 < D) (hden : ∀ x j, (fit.base x j).den ∣ D) (p : P₁)
    (hSaved : saved p = fit.savedMaskBase point P hP D hD hden)
    (hIntegral : integrality.HasTerminalForms root saved)
    (shapes : List (SourceStageTerminalGateShape E k))
    (hShapes : List.Forall₂ (SourceStageTerminalGateShape.Matches point) (chart.gates ++ cap) shapes) :
    SourceStageTerminalTableCertificate point root saved (fit.frozenChildAt cap B point integrality frozen) where
  shapes := fit.clippedChildShapes B P shapes ++ frozen.map (fun guard => ⟨0, -guard.linear⟩)
  gates_match h m := by
    have hfrozen : List.Forall₂ (SourceStageTerminalGateShape.Matches (rank := fit.rank) point)
        (frozen.map (·.toGate point)) (frozen.map (fun guard => ⟨0, -guard.linear⟩)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      apply List.forall₂_same.mpr
      intro guard _
      simp [SourceStageTerminalGateShape.Matches, SourceStageFrozenGuard.toGate, add_comm]
    exact List.rel_append (fit.clippedChildAt_matchesShapes cap B P shapes point hP hShapes h m) hfrozen
  masks h m := by
    change SourceStageMasks.HasTerminalForms root saved
      ((fun x _ _ => integralRationalVector (fit.labelBase h m x)) :: integrality)
    apply SourceStageMasks.HasTerminalForms.consIntegral hIntegral p
    intro _ _
    rw [hSaved]
    exact ⟨fit.intercept h m, fun _ => Iff.rfl⟩
  gated x h m z hg :=
    fit.frozenChildAt_all_gated_in_box cap B point integrality frozen h m x h m z hg
  lower hr h m := by
    let i : Fin fit.rank := ⟨0, by omega⟩
    let g : SourceStageGate X fit.rank := sourceStageBoxLower (-fit.boxRadius B) i
    refine ⟨g, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_))), ?_⟩
    · exact List.mem_flatMap.mpr ⟨i, by simp, by simp [g]⟩
    · norm_num [g, sourceStageBoxLower]
  upper hr h m := by
    let i : Fin fit.rank := ⟨0, by omega⟩
    let g : SourceStageGate X fit.rank := sourceStageBoxUpper (fit.boxRadius B) i
    refine ⟨g, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_))), ?_⟩
    · exact List.mem_flatMap.mpr ⟨i, by simp, by simp [g]⟩
    · norm_num [g, sourceStageBoxUpper]

theorem frozenChild_at_hasTerminalProfileCertificate (fit : SourceStageTerminalFit chart domain)
    (cap : List (SourceStageGate X k)) (B : ℤ)
    (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard E))
    (P : E →ₗ[ℝ] (Fin fit.q → ℝ)) (hP : ∀ x j, (fit.base x j : ℝ) = P (point x) j)
    (D : ℕ) (hD : 0 < D) (hden : ∀ x j, (fit.base x j).den ∣ D) (p : P₁)
    (hSaved : saved p = fit.savedMaskBase point P hP D hD hden)
    (hIntegral : integrality.HasTerminalForms root saved)
    (hrow : ∀ g ∈ chart.gates ++ cap, g.HasLinearBase point) :
    (RecursiveSourceChart.terminal fit.rank fit.small
      (fit.frozenChildAt cap B point integrality frozen)).HasTerminalProfileCertificate point root saved := by
  have hAffine (g : SourceStageGate X k) (hg : g ∈ chart.gates ++ cap) :
      ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, g.base x = L (point x) + c := by
    obtain ⟨L, hL⟩ := hrow g hg
    exact ⟨L, 0, fun x => (hL x).trans (add_zero _).symm⟩
  obtain ⟨shapes, hShapes⟩ := sourceStage_terminal_shapes_of_affine point _ hAffine
  exact ⟨fit.frozenChildAt_certificate cap B integrality frozen P hP D hD hden p hSaved hIntegral shapes hShapes⟩

end SourceStageTerminalFit

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalRoster. -/
section


/-! Actual terminal charts and exact omission of zero deferred counts. -/

namespace Erdos269Proof

def RecursiveSourceChart.isTerminal {X : Type*} : RecursiveSourceChart X → Bool
  | .terminal .. => true
  | _ => false

def sourceStageTerminalRoster {X : Type*} (roster : RecursiveSourceRoster X) : RecursiveSourceRoster X :=
  roster.filter (fun term => term.2.isTerminal)

theorem sourceStage_terminal_roster_member {X : Type*} (roster : RecursiveSourceRoster X)
    (term : ℤ × RecursiveSourceChart X) (ht : term ∈ sourceStageTerminalRoster roster) :
    ∃ (k : ℕ) (small : k ≤ 1) (table : ℤ → ℤ → SourceStageRawChart X k), term.2 = .terminal k small table := by
  have hterm := (List.mem_filter.mp ht).2
  cases heq : term.2 with
  | continued k raw => simp [RecursiveSourceChart.isTerminal, heq] at hterm
  | terminal k small table => exact ⟨k, small, table, rfl⟩
  | deferred k raw => simp [RecursiveSourceChart.isTerminal, heq] at hterm

theorem sourceStage_terminal_roster_exact {X : Type*} (roster : RecursiveSourceRoster X) (x : X) (h m : ℤ)
    (hnone : ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k), (c, .continued k raw) ∉ roster)
    (hzero : ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k),
      (c, .deferred k raw) ∈ roster → raw.count x h m = 0) :
    recursiveSourceRosterCount roster x h m = recursiveSourceRosterCount (sourceStageTerminalRoster roster) x h m := by
  induction roster with
  | nil => rfl
  | cons first rest ih =>
    have hrest := ih (fun c k raw ht => hnone c k raw (List.mem_cons_of_mem _ ht))
      (fun c k raw ht => hzero c k raw (List.mem_cons_of_mem _ ht))
    obtain ⟨c, chart⟩ := first
    cases chart with
    | continued k raw => exact (hnone c k raw List.mem_cons_self).elim
    | terminal k small table =>
      change c * (table h m).count x h m + recursiveSourceRosterCount rest x h m =
        c * (table h m).count x h m + recursiveSourceRosterCount (sourceStageTerminalRoster rest) x h m
      rw [hrest]
    | deferred k raw =>
      change c * raw.count x h m + recursiveSourceRosterCount rest x h m =
        recursiveSourceRosterCount (sourceStageTerminalRoster rest) x h m
      rw [hzero c k raw List.mem_cons_self, mul_zero, zero_add, hrest]

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalRosterProfile. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual filtered terminal roster supplies the tables, labels, and stable rounding keys. -/
namespace Erdos269Proof

open scoped BigOperators

variable {X E P₀ P₁ : Type*} [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
variable {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}

structure SourceStageTerminalOccurrence (point : X →+ E)
    (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)) (saved : P₁ → SourceStageSavedMaskBase X)
    (chart : RecursiveSourceChart X) where
  rank : ℕ
  small : rank ≤ 1
  table : ℤ → ℤ → SourceStageRawChart X rank
  chart_eq : chart = .terminal rank small table
  certificate : SourceStageTerminalTableCertificate point root saved table

namespace SourceStageTerminalOccurrence

variable {chart : RecursiveSourceChart X}

def tableAtRank (T : SourceStageTerminalOccurrence point root saved chart) {rank : ℕ} (hr : T.rank = rank) :
    ℤ → ℤ → SourceStageRawChart X rank :=
  hr ▸ T.table

def certificateAtRank (T : SourceStageTerminalOccurrence point root saved chart)
    {rank : ℕ} (hr : T.rank = rank) : SourceStageTerminalTableCertificate point root saved (T.tableAtRank hr) := by
  cases hr
  exact T.certificate

theorem count_tableAtRank (T : SourceStageTerminalOccurrence point root saved chart)
    {rank : ℕ} (hr : T.rank = rank) (x : X) (h m : ℤ) :
    (T.tableAtRank hr h m).count x h m = chart.count x h m := by
  cases hr
  exact (congrArg (fun c : RecursiveSourceChart X => c.count x h m) T.chart_eq).symm

end SourceStageTerminalOccurrence

abbrev SourceStageTerminalRosterData (point : X →+ E)
    (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)) (saved : P₁ → SourceStageSavedMaskBase X)
    (roster : RecursiveSourceRoster X) :=
  (j : Fin (sourceStageTerminalRoster roster).length) →
    SourceStageTerminalOccurrence point root saved ((sourceStageTerminalRoster roster).get j).2

noncomputable def sourceStageTerminalRosterData_of_certified (roster : RecursiveSourceRoster X)
    (hvalid : ∀ t ∈ roster, t.2.HasTerminalProfileCertificate point root saved) :
    SourceStageTerminalRosterData point root saved roster := by
  intro j
  let t := (sourceStageTerminalRoster roster).get j
  have ht : t ∈ sourceStageTerminalRoster roster := List.get_mem _ _
  have h : Nonempty (SourceStageTerminalOccurrence point root saved t.2) := by
    obtain ⟨k, small, table, htable⟩ := sourceStage_terminal_roster_member roster t ht
    have hc := hvalid t (List.mem_filter.mp ht).1
    rw [htable] at hc
    obtain ⟨C⟩ := hc
    exact ⟨⟨k, small, table, htable, C⟩⟩
  exact Classical.choice h

namespace SourceStageTerminalRosterData

variable {roster : RecursiveSourceRoster X}
variable (D : SourceStageTerminalRosterData point root saved roster)

abbrev Index (rank : ℕ) :=
  {j : Fin (sourceStageTerminalRoster roster).length // (D j).rank = rank}

def table {rank : ℕ} (j : D.Index rank) : ℤ → ℤ → SourceStageRawChart X rank :=
  (D j.1).tableAtRank j.2

def tableCertificate {rank : ℕ} (j : D.Index rank) :
    SourceStageTerminalTableCertificate point root saved (D.table j) :=
  (D j.1).certificateAtRank j.2

def shapes (rank : ℕ) (j : D.Index rank) : List (SourceStageTerminalGateShape E rank) :=
  (D.tableCertificate j).shapes

variable {L : Type*} (own scale : L → ℤ)

def family (rank : ℕ) : SourceStageTerminalFamily (D.Index rank × L) point rank :=
  sourceStageTerminalFamilyOfShapes point
    (fun a => D.table a.1 (own a.2) (scale a.2)) (fun a => own a.2) (fun a => scale a.2)
    Prod.fst (D.shapes rank) (fun a => (D.tableCertificate a.1).gates_match (own a.2) (scale a.2))

def gateKey (j : (D.family own scale 1).Gate) : SourceStageTerminalShapeKey (D.shapes 1) :=
  sourceStageTerminalShapeKey point _ _ _ _ _ _ j

noncomputable def roundLinear (r : SourceStageTerminalShapeKey (D.shapes 1)) : E →ₗ[ℝ] ℝ :=
  sourceStageTerminalShapeSlope ((D.shapes 1 r.1).get r.2)

theorem endpointSlope_eq (j : (D.family own scale 1).Gate) :
    (D.family own scale 1).endpointSlope j = D.roundLinear (D.gateKey own scale j) :=
  sourceStageTerminalFamilyOfShapes_endpointSlope point _ _ _ _ _ _ j

theorem family_count_eq (rank : ℕ) (j : D.Index rank × L) (x : X) :
    ((D.family own scale rank).chart j).count x ((D.family own scale rank).ownLabel j)
      ((D.family own scale rank).scaleLabel j) =
        ((sourceStageTerminalRoster roster).get j.1.1).2.count x (own j.2) (scale j.2) :=
  (D j.1.1).count_tableAtRank j.1.2 x (own j.2) (scale j.2)

theorem family_hasPeriods (rank : ℕ) :
    (D.family own scale rank).HasPeriods (sourceStageTerminalMixedPeriods root saved) :=
  SourceStageMasks.HasTerminalForms.ofChartFamily (D.family own scale rank)
    (fun j => (D.tableCertificate j.1).masks (own j.2) (scale j.2))

variable [Fintype L] [DecidableEq L]

abbrev Profile :=
  SourceStageTerminalProfile (D.family own scale 0) (D.family own scale 1)
    (sourceStageTerminalMixedPeriods root saved) (D.gateKey own scale)

noncomputable def profile (x : X) : D.Profile own scale :=
  sourceStageTerminalProfile (D.family own scale 0) (D.family own scale 1)
    (sourceStageTerminalMixedPeriods root saved) (D.gateKey own scale) D.roundLinear x

end SourceStageTerminalRosterData

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalRegistry. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Combine the finite arithmetic-mask registries of the actual selected terminal occurrences. -/
namespace Erdos269Proof

open scoped BigOperators

variable {X E P₀ P₁ P₂ : Type*} [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
variable {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)}
variable {saved : P₁ → SourceStageSavedMaskBase X} {larger : P₂ → SourceStageSavedMaskBase X}

theorem SourceStageMasks.HasTerminalForms.mapSaved {masks : SourceStageMasks X}
    (hmasks : masks.HasTerminalForms root saved) (index : P₁ → P₂)
    (hindex : ∀ p, larger (index p) = saved p) :
    masks.HasTerminalForms root larger := by
  intro f hf h m
  rcases hmasks f hf h m with hRoot | ⟨p, offset, he⟩
  · exact Or.inl hRoot
  · refine Or.inr ⟨index p, ?_⟩
    rw [hindex p]
    exact ⟨offset, he⟩

theorem RecursiveSourceChart.HasTerminalProfileCertificate.mapSaved
    {chart : RecursiveSourceChart X} (hc : chart.HasTerminalProfileCertificate point root saved)
    (index : P₁ → P₂) (hindex : ∀ p, larger (index p) = saved p) :
    chart.HasTerminalProfileCertificate point root larger := by
  cases chart with
  | continued => trivial
  | deferred => trivial
  | terminal rank small table =>
    obtain ⟨C⟩ := hc
    exact ⟨⟨C.shapes, C.gates_match,
      fun h m => SourceStageMasks.HasTerminalForms.mapSaved (C.masks h m) index hindex,
      C.gated, C.lower, C.upper⟩⟩

structure SourceStageTerminalLocalRegistry (point : X →+ E)
    (root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)) (perTerm : ℕ) (Dmax : ℝ)
    (chart : RecursiveSourceChart X) where
  size : ℕ
  size_le : size ≤ perTerm
  bases : Fin size → SourceStageSavedMaskBase X
  denominator_le : ∀ p, ((bases p).denominator : ℝ) ≤ Dmax
  certificate : chart.HasTerminalProfileCertificate point root bases

theorem sourceStageTerminalRosterData_of_local_registries (roster : RecursiveSourceRoster X)
    (perTerm : ℕ) (Dmax : ℝ)
    (hlocal : ∀ j : Fin (sourceStageTerminalRoster roster).length,
      Nonempty (SourceStageTerminalLocalRegistry point root perTerm Dmax
        ((sourceStageTerminalRoster roster).get j).2)) :
    ∃ (sizes : Fin (sourceStageTerminalRoster roster).length → ℕ)
      (bases : (Σ j, Fin (sizes j)) → SourceStageSavedMaskBase X),
      Fintype.card (Σ j, Fin (sizes j)) ≤ roster.length * perTerm ∧
        (∀ p, ((bases p).denominator : ℝ) ≤ Dmax) ∧
        Nonempty (SourceStageTerminalRosterData point root bases roster) := by
  let terminal := sourceStageTerminalRoster roster
  let localCert (j : Fin terminal.length) := Classical.choice (hlocal j)
  let sizes (j : Fin terminal.length) := (localCert j).size
  let bases (p : Σ j, Fin (sizes j)) := (localCert p.1).bases p.2
  have hsize : Fintype.card (Σ j, Fin (sizes j)) ≤ roster.length * perTerm := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _j : Fin terminal.length, perTerm := Finset.sum_le_sum (fun j _ => (localCert j).size_le)
      _ = terminal.length * perTerm := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (List.length_filter_le _ _)
  have hvalid : ∀ t ∈ roster, t.2.HasTerminalProfileCertificate point root bases := by
    rintro ⟨c, t⟩ ht
    cases t with
    | continued => trivial
    | deferred => trivial
    | terminal rank small table =>
      have ht' : (c, RecursiveSourceChart.terminal rank small table) ∈ terminal :=
        List.mem_filter.mpr ⟨ht, rfl⟩
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp ht'
      have h := RecursiveSourceChart.HasTerminalProfileCertificate.mapSaved (localCert j).certificate
        (fun p => (⟨j, p⟩ : Σ j, Fin (sizes j))) (larger := bases) (fun _ => rfl)
      have heq : ((sourceStageTerminalRoster roster).get j).2 = .terminal rank small table :=
        congrArg Prod.snd hj
      exact (congrArg (fun chart => chart.HasTerminalProfileCertificate point root bases) heq).mp h
  exact ⟨sizes, bases, hsize, fun p => (localCert p.1).denominator_le p.2,
    ⟨sourceStageTerminalRosterData_of_certified roster hvalid⟩⟩

end Erdos269Proof

end

/- Inlined local module SourceStageProfileBranchRegistry. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Every active fit contributes one saved arithmetic mask base and inherits the existing ones. -/
namespace Erdos269Proof

variable {G E P : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
  [DecidableEq (SourceStageSavedMaskBase G)]
variable {point : G →+ E} {root : P → Submodule ℤ ((G × ℤ) × ℤ)}

theorem SourceStageMasks.HasTerminalForms.monoSavedFinset {a b : Finset (SourceStageSavedMaskBase G)}
    {masks : SourceStageMasks G} (h : masks.HasTerminalForms root (fun j : a => j.1))
    (hab : a ⊆ b) : masks.HasTerminalForms root (fun j : b => j.1) :=
  SourceStageMasks.HasTerminalForms.mapSaved h (fun j => ⟨j.1, hab j.2⟩) (fun _ => rfl)

def RecursiveSourceChart.HasProfileRegistry (point : G →+ E) (root : P → Submodule ℤ ((G × ℤ) × ℤ))
    (saved : Finset (SourceStageSavedMaskBase G)) (chart : RecursiveSourceChart G) : Prop :=
  match chart with
  | .continued _ chart => ∃ data : SourceStageContinuedData chart point,
      data.integrality.HasTerminalForms root (fun j : saved => j.1)
  | .terminal k small table => (RecursiveSourceChart.terminal k small table).HasTerminalProfileCertificate
      point root (fun j : saved => j.1)
  | .deferred .. => True

theorem RecursiveSourceChart.HasProfileRegistry.mono {a b : Finset (SourceStageSavedMaskBase G)}
    {chart : RecursiveSourceChart G} (h : chart.HasProfileRegistry point root a) (hab : a ⊆ b) :
    chart.HasProfileRegistry point root b := by
  cases chart with
  | continued k chart =>
    obtain ⟨data, hd⟩ := h
    exact ⟨data, SourceStageMasks.HasTerminalForms.monoSavedFinset hd hab⟩
  | deferred => trivial
  | terminal k small table =>
    change (RecursiveSourceChart.terminal k small table).HasTerminalProfileCertificate point root (fun j : a => j.1) at h
    change (RecursiveSourceChart.terminal k small table).HasTerminalProfileCertificate point root (fun j : b => j.1)
    exact RecursiveSourceChart.HasTerminalProfileCertificate.mapSaved h
      (fun j : a => (⟨j.1, hab j.2⟩ : b)) (fun _ => rfl)

theorem RecursiveSourceChart.HasProfileRegistry.terminal {saved : Finset (SourceStageSavedMaskBase G)}
    {chart : RecursiveSourceChart G} (h : chart.HasProfileRegistry point root saved) :
    chart.HasTerminalProfileCertificate point root (fun j : saved => j.1) := by
  cases chart with
  | continued => trivial
  | deferred => trivial
  | terminal => exact h

theorem RecursiveSourceChart.HasProfileRegistry.passive {saved : Finset (SourceStageSavedMaskBase G)}
    {chart : RecursiveSourceChart G} (h : chart.HasProfileRegistry point root saved)
    (hPassive : chart.continuedRanksBelow 0) (e A : ℤ) :
    (chart.translateLabels e A).HasProfileRegistry point root saved := by
  cases chart with
  | continued k chart => exact (Nat.not_lt_zero _ hPassive).elim
  | deferred => trivial
  | terminal k small table =>
    change (RecursiveSourceChart.terminal k small table).HasTerminalProfileCertificate point root (fun j : saved => j.1) at h
    change ((RecursiveSourceChart.terminal k small table).translateLabels e A).HasTerminalProfileCertificate
      point root (fun j : saved => j.1)
    exact RecursiveSourceChart.HasTerminalProfileCertificate.translateLabels h e A

def RecursiveSourceChart.HasProfileRegistryWithFrozen (point : G →+ E) (root : P → Submodule ℤ ((G × ℤ) × ℤ))
    (saved : Finset (SourceStageSavedMaskBase G)) (frozen : List (SourceStageFrozenGuard E))
    (chart : RecursiveSourceChart G) : Prop :=
  match chart with
  | .continued _ chart => ∃ data : SourceStageContinuedData chart point,
      data.frozen = frozen ∧ data.integrality.HasTerminalForms root (fun j : saved => j.1)
  | chart => chart.HasProfileRegistry point root saved

theorem RecursiveSourceChart.HasProfileRegistryWithFrozen.base {saved : Finset (SourceStageSavedMaskBase G)}
    {frozen : List (SourceStageFrozenGuard E)} {chart : RecursiveSourceChart G}
    (h : chart.HasProfileRegistryWithFrozen point root saved frozen) : chart.HasProfileRegistry point root saved := by
  cases chart with
  | continued k raw =>
    obtain ⟨data, _, hmasks⟩ := h
    exact ⟨data, hmasks⟩
  | terminal | deferred => exact h

theorem RecursiveSourceChart.HasProfileRegistryWithFrozen.mono {a b : Finset (SourceStageSavedMaskBase G)}
    {frozen : List (SourceStageFrozenGuard E)} {chart : RecursiveSourceChart G}
    (h : chart.HasProfileRegistryWithFrozen point root a frozen) (hab : a ⊆ b) :
    chart.HasProfileRegistryWithFrozen point root b frozen := by
  cases chart with
  | continued k raw =>
    obtain ⟨data, hfrozen, hmasks⟩ := h
    exact ⟨data, hfrozen, SourceStageMasks.HasTerminalForms.monoSavedFinset hmasks hab⟩
  | terminal k small table =>
    change (RecursiveSourceChart.terminal k small table).HasProfileRegistry point root b
    exact RecursiveSourceChart.HasProfileRegistry.mono (RecursiveSourceChart.HasProfileRegistryWithFrozen.base h) hab
  | deferred => trivial

theorem SourceStagePreparedLeaf.profile_registry_delta_withFrozen
    {k : ℕ} {chart : SourceStageRawChart G k} {outer : Set G} {M U : ℕ} {A H : ℤ}
    {cap : List (SourceStageGate G k)} {B : ℤ}
    {integrality : SourceStageMasks G} {frozen : List (SourceStageFrozenGuard E)}
    {Q : ℕ} {Dmax : ℝ} {sparse : Prop} {child : RecursiveSourceChart G}
    (leaf : SourceStagePreparedLeaf chart outer M U A H point cap B integrality frozen Q Dmax sparse child)
    {saved : Finset (SourceStageSavedMaskBase G)}
    (hIntegral : integrality.HasTerminalForms root (fun j : saved => j.1))
    (hrow : ∀ g ∈ chart.gates ++ cap, g.HasLinearBase point) :
    ∃ extra : Finset (SourceStageSavedMaskBase G), extra.card ≤ 1 ∧
      (∀ b ∈ extra, (b.denominator : ℝ) ≤ Dmax) ∧
        child.HasProfileRegistryWithFrozen point root (saved ∪ extra) frozen := by
  cases leaf with
  | sparse hs => exact ⟨∅, by simp, by simp, trivial⟩
  | ratio f h => exact ⟨∅, by simp, by simp, trivial⟩
  | terminal fit D hD hDmax P hP hden affineGates =>
    let b := fit.savedMaskBase point P hP D hD hden
    let extra : Finset (SourceStageSavedMaskBase G) := {b}
    let i : ↥(saved ∪ extra) := ⟨b, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    refine ⟨extra, by simp [extra], ?_, ?_⟩
    · intro p hp
      rw [show p = b from Finset.mem_singleton.mp hp]
      exact hDmax
    · exact fit.frozenChild_at_hasTerminalProfileCertificate cap B integrality frozen P hP D hD hden i rfl
        (SourceStageMasks.HasTerminalForms.monoSavedFinset hIntegral Finset.subset_union_left) hrow
  | continued fit large D hD hDmax P hP hden period hp hbound hownDen hnewPeriod hnewOwn hlinear hmasks =>
    let b := fit.savedMaskBase point P hP D hD hden
    let extra : Finset (SourceStageSavedMaskBase G) := {b}
    let i : ↥(saved ∪ extra) := ⟨b, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    let T := sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
    let radius := sourceStageBoxImageRadius T B
    let tests : SourceStageMasks G :=
      (fun x (h m : ℤ) => integralRationalVector (fit.base x + h • fit.own + m • fit.scale)) :: integrality
    let data : SourceStageContinuedData (fit.clippedChild cap B) point :=
      ⟨-radius, radius, fun _ _ _ => rfl, hlinear, tests, frozen, hmasks, Q * period, hnewPeriod, by
        apply SourceStageMasks.HasOwnPeriod.left (b := frozen.map (fun guard x _ m => guard.holds (point x) m))
        rw [← show (fit.clippedChild cap B).masks = tests ++ _ from hmasks]
        exact hnewOwn⟩
    refine ⟨extra, by simp [extra], ?_, ⟨data, rfl, ?_⟩⟩
    · intro p hp
      rw [show p = b from Finset.mem_singleton.mp hp]
      exact hDmax
    · have hOld : integrality.HasTerminalForms root (fun j : ↥(saved ∪ extra) => j.1) :=
        SourceStageMasks.HasTerminalForms.monoSavedFinset hIntegral Finset.subset_union_left
      apply SourceStageMasks.HasTerminalForms.consIntegral hOld i
      intro h m
      refine ⟨h • fit.own + m • fit.scale, fun x => ?_⟩
      change integralRationalVector (fit.base x + h • fit.own + m • fit.scale) ↔
        integralRationalVector (fit.base x + (h • fit.own + m • fit.scale))
      rw [add_assoc]

theorem SourceStagePreparedLeaf.profile_registry_delta
    {k : ℕ} {chart : SourceStageRawChart G k} {outer : Set G} {M U : ℕ} {A H : ℤ}
    {cap : List (SourceStageGate G k)} {B : ℤ}
    {integrality : SourceStageMasks G} {frozen : List (SourceStageFrozenGuard E)}
    {Q : ℕ} {Dmax : ℝ} {sparse : Prop} {child : RecursiveSourceChart G}
    (leaf : SourceStagePreparedLeaf chart outer M U A H point cap B integrality frozen Q Dmax sparse child)
    {saved : Finset (SourceStageSavedMaskBase G)}
    (hIntegral : integrality.HasTerminalForms root (fun j : saved => j.1))
    (hrow : ∀ g ∈ chart.gates ++ cap, g.HasLinearBase point) :
    ∃ extra : Finset (SourceStageSavedMaskBase G), extra.card ≤ 1 ∧
      (∀ b ∈ extra, (b.denominator : ℝ) ≤ Dmax) ∧ child.HasProfileRegistry point root (saved ∪ extra) := by
  obtain ⟨extra, hCard, hDen, hValid⟩ := leaf.profile_registry_delta_withFrozen hIntegral hrow
  exact ⟨extra, hCard, hDen, RecursiveSourceChart.HasProfileRegistryWithFrozen.base hValid⟩

end Erdos269Proof

end

/- Inlined local module SourceStageTerminalRosterBalance. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A single mixed profile balances the actual signed terminal roster at every labelled pair. -/
namespace Erdos269Proof

open scoped BigOperators

variable {X E P₀ P₁ L : Type*} [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
  [Fintype L] [DecidableEq L]
variable {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}
variable {roster : RecursiveSourceRoster X}


theorem sourceStageTerminalRoster_profile_balanced_of_subset
    (D : SourceStageTerminalRosterData point root saved roster) (own scale : L → ℤ)
    (subroster : RecursiveSourceRoster X)
    (hsubset : ∀ t ∈ sourceStageTerminalRoster subroster, t ∈ sourceStageTerminalRoster roster)
    (x : Fin 4 → X) (hx : x 0 + x 3 = x 1 + x 2)
    (hprofile : ∀ i, D.profile own scale (x 0) = D.profile own scale (x i)) (label : L) :
    recursiveSourceRosterCount (sourceStageTerminalRoster subroster) (x 0) (own label) (scale label) +
      recursiveSourceRosterCount (sourceStageTerminalRoster subroster) (x 3) (own label) (scale label) =
    recursiveSourceRosterCount (sourceStageTerminalRoster subroster) (x 1) (own label) (scale label) +
      recursiveSourceRosterCount (sourceStageTerminalRoster subroster) (x 2) (own label) (scale label) := by
  have hterm := sourceStageTerminalRosterTerm_balanced (D.family own scale 0) (D.family own scale 1)
    (sourceStageTerminalMixedPeriods root saved) (D.gateKey own scale) D.roundLinear x hx hprofile
    (D.endpointSlope_eq own scale) (D.family_hasPeriods own scale 0) (D.family_hasPeriods own scale 1)
    (fun l i _ hg => (D.tableCertificate l.1).gated (x i) (own l.2) (scale l.2) 0 hg)
    (fun l => (D.tableCertificate l.1).lower rfl (own l.2) (scale l.2))
    (fun l => (D.tableCertificate l.1).upper rfl (own l.2) (scale l.2))
    (fun l i _ z hg => (D.tableCertificate l.1).gated (x i) (own l.2) (scale l.2) z hg)
  let terminal := sourceStageTerminalRoster subroster
  have hbalanced (j : Fin terminal.length) :
      (terminal.get j).2.count (x 0) (own label) (scale label) +
        (terminal.get j).2.count (x 3) (own label) (scale label) =
      (terminal.get j).2.count (x 1) (own label) (scale label) +
        (terminal.get j).2.count (x 2) (own label) (scale label) := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (hsubset (terminal.get j) (List.get_mem _ _))
    rw [← hk]
    by_cases h0 : (D k).rank = 0
    · have hb := hterm (.inl (⟨k, h0⟩, label))
      simpa only [sourceStageTerminalRosterTerm, Sum.elim_inl, D.family_count_eq] using hb
    · have h1 : (D k).rank = 1 := by have := (D k).small; omega
      have hb := hterm (.inr (⟨k, h1⟩, label))
      simpa only [sourceStageTerminalRosterTerm, Sum.elim_inr, D.family_count_eq] using hb
  have hsum (y : X) : recursiveSourceRosterCount terminal y (own label) (scale label) =
      ∑ j : Fin terminal.length, (terminal.get j).1 * (terminal.get j).2.count y (own label) (scale label) := by
    unfold recursiveSourceRosterCount
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map terminal _).symm
  change recursiveSourceRosterCount terminal (x 0) _ _ + recursiveSourceRosterCount terminal (x 3) _ _ =
    recursiveSourceRosterCount terminal (x 1) _ _ + recursiveSourceRosterCount terminal (x 2) _ _
  simp only [hsum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add, ← mul_add, hbalanced j]

theorem sourceStageTerminalRoster_profile_balanced
    (D : SourceStageTerminalRosterData point root saved roster) (own scale : L → ℤ)
    (x : Fin 4 → X) (hx : x 0 + x 3 = x 1 + x 2)
    (hprofile : ∀ i, D.profile own scale (x 0) = D.profile own scale (x i)) (label : L) :
    recursiveSourceRosterCount (sourceStageTerminalRoster roster) (x 0) (own label) (scale label) +
      recursiveSourceRosterCount (sourceStageTerminalRoster roster) (x 3) (own label) (scale label) =
    recursiveSourceRosterCount (sourceStageTerminalRoster roster) (x 1) (own label) (scale label) +
      recursiveSourceRosterCount (sourceStageTerminalRoster roster) (x 2) (own label) (scale label) :=
  sourceStageTerminalRoster_profile_balanced_of_subset D own scale roster (fun _ h => h) x hx hprofile label

end Erdos269Proof

end

/- Inlined local module ForcingSelectedSource. -/
section



/-! The terminal word uses the multiplier already chosen for the combined forcing deletions. -/

namespace Erdos269Proof

theorem sourceStage_terminal_word_at_selected_multiplier {X ι : Type*}
    (roster : ℕ → RecursiveSourceRoster X) (outer : ℕ → Set X)
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ)
    (scaleCap shiftCap amp : ℕ → ℤ) (survives : ℕ → X → ℤ → Prop) (steps M U : ℕ)
    (hscale : 1 ≤ scaleCap steps) (hshift : 0 ≤ shiftCap steps)
    (hnone : ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k), (c, .continued k raw) ∉ roster steps)
    (hword : ∀ x h m, sourceStageGuardedDomain outer M U scaleCap shiftCap amp survives steps x h m →
      recursiveSourceRosterCount (roster steps) x h m =
        recursiveSourceWord slots clock amp (recursiveSourceRosterCount (roster 0)) steps x h m)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2 * M)) {x : X} (hx : x ∈ outer steps)
    (hsurvives : sourceStageAncestorSurvives amp survives steps x μ)
    {u : ℤ} (hu : -(U : ℤ) ≤ u) (hnegative : u ≤ -1)
    (hzero : ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k),
      (c, .deferred k raw) ∈ roster steps → raw.count x u μ = 0) :
    recursiveSourceWord slots clock amp (recursiveSourceRosterCount (roster 0)) steps x u μ =
      recursiveSourceRosterCount (sourceStageTerminalRoster (roster steps)) x u μ := by
  let L : SourceStageLongLabel := ⟨1, 0⟩
  have hL : L.bounded (scaleCap steps) (shiftCap steps) := by
    simp [L, SourceStageLongLabel.bounded, hscale, hshift]
  have hμ' := Finset.mem_Ico.mp hμ
  have hforecast : sourceStageForecastDomain (outer steps) M U (scaleCap steps) (shiftCap steps) x u μ :=
    ⟨hx, L, u, μ, hL, hu, hnegative, hμ'.1, hμ'.2,
      by simp [L, SourceStageLongLabel.own], by simp [L, SourceStageLongLabel.scale]⟩
  exact (hword x u μ ⟨hforecast, hsurvives⟩).symm.trans
    (sourceStage_terminal_roster_exact (roster steps) x u μ hnone hzero)

end Erdos269Proof


end

/- Inlined local module SourceStageSelectedTerminalProfile. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The exact mixed terminal profile cancels every left short label at the selected multiplier. -/
namespace Erdos269Proof

abbrev SourceStageShortLabel (U : ℕ) := ↥(Finset.Icc (-(U : ℤ)) (-1))

namespace SourceStageTerminalRosterData

variable {X E P₀ P₁ : Type*} [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
variable {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}
variable {roster : RecursiveSourceRoster X}

abbrev ShortProfile (D : SourceStageTerminalRosterData point root saved roster) (U μ : ℕ) :=
  D.Profile (fun l : SourceStageShortLabel U => l.1) (fun _ => (μ : ℤ))

noncomputable def shortProfile (D : SourceStageTerminalRosterData point root saved roster) (U μ : ℕ)
    (x : X) : D.ShortProfile U μ :=
  D.profile (fun l : SourceStageShortLabel U => l.1) (fun _ => (μ : ℤ)) x

end SourceStageTerminalRosterData


theorem sourceStage_terminal_word_profile_balanced {X E ι P₀ P₁ : Type*}
    [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
    {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}
    (roster : ℕ → RecursiveSourceRoster X) (outer : ℕ → Set X)
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (scaleCap shiftCap amp : ℕ → ℤ)
    (survives : ℕ → X → ℤ → Prop) (steps M U : ℕ)
    (D : SourceStageTerminalRosterData point root saved (roster steps))
    (hscale : 1 ≤ scaleCap steps) (hshift : 0 ≤ shiftCap steps)
    (hnone : ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k), (c, .continued k raw) ∉ roster steps)
    (hword : ∀ x h m, sourceStageGuardedDomain outer M U scaleCap shiftCap amp survives steps x h m →
      recursiveSourceRosterCount (roster steps) x h m =
        recursiveSourceWord slots clock amp (recursiveSourceRosterCount (roster 0)) steps x h m)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2 * M)) (x : Fin 4 → X)
    (hx : x 0 + x 3 = x 1 + x 2)
    (hprofile : ∀ i, D.shortProfile U μ (x 0) = D.shortProfile U μ (x i))
    (houter : ∀ i, x i ∈ outer steps)
    (hsurvives : ∀ i, sourceStageAncestorSurvives amp survives steps (x i) μ)
    (hzero : ∀ i (u : ℤ), -(U : ℤ) ≤ u → u ≤ -1 → ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k),
      (c, .deferred k raw) ∈ roster steps → raw.count (x i) u μ = 0) :
    ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
      recursiveSourceWord slots clock amp (recursiveSourceRosterCount (roster 0)) steps (x 0) u μ +
        recursiveSourceWord slots clock amp (recursiveSourceRosterCount (roster 0)) steps (x 3) u μ =
      recursiveSourceWord slots clock amp (recursiveSourceRosterCount (roster 0)) steps (x 1) u μ +
        recursiveSourceWord slots clock amp (recursiveSourceRosterCount (roster 0)) steps (x 2) u μ := by
  intro u hu hu'
  let l : SourceStageShortLabel U := ⟨u, Finset.mem_Icc.mpr ⟨hu, hu'⟩⟩
  have hAt (i : Fin 4) := sourceStage_terminal_word_at_selected_multiplier roster outer slots clock
    scaleCap shiftCap amp survives steps M U hscale hshift hnone hword hμ (houter i)
    (hsurvives i) hu hu' (hzero i u hu hu')
  rw [hAt 0, hAt 3, hAt 1, hAt 2]
  exact sourceStageTerminalRoster_profile_balanced D
    (fun l : SourceStageShortLabel U => l.1) (fun _ => (μ : ℤ)) x hx hprofile l

end Erdos269Proof

end

/- Inlined local module SourceStageAdaptiveWord. -/
section


/-! Exact invariants of the realized sequence of source charts. -/

namespace Erdos269Proof.SourceStageRealizedTrace

variable {R X ι : Type*} {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  (run : SourceStageRealizedTrace R X ι steps M U arity scaleCap shiftCap ampCap stepCap)

noncomputable def amplifier (i : ℕ) : ℤ :=
  if hi : i < steps then (run.link ⟨i, hi⟩).amplifier else 1

noncomputable def slots (i : ℕ) : Finset ι :=
  if hi : i < steps then (run.link ⟨i, hi⟩).slots else ∅

noncomputable def clock (i : ℕ) : ι → R → ℤ :=
  if hi : i < steps then (run.link ⟨i, hi⟩).clock else fun _ _ => 0

theorem amplifier_on (i : Fin steps) : run.amplifier i = (run.link i).amplifier := by
  simp [amplifier, i.isLt]

theorem slots_on (i : Fin steps) : run.slots i = (run.link i).slots := by
  simp [slots, i.isLt]

theorem clock_on (i : Fin steps) : run.clock i = (run.link i).clock := by
  simp [clock, i.isLt]


theorem guards_iff (hinit : (run.level 0).allGuards = (run.level 0).guard)
    {i : ℕ} (hi : i ≤ steps) (x : X) (m : ℤ) :
    (run.level i).allGuards x m ↔ sourceStageAncestorSurvives run.amplifier
      (fun j => (run.level j).guard) i x m := by
  induction i generalizing m with
  | zero => simp [hinit, sourceStageAncestorSurvives]
  | succ i ih =>
    let j : Fin steps := ⟨i, hi⟩
    have ha : run.amplifier i = (run.link j).amplifier := run.amplifier_on j
    have hadvance : run.level (i + 1) = (run.link j).next := run.advance j
    simp only [sourceStageAncestorSurvives, hadvance, ha, SourceStageAdaptiveLink.next]
    exact and_congr_right (fun _ => ih (Nat.le_of_succ_le hi) _)

theorem roster_length_le {i : ℕ} (hi : i ≤ steps) (row : R) :
    ((run.level i).roster row).length ≤ ((run.level 0).roster row).length * arity ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    let j : Fin steps := ⟨i, hi⟩
    have hadvance : run.level (i + 1) = (run.link j).next := run.advance j
    rw [hadvance]
    exact ((run.link j).length_bound row).trans (by
      rw [pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hi)))

theorem continued_rank_le (rankBound : ℕ)
    (hinitial : ∀ (row : R) (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k), (c, .continued k raw) ∈
      (run.level 0).roster row → k ≤ rankBound)
    {i : ℕ} (hi : i ≤ steps) (row : R) (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k)
    (hraw : (c, .continued k raw) ∈ (run.level i).roster row) :
    k + i ≤ rankBound := by
  induction i generalizing c k with
  | zero => simpa only [add_zero] using hinitial row c k raw hraw
  | succ i ih =>
    let j : Fin steps := ⟨i, hi⟩
    have hmem : (c, .continued k raw) ∈ (run.link j).roster row := by
      have ha : run.level (i + 1) = (run.link j).next := run.advance j
      simpa only [ha, SourceStageAdaptiveLink.next] using hraw
    obtain ⟨c₀, k₀, prior, hprior, hdrop⟩ := (run.link j).rank_drop row c k raw hmem
    have hb := ih (Nat.le_of_succ_le hi) c₀ k₀ prior hprior
    omega


private theorem word_exact_at_survivors {i : ℕ} (hi : i ≤ steps) (row : R)
    (x : X) (h m : ℤ)
    (hforecast : sourceStageForecastDomain (run.level i).outer M U (scaleCap i) (shiftCap i) x h m)
    (hguards : (run.level i).allGuards x m) :
    recursiveSourceRosterCount ((run.level i).roster row) x h m =
      recursiveSourceWord run.slots (fun j k => run.clock j k row) run.amplifier
        (recursiveSourceRosterCount ((run.level 0).roster row)) i x h m := by
  induction i generalizing h m with
  | zero => rfl
  | succ i ih =>
    let j : Fin steps := ⟨i, hi⟩
    let link := run.link j
    have ha : run.amplifier i = link.amplifier := run.amplifier_on j
    have hslots : run.slots i = link.slots := run.slots_on j
    have hclock : run.clock i = link.clock := run.clock_on j
    have hadvance : run.level (i + 1) = link.next := run.advance j
    have hnew : sourceStageForecastDomain link.outer M U (scaleCap (i + 1)) (shiftCap (i + 1)) x h m := by
      simpa only [hadvance, SourceStageAdaptiveLink.next] using hforecast
    have hsurv : link.guard x m ∧ (run.level i).allGuards x (link.amplifier * m) := by
      simpa only [hadvance, SourceStageAdaptiveLink.next] using hguards
    rw [hadvance, recursiveSourceWord, hslots, hclock, ha]
    change recursiveSourceRosterCount (link.roster row) x h m = _
    rw [← link.exact_count row x h m hnew hsurv.1 hsurv.2]
    apply sourceStagePacketSum_congr
    intro S hS
    exact ih (Nat.le_of_succ_le hi) _ _ (link.forecast_prepend row S hS x h m hnew) hsurv.2

theorem word_exact
    (hinit : (run.level 0).allGuards = (run.level 0).guard)
    {i : ℕ} (hi : i ≤ steps) (row : R) (x : X) (h m : ℤ)
    (hguarded : sourceStageGuardedDomain (fun j => (run.level j).outer) M U scaleCap shiftCap
      run.amplifier (fun j => (run.level j).guard) i x h m) :
    recursiveSourceRosterCount ((run.level i).roster row) x h m =
      recursiveSourceWord run.slots (fun j k => run.clock j k row) run.amplifier
        (recursiveSourceRosterCount ((run.level 0).roster row)) i x h m :=
  run.word_exact_at_survivors hi row x h m hguarded.1 ((run.guards_iff hinit hi x m).mpr hguarded.2)

end Erdos269Proof.SourceStageRealizedTrace


end

/- Inlined local module SourceStageJointTerminalProfile. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! One mixed profile covers every row of the realized final source roster. -/
namespace Erdos269Proof

open scoped BigOperators

noncomputable def sourceStageJointTerminalRoster {R X : Type*} [Fintype R]
    (roster : R → RecursiveSourceRoster X) : RecursiveSourceRoster X :=
  (Finset.univ : Finset R).toList.flatMap roster

theorem mem_sourceStageJointTerminalRoster {R X : Type*} [Fintype R]
    (roster : R → RecursiveSourceRoster X) (t : ℤ × RecursiveSourceChart X) :
    t ∈ sourceStageJointTerminalRoster roster ↔ ∃ row, t ∈ roster row := by
  simp [sourceStageJointTerminalRoster, List.mem_flatMap]

theorem sourceStageJointTerminalRoster_length {R X : Type*} [Fintype R]
    (roster : R → RecursiveSourceRoster X) :
    (sourceStageJointTerminalRoster roster).length = ∑ row, (roster row).length := by
  simp only [sourceStageJointTerminalRoster, List.length_flatMap, Finset.sum_map_toList]

section JointProfile

variable {R X E P₀ P₁ L : Type*} [Fintype R] [AddCommGroup X] [AddCommGroup E] [Module ℝ E]
    {point : X →+ E} {root : P₀ → Submodule ℤ ((X × ℤ) × ℤ)} {saved : P₁ → SourceStageSavedMaskBase X}

noncomputable def sourceStageJointTerminalRosterData_of_certified
    (roster : R → RecursiveSourceRoster X)
    (hvalid : ∀ row t, t ∈ roster row → t.2.HasTerminalProfileCertificate point root saved) :
    SourceStageTerminalRosterData point root saved (sourceStageJointTerminalRoster roster) :=
  sourceStageTerminalRosterData_of_certified _ (fun t ht => by
    obtain ⟨row, hr⟩ := (mem_sourceStageJointTerminalRoster roster t).mp ht
    exact hvalid row t hr)

theorem sourceStage_joint_terminal_roster_profile_balanced [Fintype L] [DecidableEq L]
    (roster : R → RecursiveSourceRoster X)
    (D : SourceStageTerminalRosterData point root saved (sourceStageJointTerminalRoster roster))
    (own scale : L → ℤ) (x : Fin 4 → X) (hx : x 0 + x 3 = x 1 + x 2)
    (hprofile : ∀ i, D.profile own scale (x 0) = D.profile own scale (x i)) (row : R) (label : L) :
    recursiveSourceRosterCount (sourceStageTerminalRoster (roster row)) (x 0) (own label) (scale label) +
      recursiveSourceRosterCount (sourceStageTerminalRoster (roster row)) (x 3) (own label) (scale label) =
    recursiveSourceRosterCount (sourceStageTerminalRoster (roster row)) (x 1) (own label) (scale label) +
      recursiveSourceRosterCount (sourceStageTerminalRoster (roster row)) (x 2) (own label) (scale label) := by
  apply sourceStageTerminalRoster_profile_balanced_of_subset D own scale (roster row) _ x hx hprofile label
  intro t ht
  obtain ⟨hm, hterm⟩ := List.mem_filter.mp ht
  exact List.mem_filter.mpr ⟨(mem_sourceStageJointTerminalRoster roster t).mpr ⟨row, hm⟩, hterm⟩


theorem SourceStageRealizedTrace.terminal_word_profile_balanced
    {ι : Type*} {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace R X ι steps M U arity scaleCap shiftCap ampCap stepCap)
    (D : SourceStageTerminalRosterData point root saved (sourceStageJointTerminalRoster (run.level steps).roster))
    (hinit : (run.level 0).allGuards = (run.level 0).guard)
    (hscale : 1 ≤ scaleCap steps) (hshift : 0 ≤ shiftCap steps)
    (hnone : ∀ row (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k),
      (c, .continued k raw) ∉ (run.level steps).roster row)
    {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2 * M)) (x : Fin 4 → X)
    (hx : x 0 + x 3 = x 1 + x 2)
    (hprofile : ∀ i, D.shortProfile U μ (x 0) = D.shortProfile U μ (x i))
    (houter : ∀ i, x i ∈ (run.level steps).outer)
    (hsurvives : ∀ i, sourceStageAncestorSurvives run.amplifier (fun j => (run.level j).guard) steps (x i) μ)
    (hzero : ∀ row i (u : ℤ), -(U : ℤ) ≤ u → u ≤ -1 → ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart X k),
      (c, .deferred k raw) ∈ (run.level steps).roster row → raw.count (x i) u μ = 0) :
    ∀ row (u : ℤ), -(U : ℤ) ≤ u → u ≤ -1 →
      let word := recursiveSourceWord run.slots (fun j k => run.clock j k row) run.amplifier
        (recursiveSourceRosterCount ((run.level 0).roster row)) steps
      word (x 0) u μ + word (x 3) u μ = word (x 1) u μ + word (x 2) u μ := by
  intro row u hu hu'
  dsimp only
  let label : SourceStageShortLabel U := ⟨u, Finset.mem_Icc.mpr ⟨hu, hu'⟩⟩
  have hAt (i : Fin 4) := sourceStage_terminal_word_at_selected_multiplier
    (fun j => (run.level j).roster row) (fun j => (run.level j).outer) run.slots
    (fun j k => run.clock j k row) scaleCap shiftCap run.amplifier (fun j => (run.level j).guard)
    steps M U hscale hshift (hnone row) (run.word_exact hinit le_rfl row)
    hμ (houter i) (hsurvives i) hu hu' (hzero row i u hu hu')
  rw [hAt 0, hAt 3, hAt 1, hAt 2]
  exact sourceStage_joint_terminal_roster_profile_balanced (run.level steps).roster D
    (fun l : SourceStageShortLabel U => l.1) (fun _ => (μ : ℤ)) x hx hprofile row label

end JointProfile

end Erdos269Proof

end

/- Inlined local module SourceStageProfileRegistryRun. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The finite mask registry grows by at most one entry for each actual realized output occurrence. -/
namespace Erdos269Proof

open scoped BigOperators

variable {R G E P : Type*} [Fintype R] [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
  [DecidableEq (SourceStageSavedMaskBase G)]
variable {point : G →+ E} {root : P → Submodule ℤ ((G × ℤ) × ℤ)}

theorem sourceStage_profile_registry_join
    (roster : R → RecursiveSourceRoster G) (prior : Finset (SourceStageSavedMaskBase G))
    (Dmax : ℝ) (hPrior : ∀ b ∈ prior, (b.denominator : ℝ) ≤ Dmax)
    (hNew : ∀ row t, t ∈ roster row → ∃ extra : Finset (SourceStageSavedMaskBase G),
      extra.card ≤ 1 ∧ (∀ b ∈ extra, (b.denominator : ℝ) ≤ Dmax) ∧
        t.2.HasProfileRegistry point root (prior ∪ extra)) :
    ∃ saved : Finset (SourceStageSavedMaskBase G),
      prior ⊆ saved ∧ saved.card ≤ prior.card + (sourceStageJointTerminalRoster roster).length ∧
      (∀ b ∈ saved, (b.denominator : ℝ) ≤ Dmax) ∧
      ∀ row t, t ∈ roster row → t.2.HasProfileRegistry point root saved := by
  let combined := sourceStageJointTerminalRoster roster
  have hOccurrence (i : Fin combined.length) :
      ∃ extra : Finset (SourceStageSavedMaskBase G), extra.card ≤ 1 ∧
        (∀ b ∈ extra, (b.denominator : ℝ) ≤ Dmax) ∧
        (combined.get i).2.HasProfileRegistry point root (prior ∪ extra) := by
    obtain ⟨row, hr⟩ := (mem_sourceStageJointTerminalRoster roster _).mp (List.get_mem _ i)
    exact hNew row _ hr
  let extra (i : Fin combined.length) := (hOccurrence i).choose
  let added := Finset.univ.biUnion extra
  let saved := prior ∪ added
  have hCard : added.card ≤ combined.length := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _i : Fin combined.length, 1 :=
        Finset.sum_le_sum (fun i _ => (hOccurrence i).choose_spec.1)
      _ = _ := by simp
  refine ⟨saved, Finset.subset_union_left,
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left hCard _), ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with h0 | h1
    · exact hPrior b h0
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
      exact (hOccurrence i).choose_spec.2.1 b hi
  · intro row t ht
    have hm : t ∈ combined := (mem_sourceStageJointTerminalRoster roster t).mpr ⟨row, ht⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    have hSub : prior ∪ extra i ⊆ saved := by
      intro b hb
      rcases Finset.mem_union.mp hb with h0 | h1
      · exact Finset.mem_union_left _ h0
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h1⟩)
    have hv := RecursiveSourceChart.HasProfileRegistry.mono (hOccurrence i).choose_spec.2.2 hSub
    exact (congrArg (fun pair : ℤ × RecursiveSourceChart G => pair.2.HasProfileRegistry point root saved) hi).mp hv

namespace SourceStageRealizedTrace

variable {ι : Type*} {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  (run : SourceStageRealizedTrace R G ι steps M U arity scaleCap shiftCap ampCap stepCap)

theorem joint_roster_length_le {i : ℕ} (hi : i ≤ steps) :
    (sourceStageJointTerminalRoster (run.level i).roster).length ≤
      (sourceStageJointTerminalRoster (run.level 0).roster).length * arity ^ i := by
  rw [sourceStageJointTerminalRoster_length, sourceStageJointTerminalRoster_length, Finset.sum_mul]
  exact Finset.sum_le_sum (fun row _ => run.roster_length_le hi row)

theorem profile_registry_of_branches (Dmax : ℝ) {entryCap : ℕ}
    (hEntry : ∀ i ≤ steps, (sourceStageJointTerminalRoster (run.level i).roster).length ≤ entryCap)
    (hInitial : ∀ row t, t ∈ (run.level 0).roster row → t.2.HasProfileRegistry point root ∅)
    (hStep : ∀ i < steps, ∀ prior : Finset (SourceStageSavedMaskBase G),
      (∀ row t, t ∈ (run.level i).roster row → t.2.HasProfileRegistry point root prior) →
      ∀ row t, t ∈ (run.level (i + 1)).roster row → ∃ extra : Finset (SourceStageSavedMaskBase G),
        extra.card ≤ 1 ∧ (∀ b ∈ extra, (b.denominator : ℝ) ≤ Dmax) ∧
          t.2.HasProfileRegistry point root (prior ∪ extra)) :
    ∃ saved : Finset (SourceStageSavedMaskBase G), saved.card ≤ steps * entryCap ∧
      (∀ b ∈ saved, (b.denominator : ℝ) ≤ Dmax) ∧
      ∀ row t, t ∈ (run.level steps).roster row → t.2.HasProfileRegistry point root saved := by
  suffices h : ∀ i ≤ steps, ∃ saved : Finset (SourceStageSavedMaskBase G), saved.card ≤ i * entryCap ∧
      (∀ b ∈ saved, (b.denominator : ℝ) ≤ Dmax) ∧
      ∀ row t, t ∈ (run.level i).roster row → t.2.HasProfileRegistry point root saved by
    exact h steps le_rfl
  intro i
  induction i with
  | zero => exact fun _ => ⟨∅, by simp, by simp, hInitial⟩
  | succ i ih =>
    intro hi
    obtain ⟨prior, hcard, hden, hvalid⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨saved, _, hcard', hden', hvalid'⟩ := sourceStage_profile_registry_join
      (run.level (i + 1)).roster prior Dmax hden (hStep i hi prior hvalid)
    refine ⟨saved, hcard'.trans ?_, hden', hvalid'⟩
    rw [Nat.succ_mul]
    exact Nat.add_le_add hcard (hEntry _ hi)

end SourceStageRealizedTrace

end Erdos269Proof

end

/- Inlined local module SourceStageAnnotatedState. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! A physical source stage retains certificates on its literal roster. -/

namespace Erdos269Proof

noncomputable abbrev sourceStageLatticePoint {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) : witnessIntegerLattice W →+ W :=
  (witnessIntegerLattice W).subtype.toAddMonoidHom

abbrev SourceStageLiveArithmetic {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :=
  ∀ (k : ℕ) (chart : SourceStageRawChart (witnessIntegerLattice W) k),
    SourceStageContinuedData chart (sourceStageLatticePoint W) →
      Set (witnessIntegerLattice W) → ℝ → Prop

structure SourceStageCarriedLiveData {r k : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {P : Type*}
    (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ))
    (arithmetic : SourceStageLiveArithmetic W)
    (chart : SourceStageRawChart (witnessIntegerLattice W) k)
    (samples : Set (witnessIntegerLattice W)) (height periodCap : ℝ) (budget : SourceForcingPrefixCapacity)
    (saved : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W))) where
  data : SourceStageContinuedData chart (sourceStageLatticePoint W)
  axes : SourceStageCapAxes chart data.low data.high
  coefficients : arithmetic k chart data samples height
  rank_pos : 0 < k
  rank_bound : k ≤ r
  row_bound : chart.gates.length ≤ budget.rows
  frozen_bound : data.frozen.length ≤ budget.frozen
  period_bound : (data.period : ℝ) ≤ periodCap
  integrality : data.integrality.HasTerminalForms root (fun j : saved => j.1)

def SourceStageAnnotatedEntry {r : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {P : Type*}
    (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ))
    (arithmetic : SourceStageLiveArithmetic W)
    (samples : Set (witnessIntegerLattice W)) (height periodCap : ℝ) (budget : SourceForcingPrefixCapacity)
    (saved : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W)))
    (entry : RecursiveSourceChart (witnessIntegerLattice W)) : Prop :=
  match entry with
  | .continued _ chart => Nonempty (SourceStageCarriedLiveData root arithmetic chart samples height periodCap budget saved)
  | .terminal k small table =>
    (RecursiveSourceChart.terminal k small table).HasTerminalProfileCertificate
      (sourceStageLatticePoint W) root (fun j : saved => j.1) ∧
      (table 0 0).gates.length ≤ budget.gateCap
  | .deferred .. => True

namespace SourceStageAnnotatedEntry

variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {P : Type*}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W} {samples : Set (witnessIntegerLattice W)} {height periodCap : ℝ} {budget : SourceForcingPrefixCapacity}
  {a b : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W))}
  {entry : RecursiveSourceChart (witnessIntegerLattice W)}

theorem monoSaved [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
    (h : SourceStageAnnotatedEntry root arithmetic samples height periodCap budget a entry) (hab : a ⊆ b) :
    SourceStageAnnotatedEntry root arithmetic samples height periodCap budget b entry := by
  cases entry with
  | continued k chart =>
    obtain ⟨live⟩ := h
    exact ⟨⟨live.data, live.axes, live.coefficients, live.rank_pos, live.rank_bound, live.row_bound,
      live.frozen_bound, live.period_bound, live.integrality.monoSavedFinset hab⟩⟩
  | terminal k small table =>
    exact ⟨RecursiveSourceChart.HasTerminalProfileCertificate.mapSaved h.1
      (fun j : a => (⟨j.1, hab j.2⟩ : b)) (fun _ => rfl), h.2⟩
  | deferred => trivial

theorem profileRegistry (h : SourceStageAnnotatedEntry root arithmetic samples height periodCap budget a entry) :
    entry.HasProfileRegistry (sourceStageLatticePoint W) root a := by
  cases entry with
  | continued k chart =>
    obtain ⟨live⟩ := h
    exact ⟨live.data, live.integrality⟩
  | terminal => exact h.1
  | deferred => trivial

theorem passive (h : SourceStageAnnotatedEntry root arithmetic samples height periodCap budget a entry)
    (hPassive : entry.continuedRanksBelow 0) (step amp : ℤ)
    (otherSamples : Set (witnessIntegerLattice W)) (otherHeight otherPeriodCap : ℝ) (otherBudget : SourceForcingPrefixCapacity)
    (hGate : budget.gateCap ≤ otherBudget.gateCap) :
    SourceStageAnnotatedEntry root arithmetic otherSamples otherHeight otherPeriodCap otherBudget a (entry.translateLabels step amp) := by
  cases entry with
  | continued k chart => exact (Nat.not_lt_zero _ hPassive).elim
  | terminal k small table =>
    refine ⟨RecursiveSourceChart.HasTerminalProfileCertificate.translateLabels h.1 step amp, ?_⟩
    simpa only [RecursiveSourceChart.translateLabels, SourceStageRawChart.translateLabels,
      Int.zero_mul, Int.mul_zero, Int.add_zero, List.length_map] using h.2.trans hGate
  | deferred => trivial

end SourceStageAnnotatedEntry

structure SourceStageAnnotatedState {r : ℕ} {P : Type*}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) (Y : ℝ)
    (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ))
    (arithmetic : SourceStageLiveArithmetic W) where
  state : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)
  timeRadius : ℝ
  phaseRadius : ℝ
  time_pos : 0 < timeRadius
  phase_pos : 0 < phaseRadius
  outer_eq : state.outer = sourceStageTubeOuter (witnessIntegerLattice W) time direction hdir timeRadius phaseRadius
  exponent : ℝ
  exponent_nonneg : 0 ≤ exponent
  family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir)
  density : ℝ
  density_pos : 0 < density
  budget : SourceForcingPrefixCapacity
  periodCap : ℝ
  saved : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W))
  processed : ℕ
  saved_le_processed : saved.card ≤ processed
  roster_bound : (sourceStageJointTerminalRoster state.roster).length ≤ budget.occurrences
  entries : ∀ row t, t ∈ state.roster row →
    SourceStageAnnotatedEntry root arithmetic state.outer (Y ^ exponent) periodCap budget saved t.2

namespace SourceStageAnnotatedState

variable {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W}

variable (S : SourceStageAnnotatedState W time direction hdir Y root arithmetic)

noncomputable def live (e : SourceStageLiveOccurrence S.state) :
    SourceStageCarriedLiveData root arithmetic e.chart S.state.outer (Y ^ S.exponent) S.periodCap S.budget S.saved := by
  have h := S.entries e.row e.term e.term_mem
  rw [e.term_continued] at h
  exact Classical.choice h

theorem profile (row : Fin r) (t : ℤ × RecursiveSourceChart (witnessIntegerLattice W))
    (ht : t ∈ S.state.roster row) : t.2.HasProfileRegistry (sourceStageLatticePoint W) root S.saved :=
  SourceStageAnnotatedEntry.profileRegistry (S.entries row t ht)

end SourceStageAnnotatedState

end Erdos269Proof

end

/- Inlined local module SourceStageRosterReplacement. -/
section


/-! Counts on the prospective domain survive replacing each fitted chart by its normalized chart. -/

namespace Erdos269Proof

theorem sourceStage_replace_roster {X : Type*} (prior : RecursiveSourceRoster X)
    (domain : SourceStageDomain X) (valid : RecursiveSourceChart X → Prop)
    (replace : ∀ t ∈ prior, ∃ child : RecursiveSourceChart X, valid child ∧
      ∀ x h m, domain x h m → t.2.count x h m = child.count x h m) :
    ∃ roster : RecursiveSourceRoster X, roster.length = prior.length ∧
      (∀ t ∈ roster, valid t.2) ∧
      ∀ x h m, domain x h m → recursiveSourceRosterCount prior x h m = recursiveSourceRosterCount roster x h m := by
  induction prior with
  | nil =>
    exact ⟨[], rfl, by simp, fun _ _ _ _ => rfl⟩
  | cons t rest ih =>
    obtain ⟨child, hChild, hEq⟩ := replace t List.mem_cons_self
    obtain ⟨tail, hLen, hTail, hCount⟩ := ih (fun s hs => replace s (List.mem_cons_of_mem _ hs))
    refine ⟨(t.1, child) :: tail, by simp [hLen], ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hChild
      · exact hTail s hs
    · intro x h m hd
      simp only [recursiveSourceRosterCount, List.map_cons, List.sum_cons]
      rw [hEq x h m hd]
      exact congrArg (t.1 * child.count x h m + ·) (hCount x h m hd)

end Erdos269Proof

end

/- Inlined local module SourceStageInitialReplacement. -/
section



/-! Normalize each retained initial chart while preserving the whole signed row count. -/
namespace Erdos269Proof

theorem exists_sourceStage_rechart_initial {R X : Type*}
    (initial : SourceStageAdaptiveState R X) (domain : SourceStageDomain X)
    (valid : R → RecursiveSourceChart X → Prop)
    (replace : ∀ row term, term ∈ initial.roster row → ∃ child : RecursiveSourceChart X,
      valid row child ∧ ∀ x h m, domain x h m → term.2.count x h m = child.count x h m) :
    ∃ state : SourceStageAdaptiveState R X,
      state.outer = initial.outer ∧ state.guard = initial.guard ∧ state.allGuards = initial.allGuards ∧
      (∀ row, (state.roster row).length = (initial.roster row).length ∧
        ∀ term ∈ state.roster row, valid row term.2) ∧
      ∀ row x h m, domain x h m →
        recursiveSourceRosterCount (initial.roster row) x h m =
          recursiveSourceRosterCount (state.roster row) x h m := by
  classical
  have rechart (row : R) := sourceStage_replace_roster (initial.roster row) domain (valid row) (replace row)
  choose roster hlength hvalid hexact using rechart
  exact ⟨⟨roster, initial.outer, initial.guard, initial.allGuards⟩, rfl, rfl, rfl,
    fun row => ⟨hlength row, hvalid row⟩, hexact⟩

end Erdos269Proof

end

/- Inlined local module SourceStageSavedOccurrence. -/
section


/-! Saved chart occurrences use their actual depth and position in the signed roster. -/

namespace Erdos269Proof

open scoped BigOperators

abbrev SourceStageSavedOccurrence {X : Type*} (roster : ℕ → RecursiveSourceRoster X) (steps : ℕ) :=
  Σ i : Fin (steps + 1), Fin (roster i).length

def SourceStageSavedOccurrence.term {X : Type*} {roster : ℕ → RecursiveSourceRoster X} {steps : ℕ}
    (entry : SourceStageSavedOccurrence roster steps) : ℤ × RecursiveSourceChart X :=
  (roster entry.1).get entry.2

theorem SourceStageSavedOccurrence.term_mem {X : Type*} {roster : ℕ → RecursiveSourceRoster X} {steps : ℕ}
    (entry : SourceStageSavedOccurrence roster steps) : entry.term ∈ roster entry.1 :=
  List.get_mem _ _

theorem sourceStage_saved_occurrence_card {X : Type*} (roster : ℕ → RecursiveSourceRoster X)
    (steps arity : ℕ) (ha : 1 ≤ arity)
    (hlen : ∀ i ≤ steps, (roster i).length ≤ (roster 0).length * arity ^ i) :
    Fintype.card (SourceStageSavedOccurrence roster steps) ≤ (steps + 1) * ((roster 0).length * arity ^ steps) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _i : Fin (steps + 1), (roster 0).length * arity ^ steps := by
      apply Finset.sum_le_sum
      intro i _
      have hdepth : (i : ℕ) ≤ steps := Nat.le_of_lt_succ i.isLt
      exact (hlen i hdepth).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (zero_lt_one.trans_le ha) hdepth))
    _ = _ := by simp

theorem sourceStage_saved_occurrence_subset_card {X : Type*} (roster : ℕ → RecursiveSourceRoster X)
    (steps arity : ℕ) (ha : 1 ≤ arity)
    (hlen : ∀ i ≤ steps, (roster i).length ≤ (roster 0).length * arity ^ i)
    (saved : Finset (SourceStageSavedOccurrence roster steps)) :
    saved.card ≤ (steps + 1) * ((roster 0).length * arity ^ steps) :=
  (Finset.card_le_univ saved).trans (sourceStage_saved_occurrence_card roster steps arity ha hlen)

end Erdos269Proof

end

/- Inlined local module SourceStageSavedWord. -/
section


/-! A saved chart which vanishes at its actual suffix labels contributes zero to the final word. -/

namespace Erdos269Proof

theorem recursiveSourceWord_factor_first_packet {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (f : X → ℤ → ℤ → ℤ) (n : ℕ) :
    let first := fun x h m => sourceStagePacketSum (slots 0) (fun S =>
      f x (h + m * sourceStageOffset (clock 0) S) (amp 0 * m))
    recursiveSourceWord (fun i => slots (i + 1)) (fun i => clock (i + 1))
      (fun i => amp (i + 1)) first n = recursiveSourceWord slots clock amp f (n + 1) := by
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x h m
    simp only [recursiveSourceWord, ih]

theorem sourceStage_saved_chart_word_zero {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ) (n i : ℕ)
    (f : X → ℤ → ℤ → ℤ) (x : X) (u μ : ℤ)
    (hzero : ∀ label ∈ sourceStageActualSuffixLabels slots clock amp n i,
      f x (label.own u μ) (label.scale μ) = 0) :
    recursiveSourceWord (fun j => slots (i + j)) (fun j => clock (i + j)) (fun j => amp (i + j)) f n x u μ = 0 := by
  induction n generalizing i f with
  | zero =>
    have hlabel : (⟨1, 0⟩ : SourceStageLongLabel) ∈ sourceStageActualSuffixLabels slots clock amp 0 i := by
      simp [sourceStageActualSuffixLabels]
    simpa [SourceStageLongLabel.own, SourceStageLongLabel.scale, recursiveSourceWord] using hzero _ hlabel
  | succ n ih =>
    let first := fun y h m => sourceStagePacketSum (slots i) (fun S =>
      f y (h + m * sourceStageOffset (clock i) S) (amp i * m))
    have hfirst : ∀ label ∈ sourceStageActualSuffixLabels slots clock amp n (i + 1),
        first x (label.own u μ) (label.scale μ) = 0 := by
      intro L hL
      change sourceStagePacketSum (slots i) (fun S => f x
        (L.own u μ + L.scale μ * sourceStageOffset (clock i) S) (amp i * L.scale μ)) = 0
      calc
        _ = sourceStagePacketSum (slots i) (fun _ => 0) := by
          apply sourceStagePacketSum_congr
          intro S hS
          have hmem : L.prepend (amp i) (sourceStageOffset (clock i) S) ∈
              sourceStageActualSuffixLabels slots clock amp (n + 1) i :=
            sourceStageActualLongLabels.mem_prepend (clock i) (amp i) hL hS
          have hlab := L.prepend_labels (amp i) (sourceStageOffset (clock i) S) u μ
          rw [← hlab.1, ← hlab.2]
          exact hzero _ hmem
        _ = 0 := by simp [sourceStagePacketSum]
    have hshift := recursiveSourceWord_factor_first_packet (fun j => slots (i + j))
      (fun j => clock (i + j)) (fun j => amp (i + j)) f n
    have hindex (j : ℕ) : i + (j + 1) = i + 1 + j := by omega
    have heq : recursiveSourceWord (fun j => slots (i + 1 + j)) (fun j => clock (i + 1 + j))
        (fun j => amp (i + 1 + j)) first n =
        recursiveSourceWord (fun j => slots (i + j)) (fun j => clock (i + j)) (fun j => amp (i + j)) f (n + 1) := by
      have hs : (fun j => slots (i + (j + 1))) = (fun j => slots (i + 1 + j)) :=
        funext (fun j => congrArg slots (hindex j))
      have hc : (fun j => clock (i + (j + 1))) = (fun j => clock (i + 1 + j)) :=
        funext (fun j => congrArg clock (hindex j))
      have ha : (fun j => amp (i + (j + 1))) = (fun j => amp (i + 1 + j)) :=
        funext (fun j => congrArg amp (hindex j))
      dsimp only at hshift
      rw [hs, hc, ha] at hshift
      simpa only [Nat.add_zero, first] using hshift
    rw [← heq]
    exact ih (i + 1) first hfirst

end Erdos269Proof

end

/- Inlined local module SourceStageDeferredTransport. -/
section




/-! A passive descendant uses one exact suffix label of its saved birth chart. -/

namespace Erdos269Proof

inductive SourceStagePassiveTransport {X ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ) :
    ℕ → ℕ → RecursiveSourceChart X → RecursiveSourceChart X → Prop
  | nil (i : ℕ) (chart : RecursiveSourceChart X) : SourceStagePassiveTransport slots clock amp i 0 chart chart
  | cons {i n : ℕ} {chart out : RecursiveSourceChart X} (S : Finset ι) (hS : S ⊆ slots i)
      (later : SourceStagePassiveTransport slots clock amp (i + 1) n
        (chart.translateLabels (sourceStageOffset (clock i) S) (amp i)) out) :
      SourceStagePassiveTransport slots clock amp i (n + 1) chart out

namespace SourceStagePassiveTransport

variable {X ι : Type*} {slots : ℕ → Finset ι} {clock : ℕ → ι → ℤ} {amp : ℕ → ℤ}
  {i n : ℕ} {chart out : RecursiveSourceChart X}

theorem snoc (path : SourceStagePassiveTransport slots clock amp i n chart out)
    (S : Finset ι) (hS : S ⊆ slots (i + n)) :
    SourceStagePassiveTransport slots clock amp i (n + 1) chart
      (out.translateLabels (sourceStageOffset (clock (i + n)) S) (amp (i + n))) := by
  induction path with
  | nil i chart =>
    simp only [Nat.add_zero] at hS ⊢
    exact .cons S hS (.nil _ _)
  | @cons i n chart out Q hQ later ih =>
    have hi : i + (n + 1) = i + 1 + n := by omega
    rw [hi] at hS ⊢
    exact .cons Q hQ (ih hS)

theorem realized_label (path : SourceStagePassiveTransport slots clock amp i n chart out) :
    ∃ label ∈ sourceStageActualSuffixLabels slots clock amp n i, ∀ x u m,
      out.count x u m = chart.count x (label.own u m) (label.scale m) := by
  induction path with
  | nil i chart =>
    refine ⟨⟨1, 0⟩, by simp [sourceStageActualSuffixLabels], fun x u m => ?_⟩
    simp [SourceStageLongLabel.own, SourceStageLongLabel.scale]
  | @cons i n chart out S hS later ih =>
    obtain ⟨label, hl, he⟩ := ih
    refine ⟨label.prepend (amp i) (sourceStageOffset (clock i) S),
      sourceStageActualLongLabels.mem_prepend (clock i) (amp i) hl hS, ?_⟩
    intro x u m
    rw [he, RecursiveSourceChart.translateLabels_count,
      (label.prepend_labels (amp i) (sourceStageOffset (clock i) S) u m).1,
      (label.prepend_labels (amp i) (sourceStageOffset (clock i) S) u m).2]

theorem count_eq_zero (path : SourceStagePassiveTransport slots clock amp i n chart out)
    (x : X) (u m : ℤ) (hzero : ∀ label ∈ sourceStageActualSuffixLabels slots clock amp n i,
      chart.count x (label.own u m) (label.scale m) = 0) :
    out.count x u m = 0 := by
  obtain ⟨label, hl, he⟩ := path.realized_label
  exact (he x u m).trans (hzero label hl)

end SourceStagePassiveTransport

abbrev SourceStageSavedRowOccurrence {R X : Type*} (roster : ℕ → R → RecursiveSourceRoster X) (steps : ℕ) :=
  Σ row : R, SourceStageSavedOccurrence (fun i => roster i row) steps

namespace SourceStageSavedRowOccurrence

variable {R X : Type*} {roster : ℕ → R → RecursiveSourceRoster X} {steps : ℕ}

def depth (j : SourceStageSavedRowOccurrence roster steps) : ℕ := j.2.1

def term (j : SourceStageSavedRowOccurrence roster steps) : ℤ × RecursiveSourceChart X := j.2.term

theorem term_mem (j : SourceStageSavedRowOccurrence roster steps) : j.term ∈ roster j.depth j.1 :=
  j.2.term_mem

theorem card_le [Fintype R] (roster : ℕ → R → RecursiveSourceRoster X) (steps arity : ℕ)
    (ha : 1 ≤ arity)
    (hlen : ∀ i ≤ steps, ∀ row, (roster i row).length ≤ (roster 0 row).length * arity ^ i) :
    Fintype.card (SourceStageSavedRowOccurrence roster steps) ≤
      (steps + 1) * ((∑ row, (roster 0 row).length) * arity ^ steps) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ row, (steps + 1) * ((roster 0 row).length * arity ^ steps) :=
      Finset.sum_le_sum (fun row _ => sourceStage_saved_occurrence_card (fun i => roster i row)
        steps arity ha (fun i hi => hlen i hi row))
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]

end SourceStageSavedRowOccurrence

def RecursiveSourceChart.IsDeferred {X : Type*} : RecursiveSourceChart X → Prop
  | .deferred _ _ => True
  | _ => False

theorem sourceStage_deferred_has_birth {R X ι : Type*}
    (roster : ℕ → R → RecursiveSourceRoster X) (steps : ℕ)
    (slots : ℕ → Finset ι) (clock : R → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (births : Finset (SourceStageSavedRowOccurrence roster steps))
    (hzero : ∀ row (pos : Fin (roster 0 row).length), ((roster 0 row).get pos).2.IsDeferred →
      (⟨row, ⟨0, Nat.zero_lt_succ steps⟩, pos⟩ : SourceStageSavedRowOccurrence roster steps) ∈ births)
    (hnext : ∀ i (hi : i < steps) row (pos : Fin (roster (i + 1) row).length),
      let child := ((roster (i + 1) row).get pos).2
      child.IsDeferred →
        (⟨row, ⟨i + 1, Nat.succ_lt_succ hi⟩, pos⟩ : SourceStageSavedRowOccurrence roster steps) ∈ births ∨
        ∃ (prior : Fin (roster i row).length) (S : Finset ι),
          S ⊆ slots i ∧ ((roster i row).get prior).2.IsDeferred ∧
          child = ((roster i row).get prior).2.translateLabels (sourceStageOffset (clock row i) S) (amp i)) :
    ∀ i ≤ steps, ∀ row (pos : Fin (roster i row).length), ((roster i row).get pos).2.IsDeferred →
      ∃ j ∈ births, j.1 = row ∧ j.depth ≤ i ∧
        SourceStagePassiveTransport slots (clock row) amp j.depth (i - j.depth) j.term.2 ((roster i row).get pos).2 := by
  intro i
  induction i with
  | zero =>
    intro hi row pos hd
    refine ⟨⟨row, ⟨0, Nat.zero_lt_succ steps⟩, pos⟩, hzero row pos hd, rfl, le_rfl, ?_⟩
    exact .nil 0 _
  | succ i ih =>
    intro hi row pos hd
    rcases hnext i (Nat.lt_of_succ_le hi) row pos hd with hb | ⟨prior, S, hS, hprior, he⟩
    · refine ⟨⟨row, ⟨i + 1, Nat.lt_succ_of_le hi⟩, pos⟩, hb, rfl, le_rfl, ?_⟩
      change SourceStagePassiveTransport slots (clock row) amp (i + 1) (i + 1 - (i + 1)) _ _
      rw [Nat.sub_self]
      exact .nil _ _
    · obtain ⟨j, hj, hrow, hdepth, hp⟩ := ih (Nat.le_of_succ_le hi) row prior hprior
      refine ⟨j, hj, hrow, hdepth.trans (Nat.le_succ _), ?_⟩
      have hjindex : j.depth + (i - j.depth) = i := Nat.add_sub_of_le hdepth
      have hstep := hp.snoc S (by rwa [hjindex])
      rwa [hjindex, show i - j.depth + 1 = i + 1 - j.depth by omega, ← he] at hstep

end Erdos269Proof

end

/- Inlined local module SourceStageInitialAnnotated. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Exact recharting of the initial roster preserves both guards and the signed source count. -/
namespace Erdos269Proof


theorem exists_sourceStage_rechart_annotated_initial {r : ℕ} {P : Type*}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
    (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ))
    (arithmetic : SourceStageLiveArithmetic W)
    (initial : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W))
    (domain : SourceStageDomain (witnessIntegerLattice W))
    (timeRadius phaseRadius exponent density periodCap : ℝ)
    (hTime : 0 < timeRadius) (hPhase : 0 < phaseRadius) (hExponent : 0 ≤ exponent) (hDensity : 0 < density)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (budget : SourceForcingPrefixCapacity)
    (hOuter : initial.outer = sourceStageTubeOuter (witnessIntegerLattice W) time direction hdir timeRadius phaseRadius)
    (hSize : (sourceStageJointTerminalRoster initial.roster).length ≤ budget.occurrences)
    (rankBound : ℕ)
    (replace : ∀ row term, term ∈ initial.roster row → ∃ child : RecursiveSourceChart (witnessIntegerLattice W),
      SourceStageAnnotatedEntry root arithmetic initial.outer (Y ^ exponent) periodCap budget ∅ child ∧
        child.continuedRanksBelow (rankBound + 1) ∧ ¬child.IsDeferred ∧
        ∀ x h m, domain x h m → term.2.count x h m = child.count x h m) :
    ∃ start : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
      start.state.outer = initial.outer ∧ start.state.guard = initial.guard ∧
      start.state.allGuards = initial.allGuards ∧
      start.timeRadius = timeRadius ∧ start.phaseRadius = phaseRadius ∧ start.exponent = exponent ∧
      start.density = density ∧ start.periodCap = periodCap ∧ start.family = family ∧ start.budget = budget ∧
      start.saved = ∅ ∧ start.processed = 0 ∧
      (∀ row, (start.state.roster row).length = (initial.roster row).length) ∧
      (∀ row c k (chart : SourceStageRawChart (witnessIntegerLattice W) k),
        (c, .continued k chart) ∈ start.state.roster row → k ≤ rankBound) ∧
      (∀ row t, t ∈ start.state.roster row → ¬t.2.IsDeferred) ∧
      ∀ row x h m, domain x h m →
        recursiveSourceRosterCount (initial.roster row) x h m = recursiveSourceRosterCount (start.state.roster row) x h m := by
  let valid (_row : Fin r) (child : RecursiveSourceChart (witnessIntegerLattice W)) :=
    SourceStageAnnotatedEntry root arithmetic initial.outer (Y ^ exponent) periodCap budget ∅ child ∧
      child.continuedRanksBelow (rankBound + 1) ∧ ¬child.IsDeferred
  have hReplace : ∀ row term, term ∈ initial.roster row → ∃ child,
      valid row child ∧ ∀ x h m, domain x h m → term.2.count x h m = child.count x h m := by
    intro row term hm
    obtain ⟨child, hv, hrank, hn, heq⟩ := replace row term hm
    exact ⟨child, ⟨hv, hrank, hn⟩, heq⟩
  obtain ⟨state, hT, hg, hag, hRoster, hCount⟩ :=
    exists_sourceStage_rechart_initial initial domain valid hReplace
  have hLength : (sourceStageJointTerminalRoster state.roster).length =
      (sourceStageJointTerminalRoster initial.roster).length := by
    simp only [sourceStageJointTerminalRoster_length]
    exact Finset.sum_congr rfl (fun row _ => (hRoster row).1)
  let start : SourceStageAnnotatedState W time direction hdir Y root arithmetic := {
    state := state
    timeRadius := timeRadius
    phaseRadius := phaseRadius
    time_pos := hTime
    phase_pos := hPhase
    outer_eq := hT.trans hOuter
    exponent := exponent
    exponent_nonneg := hExponent
    family := family
    density := density
    density_pos := hDensity
    budget := budget
    periodCap := periodCap
    saved := ∅
    processed := 0
    saved_le_processed := by simp
    roster_bound := hLength.trans_le hSize
    entries := fun row term hm => by
      rw [hT]
      exact ((hRoster row).2 term hm).1
  }
  refine ⟨start, hT, hg, hag, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun row => (hRoster row).1, ?_,
    (fun row t hm => ((hRoster row).2 t hm).2.2), hCount⟩
  intro row c k chart hm
  exact Nat.le_of_lt_succ ((hRoster row).2 (c, .continued k chart) hm).2.1

end Erdos269Proof

end
