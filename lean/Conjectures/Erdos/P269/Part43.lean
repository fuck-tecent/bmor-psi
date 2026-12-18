import Conjectures.Erdos.P269.Part42
noncomputable section
/- Inlined local module SourceStagePreparePolarLeaf. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


open scoped BigOperators

/-! Run the actual pre-multiplier forecast for each stopped leaf of a frozen cone. -/

namespace Erdos269Proof

open Filter

structure SourceStageForecastGeometry {r k : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (time : W →L[ℝ] ℝ)
    (direction : W) (hdir : time direction = 1)
    (Y η : ℝ) (M U : ℕ) (A H : ℤ) where
  family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir)
  density : ℝ
  timeRadius : ℝ
  phaseRadius : ℝ
  dilation : ℝ
  positiveM : 0 < M
  nonnegativeAmp : 0 ≤ A
  nonnegativeShift : 0 ≤ H
  positiveDensity : 0 < density
  positiveDilation : 0 < dilation
  radii : ∀ v ∈ family, timeRadius ≤ 2 * dilation * v.T ∧ phaseRadius ≤ 2 * dilation * v.P
  mesh : ∀ v ∈ family, v.ε *
    (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
      Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) * density < 1
  margins : let σ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * k
    ∀ q : ℕ, 0 < q → q ≤ k →
      let error := sourceStageIndexCap (Module.finrank ℝ W) density * σ +
        dilation * sourceStageSlopeCap (Module.finrank ℝ W) q density σ
      4 * (2 * (q : ℝ) * σ) ≤ 1 ∧
        (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
          ((2 : ℝ) ^ Module.finrank ℝ W * density) < 1 ∧
        error < 1 / 2 ∧
        6 * error * ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) * (2 * (M : ℝ) * (A : ℝ)) < 1

namespace SourceStageForecastGeometry

variable {r k : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {Y η : ℝ} {M U : ℕ} {A H : ℤ}
  (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U A H)

def outer : Set (witnessIntegerLattice W) :=
  {x | (x : W) ∈ sourceChamberPhysicalTube time direction hdir 0 G.timeRadius G.phaseRadius}

def domain : SourceStageDomain (witnessIntegerLattice W) :=
  sourceStageForecastDomain G.outer M U A H

def sparse [IsZLattice ℝ (witnessIntegerLattice W)] (chart : SourceStageRawChart W k) : Prop :=
  ∀ v ∈ G.family, ∀ h m, sourceStageForecastLabelAt M U A H h m →
    ((sourceStageFixedLabelOccupied W chart v.bases h m).card : ℝ) < v.nominalPopulation / G.density

end SourceStageForecastGeometry

universe u v w

namespace SourceFrozenPolarData

section Stopped

variable {r k : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {Y η : ℝ} {M U₀ : ℕ} {A H : ℤ}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {P R ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R]
  (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
  {U : Finset ι} (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ) (Q : ℕ)
  (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)

def PreparedStopped (I : D.Basis) (C : SourceStageClipCell U) (bands : SourceStageBands k)
    (S : Finset ι) (out : RecursiveSourceChart (witnessIntegerLattice W)) : Prop :=
  let rows := D.clippedRows I C d
  let masks := sourceStageShiftMasks (D.polarMasks I) (sourceStageOffset e S)
  let chart : SourceStageRawChart (witnessIntegerLattice W) k :=
    ⟨rows.endpointGates bands, masks, fun x _ m => rows.clip x m⟩
  let R := D.realClippedRows I C d
  let ambient : SourceStageRawChart W k := ⟨R.endpointGates bands, [], fun x _ m => R.clip x m⟩
  SourceStagePreparedLeaf chart G.outer M U₀ A H D.embed (D.leafCap C d) B
    (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S)) (D.polarGuards I) Q
    (sourceStageIndexCap (Module.finrank ℝ W) G.density) (G.sparse ambient) out

end Stopped


theorem eventually_prepare_frozen_polar_leaf_uniform {r k : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {P : Type u} {R : Type v} {ι : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R]
        {M U₀ : ℕ} {A H : ℤ} {L envelope : ℝ} {top : ℕ}
        (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
        (hEmbed : D.embed = fun x : witnessIntegerLattice W => (x : W))
        (grid : D.PreclockGrid Y η L envelope top)
        (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)
        (allowed : ℤ → Prop) (hnonneg : ∀ m, allowed m → 0 ≤ m)
        (hLabel : ∀ h m, sourceStageForecastLabelAt M U₀ A H h m → allowed m)
        (Q : ℕ) (hQ : 0 < Q) (hPeriod : D.integrality.HasOwnPeriod Q)
        (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ)
        (hBox : ∀ S ⊆ U, ∀ j, -B ≤ D.lowScaled j - sourceStageOffset d S j ∧
          D.highScaled j - sourceStageOffset d S j ≤ B)
        (I : D.Basis) (C : SourceStageClipCell U)
        (leaf : SourceStageLeaf (witnessIntegerLattice W) k)
        (hstop : ¬ grid.short I leaf.tuple)
        (hwidth : ∀ j, (D.clippedRows I C d).hasWidth allowed j (leaf.bands j) (grid.width (leaf.tuple j)))
        (S : Finset ι) (hMasks : leaf.masks = sourceStageShiftMasks (D.polarMasks I) (sourceStageOffset e S)),
      let chart : SourceStageRawChart (witnessIntegerLattice W) k :=
        ⟨(D.clippedRows I C d).endpointGates leaf.bands, leaf.masks, fun x _ m => (D.clippedRows I C d).clip x m⟩
      ∃ out, out.continuedRanksBelow k ∧ D.PreparedStopped e d B Q G I C leaf.bands S out ∧
        ∀ x h m, G.domain x h m → chart.count x h m = out.count x h m := by
  filter_upwards [eventually_sourceStage_prepare_stopped_leaf (k := k) W time direction hdir hη,
    eventually_gt_atTop (0 : ℝ)] with Y hY hpos
  intro P R ι _ _ _ _ M U₀ A H L envelope top D hEmbed grid G allowed hnonneg hLabel Q hQ hPeriod U e d B hBox
    I C leaf hstop hwidth S hMasks
  let rows := D.realClippedRows I C d
  let width : Fin k → ℝ := fun j => grid.width (leaf.tuple j)
  have hposWidth (j : Fin k) : 0 < width j := sourceStageWidth_positive hpos _
  have hactualWidth (j : Fin k) : rows.hasWidth allowed j (leaf.bands j) (width j) :=
    D.realClippedRows_width I C d (hwidth j)
  obtain ⟨centerTwice, hreflect⟩ := sourceStage_aligned_box_cell_reflection C D.lowScaled D.highScaled d
    rows allowed hnonneg
  let coeff := ∑ i : Fin k, ∑ j : Fin k, |rows.row i (Pi.single j 1)| / width i
  have hcoeff : 0 ≤ coeff := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    div_nonneg (abs_nonneg _) (hposWidth i).le))
  have hcoef (i j : Fin k) : |rows.row i (Pi.single j 1)| ≤ width i * coeff := by
    rw [mul_comm]
    apply (div_le_iff₀ (hposWidth i)).mp
    have h1 := Finset.single_le_sum (f := fun j : Fin k => |rows.row i (Pi.single j 1)| / width i)
      (fun j _ => div_nonneg (abs_nonneg _) (hposWidth i).le) (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum
      (f := fun i : Fin k => ∑ j : Fin k, |rows.row i (Pi.single j 1)| / width i)
      (fun i _ => Finset.sum_nonneg (fun j _ => div_nonneg (abs_nonneg _) (hposWidth i).le))
      (Finset.mem_univ i))
  have hbox (x : witnessIntegerLattice W) (h m : ℤ) (hd : G.domain x h m) :
      (∀ z, z ∈ rows.clip (x : W) m ↔ ∀ g ∈ D.leafCap C d, g.holds x z h m) ∧
      rows.clip (x : W) m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m := by
    refine ⟨fun z => ?_, D.leafCap_box I C d B ?_ (x : W) (hnonneg m (hLabel h m hd.label))⟩
    · simpa only [hEmbed] using D.leafCap_mem I C d x h m z
    · intro T hT j
      exact hBox T (sourceStageClipCell_subset C hT) j
  have hcapLinear : ∀ g ∈ D.leafCap C d, g.HasLinearBase (fun x : witnessIntegerLattice W => (x : W)) := by
    simpa only [hEmbed] using D.leafCap_linear_base C d
  obtain ⟨out, hRank, hPrepared, hCount⟩ :=
    hY rows allowed leaf.bands width hposWidth centerTwice hreflect
      (fun j => D.baseLinear (D.basisIndex I j)) (fun _ _ => rfl) (D.polarNormal I) (fun _ _ => rfl)
      hactualWidth hstop coeff hcoeff hcoef G.family M U₀ A H G.density G.timeRadius G.phaseRadius G.dilation
      G.positiveM G.nonnegativeAmp G.nonnegativeShift G.positiveDensity G.positiveDilation hLabel G.radii G.mesh
      G.margins (D.leafCap C d) B (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S))
      (D.polarGuards I) Q hQ (D.shifted_amplified_integrality_period hPeriod _) hcapLinear hbox
  let masks := sourceStageShiftMasks (D.polarMasks I) (sourceStageOffset e S)
  have hm : sourceStageSeparateMasks (fun x : witnessIntegerLattice W => (x : W))
      (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S)) (D.polarGuards I) = masks := by
    simpa only [hEmbed] using (D.polarMasks_shift I (sourceStageOffset e S)).symm
  have hRows : rows.restrictBase (fun x : witnessIntegerLattice W => (x : W)) = D.clippedRows I C d := by
    simpa only [hEmbed] using D.realClippedRows_restrict I C d
  refine ⟨out, hRank, ?_, ?_⟩
  · let pureRows := rows.restrictBase (fun z : witnessIntegerLattice W => (z : W))
    change SourceStagePreparedLeaf ⟨pureRows.endpointGates leaf.bands,
      sourceStageSeparateMasks (fun z : witnessIntegerLattice W => (z : W))
        (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S)) (D.polarGuards I),
      fun z _ m => pureRows.clip z m⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ out at hPrepared
    dsimp only [pureRows] at hPrepared
    rw [hm, hRows] at hPrepared
    dsimp only [PreparedStopped]
    rw [hEmbed]
    exact hPrepared
  · intro x h m hd
    have hh := hCount x h m hd
    change SourceStageRawChart.count ⟨(rows.restrictBase (fun z : witnessIntegerLattice W => (z : W))).endpointGates leaf.bands,
      sourceStageSeparateMasks (fun z : witnessIntegerLattice W => (z : W))
        (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S)) (D.polarGuards I),
      fun z _ m => (rows.restrictBase (fun z : witnessIntegerLattice W => (z : W))).clip z m⟩ x h m = _ at hh
    rw [hm, hRows] at hh
    simpa only [hMasks] using hh

theorem eventually_prepare_frozen_polar_leaf {r k : ℕ} {P R ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {M U₀ : ℕ} {A H : ℤ} {L envelope : ℝ} {top : ℕ}
        (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
        (hEmbed : D.embed = fun x : witnessIntegerLattice W => (x : W))
        (grid : D.PreclockGrid Y η L envelope top)
        (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)
        (allowed : ℤ → Prop) (hnonneg : ∀ m, allowed m → 0 ≤ m)
        (hLabel : ∀ h m, sourceStageForecastLabelAt M U₀ A H h m → allowed m)
        (Q : ℕ) (hQ : 0 < Q) (hPeriod : D.integrality.HasOwnPeriod Q)
        (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ)
        (hBox : ∀ S ⊆ U, ∀ j, -B ≤ D.lowScaled j - sourceStageOffset d S j ∧
          D.highScaled j - sourceStageOffset d S j ≤ B)
        (I : D.Basis) (C : SourceStageClipCell U)
        (leaf : SourceStageLeaf (witnessIntegerLattice W) k)
        (hstop : ¬ grid.short I leaf.tuple)
        (hwidth : ∀ j, (D.clippedRows I C d).hasWidth allowed j (leaf.bands j) (grid.width (leaf.tuple j)))
        (S : Finset ι) (hMasks : leaf.masks = sourceStageShiftMasks (D.polarMasks I) (sourceStageOffset e S)),
      let chart : SourceStageRawChart (witnessIntegerLattice W) k :=
        ⟨(D.clippedRows I C d).endpointGates leaf.bands, leaf.masks, fun x _ m => (D.clippedRows I C d).clip x m⟩
      ∃ out, out.continuedRanksBelow k ∧ D.PreparedStopped e d B Q G I C leaf.bands S out ∧
        ∀ x h m, G.domain x h m → chart.count x h m = out.count x h m := by
  filter_upwards [eventually_prepare_frozen_polar_leaf_uniform (k := k) W time direction hdir hη] with Y hY
  exact hY (P := P) (R := R) (ι := ι)

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStageDeferredBirth. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Preserve an actual stopped forecast at the birth of a deferred chart. -/

namespace Erdos269Proof

structure SourceStageDeferredBirth {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) (M U : ℕ) where
  rank : ℕ
  ambient : SourceStageRawChart W rank
  maskless : ambient.masks = []
  masks : SourceStageMasks (witnessIntegerLattice W)
  outer : Set (witnessIntegerLattice W)
  scaleCap : ℤ
  shiftCap : ℤ
  family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir)
  density : ℝ
  density_pos : 0 < density
  ratio : Option (SourceStageLongLabel → ℚ)
  forecast : match ratio with
    | some value => ∀ w : SourceStageForecastWitness
        (ambient.restrictBase (fun x : witnessIntegerLattice W => (x : W))) outer M U scaleCap shiftCap,
        (w.short : ℚ) = value w.long * (w.μ : ℚ)
    | none => ∀ tube ∈ family, ∀ h m, sourceStageForecastLabelAt M U scaleCap shiftCap h m →
        ((sourceStageFixedLabelOccupied W ambient tube.bases h m).card : ℝ) < tube.nominalPopulation / density

namespace SourceStageDeferredBirth

variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {M U : ℕ}
  (B : SourceStageDeferredBirth W time direction hdir M U)

def raw : SourceStageRawChart (witnessIntegerLattice W) B.rank :=
  { B.ambient.restrictBase (fun x : witnessIntegerLattice W => (x : W)) with masks := B.masks }

def entry : RecursiveSourceChart (witnessIntegerLattice W) := .deferred B.rank B.raw

theorem count_eq_zero_of_ambient {x : witnessIntegerLattice W} {h m : ℤ}
    (hz : B.ambient.count (x : W) h m = 0) :
    B.entry.count x h m = 0 := by
  have hbase := (B.ambient.restrictBase_count (fun x : witnessIntegerLattice W => (x : W)) x h m).trans hz
  have hmasks : (B.ambient.restrictBase (fun x : witnessIntegerLattice W => (x : W))).masks = [] := by
    change B.ambient.masks.map _ = []
    rw [B.maskless, List.map_nil]
  have hmask : sourceStageMaskValue
      (B.ambient.restrictBase (fun x : witnessIntegerLattice W => (x : W))).masks x h m = 1 := by
    rw [hmasks]
    simp [sourceStageMaskValue, predicateBit]
  rw [SourceStageRawChart.count, hmask, one_mul] at hbase
  change B.raw.count x h m = 0
  unfold raw SourceStageRawChart.count
  rw [hbase, mul_zero]

theorem ratio_spec {f : SourceStageLongLabel → ℚ} (hf : B.ratio = some f) :
    ∀ w : SourceStageForecastWitness
      (B.ambient.restrictBase (fun x : witnessIntegerLattice W => (x : W)))
      B.outer M U B.scaleCap B.shiftCap, (w.short : ℚ) = f w.long * (w.μ : ℚ) := by
  have h := B.forecast
  rwa [hf] at h

theorem sparse_spec (hf : B.ratio = none)
    (tube : SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir)
    (htube : tube ∈ B.family) {D : ℝ} (hDpos : 0 < D) (hD : D ≤ B.density)
    (h m : ℤ) (hl : sourceStageForecastLabelAt M U B.scaleCap B.shiftCap h m) :
    ((sourceStageFixedLabelOccupied W B.ambient tube.bases h m).card : ℝ) < tube.nominalPopulation / D := by
  have hforecast := B.forecast
  rw [hf] at hforecast
  have hN : 0 ≤ tube.nominalPopulation := by
    unfold SourceStageProspectiveTube.nominalPopulation
    exact div_nonneg (MeasureTheory.measureReal_nonneg (μ := (MeasureTheory.volume : MeasureTheory.Measure W)))
      (ZLattice.covolume_pos (witnessIntegerLattice W)).le
  exact (hforecast tube htube h m hl).trans_le
    (div_le_div_of_nonneg_left hN hDpos hD)

end SourceStageDeferredBirth

namespace SourceFrozenPolarData


theorem deferred_birth_of_prepared
    {r k : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
    {Y η : ℝ} {M U₀ : ℕ} {A H : ℤ}
    {P R ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R]
    (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
    (hEmbed : D.embed = fun x : witnessIntegerLattice W => (x : W))
    {U : Finset ι} (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ) (Q : ℕ)
    (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)
    (I : D.Basis) (C : SourceStageClipCell U) (bands : SourceStageBands k) (S : Finset ι)
    {k' : ℕ} {chart : SourceStageRawChart (witnessIntegerLattice W) k'}
    (hleaf : D.PreparedStopped e d B Q G I C bands S (.deferred k' chart)) :
    ∃ born : SourceStageDeferredBirth W time direction hdir M U₀,
      born.entry = .deferred k' chart ∧
      born.outer = G.outer ∧ born.scaleCap = A ∧ born.shiftCap = H ∧
      born.family = G.family ∧ born.density = G.density := by
  let rows := D.realClippedRows I C d
  let ambient : SourceStageRawChart W k := ⟨rows.endpointGates bands, [], fun x _ m => rows.clip x m⟩
  let masks := sourceStageShiftMasks (D.polarMasks I) (sourceStageOffset e S)
  let pure : SourceStageRawChart (witnessIntegerLattice W) k :=
    ⟨(D.clippedRows I C d).endpointGates bands, masks, fun x _ m => (D.clippedRows I C d).clip x m⟩
  let embed := fun x : witnessIntegerLattice W => (x : W)
  have hrows : rows.restrictBase embed = D.clippedRows I C d := by
    simpa only [rows, embed, hEmbed] using D.realClippedRows_restrict I C d
  have hpure : { ambient.restrictBase embed with masks := masks } = pure := by
    rw [show ambient.restrictBase embed =
      ⟨(rows.restrictBase embed).endpointGates bands, [], fun x _ m => (rows.restrictBase embed).clip x m⟩
        from rows.restrictBase_raw_leaf embed bands [], hrows]
  have hmake (f : Option (SourceStageLongLabel → ℚ))
      (hf : match f with
        | some value => ∀ w : SourceStageForecastWitness (ambient.restrictBase embed) G.outer M U₀ A H,
            (w.short : ℚ) = value w.long * (w.μ : ℚ)
        | none => G.sparse ambient) :
      ∃ born : SourceStageDeferredBirth W time direction hdir M U₀,
        born.entry = .deferred k pure ∧ born.outer = G.outer ∧ born.scaleCap = A ∧ born.shiftCap = H ∧
          born.family = G.family ∧ born.density = G.density := by
    let born : SourceStageDeferredBirth W time direction hdir M U₀ :=
      ⟨k, ambient, rfl, masks, G.outer, A, H, G.family, G.density, G.positiveDensity, f, hf⟩
    exact ⟨born, congrArg (RecursiveSourceChart.deferred k) hpure, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [PreparedStopped] at hleaf
  cases hleaf with
  | sparse hs => exact hmake none hs
  | ratio f hf =>
    apply hmake (some f)
    intro w
    change ∀ z : SourceStageForecastWitness pure G.outer M U₀ A H,
      (z.short : ℚ) = f z.long * (z.μ : ℚ) at hf
    rw [← hpure] at hf
    exact hf ⟨w.x, w.long, w.short, w.μ, w.z, w.inOuter, w.longBound, w.shortLower,
      w.shortUpper, w.μLower, w.μUpper, w.inPoints, w.gatesHold⟩

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingOriginalSparse. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Add the occupied original sparse roots at the same multiplier as all earlier exclusions. -/

namespace Erdos269Proof

open Filter
open scoped Classical

theorem eventually_forcing_original_sparse_labels {C power ξ : ℝ} (hC : 0 ≤ C) (hξ : 0 < ξ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {K : Type*} (labels : Finset K),
      (labels.card : ℝ) ≤ C * (Real.log Y) ^ power → (labels.card : ℝ) ≤ Y ^ ξ := by
  filter_upwards [sourceChamber_polylog_roster_absorbed (p := power) hC hξ] with Y hY
  exact fun labels h => h.trans hY

namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
variable (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)

theorem add_actual_original_sparse_roots {K : Type*}
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (M : ℕ) (oldSurvives : ℕ → frame.lattice → Prop)
    (labels : ℕ → Finset K) (crossing : ℕ → K → frame.lattice → ℤ)
    {Y p ξ Cbad Croot : ℝ} (hY : 0 < Y)
    (hchosen : ∃ multiplier ∈ Finset.Ico M (2 * M), ∃ bad : Finset frame.lattice,
      bad ⊆ tube.bases ∧
        (bad.card : ℝ) ≤ Cbad * (tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume) * Y ^ (-p + ξ) ∧
        ∀ x ∈ tube.bases, x ∉ bad → oldSurvives multiplier x)
    (hlabels : ∀ multiplier ∈ Finset.Ico M (2 * M), ((labels multiplier).card : ℝ) ≤ Croot * Y ^ ξ)
    (hsparse : ∀ multiplier ∈ Finset.Ico M (2 * M), ∀ key ∈ labels multiplier,
      ((tube.bases.filter (fun x => crossing multiplier key x ≠ 0)).card : ℝ) ≤ tube.nominalPopulation / Y ^ p) :
    ∃ multiplier ∈ Finset.Ico M (2 * M), ∃ bad : Finset frame.lattice,
      bad ⊆ tube.bases ∧
        (bad.card : ℝ) ≤ (Cbad + Croot) * (tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume) *
          Y ^ (-p + ξ) ∧
        ∀ x ∈ tube.bases, x ∉ bad →
          oldSurvives multiplier x ∧ ∀ key ∈ labels multiplier, crossing multiplier key x = 0 := by
  classical
  obtain ⟨multiplier, hmultiplier, bad, hsub, hbound, hsurvive⟩ := hchosen
  let N := tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume
  let support := fun key => tube.bases.filter (fun x => crossing multiplier key x ≠ 0)
  let rootBad := (labels multiplier).biUnion support
  have hN : 0 ≤ N := (div_pos (mul_pos tube.Tpos (pow_pos tube.Ppos _)) frame.forcing_covolume_pos).le
  have hNominal : tube.nominalPopulation = N := tube.nominal_eq_tube_population.trans
    (frame.forcing_tube_population tube.center tube.Tpos tube.Ppos)
  have hroot : (rootBad.card : ℝ) ≤ (Croot * 1) * N * Y ^ (-p + ξ) := by
    apply forcing_actual_labels_union_bound _ _ hY hN zero_le_one (hlabels multiplier hmultiplier)
    intro key hk
    have hs := hsparse multiplier hmultiplier key hk
    rwa [hNominal, div_eq_mul_inv, ← Real.rpow_neg hY.le, ← one_mul N] at hs
  refine ⟨multiplier, hmultiplier, bad ∪ rootBad, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hsub hx
    · obtain ⟨key, _, hkey⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hkey).1
  · calc
      _ ≤ (bad.card : ℝ) + rootBad.card := by exact_mod_cast Finset.card_union_le bad rootBad
      _ ≤ Cbad * N * Y ^ (-p + ξ) + (Croot * 1) * N * Y ^ (-p + ξ) := add_le_add hbound hroot
      _ = _ := by ring
  · intro x hx hbad
    refine ⟨hsurvive x hx (fun h => hbad (Finset.mem_union_left _ h)), ?_⟩
    intro key hkey
    by_contra hn
    exact hbad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨key, hkey, Finset.mem_filter.mpr ⟨hx, hn⟩⟩))

end PrimeSpectralMeshFrame

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingSavedLosses. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual saved suffix keys and guard budget fit one multiplier band. -/

namespace Erdos269Proof

open Filter
open scoped Classical

theorem eventually_forcing_sparse_label_count (keyCap : ℕ)
    {CU power ξ : ℝ} (hCU : 0 ≤ CU) (hξ : 0 < ξ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {K : Type*} (keys : Finset K) (U : ℕ),
      keys.card ≤ keyCap → (U : ℝ) ≤ CU * (Real.log Y) ^ power →
      (((keys.card * U : ℕ) : ℝ)) ≤ Y ^ ξ := by
  filter_upwards [sourceChamber_polylog_roster_absorbed (p := power)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) keyCap) hCU) hξ] with Y hY
  intro K keys U hkeys hU
  have hcount : (((keys.card * U : ℕ) : ℝ)) ≤ (keyCap : ℝ) * (U : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right U hkeys
  exact hcount.trans ((mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)).trans (by
    rw [← mul_assoc]
    exact hY))

noncomputable def forcingCertifiedDeletionCoefficient (r guardStages : ℕ) (Co cT cW : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (r + 1), (
    (guardStages : ℝ) * (sourceChamberSlabConstant d * (1 + (r : ℝ) * latticeCoordinateConstantSum r)) +
      2 + Co * forcingCovolumeCoefficient d / (cT * cW ^ d))

theorem forcing_certified_deletion_coefficient_le {r d guardStages : ℕ}
    (hd : d ≤ r) {Co cT cW : ℝ} (hCo : 0 ≤ Co) (hcT : 0 < cT) (hcW : 0 < cW)
    {I : Type*} (stages : Finset I) (hstage : stages.card ≤ guardStages) :
    (∑ _i ∈ stages, sourceChamberSlabConstant d * (1 + (r : ℝ) * latticeCoordinateConstantSum r)) +
      1 + 1 * (Co * forcingCovolumeCoefficient d / (cT * cW ^ d)) + 1 ≤
        forcingCertifiedDeletionCoefficient r guardStages Co cT cW := by
  have hC (j : ℕ) : 0 ≤ sourceChamberSlabConstant j * (1 + (r : ℝ) * latticeCoordinateConstantSum r) :=
    mul_nonneg (sourceChamberSlabConstant_pos j).le
      (by positivity [latticeCoordinateConstantSum_pos r])
  have hΔ (j : ℕ) : 0 ≤ forcingCovolumeCoefficient j := (forcing_covolume_coefficient_pos j).le
  have hcard : (stages.card : ℝ) ≤ (guardStages : ℝ) := by exact_mod_cast hstage
  let A := fun j => (guardStages : ℝ) *
    (sourceChamberSlabConstant j * (1 + (r : ℝ) * latticeCoordinateConstantSum r)) +
      2 + Co * forcingCovolumeCoefficient j / (cT * cW ^ j)
  have hA (j : ℕ) : 0 ≤ A j := by
    dsimp only [A]
    have hnonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) guardStages) (hC j)
    have hdiv := div_nonneg (mul_nonneg hCo (hΔ j)) (mul_nonneg hcT.le (pow_nonneg hcW.le j))
    linarith only [hnonneg, hdiv]
  have hle : A d ≤ ∑ j ∈ Finset.range (r + 1), A j := Finset.single_le_sum
    (f := A) (fun j _ => hA j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  simp only [Finset.sum_const, nsmul_eq_mul, one_mul]
  exact le_trans (by
    dsimp only [A]
    linarith only [mul_le_mul_of_nonneg_right hcard (hC d)]) hle

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingRealizedKeys. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Actual deferred keys retain the own row of each saved chart. -/

namespace Erdos269Proof

open Filter
open scoped Classical

noncomputable def sourceStageRealizedKeys {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps : ℕ) (slots : ℕ → Finset ι) (clock : J → ℕ → ι → ℤ) (amp : ℕ → ℤ) :
    Finset (J × SourceStageLongLabel) :=
  entries.biUnion fun j =>
    (sourceStageActualSuffixLabels slots (clock j) amp (steps - depth j) (depth j)).image
      (fun label => (j, label))

theorem mem_sourceStageRealizedKeys {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps : ℕ) (slots : ℕ → Finset ι) (clock : J → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (j : J) (label : SourceStageLongLabel) :
    (j, label) ∈ sourceStageRealizedKeys entries depth steps slots clock amp ↔
      j ∈ entries ∧ label ∈ sourceStageActualSuffixLabels slots (clock j) amp (steps - depth j) (depth j) := by
  constructor
  · intro h
    obtain ⟨j', hj', h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨label', hl', he⟩ := Finset.mem_image.mp h
    cases he
    exact ⟨hj', hl'⟩
  · rintro ⟨hj, hl⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨label, hl, rfl⟩⟩

theorem sourceStage_realized_keys_card {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps maxSlots : ℕ) (slots : ℕ → Finset ι) (clock : J → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (hslots : ∀ i, (slots i).card ≤ maxSlots) :
    (sourceStageRealizedKeys entries depth steps slots clock amp).card ≤ entries.card * 2 ^ (steps * maxSlots) := by
  unfold sourceStageRealizedKeys
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ entries, 2 ^ (steps * maxSlots) := by
      apply Finset.sum_le_sum
      intro j _
      refine Finset.card_image_le.trans ((
        sourceStage_actual_suffix_label_card slots (clock j) amp _ _).trans ?_)
      exact Nat.pow_le_pow_right (by norm_num)
        ((sourceStage_actual_suffix_slots_le slots maxSlots hslots _ _).trans
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    _ = _ := by simp

theorem sourceStage_realized_keys_preMu_band {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps maxSlots entryCap U : ℕ) (slots : ℕ → Finset ι) (clock : J → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (hentries : entries.card ≤ entryCap) (hslots : ∀ i, (slots i).card ≤ maxSlots) :
    (sourceStageRealizedKeys entries depth steps slots clock amp).card * (U + 1) <
      sourceStagePreMuBand (entryCap * 2 ^ (steps * maxSlots)) U := by
  have hcount := (sourceStage_realized_keys_card entries depth steps maxSlots slots clock amp hslots).trans
    (Nat.mul_le_mul_right (2 ^ (steps * maxSlots)) hentries)
  exact (Nat.mul_le_mul_right (U + 1) hcount).trans_lt
    ((Nat.le_add_right _ U).trans_lt (sourceStage_preMu_band_reserve _ U))

theorem eventually_sourceStage_realized_sparse_label_bound (entryCap steps maxSlots : ℕ)
    {CU power ξ : ℝ} (hCU : 0 ≤ CU) (hξ : 0 < ξ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {J ι : Type*}
      (entries : Finset J) (depth : J → ℕ) (slots : ℕ → Finset ι)
      (clock : J → ℕ → ι → ℤ) (amp : ℕ → ℤ) (U : ℕ),
      entries.card ≤ entryCap → (∀ i, (slots i).card ≤ maxSlots) →
      (U : ℝ) ≤ CU * (Real.log Y) ^ power →
      (((sourceStageRealizedKeys entries depth steps slots clock amp).card * U : ℕ) : ℝ) ≤ Y ^ ξ := by
  let F := entryCap * 2 ^ (steps * maxSlots)
  filter_upwards [eventually_forcing_sparse_label_count F hCU hξ] with Y hY
  intro J ι entries depth slots clock amp U hentries hslots hU
  apply hY _ U _ hU
  exact (sourceStage_realized_keys_card entries depth steps maxSlots slots clock amp hslots).trans
    (Nat.mul_le_mul_right _ hentries)

theorem sourceStage_realized_keys_bounded {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps : ℕ) (slots : ℕ → Finset ι) (clock : J → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (scaleCap shiftCap stepBound : J → ℕ → ℤ)
    (hcap : ∀ j ∈ entries, ∀ i, 1 ≤ scaleCap j i ∧ 0 ≤ shiftCap j i)
    (hamp : ∀ i, 0 < amp i)
    (hclock : ∀ j ∈ entries, ∀ i k, k ∈ slots i → -stepBound j i ≤ clock j i k ∧ clock j i k ≤ 0)
    (hstep : ∀ j ∈ entries, ∀ i, 0 ≤ stepBound j i)
    (hscale : ∀ j ∈ entries, ∀ i, amp i * scaleCap j (i + 1) ≤ scaleCap j i)
    (hshift : ∀ j ∈ entries, ∀ i,
      shiftCap j (i + 1) + scaleCap j (i + 1) * ((slots i).card : ℤ) * stepBound j i ≤ shiftCap j i) :
    ∀ key ∈ sourceStageRealizedKeys entries depth steps slots clock amp,
      key.2.bounded (scaleCap key.1 (depth key.1)) (shiftCap key.1 (depth key.1)) := by
  rintro ⟨j, label⟩ hk
  obtain ⟨hj, hl⟩ := (mem_sourceStageRealizedKeys entries depth steps slots clock amp j label).mp hk
  exact sourceStage_actual_suffix_labels_bounded slots (clock j) amp (scaleCap j) (shiftCap j) (stepBound j)
    (hcap j hj) hamp (hclock j hj) (hstep j hj) (hscale j hj) (hshift j hj) _ _ hl

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingBirthForecasts. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The realized birth registry supplies the exact ratio and sparse inputs for one deletion. -/

namespace Erdos269Proof

open Filter
open scoped Classical

structure SourceStageDeferredBirthRegistry {r : ℕ} {R : Type*}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) (M U : ℕ)
    (roster : ℕ → R → RecursiveSourceRoster (witnessIntegerLattice W)) (steps : ℕ) where
  entries : Finset (SourceStageSavedRowOccurrence roster steps)
  born : (j : entries) → SourceStageDeferredBirth W time direction hdir M U
  birth_exact : ∀ j : entries, (born j).entry = j.1.term.2

namespace SourceStageDeferredBirthRegistry

variable {r : ℕ} {R ι : Type*}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {M U : ℕ}
  {roster : ℕ → R → RecursiveSourceRoster (witnessIntegerLattice W)} {steps : ℕ}
  (B : SourceStageDeferredBirthRegistry W time direction hdir M U roster steps)

noncomputable def ratioEntries : Finset B.entries :=
  Finset.univ.filter fun j => (B.born j).ratio.isSome

noncomputable def sparseEntries : Finset B.entries :=
  Finset.univ.filter fun j => (B.born j).ratio.isNone

noncomputable def depth (j : B.entries) : ℕ := j.1.depth

def ratio (j : B.entries) : SourceStageLongLabel → ℚ := (B.born j).ratio.getD 0

noncomputable abbrev keys (selected : Finset B.entries) (slots : ℕ → Finset ι)
    (clock : R → ℕ → ι → ℤ) (amp : ℕ → ℤ) :=
  sourceStageRealizedKeys selected B.depth steps slots (fun j => clock j.1.1) amp

theorem entries_split (j : B.entries) : j ∈ B.ratioEntries ∨ j ∈ B.sparseEntries := by
  cases h : (B.born j).ratio <;> simp [ratioEntries, sparseEntries, h]

theorem ratio_spec {j : B.entries} (hj : j ∈ B.ratioEntries) :
    ∀ w : SourceStageForecastWitness
      ((B.born j).ambient.restrictBase (fun x : witnessIntegerLattice W => (x : W)))
      (B.born j).outer M U (B.born j).scaleCap (B.born j).shiftCap,
      (w.short : ℚ) = B.ratio j w.long * (w.μ : ℚ) := by
  cases hf : (B.born j).ratio with
  | none => simp [ratioEntries, hf] at hj
  | some f => simpa only [ratio, hf, Option.getD_some] using (B.born j).ratio_spec hf

theorem sparse_spec {j : B.entries} (hj : j ∈ B.sparseEntries) :
    (B.born j).ratio = none := by
  cases hf : (B.born j).ratio with
  | none => rfl
  | some f => simp [sparseEntries, hf] at hj

theorem entries_card (selected : Finset B.entries) : selected.card ≤ B.entries.card := by
  simpa only [Fintype.card_coe] using Finset.card_le_univ selected

theorem entries_card_of_roster [Fintype R] (arity : ℕ) (ha : 1 ≤ arity)
    (hlen : ∀ i ≤ steps, ∀ row, (roster i row).length ≤ (roster 0 row).length * arity ^ i) :
    B.entries.card ≤ (steps + 1) * ((∑ row, (roster 0 row).length) * arity ^ steps) :=
  (Finset.card_le_univ _).trans (SourceStageSavedRowOccurrence.card_le roster steps arity ha hlen)

theorem keys_band (slots : ℕ → Finset ι) (clock : R → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    {entryCap maxSlots : ℕ} (hentry : B.entries.card ≤ entryCap)
    (hslots : ∀ i, (slots i).card ≤ maxSlots)
    (hM : M = sourceStagePreMuBand (entryCap * 2 ^ (steps * maxSlots)) U) :
    (B.keys B.ratioEntries slots clock amp).card * (U + 1) < M := by
  exact (sourceStage_realized_keys_preMu_band B.ratioEntries B.depth steps maxSlots entryCap U
    slots (fun j => clock j.1.1) amp ((B.entries_card _).trans hentry) hslots).trans_le hM.symm.le

theorem keys_bounded (selected : Finset B.entries) (slots : ℕ → Finset ι)
    (clock : R → ℕ → ι → ℤ) (amp : ℕ → ℤ) (scaleCap shiftCap stepBound : ℕ → ℤ)
    (hBirthCaps : ∀ j : B.entries, (B.born j).scaleCap = scaleCap (B.depth j) ∧
      (B.born j).shiftCap = shiftCap (B.depth j))
    (hCap : ∀ i, 1 ≤ scaleCap i ∧ 0 ≤ shiftCap i) (hAmp : ∀ i, 0 < amp i)
    (hClock : ∀ row i k, k ∈ slots i → -stepBound i ≤ clock row i k ∧ clock row i k ≤ 0)
    (hStep : ∀ i, 0 ≤ stepBound i)
    (hScale : ∀ i, amp i * scaleCap (i + 1) ≤ scaleCap i)
    (hShift : ∀ i, shiftCap (i + 1) + scaleCap (i + 1) * ((slots i).card : ℤ) * stepBound i ≤ shiftCap i) :
    ∀ key ∈ B.keys selected slots clock amp,
      key.2.bounded (B.born key.1).scaleCap (B.born key.1).shiftCap := by
  intro key hk
  rw [(hBirthCaps key.1).1, (hBirthCaps key.1).2]
  exact sourceStage_realized_keys_bounded selected B.depth steps slots (fun j => clock j.1.1) amp
    (fun _ => scaleCap) (fun _ => shiftCap) (fun _ => stepBound)
    (fun _ _ => hCap) hAmp (fun j _ => hClock j.1.1) (fun _ _ => hStep) (fun _ _ => hScale)
    (fun _ _ => hShift) key hk

theorem eventual_sparse_keys_power {entryCap maxSlots steps : ℕ} {C power ξ : ℝ} (hC : 0 ≤ C) (hξ : 0 < ξ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {R X ι : Type*} {roster : ℕ → R → RecursiveSourceRoster X}
        (entries : Finset (SourceStageSavedRowOccurrence roster steps))
        (subset : Finset entries) (slots : ℕ → Finset ι)
        (clock : R → ℕ → ι → ℤ) (amp : ℕ → ℤ) (U : ℕ),
      entries.card ≤ entryCap → (∀ i, (slots i).card ≤ maxSlots) →
      (U : ℝ) ≤ C * (Real.log Y) ^ power →
      (((sourceStageRealizedKeys subset (fun j => j.1.depth) steps slots
        (fun j => clock j.1.1) amp).card * U : ℕ) : ℝ) ≤ Y ^ ξ := by
  filter_upwards [eventually_sourceStage_realized_sparse_label_bound entryCap steps maxSlots hC hξ]
    with Y hY
  intro R X ι roster entries subset slots clock amp U he hs hU
  have hsub : subset.card ≤ entries.card := by
    simpa only [Fintype.card_coe] using Finset.card_le_univ subset
  exact hY subset (fun j => j.1.depth) slots (fun j => clock j.1.1) amp U (hsub.trans he) hs hU

theorem forecast_inputs (slots : ℕ → Finset ι) (clock : R → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (tube : SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir)
    {D : ℝ} (hD : 0 < D)
    (hOuter : ∀ j : B.entries, (tube.bases : Set (witnessIntegerLattice W)) ⊆ (B.born j).outer)
    (hFamily : ∀ j : B.entries, tube ∈ (B.born j).family)
    (hDensity : ∀ j : B.entries, D ≤ (B.born j).density) :
    (∀ key ∈ B.keys B.ratioEntries slots clock amp,
      (tube.bases : Set (witnessIntegerLattice W)) ⊆ (B.born key.1).outer) ∧
    (∀ key ∈ B.keys B.ratioEntries slots clock amp, ∀ w : SourceStageForecastWitness
      ((B.born key.1).ambient.restrictBase (fun x : witnessIntegerLattice W => (x : W)))
      (B.born key.1).outer M U (B.born key.1).scaleCap (B.born key.1).shiftCap,
        (w.short : ℚ) = B.ratio key.1 w.long * (w.μ : ℚ)) ∧
    (∀ key ∈ B.keys B.sparseEntries slots clock amp, ∀ h m,
      sourceStageForecastLabelAt M U (B.born key.1).scaleCap (B.born key.1).shiftCap h m →
      ((sourceStageFixedLabelOccupied W (B.born key.1).ambient tube.bases h m).card : ℝ) <
        tube.nominalPopulation / D) := by
  refine ⟨fun key _ => hOuter key.1, ?_, ?_⟩
  · rintro ⟨j, label⟩ hj
    exact B.ratio_spec ((mem_sourceStageRealizedKeys _ _ _ _ _ _ j label).mp hj).1
  · rintro ⟨j, label⟩ hj h m hl
    exact (B.born j).sparse_spec (B.sparse_spec ((mem_sourceStageRealizedKeys _ _ _ _ _ _ j label).mp hj).1)
      tube (hFamily j) hD (hDensity j) h m hl

theorem birth_zero_on_suffix (slots : ℕ → Finset ι) (clock : R → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (x : witnessIntegerLattice W) {μ : ℕ} {u : ℤ} (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1)
    (hzero : ∀ key ∈ B.keys B.ratioEntries slots clock amp ∪ B.keys B.sparseEntries slots clock amp,
      ∀ l : ℤ, -(U : ℤ) ≤ l → l ≤ -1 →
      (B.born key.1).ambient.count (x : W) (key.2.own l μ) (key.2.scale μ) = 0)
    (j : B.entries) :
    ∀ L ∈ sourceStageActualSuffixLabels slots (clock j.1.1) amp (steps - B.depth j) (B.depth j),
      j.1.term.2.count x (L.own u μ) (L.scale μ) = 0 := by
  intro L hL
  have hmem (selected : Finset B.entries) (hj : j ∈ selected) :
      (j, L) ∈ B.keys selected slots clock amp :=
    (mem_sourceStageRealizedKeys selected B.depth steps slots (fun j => clock j.1.1) amp j L).mpr ⟨hj, hL⟩
  have hk : (j, L) ∈ B.keys B.ratioEntries slots clock amp ∪ B.keys B.sparseEntries slots clock amp :=
    Finset.mem_union.mpr ((B.entries_split j).imp (hmem _) (hmem _))
  rw [← B.birth_exact j]
  exact (B.born j).count_eq_zero_of_ambient (hzero (j, L) hk u hu hu')

theorem terminal_deferred_zero (slots : ℕ → Finset ι) (clock : R → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (x : witnessIntegerLattice W) {μ : ℕ} {u : ℤ} (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1)
    (hzero : ∀ key ∈ B.keys B.ratioEntries slots clock amp ∪ B.keys B.sparseEntries slots clock amp,
      ∀ l : ℤ, -(U : ℤ) ≤ l → l ≤ -1 →
      (B.born key.1).ambient.count (x : W) (key.2.own l μ) (key.2.scale μ) = 0)
    (row : R) (head : RecursiveSourceChart (witnessIntegerLattice W))
    (j : B.entries) (hrow : j.1.1 = row)
    (lineage : SourceStagePassiveTransport slots (clock row) amp (B.depth j)
      (steps - B.depth j) j.1.term.2 head) :
    head.count x u μ = 0 := by
  apply lineage.count_eq_zero
  rw [← hrow]
  exact B.birth_zero_on_suffix slots clock amp x hu hu' hzero j

theorem saved_word_zero (slots : ℕ → Finset ι) (clock : R → ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (x : witnessIntegerLattice W) {μ : ℕ} {u : ℤ} (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1)
    (hzero : ∀ key ∈ B.keys B.ratioEntries slots clock amp ∪ B.keys B.sparseEntries slots clock amp,
      ∀ l : ℤ, -(U : ℤ) ≤ l → l ≤ -1 →
      (B.born key.1).ambient.count (x : W) (key.2.own l μ) (key.2.scale μ) = 0)
    (j : B.entries) :
    recursiveSourceWord (fun i => slots (B.depth j + i)) (fun i => clock j.1.1 (B.depth j + i))
      (fun i => amp (B.depth j + i)) j.1.term.2.count (steps - B.depth j) x u μ = 0 :=
  sourceStage_saved_chart_word_zero slots (clock j.1.1) amp (steps - B.depth j) (B.depth j)
    j.1.term.2.count x u μ (B.birth_zero_on_suffix slots clock amp x hu hu' hzero j)

theorem terminal_roster_exact_of_birth_deletion (slots : ℕ → Finset ι) (clock : R → ℕ → ι → ℤ)
    (amp : ℕ → ℤ) (x : witnessIntegerLattice W) {μ : ℕ} {u : ℤ}
    (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1)
    (hzero : ∀ key ∈ B.keys B.ratioEntries slots clock amp ∪ B.keys B.sparseEntries slots clock amp,
      ∀ l : ℤ, -(U : ℤ) ≤ l → l ≤ -1 →
      (B.born key.1).ambient.count (x : W) (key.2.own l μ) (key.2.scale μ) = 0)
    (row : R)
    (hNoContinued : ∀ (c : ℤ) (k : ℕ) (raw : SourceStageRawChart (witnessIntegerLattice W) k),
      (c, .continued k raw) ∉ roster steps row)
    (hLineage : ∀ pos : Fin (roster steps row).length, ((roster steps row).get pos).2.IsDeferred →
      ∃ j ∈ B.entries, j.1 = row ∧ j.depth ≤ steps ∧
        SourceStagePassiveTransport slots (clock row) amp j.depth (steps - j.depth)
          j.term.2 ((roster steps row).get pos).2) :
    recursiveSourceRosterCount (roster steps row) x u μ =
      recursiveSourceRosterCount (sourceStageTerminalRoster (roster steps row)) x u μ := by
  apply sourceStage_terminal_roster_exact _ _ _ _ hNoContinued
  intro c k raw hraw
  obtain ⟨pos, he⟩ := List.mem_iff_get.mp hraw
  have hd : ((roster steps row).get pos).2.IsDeferred := by rw [he]; trivial
  obtain ⟨j, hj, hrow, _, lineage⟩ := hLineage pos hd
  have hz := B.terminal_deferred_zero slots clock amp x hu hu' hzero row ((roster steps row).get pos).2
    ⟨j, hj⟩ hrow lineage
  simpa only [he, RecursiveSourceChart.count] using hz

end SourceStageDeferredBirthRegistry

end Erdos269Proof

end

/- Inlined local module SourceStageDeferredRegistryRun. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Collect actual deferred births and translations from the certified adaptive trace. -/

namespace Erdos269Proof

open scoped Classical

def SourceStageDeferredStep {X ι : Type*} (born : RecursiveSourceChart X → Prop)
    (old : RecursiveSourceRoster X) (slots : Finset ι) (clock : ι → ℤ) (amp : ℤ)
    (child : RecursiveSourceChart X) : Prop :=
  child.IsDeferred →
    born child ∨ ∃ prior ∈ old, ∃ S ⊆ slots, prior.2.IsDeferred ∧
      child = prior.2.translateLabels (sourceStageOffset clock S) amp

namespace SourceStageDeferredStep

theorem birth {X ι : Type*} {born : RecursiveSourceChart X → Prop}
    {old : RecursiveSourceRoster X} {slots : Finset ι} {clock : ι → ℤ} {amp : ℤ}
    {child : RecursiveSourceChart X} (h : child.IsDeferred → born child) :
    SourceStageDeferredStep born old slots clock amp child :=
  fun hd => Or.inl (h hd)

theorem passive {X ι : Type*} {born : RecursiveSourceChart X → Prop}
    {old : RecursiveSourceRoster X} {slots : Finset ι} {clock : ι → ℤ} {amp : ℤ}
    (prior : ℤ × RecursiveSourceChart X) (hp : prior ∈ old) (S : Finset ι) (hS : S ⊆ slots) :
    SourceStageDeferredStep born old slots clock amp
      (prior.2.translateLabels (sourceStageOffset clock S) amp) := by
  intro hd
  right
  refine ⟨prior, hp, S, hS, ?_, rfl⟩
  cases h : prior.2 with
  | deferred k raw => trivial
  | continued k raw => simpa only [h, RecursiveSourceChart.translateLabels, RecursiveSourceChart.IsDeferred] using hd
  | terminal k small table =>
      simpa only [h, RecursiveSourceChart.translateLabels, RecursiveSourceChart.IsDeferred] using hd

end SourceStageDeferredStep

namespace SourceStageRealizedTrace

variable {r : ℕ} {R ι : Type*} [Fintype R]
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  (run : SourceStageRealizedTrace R (witnessIntegerLattice W) ι steps M U arity
    scaleCap shiftCap ampCap stepCap)


theorem deferred_birth_registry
    (scope : ℕ → SourceStageDeferredBirth W time direction hdir M U → Prop)
    (hArity : 1 ≤ arity)
    (hInitial : ∀ row t, t ∈ (run.level 0).roster row → t.2.IsDeferred →
      ∃ b, b.entry = t.2 ∧ scope 0 b)
    (hStep : ∀ (i : Fin steps) row t, t ∈ (run.link i).roster row →
      SourceStageDeferredStep (fun chart => ∃ b, b.entry = chart ∧ scope (i.val + 1) b)
        ((run.level i).roster row) (run.link i).slots (fun k => (run.link i).clock k row)
        (run.link i).amplifier t.2) :
    ∃ B : SourceStageDeferredBirthRegistry W time direction hdir M U
        (fun i => (run.level i).roster) steps,
      (∀ j : B.entries, scope (B.depth j) (B.born j)) ∧
      B.entries.card ≤ (steps + 1) * ((∑ row, ((run.level 0).roster row).length) * arity ^ steps) ∧
      ∀ row (pos : Fin ((run.level steps).roster row).length), (((run.level steps).roster row).get pos).2.IsDeferred →
        ∃ j ∈ B.entries, j.1 = row ∧ j.depth ≤ steps ∧
          SourceStagePassiveTransport run.slots (fun i k => run.clock i k row) run.amplifier j.depth
            (steps - j.depth) j.term.2 (((run.level steps).roster row).get pos).2 := by
  classical
  let roster := fun i => (run.level i).roster
  let J := SourceStageSavedRowOccurrence roster steps
  let certified (j : J) : Prop := ∃ b, b.entry = j.term.2 ∧ scope j.depth b
  let entries : Finset J := Finset.univ.filter certified
  have cert (j : entries) : certified j.1 := (Finset.mem_filter.mp j.property).2
  let registry : SourceStageDeferredBirthRegistry W time direction hdir M U roster steps :=
    ⟨entries, fun j => (cert j).choose, fun j => (cert j).choose_spec.1⟩
  refine ⟨registry, fun j => (cert j).choose_spec.2,
    registry.entries_card_of_roster arity hArity (fun _ hi row => run.roster_length_le hi row), ?_⟩
  have hstart (row : R) (pos : Fin (roster 0 row).length) (hd : ((roster 0 row).get pos).2.IsDeferred) :
      (⟨row, ⟨0, Nat.zero_lt_succ steps⟩, pos⟩ : J) ∈ entries :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInitial row _ (List.get_mem _ _) hd⟩
  refine sourceStage_deferred_has_birth roster steps run.slots (fun row i k => run.clock i k row)
    run.amplifier entries hstart ?_ steps le_rfl
  intro i hi row pos child hd
  let j : Fin steps := ⟨i, hi⟩
  have hmem : (roster (i + 1) row).get pos ∈ (run.link j).roster row := by
    have hm : (roster (i + 1) row).get pos ∈ (run.level (i + 1)).roster row := List.get_mem _ _
    simpa only [show run.level (i + 1) = (run.link j).next from run.advance j,
      SourceStageAdaptiveLink.next] using hm
  rcases hStep j row _ hmem hd with hb | ⟨prior, hp, S, hS, hpD, hEq⟩
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  · obtain ⟨priorPos, he⟩ := List.mem_iff_get.mp hp
    refine Or.inr ⟨priorPos, S, ?_, by rw [he]; exact hpD, ?_⟩
    · simpa only [show run.slots i = (run.link j).slots from run.slots_on j] using hS
    · rw [he, show run.clock i = (run.link j).clock from run.clock_on j,
        show run.amplifier i = (run.link j).amplifier from run.amplifier_on j]
      exact hEq

end SourceStageRealizedTrace

end Erdos269Proof

end

/- Inlined local module SourceStageCommonRatioSelection. -/
section


/-! One multiplier avoids both saved source ratios and omitted original root ratios. -/

namespace Erdos269Proof

open scoped Classical

theorem sourceStage_common_ratio_multiplier {J K : Type*}
    (saved : Finset (J × SourceStageLongLabel)) (original : Finset K)
    (savedRatio : J → SourceStageLongLabel → ℚ) (originalRatio : K → ℚ)
    (M U : ℕ) (hsize : (saved.card + original.card) * (U + 1) < M) :
    ∃ μ ∈ Finset.Ico M (2 * M),
      (∀ key ∈ saved, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
        (u : ℚ) ≠ savedRatio key.1 key.2 * (μ : ℚ)) ∧
      (∀ key ∈ original, ∀ u : ℤ, |u| ≤ U → u ≠ 0 →
        (u : ℚ) ≠ originalRatio key * (μ : ℚ)) := by
  let keys := saved.disjSum original
  let ratio : (J × SourceStageLongLabel) ⊕ K → ℚ :=
    Sum.elim (fun key => savedRatio key.1 key.2) originalRatio
  have hcard : keys.card * (U + 1) < M := by
    simpa only [keys, Finset.card_disjSum] using hsize
  obtain ⟨μ, hμ, hav⟩ := exists_common_multiplier keys ratio M U hcard
  have hn (k : (J × SourceStageLongLabel) ⊕ K) (hk : k ∈ keys) (u : ℤ)
      (hu : |u| ≤ U) (hu₀ : u ≠ 0) : (u : ℚ) ≠ ratio k * (μ : ℚ) := by
    by_cases h : ratio k = 0
    · rw [h, zero_mul]
      exact_mod_cast hu₀
    · exact hav k hk h u hu
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro key hk u ulo uhi
    have hu : |u| ≤ U := abs_le.mpr ⟨ulo, uhi.trans (by have := Int.natCast_nonneg U; omega)⟩
    exact hn (.inl key) (Finset.inl_mem_disjSum.mpr hk) u hu (by omega)
  · intro key hk u hu hu₀
    exact hn (.inr key) (Finset.inr_mem_disjSum.mpr hk) u hu hu₀

theorem sourceStage_joint_ratio_band_size {J K : Type*} (saved : Finset J) (original : Finset K)
    (savedCap originalCap U : ℕ) (hs : saved.card ≤ savedCap) (ho : original.card ≤ originalCap) :
    (saved.card + original.card) * (U + 1) < sourceStagePreMuBand (savedCap + originalCap) U :=
  (Nat.mul_le_mul_right _ (Nat.add_le_add hs ho)).trans_lt
    ((Nat.le_add_right _ U).trans_lt (sourceStage_preMu_band_reserve _ U))

theorem sourceStage_delete_heterogeneous_saved_supports_at {X J : Type*}
    (rank : J → ℕ) (chart : (j : J) → SourceStageRawChart X (rank j))
    (bases : Finset X) (outer : J → Set X) (scaleCap shiftCap : J → ℤ)
    (ratioKeys sparseKeys : Finset (J × SourceStageLongLabel))
    (ratio : J → SourceStageLongLabel → ℚ) (M U μ : ℕ) (cap : J → ℕ)
    (hμ : μ ∈ Finset.Ico M (2 * M))
    (havoid : ∀ key ∈ ratioKeys, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
      (u : ℚ) ≠ ratio key.1 key.2 * (μ : ℚ))
    (hbases : ∀ key ∈ ratioKeys, (bases : Set X) ⊆ outer key.1)
    (hbound : ∀ key ∈ ratioKeys, key.2.bounded (scaleCap key.1) (shiftCap key.1))
    (hratio : ∀ key ∈ ratioKeys, ∀ w : SourceStageForecastWitness (chart key.1) (outer key.1)
      M U (scaleCap key.1) (shiftCap key.1), (w.short : ℚ) = ratio key.1 w.long * (w.μ : ℚ))
    (hsparse : ∀ key ∈ sparseKeys, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
      (sourceStageOccupancy bases (fun x => (chart key.1).count x (key.2.own u μ) (key.2.scale μ))).card ≤ cap key.1) :
    ∃ deleted : Finset X, deleted ⊆ bases ∧ deleted.card ≤ U * (∑ key ∈ sparseKeys, cap key.1) ∧
      ∀ x ∈ bases, x ∉ deleted → ∀ key ∈ ratioKeys ∪ sparseKeys, ∀ u : ℤ,
        -(U : ℤ) ≤ u → u ≤ -1 → (chart key.1).count x (key.2.own u μ) (key.2.scale μ) = 0 := by
  classical
  let shorts := Finset.Icc (-(U : ℤ)) (-1)
  let keys := sparseKeys ×ˢ shorts
  let support := fun (key : (J × SourceStageLongLabel) × ℤ) => sourceStageOccupancy bases
    (fun x => (chart key.1.1).count x (key.1.2.own key.2 μ) (key.1.2.scale μ))
  let deleted := keys.biUnion support
  refine ⟨deleted, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx').1
  · have hshort : shorts.card = U := by simp [shorts, Int.card_Icc]
    calc
      _ ≤ ∑ key ∈ keys, (support key).card := Finset.card_biUnion_le
      _ ≤ ∑ key ∈ keys, cap key.1.1 := by
        apply Finset.sum_le_sum
        intro key hk
        obtain ⟨hk, hu⟩ := Finset.mem_product.mp hk
        obtain ⟨hu₁, hu₂⟩ := Finset.mem_Icc.mp hu
        exact hsparse key.1 hk key.2 hu₁ hu₂
      _ = _ := by simp only [keys, Finset.sum_product, Finset.sum_const, nsmul_eq_mul, hshort,
          Finset.mul_sum, Nat.cast_id]
  · intro x hx hdeleted key hk u ulo uhi
    rcases Finset.mem_union.mp hk with hk | hk
    · exact sourceStage_ratio_leaf_count_zero (ratio key.1) (hratio key hk) (hbound key hk)
        ulo uhi hμ (havoid key hk u ulo uhi) (hbases key hk hx)
    · by_contra hn
      have hu : (key, u) ∈ keys := Finset.mem_product.mpr ⟨hk, Finset.mem_Icc.mpr ⟨ulo, uhi⟩⟩
      exact hdeleted (Finset.mem_biUnion.mpr ⟨(key, u), hu, Finset.mem_filter.mpr ⟨hx, hn⟩⟩)

end Erdos269Proof

end

/- Inlined local module SourceStageAdaptiveSlotNumbering. -/
section



/-! Packets and guarded adaptive links retain their exact clocks under an injective slot numbering. -/

namespace Erdos269Proof

open scoped BigOperators

private theorem sourceStage_powerset_map {ι κ : Type*} (e : ι ↪ κ) (U : Finset ι) :
    (U.map e).powerset = U.powerset.map ⟨Finset.map e, Finset.map_injective e⟩ := by
  classical
  ext S
  constructor
  · intro hs
    obtain ⟨T, hT, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hs)
    exact Finset.mem_map.mpr ⟨T, Finset.mem_powerset.mpr hT, rfl⟩
  · intro hs
    obtain ⟨T, hT, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))

theorem sourceStage_packet_map {ι κ : Type*} (e : ι ↪ κ) (U : Finset ι) (f : Finset κ → ℤ) :
    sourceStagePacketSum (U.map e) f = sourceStagePacketSum U (fun S => f (S.map e)) := by
  classical
  unfold sourceStagePacketSum
  rw [sourceStage_powerset_map, Finset.sum_map]
  simp

noncomputable def sourceStageExtendClock {ι κ R : Type*} (e : ι ↪ κ) (clock : ι → R → ℤ)
    (j : κ) : R → ℤ := by
  classical
  exact if hj : ∃ i, e i = j then clock hj.choose else 0

theorem sourceStage_extend_clock_apply {ι κ R : Type*} (e : ι ↪ κ) (clock : ι → R → ℤ) (j : ι) :
    sourceStageExtendClock e clock (e j) = clock j := by
  classical
  have h : ∃ i, e i = e j := ⟨j, rfl⟩
  unfold sourceStageExtendClock
  rw [dite_eq_left h]
  exact congrArg clock (e.injective h.choose_spec)

theorem sourceStage_extend_clock_offset {ι κ R : Type*} (e : ι ↪ κ)
    (clock : ι → R → ℤ) (S : Finset ι) (row : R) :
    sourceStageOffset (fun j => sourceStageExtendClock e clock j row) (S.map e) =
      sourceStageOffset (fun j => clock j row) S := by
  unfold sourceStageOffset
  rw [Finset.sum_map]
  simp [sourceStage_extend_clock_apply]

namespace SourceStageAdaptiveLink

variable {R X ι κ : Type*} {old : SourceStageAdaptiveState R X}
  {M U arity : ℕ} {A H A' H' ampCap stepCap : ℤ}
  (link : SourceStageAdaptiveLink (ι := ι) old M U arity A H A' H' ampCap stepCap)

noncomputable def relabelSlots (e : ι ↪ κ) :
    SourceStageAdaptiveLink (ι := κ) old M U arity A H A' H' ampCap stepCap where
  roster := link.roster
  outer := link.outer
  guard := link.guard
  amplifier := link.amplifier
  slots := link.slots.map e
  clock := sourceStageExtendClock e link.clock
  outer_subset := link.outer_subset
  amplifier_bounds := link.amplifier_bounds
  clock_bounds := by
    intro j hj row
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
    simpa only [sourceStage_extend_clock_apply] using link.clock_bounds a ha row
  length_bound := link.length_bound
  rank_drop := link.rank_drop
  forecast_prepend := by
    intro row S hS x h m hd
    obtain ⟨T, hT, rfl⟩ := Finset.subset_map_iff.mp hS
    rw [sourceStage_extend_clock_offset]
    exact link.forecast_prepend row T hT x h m hd
  exact_count := by
    intro row x h m hd hg hold
    rw [sourceStage_packet_map]
    simp only [sourceStage_extend_clock_offset]
    exact link.exact_count row x h m hd hg hold

theorem relabelSlots_next (e : ι ↪ κ) : (link.relabelSlots e).next = link.next := rfl

theorem relabelSlots_clock (e : ι ↪ κ) (j : ι) :
    (link.relabelSlots e).clock (e j) = link.clock j :=
  sourceStage_extend_clock_apply e link.clock j

theorem relabelSlots_card (e : ι ↪ κ) : (link.relabelSlots e).slots.card = link.slots.card :=
  Finset.card_map _

noncomputable def numberSlots [Fintype ι] :
    SourceStageAdaptiveLink (ι := ℕ) old M U arity A H A' H' ampCap stepCap :=
  link.relabelSlots ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding)

end SourceStageAdaptiveLink

end Erdos269Proof

end

/- Inlined local module SourceStageAdaptiveCapacity. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The realized stages share the final forecast's fixed capacity. -/
namespace Erdos269Proof

open scoped BigOperators

namespace SourceStageAdaptiveLink

variable {R X ι : Type*} {old : SourceStageAdaptiveState R X}
  {M U arity arity' : ℕ} {A H A' H' ampCap stepCap : ℤ}

def mono_arity (link : SourceStageAdaptiveLink (ι := ι) old M U arity A H A' H' ampCap stepCap)
    (h : arity ≤ arity') : SourceStageAdaptiveLink (ι := ι) old M U arity' A H A' H' ampCap stepCap :=
  { link with length_bound := fun row =>
      (link.length_bound row).trans (Nat.mul_le_mul_left _ h) }

theorem mono_arity_next (link : SourceStageAdaptiveLink (ι := ι) old M U arity A H A' H' ampCap stepCap)
    (h : arity ≤ arity') : (link.mono_arity h).next = link.next := rfl

end SourceStageAdaptiveLink

namespace SourceStageRealizedTrace

variable {R X ι : Type*} {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  (run : SourceStageRealizedTrace R X ι steps M U arity scaleCap shiftCap ampCap stepCap)

theorem amplifier_pos (j : ℕ) : 0 < run.amplifier j := by
  by_cases hj : j < steps
  · rw [run.amplifier_on ⟨j, hj⟩]
    exact (run.link ⟨j, hj⟩).amplifier_bounds.1
  · simp [amplifier, hj]

theorem slots_card_at (cap : ℕ) (hcap : ∀ i : Fin steps, (run.link i).slots.card ≤ cap) (j : ℕ) :
    (run.slots j).card ≤ cap := by
  by_cases hj : j < steps
  · rw [run.slots_on ⟨j, hj⟩]
    exact hcap ⟨j, hj⟩
  · simp [slots, hj]

theorem sum_slot_card_le (cap : ℕ) (hcap : ∀ i : Fin steps, (run.link i).slots.card ≤ cap) :
    ∑ j ∈ Finset.range steps, (run.slots j).card ≤ steps * cap := by
  calc
    _ ≤ ∑ _j ∈ Finset.range steps, cap := Finset.sum_le_sum (fun j _ => run.slots_card_at cap hcap j)
    _ = _ := by simp

end SourceStageRealizedTrace

end Erdos269Proof

end

/- Inlined local module MainFilterInitialRatio. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Original dense ratio roots provide the rational slopes used by the multiplier sieve. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (i : Fin r) (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    {M U : ℤ}

/-- A rational slope depends on the whole fixed linear label, including its shift. -/
theorem InitialRatio.exists_slope (hRatio : G.InitialRatio i a bases labels M U) :
    ∃ f : ℤ × ℤ → ℚ, ∀ B c : ℤ, B ≠ 0 →
      ∀ x ∈ bases, ∀ {u μ : ℤ}, 0 < μ → μ < 2*M → |u| ≤ U →
        (u + μ*c, B*μ) ∈ labels →
        (G.initialTermCrossing i a (B*μ) (SourceRootOwnReal.integerOwn i W x + (u + μ*c))).Nonempty →
          (u : ℚ) = f (B,c) * (μ : ℚ) := by
  classical
  have chooseSlope (B c : ℤ) (hB : B ≠ 0) :
      ∃ f : ℚ, ∀ x ∈ bases, ∀ {u μ : ℤ}, 0 < μ → μ < 2*M → |u| ≤ U →
        (u + μ*c, B*μ) ∈ labels →
        (G.initialTermCrossing i a (B*μ) (SourceRootOwnReal.integerOwn i W x + (u + μ*c))).Nonempty →
          (u : ℚ) = f * (μ : ℚ) := by
    by_cases existsAnchor : ∃ x ∈ bases, ∃ u μ : ℤ, 0 < μ ∧ μ < 2*M ∧ |u| ≤ U ∧
        (u + μ*c, B*μ) ∈ labels ∧
        (G.initialTermCrossing i a (B*μ) (SourceRootOwnReal.integerOwn i W x + (u + μ*c))).Nonempty
    · obtain ⟨x₀,hx₀,u₀,μ₀,hm₀,hM₀,hU₀,hl₀,hw₀⟩ := existsAnchor
      refine ⟨(u₀ : ℚ) / (μ₀ : ℚ), ?_⟩
      intro x hx u μ hm hM hU hl hw
      have he := hRatio x hx x₀ hx₀ hB hm.le hm₀.le hM hM₀ hU hU₀ hl hl₀ hw hw₀
      have heQ : (μ₀ : ℚ) * (u : ℚ) = (μ : ℚ) * (u₀ : ℚ) := by exact_mod_cast he
      have hμ₀ : (μ₀ : ℚ) ≠ 0 := by exact_mod_cast hm₀.ne'
      rw [div_mul_eq_mul_div, eq_div_iff hμ₀, mul_comm (u : ℚ), mul_comm (u₀ : ℚ)]
      exact heQ
    · refine ⟨0, ?_⟩
      intro x hx u μ hm hM hU hl hw
      exact (existsAnchor ⟨x,hx,u,μ,hm,hM,hU,hl,hw⟩).elim
  let f (key : ℤ × ℤ) := if hB : key.1 ≠ 0 then
    Classical.choose (chooseSlope key.1 key.2 hB) else 0
  refine ⟨f, ?_⟩
  intro B c hB x hx u μ hm hM hU hl hw
  simpa only [f, dif_pos hB] using (Classical.choose_spec (chooseSlope B c hB)) x hx hm hM hU hl hw

theorem initialCount_eq_zero_of_avoids_slope (B c u μ : ℤ) (x : witnessIntegerLattice W) (f : ℚ)
    (hSlope : (G.initialTermCrossing i a (B*μ)
      (SourceRootOwnReal.integerOwn i W x + (u + μ*c))).Nonempty → (u : ℚ) = f * (μ : ℚ))
    (hAvoid : (u : ℚ) ≠ f * (μ : ℚ)) :
    G.initialCount i a x (u + μ*c) (B*μ) = 0 := by
  have hEmpty := Set.not_nonempty_iff_eq_empty.mp (hAvoid ∘ hSlope)
  simp only [initialCount, hEmpty, Set.ncard_empty, Int.natCast_zero]

end MainPrimeOrientedRoster
end
end Erdos269Proof



end

/- Inlined local module MainFilterInitialRatioRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The original ratio sieve uses only actual terms and long labels, independently of U. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section
namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

abbrev InitialRatioKey := Σ i : Fin r,
  InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i × SourceStageLongLabel

def InitialChoice.isRatio {domain : SourceStageDomain (witnessIntegerLattice W)}
    {i : Fin r} {a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i}
    (choice : G.InitialChoice domain i a) : Prop :=
  match choice with
  | .ratio _ => True
  | _ => False

variable {ι : Type*} (slots : ℕ → Finset ι) (clock : ℕ → ι → Fin r → ℤ) (amp : ℕ → ℤ) (steps : ℕ)
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    (choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a)

def initialRatioKeys : Finset (InitialRatioKey (r := r) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  Finset.univ.sigma fun i =>
    ((G.initialTerms i).toFinset.filter (fun a => InitialChoice.isRatio G (choices i a))) ×ˢ
      sourceStageActualSuffixLabels slots (fun j a => clock j a i) amp steps 0

theorem mem_initialRatioKeys
    (key : InitialRatioKey (r := r) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    key ∈ G.initialRatioKeys slots clock amp steps bases labels choices ↔
      key.2.1 ∈ G.initialTerms key.1 ∧ InitialChoice.isRatio G (choices key.1 key.2.1) ∧
      key.2.2 ∈ sourceStageActualSuffixLabels slots (fun j a => clock j a key.1) amp steps 0 := by
  simp [initialRatioKeys, and_assoc]

theorem initialRatioKeys_card (maxSlots : ℕ) (hslots : ∀ j, (slots j).card ≤ maxSlots) :
    (G.initialRatioKeys slots clock amp steps bases labels choices).card ≤
      r * (mainPrimeRosterBound r bands * 2 ^ (r * mainPrimeRosterBound r bands)) * 2 ^ (steps * maxSlots) := by
  classical
  unfold initialRatioKeys
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _i : Fin r, (mainPrimeRosterBound r bands * 2 ^ (r * mainPrimeRosterBound r bands)) *
        2 ^ (steps * maxSlots) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.card_product]
      apply Nat.mul_le_mul
      · have ht := G.term_bounds i
        have hb := forcingRosterActualTerms_length_le (fun e : Fin r → ℤ => e i)
          (G.terms i) G.clocks.length (fun x hx => (ht.2.2 x hx).1)
        refine ((Finset.card_filter_le _ _).trans (List.toFinset_card_le _)).trans ?_
        exact hb.trans (Nat.mul_le_mul ht.1 (Nat.pow_le_pow_right (by decide) G.clock_count))
      · exact (sourceStage_actual_suffix_label_card slots (fun j a => clock j a i) amp steps 0).trans
          (Nat.pow_le_pow_right (by decide) (sourceStage_actual_suffix_slots_le slots maxSlots hslots steps 0))
    _ = _ := by simp [mul_assoc]


variable (t : W →L[ℝ] ℝ) (direction : W) (ht : t direction = 1)
    [IsZLattice ℝ (witnessIntegerLattice W)]
    (allowed : Set (SourceStageProspectiveTube (witnessIntegerLattice W) t direction ht))
    (loss : ℝ) (M U : ℕ) (cap : Finset ℤ)



theorem initialRatioKeys_slopes
    (hCert : ∀ i a, a ∈ G.initialTerms i →
      G.InitialChoiceCertified t direction ht allowed bases labels loss M U cap i a (choices i a))
    (hLong : ∀ i L,
      L ∈ sourceStageActualSuffixLabels slots (fun j a => clock j a i) amp steps 0 → 0 < L.amplifier) :
    let keys := G.initialRatioKeys slots clock amp steps bases labels choices
    ∃ slopes : InitialRatioKey (r := r) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) → ℚ,
      ∀ key ∈ keys, ∀ x ∈ bases, ∀ {u μ : ℤ}, 0 < μ → μ < 2*(M : ℤ) → |u| ≤ (U : ℤ) →
      (key.2.2.own u μ,key.2.2.scale μ) ∈ labels →
      (u : ℚ) ≠ slopes key * (μ : ℚ) →
      G.initialTermCrossing key.1 key.2.1 (key.2.2.scale μ)
        (SourceRootOwnReal.integerOwn key.1 W x + key.2.2.own u μ) = ∅ ∧
      (choices key.1 key.2.1).survives x (key.2.2.own u μ) (key.2.2.scale μ) := by
  classical
  intro keys
  have hOne (key : InitialRatioKey (r := r) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands))
      (hk : key ∈ keys) :
      ∃ slope : ℚ,
        ∀ x ∈ bases, ∀ {u μ : ℤ}, 0 < μ → μ < 2*(M : ℤ) → |u| ≤ (U : ℤ) →
        (key.2.2.own u μ,key.2.2.scale μ) ∈ labels →
        (u : ℚ) ≠ slope * (μ : ℚ) →
        G.initialTermCrossing key.1 key.2.1 (key.2.2.scale μ)
          (SourceRootOwnReal.integerOwn key.1 W x + key.2.2.own u μ) = ∅ ∧
        (choices key.1 key.2.1).survives x (key.2.2.own u μ) (key.2.2.scale μ) := by
    obtain ⟨ha,hclass,hL⟩ := (G.mem_initialRatioKeys slots clock amp steps bases labels choices key).mp hk
    have hValid := hCert key.1 key.2.1 ha
    cases he : choices key.1 key.2.1 with
    | sparse _ | originalTerminal _ | retained _ _ =>
      simp [InitialChoice.isRatio, he] at hclass
    | ratio early =>
      have hRatio : G.InitialRatio key.1 key.2.1 bases labels M U := by
        rw [he] at hValid
        exact hValid.2
      obtain ⟨f,hf⟩ := InitialRatio.exists_slope G key.1 key.2.1 bases labels hRatio
      refine ⟨f (key.2.2.amplifier,key.2.2.shift), ?_⟩
      intro x hx u μ hm hM hu hl hav
      have hw := hf key.2.2.amplifier key.2.2.shift (hLong key.1 _ hL).ne' x hx hm hM hu hl
      have hEmpty := Set.not_nonempty_iff_eq_empty.mp (hav ∘ hw)
      refine ⟨hEmpty,?_⟩
      simp only [InitialChoice.survives, initialTermResidual, ite_eq_right early,
        SourceStageLongLabel.own, SourceStageLongLabel.scale, hEmpty, Set.ncard_empty, Int.natCast_zero, mul_zero]
  let slopes (key : InitialRatioKey (r := r) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :=
    if hk : key ∈ keys then Classical.choose (hOne key hk) else 0
  refine ⟨slopes, ?_⟩
  intro key hk x hx u μ hm hM hu hl hav
  exact (Classical.choose_spec (hOne key hk)) x hx hm hM hu hl
    (by simpa only [slopes, dite_eq_left hk] using hav)
end MainPrimeOrientedRoster
end
end Erdos269Proof




end

/- Inlined local module SourceStageJointRatioCapacity. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! One fixed preband cap covers the actual original and saved ratio keys of the numbered run. -/

namespace Erdos269Proof

def SourceForcingPrefixCapacity.ratioKeyCap (B : SourceForcingPrefixCapacity) (r bands steps : ℕ) : ℕ :=
  (B.saved r bands steps + sourceForcingRootCap r bands) * 2 ^ (steps * B.maxSlots)

namespace MainPrimeOrientedRoster

open scoped Classical

noncomputable section

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)


theorem actual_joint_ratio_key_capacity {ι : Type*} {steps M U arity : ℕ}
    {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    (run : SourceStageRealizedTrace (Fin r) (witnessIntegerLattice W) ι steps M U arity
      scaleCap shiftCap ampCap stepCap)
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
    (births : SourceStageDeferredBirthRegistry W time direction hdir M U (fun i => (run.level i).roster) steps)
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    (choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a)
    (capacity : SourceForcingPrefixCapacity) (hArity : 1 ≤ arity) (hArityCap : arity ≤ capacity.maxArity)
    (hSlots : ∀ i : Fin steps, (run.link i).slots.card ≤ capacity.maxSlots)
    (hInitial : ∀ row, ((run.level 0).roster row).length ≤
      (G.initialSourceRoster (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) choices row).length) :
    let saved := births.keys births.ratioEntries run.slots (fun row i j => run.clock i j row) run.amplifier
    let original := G.initialRatioKeys run.slots run.clock run.amplifier steps bases labels choices
    saved.card + original.card ≤ capacity.ratioKeyCap r bands steps ∧
      (saved.card + original.card) * (U + 1) < sourceStagePreMuBand (capacity.ratioKeyCap r bands steps) U := by
  intro saved original
  have hRoot : (∑ i, ((run.level 0).roster i).length) ≤ sourceForcingRootCap r bands := by
    refine (Finset.sum_le_sum (fun row (_ : row ∈ Finset.univ) => hInitial row)).trans ?_
    simpa only [InitialRootProfileIndex, Fintype.card_sigma, Fintype.card_fin] using
      G.initialRootProfileIndex_card (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) choices
  have hPow : arity ^ steps ≤ capacity.maxArity ^ steps := Nat.pow_le_pow_left hArityCap steps
  have hBirths := births.entries_card_of_roster arity hArity (fun _ hi row => run.roster_length_le hi row)
  have hSaved : births.entries.card ≤ capacity.saved r bands steps := by
    change births.entries.card ≤ (steps + 1) * (sourceForcingRootCap r bands * capacity.maxArity ^ steps)
    exact hBirths.trans (Nat.mul_le_mul_left (steps + 1) (Nat.mul_le_mul hRoot hPow))
  have hslots := run.slots_card_at capacity.maxSlots hSlots
  have hOldKeys : saved.card ≤ capacity.saved r bands steps * 2 ^ (steps * capacity.maxSlots) :=
    (sourceStage_realized_keys_card births.ratioEntries births.depth steps capacity.maxSlots run.slots
      (fun j => fun i k => run.clock i k j.1.1) run.amplifier hslots).trans
      (Nat.mul_le_mul_right _ ((births.entries_card _).trans hSaved))
  have hNewKeys : original.card ≤ sourceForcingRootCap r bands * 2 ^ (steps * capacity.maxSlots) := by
    have hb := G.initialRatioKeys_card run.slots run.clock run.amplifier steps bases labels choices capacity.maxSlots hslots
    simpa only [sourceForcingRootCap, sourceForcingMainClockCap, sourceForcingMainRowCap,
      mainPrimeRosterBound, Nat.mul_assoc] using hb
  have hsum : saved.card + original.card ≤ capacity.ratioKeyCap r bands steps := by
    unfold SourceForcingPrefixCapacity.ratioKeyCap
    rw [Nat.add_mul]
    exact Nat.add_le_add hOldKeys hNewKeys
  exact ⟨hsum, (Nat.mul_le_mul_right _ hsum).trans_lt
    ((Nat.le_add_right _ U).trans_lt (sourceStage_preMu_band_reserve _ U))⟩

end
end MainPrimeOrientedRoster
end Erdos269Proof

end

/- Inlined local module SpectralPrimeRecurringNormalized. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Attach the actual initial source state to the same recurring spectral main frames. -/
namespace Erdos269Proof

open Filter



theorem SpectralPrimeFixedForcing.frequently_normalized_main_frames
    {r : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p) (denominator : ℤ)
    {F₀ : ℝ} (hF₀ : 0 ≤ F₀) (inputDegree outputDegree : ℕ)
    (hHeight : ∀ᶠ Y : ℝ in atTop, sourceRootInitialFinalHeight r S.κ S.cLog (Y ^ (4 : ℝ)) ≤ Y ^ F₀) :
    let low : List ℝ → ℝ := fun _ => 0
    let high := sourceStageRootHistoryHigh r inputDegree outputDegree F₀
    ∃ (h H : ℝ) (j : Fin (r * r + 1)),
      let τ := spectralGridCenter r j
      let ℓ := spectralGridHalfWidth r
      0 < h ∧ h < H ∧ 1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
      ∃ forecast : PrimeForcingForecast r S.degree S.C S.L (S.aCap denominator) H τ ℓ
          (fun a Cp pLimit => PrimeLogSeparation (fun i => (S.labels i : ℕ)) S.cLog (S.κ : ℝ) ∧
            PrimeForcingSourceOrbitalReady r low high (S.κ : ℝ) a Cp pLimit),
        forecast.budget.p ≤ forecast.budget.a / 8 ∧
        h ≤ forecast.budget.lowerHeightCap ∧ h ≤ forecast.budget.μ ∧ h < τ * forecast.budget.p ∧
        ∃ d : ℕ, 2 ≤ d ∧ d + 1 ≤ r ∧
          ∃ R : PrimeForcingRankNumerics r d (S.κ : ℝ) forecast.budget.a low high,
            R.profileCost ≤ forecast.profileCost ∧ forecast.densityLimit ≤ R.densityLimit ∧
            R.ε < sourceForcingOrbitalCap r (S.κ : ℝ) forecast.budget.a ∧
          let a := forecast.budget.a
          let η := a / (100 * ((S.κ : ℝ) + 1))
          let c₀ := η / (100 * (r : ℝ))
          let a₀ := a - η / (4 * (d : ℝ))
          let ν := (d : ℝ) * a - η
          let b := ((d : ℝ) + 1) * a
          let ratioCap := R.terminalCapacity.ratioKeyCap r R.bands (r + 1)
          let speed := ‖WithLp.toLp 2 (spectralReciprocals (fun i => (S.labels i : ℕ)))‖ + (r : ℝ) * S.cSpeed
          let COrd := MainPrimeOrientedRoster.initialOrdinaryCoefficient r R.bands S.A S.Q S.Q S.Q⁻¹
            (speed + 2)
          ∃ᶠ n : ℕ in atTop,
            let Y := spectralDyadic n ^ τ
            ∃ frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
              (spectralDyadic n) h H τ ℓ forecast.budget.μ (h * S.degree + forecast.budget.μ) S.cSpeed,
              frame.phaseRank = d ∧ frame.ForcingMesh a S.C forecast.budget.β ∧
              ∃ start : SpectralPrimeSourceStartup S R forecast.budget.p forecast.budget.β ratioCap Y frame,
                ∃ G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
                  S.A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands,
                Nonempty (start.NormalizedInitial G (forcingInitialOrdinaryCap COrd Y) ⌈COrd * Y⌉ F₀) := by
  intro low high
  obtain ⟨h, H, j, hh, hhH, hgrid₀, hgrid₁, forecast, hpa, hcap, hμ, hhp,
    d, hd, hdr, R, hProfile, hDensity, hOrbital, hrec⟩ :=
    S.frequently_main_frames_of_source_history denominator F₀ inputDegree outputDegree
  let τ := spectralGridCenter r j
  let ℓ := spectralGridHalfWidth r
  have hτ : 0 < τ := by
    change 1 / 4 ≤ τ - ℓ at hgrid₀
    have hℓ := spectralGridHalfWidth_pos r
    linarith only [hgrid₀, hℓ]
  have hp := forecast.budget.p_cap.trans hDensity
  let ratioCap := R.terminalCapacity.ratioKeyCap r R.bands (r + 1)
  have hstartup := forecast.budget.frequently_dyadic_source_startup (S := S) (R := R) hτ hh.le hcap
    hp ratioCap hrec
  have hnorm := forecast.budget.eventually_dyadic_normalized_initial S R (by omega) hp hτ hh.le hcap
    hF₀ hHeight ratioCap
  refine ⟨h, H, j, hh, hhH, hgrid₀, hgrid₁, forecast, hpa, hcap, hμ, hhp,
    d, hd, hdr, R, hProfile, hDensity, hOrbital, ?_⟩
  refine (hstartup.and_eventually hnorm).mono ?_
  rintro n ⟨⟨frame, ⟨hrank, hmesh, ⟨G⟩⟩, ⟨start⟩⟩, hnorm⟩
  exact ⟨frame, hrank, hmesh, start, G, hnorm frame hrank start G⟩

end Erdos269Proof

end

/- Inlined local module SourceStageForwardPhysicalBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Bounds for the current translated clip, stopped endpoint scales, and projected lift. -/
namespace Erdos269Proof

open Filter
open scoped BigOperators

theorem PolynomialUpperBound.eventually_uniform_interval {f : ℝ → ℝ}
    (hf : PolynomialUpperBound f) :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
      ∀ H : ℝ, 0 ≤ H → ∀ B : ℝ, 0 ≤ B → B ≤ Y ^ H → f B ≤ Y ^ ((d : ℝ) * H + ε) := by
  obtain ⟨C,hC,d,hf⟩ := hf
  have hCevent (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℝ in atTop, C * 2 ^ d ≤ Y ^ ε :=
    (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop _)
  refine ⟨d,fun ε hε => ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hCevent ε hε] with Y hY hYcap
  intro H hH B hB hBY
  have hYp := zero_lt_one.trans hY
  have hOne := Real.one_le_rpow hY.le hH
  have hsum : B + 1 ≤ 2 * Y ^ H := by linarith only [hBY,hOne]
  calc
    _ ≤ C * (B + 1) ^ d := (hf _ hB).2
    _ ≤ C * (2 * Y ^ H) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum _) hC.le
    _ = (C * 2 ^ d) * (Y ^ H) ^ d := by rw [mul_pow]; ring
    _ ≤ Y ^ ε * (Y ^ H) ^ d :=
      mul_le_mul_of_nonneg_right hYcap (pow_nonneg (Real.rpow_nonneg hYp.le _) _)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hYp.le, ← Real.rpow_add hYp]
      congr 1
      ring

def sourceStageReindexBound (r : ℕ) (X : ℝ) : ℝ := 1 + 2 * (r : ℝ) * r.factorial * X ^ (r + 2)

def sourceStagePhysicalInputHeight (r : ℕ) (X : ℝ) : ℝ :=
  let J := sourceStageReindexBound r X
  1 + X + (X ^ 2 + 1 + X * J) +
    (X ^ 2 + X * (X ^ 2 + (r : ℝ) * X * J)) +
    ((r : ℝ) ^ 2 * r.factorial * X ^ (r + 2) + 1)

theorem sourceStagePhysicalInputHeight_polynomial (r : ℕ) :
    PolynomialUpperBound (sourceStagePhysicalInputHeight r) := by
  let x := polynomialUpperBound_id
  have p1 := polynomialUpperBound_const (1 : ℝ) zero_le_one
  have p2 := polynomialUpperBound_const (2 : ℝ) (by norm_num)
  have pr := polynomialUpperBound_const (r : ℝ) (Nat.cast_nonneg _)
  have pf := polynomialUpperBound_const (r.factorial : ℝ) (Nat.cast_nonneg _)
  have pj : PolynomialUpperBound (sourceStageReindexBound r) :=
    p1.add (((p2.mul pr).mul pf).mul (x.pow _))
  have pb := ((x.pow 2).add p1).add (x.mul pj)
  have pe := (x.pow 2).add (x.mul ((x.pow 2).add ((pr.mul x).mul pj)))
  have pl := (((pr.pow 2).mul pf).mul (x.pow (r + 2))).add p1
  exact ((((p1.add x).add pb).add pe).add pl)

theorem sourceStage_live_ceiling_bounds (r : ℕ) {Y F X : ℝ} (hY : 1 ≤ Y) (_hF : 0 ≤ F) (hX : 1 ≤ X)
    (f : SourceStageStepBounds) (hB : Y ^ F ≤ X) (hW : Y ^ (2 * F + 3) ≤ X ^ 2)
    (hA : (f.amp : ℝ) ≤ X) (hS : (f.slots : ℝ) ≤ X) (hC : (f.step : ℝ) ≤ X) :
    let box : ℤ := ⌈(f.amp : ℝ) * Y ^ F⌉
    let d : ℤ := ⌈(r : ℝ) * ((r.factorial : ℝ) * (Y ^ F) ^ r) *
      (Y ^ F * (f.step : ℝ) + Y ^ (2 * F + 3))⌉
    0 ≤ d ∧ (d : ℝ) ≤ sourceStageReindexBound r X ∧
      0 ≤ box + (f.slots : ℤ) * d ∧
      ((box + (f.slots : ℤ) * d : ℤ) : ℝ) ≤ sourceStagePhysicalInputHeight r X ∧
      max (Y ^ F) ((f.amp : ℝ) * Y ^ F +
        (f.slots : ℝ) * (Y ^ F * (f.step : ℝ) + (r : ℝ) * Y ^ F * (d : ℝ))) ≤
        sourceStagePhysicalInputHeight r X := by
  let box : ℤ := ⌈(f.amp : ℝ) * Y ^ F⌉
  let d : ℤ := ⌈(r : ℝ) * ((r.factorial : ℝ) * (Y ^ F) ^ r) *
      (Y ^ F * (f.step : ℝ) + Y ^ (2 * F + 3))⌉
  let J := sourceStageReindexBound r X
  let T := sourceStagePhysicalInputHeight r X
  have hX0 := zero_le_one.trans hX
  have hp := zero_lt_one.trans_le hY
  have hYr := Real.rpow_nonneg hp.le F
  have hA0 : (0 : ℝ) ≤ f.amp := by exact_mod_cast f.amp_pos.le
  have hC0 : (0 : ℝ) ≤ f.step := by exact_mod_cast f.step_nonneg
  have hbox0 : 0 ≤ box := Int.ceil_nonneg (mul_nonneg hA0 hYr)
  have hd0 : 0 ≤ d := Int.ceil_nonneg (by positivity)
  have hbox : (box : ℝ) ≤ X ^ 2 + 1 := by
    have hprod : (f.amp : ℝ) * Y ^ F ≤ X^2 := by
      rw [pow_two]
      exact mul_le_mul hA hB hYr hX0
    exact (Int.ceil_lt_add_one _).le.trans (by linarith only [hprod])
  have hproduct : Y ^ F * (f.step : ℝ) ≤ X ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hB hC hC0 hX0
  have hUpper : (r : ℝ) * ((r.factorial : ℝ) * (Y ^ F) ^ r) *
      (Y ^ F * (f.step : ℝ) + Y ^ (2 * F + 3)) ≤
      (r : ℝ) * ((r.factorial : ℝ) * X ^ r) * (X ^ 2 + X ^ 2) := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hYr hB r)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (add_le_add hproduct hW) (by positivity) (by positivity)
  have hd : (d : ℝ) ≤ J := by
    calc
      _ ≤ _ + 1 := (Int.ceil_lt_add_one _).le
      _ ≤ (r : ℝ) * ((r.factorial : ℝ) * X ^ r) * (X ^ 2 + X ^ 2) + 1 := by
        linarith only [hUpper]
      _ = _ := by unfold J sourceStageReindexBound; rw [pow_add]; ring
  have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd0
  have hJ : 0 ≤ J := hdR.trans hd
  have hLeaf : ((box + (f.slots : ℤ) * d : ℤ) : ℝ) ≤ X ^ 2 + 1 + X * J := by
    push_cast
    exact add_le_add hbox (mul_le_mul hS hd hdR hX0)
  have hEnd : (f.amp : ℝ) * Y ^ F +
      (f.slots : ℝ) * (Y ^ F * (f.step : ℝ) + (r : ℝ) * Y ^ F * (d : ℝ)) ≤
      X ^ 2 + X * (X ^ 2 + (r : ℝ) * X * J) := by
    apply add_le_add
    · rw [pow_two]
      exact mul_le_mul hA hB hYr hX0
    · apply mul_le_mul hS (add_le_add hproduct ?_) (by positivity) hX0
      exact mul_le_mul (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)) hd hdR (by positivity)
  have hT (a : ℝ) (ha : a = X ∨ a = X ^ 2 + 1 + X * J ∨
      a = X ^ 2 + X * (X ^ 2 + (r : ℝ) * X * J)) : a ≤ T := by
    have hmid : 0 ≤ X ^ 2 + 1 + X * J := by positivity
    have hend : 0 ≤ X ^ 2 + X * (X ^ 2 + (r : ℝ) * X * J) := by positivity
    have hbase : 0 ≤ (r : ℝ) ^ 2 * r.factorial * X ^ (r + 2) + 1 := by positivity
    rcases ha with ha | ha | ha <;> rw [ha] <;> change _ ≤ 1 + X + (X ^ 2 + 1 + X * J) +
        (X ^ 2 + X * (X ^ 2 + (r : ℝ) * X * J)) + ((r : ℝ) ^ 2 * r.factorial * X ^ (r + 2) + 1) <;>
      linarith only [hX0,hmid,hend,hbase]
  refine ⟨hd0,hd,add_nonneg hbox0 (mul_nonneg (Int.natCast_nonneg _) hd0),
    hLeaf.trans (hT _ (Or.inr (Or.inl rfl))), max_le (hB.trans (hT _ (Or.inl rfl)))
      (hEnd.trans (hT _ (Or.inr (Or.inr rfl))))⟩



theorem sourceStagePhysicalInputHeight_base (r k : ℕ) (hk : k ≤ r) {X Qcap Inv H : ℝ}
    (hX : 1 ≤ X) (hQ : 0 ≤ Qcap) (hI : 0 ≤ Inv) (hH : 0 ≤ H)
    (hQcap : Qcap ≤ X) (hInvcap : Inv ≤ (r.factorial : ℝ) * X ^ r) (hHcap : H ≤ X) :
    (k : ℝ) * Qcap * ((k : ℝ) * Inv * H) + 1 ≤ sourceStagePhysicalInputHeight r X := by
  let J := sourceStageReindexBound r X
  have hr : (k : ℝ) ≤ r := by exact_mod_cast hk
  have hX0 := zero_le_one.trans hX
  have hJ : 0 ≤ J := by unfold J sourceStageReindexBound; positivity
  have h1 : 0 ≤ X ^ 2 + 1 + X * J := by positivity
  have h2 : 0 ≤ X ^ 2 + X * (X ^ 2 + (r : ℝ) * X * J) := by positivity
  calc
    _ ≤ (r : ℝ) * X * ((r : ℝ) * ((r.factorial : ℝ) * X ^ r) * X) + 1 := by gcongr
    _ = (r : ℝ)^2 * r.factorial * X^(r+2) + 1 := by rw [pow_add]; ring
    _ ≤ _ := by
      change _ ≤ 1 + X + (X ^ 2 + 1 + X * J) +
        (X ^ 2 + X * (X ^ 2 + (r : ℝ) * X * J)) + ((r : ℝ)^2 * r.factorial * X^(r+2) + 1)
      linarith only [h1,h2,hX0]

theorem exists_sourceStagePhysicalInputHeight_power (r : ℕ) :
    ∃ d : ℕ, ∀ᶠ Y : ℝ in atTop,
      ∀ (A Qcap : ℝ), 0 ≤ A → 0 ≤ Qcap → Qcap ≤ Y ^ A →
      sourceStagePhysicalInputHeight r (Y ^ A) ≤ Y ^ ((d : ℝ) * A + 1) ∧
      (∀ k ≤ r, ∀ q ≤ r, integerMatrixRepresentativeBound k q Qcap 1 ≤ Y ^ ((d : ℝ) * A + 1)) ∧
      ∀ k ≤ r, ∀ q ≤ r, (integerKernelBasisBound k q Qcap : ℝ) ≤ Y ^ ((d : ℝ) * A + 1) := by
  let I := Fin (r + 1) × Fin (r + 1)
  let S : I → ℝ → ℝ := fun i b => integerMatrixRepresentativeBound i.1.val i.2.val b 1
  let K : I → ℝ → ℝ := fun i b => (integerKernelBasisBound i.1.val i.2.val b : ℝ)
  let SS := fun b : ℝ => (Finset.univ : Finset I).sup' Finset.univ_nonempty (fun i => S i b)
  let KK := fun b : ℝ => (Finset.univ : Finset I).sup' Finset.univ_nonempty (fun i => K i b)
  have hPolP := sourceStagePhysicalInputHeight_polynomial r
  have hPolS : PolynomialUpperBound SS :=
    polynomialUpperBound_finite_sup S (fun _ => integerMatrixRepresentativeBound_polynomial _ _)
  have hPolK : PolynomialUpperBound KK :=
    polynomialUpperBound_finite_sup K (fun _ => integerKernelBasisBound_polynomial _ _)
  obtain ⟨dP,hP⟩ := hPolP.eventually_uniform_interval
  obtain ⟨dS,hS⟩ := hPolS.eventually_uniform_interval
  obtain ⟨dK,hK⟩ := hPolK.eventually_uniform_interval
  let d := dP + dS + dK
  refine ⟨d,?_⟩
  filter_upwards [hP 1 zero_lt_one,hS 1 zero_lt_one,hK 1 zero_lt_one,
    eventually_ge_atTop (1 : ℝ)] with Y hP hS hK hY
  intro A Qcap hA hQ hQcap
  have hC (n : ℕ) (hn : n ≤ d) : Y ^ ((n : ℝ) * A + 1) ≤ Y ^ ((d : ℝ) * A + 1) := by
    apply Real.rpow_le_rpow_of_exponent_le hY
    have hh := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n : ℝ) ≤ (d : ℝ)) hA
    linarith only [hh]
  refine ⟨(hP A hA _ (by positivity) le_rfl).trans (hC dP (by dsimp [d]; omega)), ?_, ?_⟩
  · intro k hk q hq
    let i : I := (⟨k,Nat.lt_succ_of_le hk⟩,⟨q,Nat.lt_succ_of_le hq⟩)
    have hi : S i Qcap ≤ SS Qcap := Finset.le_sup' (fun u => S u Qcap) (Finset.mem_univ i)
    exact hi.trans ((hS A hA Qcap hQ hQcap).trans (hC dS (by dsimp [d]; omega)))
  · intro k hk q hq
    let i : I := (⟨k,Nat.lt_succ_of_le hk⟩,⟨q,Nat.lt_succ_of_le hq⟩)
    have hi : K i Qcap ≤ KK Qcap := Finset.le_sup' (fun u => K u Qcap) (Finset.mem_univ i)
    exact hi.trans ((hK A hA Qcap hQ hQcap).trans (hC dK (by dsimp [d]; omega)))

theorem sourceStage_live_scalar_input {r : ℕ} {Y F η : ℝ} (hY : 1 ≤ Y) (hF : 0 ≤ F) (hη : 0 ≤ η)
    (f : SourceStageStepBounds) (hAmp : (f.amp : ℝ) ≤ Y ^ (2 : ℝ))
    (hSlots : (f.slots : ℝ) ≤ Y ^ η)
    (hStep : (f.step : ℝ) ≤ Y ^ ((6 * (r : ℝ) + 1) * η)) :
    let A := F + (8 * ((r : ℝ) + 1)) * η + 3
    let X := Y ^ A
    1 ≤ X ∧ Y ^ F ≤ X ∧ Y ^ (2 * F + 3) ≤ X ^ 2 ∧
      (f.amp : ℝ) ≤ X ∧ (f.slots : ℝ) ≤ X ∧ (f.step : ℝ) ≤ X := by
  let A := F + (8 * ((r : ℝ) + 1)) * η + 3
  have hR : 0 ≤ (r : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη
  have hA : 0 ≤ A := by unfold A; positivity
  have hY0 := zero_le_one.trans hY
  have hFA : F ≤ A := by dsimp [A]; nlinarith only [hη,hR]
  have hAA : (2 : ℝ) ≤ A := by dsimp [A]; nlinarith only [hF,hη,hR]
  have hSA : η ≤ A := by dsimp [A]; nlinarith only [hF,hη,hR]
  have hCA : (6 * (r : ℝ) + 1) * η ≤ A := by dsimp [A]; nlinarith only [hF,hη,hR]
  refine ⟨Real.one_le_rpow hY hA, Real.rpow_le_rpow_of_exponent_le hY hFA,
    ?_, hAmp.trans (Real.rpow_le_rpow_of_exponent_le hY hAA),
    hSlots.trans (Real.rpow_le_rpow_of_exponent_le hY hSA),
    hStep.trans (Real.rpow_le_rpow_of_exponent_le hY hCA)⟩
  change Y ^ (2 * F + 3) ≤ (Y ^ A) ^ (2 : ℕ)
  rw [← Real.rpow_mul_natCast hY0]
  exact Real.rpow_le_rpow_of_exponent_le hY (by dsimp [A]; nlinarith only [hη,hR])




end Erdos269Proof
end

/- Inlined local module SourceStageBoundedTrainingFit. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual training branch saves the quotient, base lift and two exact Cramer points. -/
namespace Erdos269Proof

open Matrix MeasureTheory

structure SourceStageAffineHeightData {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (samples : Set X) (D : ℕ)
    (quotientCap sectionCap kernelCap baseCap : ℝ) : Prop where
  quotient : ∀ i j, |(fit.quotientMap (Pi.basisFun ℤ (Fin k) i) j : ℝ)| ≤ quotientCap
  section_bound : ∀ i j, |(fit.sectionMap (Pi.basisFun ℤ (Fin fit.q) i) j : ℝ)| ≤ sectionCap
  kernel : ∀ i j, |((fit.basis i : Fin k → ℤ) j : ℝ)| ≤ kernelCap
  base : ∀ x ∈ samples, ∀ j, |(fit.base x j : ℝ)| ≤ baseCap
  base_den : ∀ x j, (fit.base x j).den ∣ D
  witnesses : ∃ a b : SourceStageFitWitness chart domain, a.h * b.m - b.h * a.m ≠ 0


theorem sourceStage_forecast_branches_with_arithmetic_height {X F : Type*}
    [AddCommGroup F] [Module ℝ F] {k l q : ℕ} (chart : SourceStageRawChart X k) (outer : Set X)
    {M U : ℕ} (hM : 0 < M) (A H : ℤ)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (hl : l < k) (D : ℕ) (hD : 0 < D)
    (embed : X → F) (P : F →ₗ[ℝ] (Fin q → ℝ)) (Pq : X → Fin q → ℚ)
    (hPq : ∀ x j, (Pq x j : ℝ) = P (embed x) j) (hden : ∀ x j, (Pq x j).den ∣ D)
    {CQ CS CK CB : ℝ}
    (hQheight : ∀ i j, |(Q (Pi.basisFun ℤ (Fin k) i) j : ℝ)| ≤ CQ)
    (hSheight : ∀ i j, |(sectionMap (Pi.basisFun ℤ (Fin q) i) j : ℝ)| ≤ CS)
    (hKheight : ∀ i j, |((basis i : Fin k → ℤ) j : ℝ)| ≤ CK)
    (hBheight : ∀ x ∈ outer, ∀ j, |(Pq x j : ℝ)| ≤ CB)
    (β C : Fin q → ℝ) {E : ℝ}
    (hresidual : ∀ (a : SourceStageFitWitness chart (sourceStageForecastDomain outer M U A H)) j,
      |(D : ℝ) * ((Q a.z j : ℝ) - (Pq a.x j : ℝ)) -
        ((D : ℝ) * β j) * (a.h : ℝ) - ((D : ℝ) * C j) * (a.m : ℝ)| ≤ E)
    (hterminal : E < 1 / 2)
    (hcramer : 6 * E * ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) * (2 * (M : ℝ) * (A : ℝ)) < 1) :
    let domain := sourceStageForecastDomain outer M U A H
    (∃ fit : SourceStageTerminalFit chart domain,
      (∃ P' : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (embed x) j) ∧
      ∀ x j, (fit.base x j).den ∣ D) ∨
    (∃ fit : SourceStageAffineFit chart domain,
      (∃ P' : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (embed x) j) ∧
      SourceStageAffineHeightData fit outer D CQ CS CK CB ∧
      ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
    (∃ ratio : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness chart outer M U A H,
      (w.short : ℚ) = ratio w.long * (w.μ : ℚ)) := by
  dsimp only
  let domain := sourceStageForecastDomain outer M U A H
  by_cases hk : l ≤ 1
  · exact Or.inl (sourceStage_terminal_fit_with_linear_base chart domain Q sectionMap hsec basis hk
      D hD embed P Pq hPq hden β C hterminal hresidual)
  right
  rcases sourceStage_forecast_ratio_or_pair chart outer (A := A) (H := H) (U := U) hM with
    ⟨w,w',hkey,hminor⟩ | hratio
  · left
    have hh (a : SourceStageFitWitness chart domain) := (sourceStage_forecast_real_label_bounds hM a.inDomain).1
    have hm (a : SourceStageFitWitness chart domain) := (sourceStage_forecast_real_label_bounds hM a.inDomain).2
    have hown' : w'.toFit.h = w'.short + (w'.μ : ℤ) * w.long.shift := by rw [hkey]; rfl
    have hscale' : w'.toFit.m = w.long.amplifier * (w'.μ : ℤ) := by rw [hkey]; rfl
    let I := SourceStageFitWitness chart domain
    obtain ⟨own,scale,hgraph,hownDen⟩ :=
      sourceStage_trained_affine_fit D hD (fun a : I => Pq a.x) (fun a => hden a.x)
        (fun a : I => Q a.z) SourceStageFitWitness.h SourceStageFitWitness.m β C hh hm hresidual hcramer
        w.toFit w'.toFit w.long.amplifier w.long.shift w.short w'.short w.μ w'.μ
        rfl hown' rfl hscale' w.longBound.1.1.ne' hminor
    let fit : SourceStageAffineFit chart domain := ⟨l,hl,q,Q,sectionMap,hsec,basis,Pq,own,scale,
      fun x h m hd z hz hg => hgraph ⟨x,h,m,z,hd,hz,hg⟩⟩
    have hdet : w.toFit.h * w'.toFit.m - w'.toFit.h * w.toFit.m ≠ 0 := by
      rw [show w.toFit.h = w.short + (w.μ : ℤ) * w.long.shift by rfl, hown',
        show w.toFit.m = w.long.amplifier * (w.μ : ℤ) by rfl, hscale', short_parameter_minor]
      exact mul_ne_zero w.longBound.1.1.ne' hminor
    let d := (w'.μ : ℤ) * w.short - (w.μ : ℤ) * w'.short
    have hU : 0 < (U : ℤ) := by linarith [w.shortLower, w.shortUpper]
    have hu : |w.short| ≤ (U : ℤ) := abs_le.mpr ⟨w.shortLower, by linarith [w.shortUpper]⟩
    have hu' : |w'.short| ≤ (U : ℤ) := abs_le.mpr ⟨w'.shortLower, by linarith [w'.shortUpper]⟩
    have hdet' : |d| < 4 * (M : ℤ) * (U : ℤ) :=
      sourceRoot_short_ratio_det_bound (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast w.μUpper) (by exact_mod_cast w'.μUpper) hU hu hu'
    have hdetCast : (d.natAbs : ℤ) ≤ ((4 * M * U : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact hdet'.le
    have hcard : d.natAbs ≤ 4 * M * U := by exact_mod_cast hdetCast
    refine ⟨fit,⟨P,hPq⟩,⟨hQheight,hSheight,hKheight,hBheight,hden,⟨w.toFit,w'.toFit,hdet⟩⟩,
      D * d.natAbs, Nat.mul_pos hD (Int.natAbs_pos.mpr hminor), Nat.mul_le_mul_left D hcard, ?_⟩
    intro j
    have hj := (dvd_abs ((fit.own j).den : ℤ) ((D : ℤ) * d)).mpr (hownDen j)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D), ← Int.natCast_natAbs] at hj
    exact_mod_cast hj
  · exact Or.inr hratio





theorem sourceStage_resolve_actual_lifted_forecast_height
    {r k l q : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (chart : SourceStageRawChart W k)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (hl : l < k) (L : W →L[ℝ] EuclideanSpace ℝ (Fin q)) (β C : Fin q → ℝ)
    {CQ CS CK CL : ℝ}
    (hQheight : ∀ i j, |(Q (Pi.basisFun ℤ (Fin k) i) j : ℝ)| ≤ CQ)
    (hSheight : ∀ i j, |(sectionMap (Pi.basisFun ℤ (Fin q) i) j : ℝ)| ≤ CS)
    (hKheight : ∀ i j, |((basis i : Fin k → ℤ) j : ℝ)| ≤ CK)
    (M U : ℕ) (A H : ℤ) (hM : 0 < M) (hA : 0 ≤ A) (hH : 0 ≤ H)
    {σ density T₀ P₀ K : ℝ} (hσ : 0 < σ) (hq : 0 < q) (hdensity : 0 < density) (hK : 0 < K)
    (hradii : ∀ v ∈ family, T₀ ≤ 2 * K * v.T ∧ P₀ ≤ 2 * K * v.P)
    (hLheight : ∀ x : witnessIntegerLattice W, (x : W) ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀ →
      ∀ j, |L (x : W) j| ≤ CL)
    (hmesh : ∀ v ∈ family, v.ε *
      (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
        Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) * density < 1)
    (hsmall : 4 * (2 * (q : ℝ) * σ) ≤ 1)
    (hgraph : (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
      ((2 : ℝ) ^ Module.finrank ℝ W * density) < 1)
    (hthin : ∀ h m, sourceStageForecastLabelAt M U A H h m →
      ∀ (x : witnessIntegerLattice W) (z : Fin k → ℤ), z ∈ chart.points x h m →
        (∀ g ∈ chart.gates, g.holds x z h m) →
        ∀ j, |(Q z j : ℝ) - (L (x : W) j + β j * (h : ℝ) + C j * (m : ℝ))| ≤ σ)
    (hterminal : sourceStageIndexCap (Module.finrank ℝ W) density * σ +
      K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ < 1 / 2)
    (hcramer : 6 * (sourceStageIndexCap (Module.finrank ℝ W) density * σ +
      K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ) *
        ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) * (2 * (M : ℝ) * (A : ℝ)) < 1) :
    let pure := chart.restrictBase (fun x : witnessIntegerLattice W => (x : W))
    let outer := {x : witnessIntegerLattice W |
      (x : W) ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀}
    let domain := sourceStageForecastDomain outer M U A H
    (∀ v ∈ family, ∀ h m, sourceStageForecastLabelAt M U A H h m →
      ((sourceStageFixedLabelOccupied W chart v.bases h m).card : ℝ) < v.nominalPopulation / density) ∨
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ W) density ∧
      ((∃ fit : SourceStageTerminalFit pure domain,
        (∃ P' : W →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (x : W) j) ∧
        ∀ x j, (fit.base x j).den ∣ D) ∨
      (∃ fit : SourceStageAffineFit pure domain,
        (∃ P' : W →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (x : W) j) ∧
        SourceStageAffineHeightData fit outer D CQ CS CK (CL + 1) ∧
        ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
      (∃ ratio : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness pure outer M U A H,
        (w.short : ℚ) = ratio w.long * (w.μ : ℚ))) := by
  dsimp only
  rcases sourceStage_select_forecast_training W time direction hdir family chart Q L β C M U A H
    hσ hq hdensity hK hradii hmesh hsmall hgraph hthin with hsparse | htrain
  · exact Or.inl hsparse
  obtain ⟨P, D, Pq, hD, hindex, hrat, hden, hslope⟩ := htrain
  refine Or.inr ⟨D, hD, hindex, ?_⟩
  let embed := fun (x : witnessIntegerLattice W) => (x : W)
  let pure := chart.restrictBase embed
  let T := sourceChamberPhysicalTube time direction hdir 0 T₀ P₀
  let outer := embed ⁻¹' T
  let I := SourceStageFitWitness pure (sourceStageForecastDomain outer M U A H)
  let coordinates := (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toLinearMap
  let Lreal := coordinates.comp L.toLinearMap
  let Preal := coordinates.comp P
  let B := K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ
  have hthin' (a : I) (j : Fin q) :
      |(Q a.z j : ℝ) - (Lreal (embed a.x) j + β j * (a.h : ℝ) + C j * (a.m : ℝ))| ≤ σ := by
    have hg := (chart.restrictBase_raw embed a.x a.z a.h a.m).mp a.gatesHold
    exact hthin a.h a.m a.inDomain.label a.x a.z a.inPoints hg j
  have hcover (a : I) : ∃ y ∈ T, embed a.x = (1 : ℝ) • y :=
    ⟨embed a.x, a.inDomain.1, (one_smul ℝ (embed a.x)).symm⟩
  have hresidual := sourceStage_trained_residual D hD Lreal Preal (fun a : I => embed a.x)
    (fun a => Pq a.x) (fun a => hrat a.x) (fun a => Q a.z) SourceStageFitWitness.h
    SourceStageFitWitness.m β C (T := T) (B := B) (by norm_num : (0 : ℝ) ≤ 1) hslope hcover hthin'
  have hE : (D : ℝ) * σ + 1 * B ≤ sourceStageIndexCap (Module.finrank ℝ W) density * σ + B := by
    simpa only [one_mul] using add_le_add (mul_le_mul_of_nonneg_right hindex hσ.le) (le_refl B)
  have hown : 0 ≤ (U : ℝ) + 2 * (M : ℝ) * (H : ℝ) := by positivity
  have hscale : 0 ≤ 2 * (M : ℝ) * (A : ℝ) := by positivity
  have hcramer' : 6 * ((D : ℝ) * σ + 1 * B) * ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) *
      (2 * (M : ℝ) * (A : ℝ)) < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num))
      hown) hscale).trans_lt hcramer
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hterm : B < 1 := by
    have hterm' := hE.trans_lt hterminal
    have hs0 : 0 ≤ (D : ℝ) * σ := by positivity
    linarith only [hterm',hs0]
  have hbaseHeight (x : witnessIntegerLattice W) (hx : x ∈ outer) (j : Fin q) :
      |(Pq x j : ℝ)| ≤ CL + 1 := by
    have hdiff : |P (embed x) j - L (embed x) j| ≤ 1 :=
      ((le_mul_of_one_le_left (abs_nonneg _) hD1).trans (hslope (embed x) hx j)).trans hterm.le
    have hL := hLheight x hx j
    have hsum : (Pq x j : ℝ) = (P (embed x) j - L (embed x) j) + L (embed x) j := by
      rw [hrat]
      change P (embed x) j = _
      ring
    rw [hsum]
    exact (abs_add_le _ _).trans (by linarith only [hdiff,hL])
  exact sourceStage_forecast_branches_with_arithmetic_height pure outer hM A H Q sectionMap hsec basis hl
    D hD embed Preal Pq hrat hden hQheight hSheight hKheight hbaseHeight β C hresidual
    (hE.trans_lt hterminal) hcramer'



end Erdos269Proof
end

/- Inlined local module SourceStageUniformHomogeneous. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The normalized-row threshold is fixed before the ambient base space. -/
namespace Erdos269Proof

open Matrix Filter

universe u

theorem eventually_sourceStage_thin_linear_uniform (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (X : Type u) [AddCommGroup X] [Module ℝ X],
      ∀ (R : SourceStageRows X k k) (allowed : ℤ → Prop) (B : SourceStageBands k)
        (width : Fin k → ℝ),
      (∀ i, 0 < width i) →
      ∀ (centerTwice : Fin k → ℤ),
      (∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m) →
      ∀ (base : Fin k → X →ₗ[ℝ] ℝ), (∀ x i, base i x = R.base i x) →
      ∀ (normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)),
      (∀ z i, normal z i = R.row i z) →
      (∀ i, R.hasWidth allowed i (B i) (width i)) →
      ¬ SourceStageShort R Y η width →
      ∀ M : ℝ, 0 ≤ M → (∀ i j, |R.row i (Pi.single j 1)| ≤ width i * M) →
      let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
      ∃ q : ℕ, 0 < q ∧ q ≤ k ∧ ∃ l < k, ∃ Q : Matrix (Fin q) (Fin k) ℤ,
        ∃ sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ),
        ∃ basis : Module.Basis (Fin l) ℤ Q.mulVecLin.ker,
        l + q = k ∧ Function.Surjective Q.mulVec ∧ Q.mulVecLin.comp sectionMap = LinearMap.id ∧
        (∀ i j, |(Q i j : ℝ)| ≤ C * (k * M)) ∧
        (∀ j i, |(sectionMap (Pi.basisFun ℤ (Fin q) j) i : ℝ)| ≤
          integerMatrixRepresentativeBound k q (C * (k * M)) 1) ∧
        (∀ j i, |(basis j : Fin k → ℤ) i| ≤ integerKernelBasisBound k q (C * (k * M))) ∧
        ∃ (L : X →ₗ[ℝ] (Fin q → ℝ)) (β θ : Fin q → ℝ),
          ∀ x h m, allowed m → ∀ z ∈ R.clip x m,
          (∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m) →
          ∀ j, |((Q *ᵥ z) j : ℝ) - (L x j + β j * (h : ℝ) + θ j * (m : ℝ))| ≤ C * k := by
  filter_upwards [eventually_uniform_row_source_chart k hη,
    eventually_gt_atTop (0 : ℝ)] with Y hY hpos
  intro X _ _ R allowed B width hw twice hreflect base hbase normal hnormal hwidth hthin M hM hrowM
  let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
  have hC : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (by norm_num) (latticeCoordinateConstantSum_pos k).le)
      (Real.rpow_nonneg hpos.le _)
  have hker : ∀ z : Fin k → ℝ, (∀ i, R.row i z = 0) → z = 0 := by
    intro z hz
    apply normal.injective
    funext i
    simpa [hnormal] using hz i
  rcases hY k R.row width hw hker M hM hrowM with hshort | hquot
  · exact False.elim (hthin hshort)
  obtain ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, hd, hsurj, hsec,
    hQ, hsection, hbasis, herror⟩ := hquot
  obtain ⟨center, own, scale, hcenter⟩ :=
    R.width_homogeneous_center allowed twice hreflect base hbase B width normal hnormal hwidth
  let QR := Q.map (Int.castRingHom ℝ)
  refine ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, hd, hsurj, hsec, hQ, hsection, hbasis,
    QR.mulVecLin.comp center, QR *ᵥ own, QR *ᵥ scale, ?_⟩
  intro x h m hm z hz hb j
  have hbox := source_quotient_box_bound R.row width hw Q hC herror
    (integerVectorCast (Fin k) z) (center x + (h : ℝ) • own + (m : ℝ) • scale)
    (R := 1) (fun i => by simpa [integerVectorCast_apply] using hcenter x h m hm z hz hb i) j
  have hcast : (QR *ᵥ integerVectorCast (Fin k) z) j = ((Q *ᵥ z) j : ℝ) := by
    simp [QR, Matrix.mulVec, dotProduct, integerVectorCast_apply]
  change |(QR *ᵥ integerVectorCast (Fin k) z) j -
    (QR *ᵥ (center x + (h : ℝ) • own + (m : ℝ) • scale)) j| ≤ C * (k * 1) at hbox
  rw [hcast, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hbox
  simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm (_ : ℝ) (h : ℝ), mul_comm (_ : ℝ) (m : ℝ), mul_one] using hbox

end Erdos269Proof

end

/- Inlined local module SourceStageThinLiftHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The actual thin quotient retains a quantitative bound on its horizontal lift. -/
namespace Erdos269Proof

open Matrix Filter
open scoped BigOperators

private theorem sourceStageRealMap_size {k q : ℕ} (L : (Fin k → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (z : Fin k → ℝ) {B H : ℝ} (hH : 0 ≤ H) (hz : ∀ i, |z i| ≤ H)
    (hL : ∀ i j, |L (Pi.single i 1) j| ≤ B) (j : Fin q) :
    |L z j| ≤ (k : ℝ) * B * H := by
  have hf : z = ∑ i, z i • Pi.single i (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have heq : L z j = ∑ i, z i * L (Pi.single i 1) j := by
    conv_lhs => rw [hf]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  calc
    _ ≤ ∑ i, |z i * L (Pi.single i 1) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, H * B := Finset.sum_le_sum (fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hz i) (hL i j) (abs_nonneg _) hH)
    _ = _ := by simp; ring

private theorem SourceStageRows.width_homogeneous_row_center_origin {X : Type*}
    [AddCommGroup X] [Module ℝ X] {k n : ℕ}
    (R : SourceStageRows X k n) (allowed : ℤ → Prop) (centerTwice : Fin k → ℤ)
    (hreflect : ∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m)
    (base : Fin n → X →ₗ[ℝ] ℝ) (hbase : ∀ x i, base i x = R.base i x)
    (i : Fin n) (B : List SourceStageEndpoint) (width : ℝ)
    (hw : R.hasWidth allowed i B width) :
    ∃ (L : X →ₗ[ℝ] ℝ) (own scale : ℝ), (L = 0 ∨ L = base i) ∧ ∀ x h m, allowed m →
      ∀ z ∈ R.clip x m, sourceStageBandHolds B (R.raw i x z h) m →
      |R.row i (fun j => (z j : ℝ)) - (L x + own * (h : ℝ) + scale * (m : ℝ))| ≤ width := by
  rcases hw with ⟨center, c, hcap⟩ | ⟨c, hband⟩
  · refine ⟨0, 0, R.row i (fun j => (centerTwice j : ℝ)) / 2, Or.inl rfl, ?_⟩
    intro x h m hm z hz _
    have hcast :
        (fun j => (((m • centerTwice - z) j : ℤ) : ℝ)) =
          (m : ℝ) • (fun j => (centerTwice j : ℝ)) - (fun j => (z j : ℝ)) := by
      funext j
      simp
    have htrue := abs_le.mp (hcap x m hm z hz)
    have hmirror := hcap x m hm (m • centerTwice - z) (hreflect x m hm z hz)
    rw [hcast, map_sub, map_smul, smul_eq_mul] at hmirror
    have hflip := abs_le.mp hmirror
    simp only [LinearMap.zero_apply, zero_mul, add_zero, zero_add]
    apply abs_le.mpr
    constructor <;> linarith [htrue.1, htrue.2, hflip.1, hflip.2]
  · refine ⟨base i, R.own i, c, Or.inr rfl, fun x h m hm z _ hz => ?_⟩
    rw [hbase]
    simpa only [SourceStageRows.raw, ← sub_sub, mul_comm c] using hband (R.raw i x z h) m hm hz

theorem SourceStageRows.width_homogeneous_center_bound {X : Type*}
    [AddCommGroup X] [Module ℝ X] {k : ℕ} (R : SourceStageRows X k k)
    (allowed : ℤ → Prop) (centerTwice : Fin k → ℤ)
    (hreflect : ∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m)
    (base : Fin k → X →ₗ[ℝ] ℝ) (hbase : ∀ x i, base i x = R.base i x)
    (B : SourceStageBands k) (width : Fin k → ℝ)
    (normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) (hnormal : ∀ z i, normal z i = R.row i z)
    (hw : ∀ i, R.hasWidth allowed i (B i) (width i))
    (samples : Set X) {H Inv : ℝ} (hH : 0 ≤ H)
    (hbaseCap : ∀ x ∈ samples, ∀ i, |R.base i x| ≤ H)
    (hInv : ∀ i j, |normal.symm (Pi.single i 1) j| ≤ Inv) :
    ∃ (center : X →ₗ[ℝ] (Fin k → ℝ)) (own scale : Fin k → ℝ),
      (∀ x ∈ samples, ∀ i, |center x i| ≤ (k : ℝ) * Inv * H) ∧
      ∀ x h m, allowed m → ∀ z ∈ R.clip x m,
        (∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m) →
        ∀ i, |R.row i ((fun j => (z j : ℝ)) -
          (center x + (h : ℝ) • own + (m : ℝ) • scale))| ≤ width i := by
  classical
  choose center own scale horigin hbound using
    fun i => R.width_homogeneous_row_center_origin allowed centerTwice hreflect base hbase i (B i) (width i) (hw i)
  refine ⟨normal.symm.toLinearMap.comp (LinearMap.pi center), normal.symm own, normal.symm scale, ?_, ?_⟩
  · intro x hx i
    have hcap (j : Fin k) : |center j x| ≤ H := by
      rcases horigin j with h | h
      · simpa only [h, LinearMap.zero_apply, abs_zero] using hH
      · simpa only [h, hbase] using hbaseCap x hx j
    exact sourceStageRealMap_size normal.symm.toLinearMap (fun j => center j x) hH hcap hInv i
  · intro x h m hm z hz hb i
    have heq :
        normal ((fun j => (z j : ℝ)) -
            (normal.symm (fun j => center j x) + (h : ℝ) • normal.symm own +
              (m : ℝ) • normal.symm scale)) i =
         R.row i (fun j => (z j : ℝ)) - (center i x + own i * (h : ℝ) + scale i * (m : ℝ)) := by
      simp only [map_sub, map_add, map_smul, LinearEquiv.apply_symm_apply, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hnormal]
      ring
    have hpi : (LinearMap.pi center) x = fun j => center j x := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hpi]
    rw [← hnormal, heq]
    exact hbound i x h m hm z hz (hb i)

universe u

theorem eventually_sourceStage_thin_linear_height (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (X : Type u) [AddCommGroup X] [Module ℝ X],
      ∀ (R : SourceStageRows X k k) (allowed : ℤ → Prop) (B : SourceStageBands k)
        (width : Fin k → ℝ),
      (∀ i, 0 < width i) →
      ∀ (centerTwice : Fin k → ℤ),
      (∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m) →
      ∀ (base : Fin k → X →ₗ[ℝ] ℝ), (∀ x i, base i x = R.base i x) →
      ∀ (normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)),
      (∀ z i, normal z i = R.row i z) →
      (∀ i, R.hasWidth allowed i (B i) (width i)) →
      ¬ SourceStageShort R Y η width →
      ∀ M : ℝ, 0 ≤ M → (∀ i j, |R.row i (Pi.single j 1)| ≤ width i * M) →
      ∀ S : Set X, ∀ H Inv : ℝ, 0 ≤ H → 0 ≤ Inv →
      (∀ x ∈ S, ∀ i, |R.base i x| ≤ H) →
      (∀ i j, |normal.symm (Pi.single i 1) j| ≤ Inv) →
      let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
      ∃ q : ℕ, 0 < q ∧ q ≤ k ∧ ∃ l < k, ∃ Q : Matrix (Fin q) (Fin k) ℤ,
        ∃ sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ),
        ∃ basis : Module.Basis (Fin l) ℤ Q.mulVecLin.ker,
        l + q = k ∧ Function.Surjective Q.mulVec ∧ Q.mulVecLin.comp sectionMap = LinearMap.id ∧
        (∀ i j, |(Q i j : ℝ)| ≤ C * (k * M)) ∧
        (∀ j i, |(sectionMap (Pi.basisFun ℤ (Fin q) j) i : ℝ)| ≤
          integerMatrixRepresentativeBound k q (C * (k * M)) 1) ∧
        (∀ j i, |(basis j : Fin k → ℤ) i| ≤ integerKernelBasisBound k q (C * (k * M))) ∧
        ∃ (L : X →ₗ[ℝ] (Fin q → ℝ)) (β θ : Fin q → ℝ),
          (∀ x ∈ S, ∀ i, |L x i| ≤ (k : ℝ) * (C * (k * M)) * ((k : ℝ) * Inv * H)) ∧
          ∀ x h m, allowed m → ∀ z ∈ R.clip x m,
          (∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m) →
          ∀ j, |((Q *ᵥ z) j : ℝ) - (L x j + β j * (h : ℝ) + θ j * (m : ℝ))| ≤ C * k := by
  filter_upwards [eventually_uniform_row_source_chart k hη,
    eventually_gt_atTop (0 : ℝ)] with Y hY hpos
  intro X _ _ R allowed B width hw twice hreflect base hbase normal hnormal hwidth hthin M hM hrowM
    S H Inv hH hInv0 hbaseCap hInv
  let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (by norm_num) (latticeCoordinateConstantSum_pos k).le) (Real.rpow_nonneg hpos.le _)
  have hker : ∀ z : Fin k → ℝ, (∀ i, R.row i z = 0) → z = 0 := by
    intro z hz
    apply normal.injective
    funext i
    simpa [hnormal] using hz i
  rcases hY k R.row width hw hker M hM hrowM with hshort | hquot
  · exact False.elim (hthin hshort)
  obtain ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, hd, hsurj, hsec,
    hQ, hsection, hbasis, herror⟩ := hquot
  obtain ⟨center, own, scale, hbound,hcenter⟩ :=
    R.width_homogeneous_center_bound allowed twice hreflect base hbase B width normal hnormal hwidth
      S hH hbaseCap hInv
  let QR := Q.map (Int.castRingHom ℝ)
  refine ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, hd, hsurj, hsec, hQ, hsection, hbasis,
    QR.mulVecLin.comp center, QR *ᵥ own, QR *ᵥ scale, ?_, ?_⟩
  · intro x hx i
    have hcoeff (a : Fin k) (b : Fin q) : |QR.mulVecLin (Pi.single a 1) b| ≤ C * (k * M) := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      exact hQ b a
    exact sourceStageRealMap_size QR.mulVecLin (center x) (by positivity) (hbound x hx) hcoeff i
  · intro x h m hm z hz hb j
    have hbox := source_quotient_box_bound R.row width hw Q hC herror
      (integerVectorCast (Fin k) z) (center x + (h : ℝ) • own + (m : ℝ) • scale)
      (R := 1) (fun i => by simpa [integerVectorCast_apply] using hcenter x h m hm z hz hb i) j
    have hcast : (QR *ᵥ integerVectorCast (Fin k) z) j = ((Q *ᵥ z) j : ℝ) := by
      simp [QR, Matrix.mulVec, dotProduct, integerVectorCast_apply]
    change |(QR *ᵥ integerVectorCast (Fin k) z) j - 
      (QR *ᵥ (center x + (h : ℝ) • own + (m : ℝ) • scale)) j| ≤ C * (k * 1) at hbox
    rw [hcast, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hbox
    simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm (_ : ℝ) (h : ℝ), mul_comm (_ : ℝ) (m : ℝ), mul_one] using hbox




end Erdos269Proof
end
