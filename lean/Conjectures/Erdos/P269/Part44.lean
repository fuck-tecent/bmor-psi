import Conjectures.Erdos.P269.Part43
noncomputable section
/- Inlined local module SourceStageUniformStopped. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Stop and prepare on the actual spectral tube after fixing the row-source threshold. -/
namespace Erdos269Proof

open Filter


theorem eventually_sourceStage_resolve_lifted_stopped_forecast_spectral_uniform {r k : ℕ}
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1),
      ∀ (R : SourceStageRows W k k) (allowed : ℤ → Prop) (bands : SourceStageBands k)
        (width : Fin k → ℝ) (masks : SourceStageMasks W),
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
      let chart : SourceStageRawChart W k := ⟨R.endpointGates bands, masks, fun x _ m => R.clip x m⟩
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
          (∀ x j, (fit.base x j).den ∣ D) ∧
          ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
        (∃ ratio : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness pure outer M U A H,
          (w.short : ℚ) = ratio w.long * (w.μ : ℚ))) := by
  filter_upwards [eventually_sourceStage_thin_linear_uniform.{0} k hη, eventually_gt_atTop (0 : ℝ)] with Y hY hpos
  intro W _ time direction hdir R allowed bands width masks hw centerTwice hreflect base hbase normal hnormal hwidth hstop
    B hB hrow family M U A H density T₀ P₀ K hM hA hH hdensity hK hallowed hradii hmesh
  dsimp only
  intro hmargins
  let chart : SourceStageRawChart W k := ⟨R.endpointGates bands, masks, fun x _ m => R.clip x m⟩
  obtain ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, _, _, hsec, _, _, _, L, β, C, hthin⟩ :=
    hY W R allowed bands width hw centerTwice hreflect base hbase normal hnormal hwidth hstop B hB hrow
  let σ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * k
  have hk : 0 < k := hq.trans_le hqk
  have hσ : 0 < σ := mul_pos (mul_pos (mul_pos (by norm_num) (latticeCoordinateConstantSum_pos k))
    (Real.rpow_pos_of_pos hpos _)) (by exact_mod_cast hk)
  obtain ⟨hsmall, hgraph, hterminal, hcramer⟩ := hmargins q hq hqk
  let Lreal : W →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toLinearMap.comp L).toContinuousLinearMap
  apply sourceStage_resolve_actual_lifted_forecast W time direction hdir family chart Q.mulVecLin sectionMap
    hsec basis hl Lreal β C M U A H hM hA hH hσ hq hdensity hK hradii hmesh hsmall hgraph _ hterminal hcramer
  intro h m hlabel x z hz hg j
  exact hthin (x : W) h m (hallowed h m hlabel) z hz ((R.endpointGates_holds bands x z h m).mp hg) j


theorem eventually_sourceStage_prepare_stopped_leaf_spectral_uniform {r k : ℕ}
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1),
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
  filter_upwards [eventually_sourceStage_resolve_lifted_stopped_forecast_spectral_uniform (r := r) (k := k) hη]
    with Y hY
  intro W _ time direction hdir R allowed bands width hwidth centerTwice hreflect base hbase normal hnormal hwide hstop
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
  have hforecast := hY W time direction hdir R allowed bands width lifted hwidth centerTwice hreflect base hbase normal hnormal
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

/- Inlined local module SourceStageStoppedFitHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual stopped forecast preserves the arithmetic height witnesses needed for the next rank. -/
namespace Erdos269Proof

open Filter


theorem eventually_sourceStage_resolve_lifted_stopped_forecast_height {r k : ℕ}
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1),
      ∀ (R : SourceStageRows W k k) (allowed : ℤ → Prop) (bands : SourceStageBands k)
        (width : Fin k → ℝ) (masks : SourceStageMasks W),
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
      ∀ Hbase Inv sectionCap kernelCap : ℝ, 0 ≤ Hbase → 0 ≤ Inv →
      (∀ x : witnessIntegerLattice W, (x : W) ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀ →
        ∀ i, |R.base i (x : W)| ≤ Hbase) →
      (∀ i j, |normal.symm (Pi.single i 1) j| ≤ Inv) →
      let Qcap := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * B)
      (∀ q ≤ k, integerMatrixRepresentativeBound k q Qcap 1 ≤ sectionCap) →
      (∀ q ≤ k, (integerKernelBasisBound k q Qcap : ℝ) ≤ kernelCap) →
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
      let chart : SourceStageRawChart W k := ⟨R.endpointGates bands, masks, fun x _ m => R.clip x m⟩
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
          SourceStageAffineHeightData fit outer D Qcap sectionCap kernelCap
            ((k : ℝ) * Qcap * ((k : ℝ) * Inv * Hbase) + 1) ∧
          ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
        (∃ ratio : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness pure outer M U A H,
          (w.short : ℚ) = ratio w.long * (w.μ : ℚ))) := by
  filter_upwards [eventually_sourceStage_thin_linear_height.{0} k hη, eventually_gt_atTop (0 : ℝ)] with Y hY hpos
  intro W _ time direction hdir R allowed bands width masks hw centerTwice hreflect base hbase normal hnormal hwidth hstop
    B hB hrow family M U A H density T₀ P₀ K hM hA hH hdensity hK hallowed hradii
    Hbase Inv sectionCap kernelCap hHbase hInv hbaseHeight hInvHeight
  dsimp only
  intro hsectionCap hkernelCap hmesh hmargins
  let chart : SourceStageRawChart W k := ⟨R.endpointGates bands, masks, fun x _ m => R.clip x m⟩
  let outer := sourceChamberPhysicalTube time direction hdir 0 T₀ P₀
  let pureOuter := {x : witnessIntegerLattice W | (x : W) ∈ outer}
  let pureImage := (fun x : witnessIntegerLattice W => (x : W)) '' pureOuter
  have hBaseOnImage (x : W) (hx : x ∈ pureImage) (i : Fin k) : |R.base i x| ≤ Hbase := by
    obtain ⟨xl,hxl,rfl⟩ := hx
    exact hbaseHeight xl hxl i
  let Qcap := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * B)
  obtain ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, _, _, hsec, hQ, hsection, hkernel, L, β, C, hL, hthin⟩ :=
    hY W R allowed bands width hw centerTwice hreflect base hbase normal hnormal hwidth hstop B hB hrow
      pureImage Hbase Inv hHbase hInv hBaseOnImage hInvHeight
  let σ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * k
  have hk : 0 < k := hq.trans_le hqk
  have hσ : 0 < σ := mul_pos (mul_pos (mul_pos (by norm_num) (latticeCoordinateConstantSum_pos k))
    (Real.rpow_pos_of_pos hpos _)) (by exact_mod_cast hk)
  obtain ⟨hsmall, hgraph, hterminal, hcramer⟩ := hmargins q hq hqk
  let Lreal : W →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toLinearMap.comp L).toContinuousLinearMap
  have hQ' (i : Fin k) (j : Fin q) : |(Q.mulVecLin (Pi.basisFun ℤ (Fin k) i) j : ℝ)| ≤ Qcap := by
    rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    exact hQ j i
  have hsec' (i j) : |(sectionMap (Pi.basisFun ℤ (Fin q) i) j : ℝ)| ≤ sectionCap :=
    (hsection i j).trans (hsectionCap q hqk)
  have hkernel' (i j) : |((basis i : Fin k → ℤ) j : ℝ)| ≤ kernelCap := by
    have h : |((basis i : Fin k → ℤ) j : ℝ)| ≤ (integerKernelBasisBound k q Qcap : ℝ) := by
      exact_mod_cast hkernel i j
    exact h.trans (hkernelCap q hqk)
  apply sourceStage_resolve_actual_lifted_forecast_height W time direction hdir family chart Q.mulVecLin sectionMap
    hsec basis hl Lreal β C hQ' hsec' hkernel' M U A H hM hA hH hσ hq hdensity hK hradii
    (fun x hx j => hL (x : W) ⟨x,hx,rfl⟩ j) hmesh hsmall hgraph _ hterminal hcramer
  intro h m hlabel x z hz hg j
  exact hthin (x : W) h m (hallowed h m hlabel) z hz ((R.endpointGates_holds bands x z h m).mp hg) j



end Erdos269Proof
end

/- Inlined local module SourceStageClippedHeightClient. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Use the saved fitted geometry to certify the actual next rational chart, including both box sides. -/
namespace Erdos269Proof

theorem SourceStageAffineFit.quotient_rank_le {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) : fit.q ≤ k := by
  have hi : Function.Injective fit.sectionMap := by
    intro x y hxy
    have he := congrArg fit.quotientMap hxy
    have hc := fun z => LinearMap.congr_fun fit.sectionRight z
    exact (hc x).symm.trans (he.trans (hc y))
  have := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using this

theorem SourceStageAffineHeightData.clippedChild_bound {X P : Type*} [Fintype P] {k : ℕ}
    {chart : SourceStageRawChart X k} {outer : Set X} {M U : ℕ} {A H : ℤ}
    (fit : SourceStageAffineFit chart (sourceStageForecastDomain outer M U A H))
    {Dfit : ℕ} {CQ CS CK CB : ℝ} (data : SourceStageAffineHeightData fit outer Dfit CQ CS CK CB)
    (saved caps : List (SourceStageArithmeticGate X P k)) (logs : P → ℝ) (B : ℤ)
    (hrows : saved.map (SourceStageArithmeticGate.gate logs) = chart.gates)
    {D : ℕ} (hD : 0 < D) (hDf : 0 < Dfit) (hM : 0 < M) {T : ℝ} (hT : 1 ≤ T)
    (hDcap : (D : ℝ) ≤ T) (hDfit : (Dfit : ℝ) ≤ T) (hB : |(B : ℝ)| ≤ T)
    (hCQ : CQ ≤ T) (hCS : CS ≤ T) (hCK : CK ≤ T) (hCB : CB ≤ T)
    (hOwn : (U : ℝ) + 2 * (M : ℝ) * (H : ℝ) ≤ T)
    (hScale : 2 * (M : ℝ) * (A : ℝ) ≤ T)
    (hsaved : ∀ g ∈ saved ++ caps, g.IsRational ∧ g.Bounded outer D T)
    (hbox : ∀ x h m, sourceStageForecastDomain outer M U A H x h m →
      chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m) :
    let cap := caps.map (SourceStageArithmeticGate.gate logs)
    let child := fit.clippedChild cap B
    let roster := (saved ++ caps).map (SourceStageArithmeticGate.pullback fit)
    let height := sourceStageChildHeight k fit.q fit.rank T
    let R := sourceStageBoxImageRadius
      (sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis) B
    roster.map (SourceStageArithmeticGate.gate logs) = child.gates ∧
      child.points = (fun _ _ m => sourceStageIntegerBox (-R) R m) ∧
      (∀ j, |(R j : ℝ)| ≤ height) ∧
      ∃ nextDen : ℕ, 0 < nextDen ∧ (nextDen : ℝ) ≤ height ∧
        ∀ g ∈ roster, g.IsRational ∧ g.Bounded outer nextDen height := by
  obtain ⟨a,b,hminor⟩ := data.witnesses
  have ha := sourceStage_forecast_real_label_bounds hM a.inDomain
  have hb := sourceStage_forecast_real_label_bounds hM b.inDomain
  exact sourceStage_clippedChild_forward_bound fit logs saved caps B hrows outer hD hDf a b hminor
    a.inDomain.1 b.inDomain.1 hT hDcap hDfit hB hsaved
    (fun i j => (data.quotient i j).trans hCQ) (fun i j => (data.section_bound i j).trans hCS)
    (fun i j => (data.kernel i j).trans hCK) (fun x hx j => (data.base x hx j).trans hCB)
    data.base_den (ha.1.trans hOwn) (hb.1.trans hOwn) (ha.2.trans hScale) (hb.2.trans hScale) hbox

theorem SourceStageRationalChartBounds.boxed {X F : Type*}
    [AddCommGroup F] [Module ℝ F] {k : ℕ} {chart : SourceStageRawChart X k}
    {embed : X → F} {data : SourceStageContinuedData chart embed} {samples : Set X} {H : ℝ}
    (arithmetic : SourceStageRationalChartBounds chart data samples H) (hH : 1 ≤ H) :
    Nonempty (SourceStageRationalChartBounds data.boxedChart data.boxedData samples H) := by
  classical
  let P := Unit
  let logs : P → ℝ := fun _ => 1
  let fromOld : List (SourceStageArithmeticGate X P k) :=
    (List.finRange chart.gates.length).map (fun i => .rational (arithmetic.coefficients i))
  let box : List (SourceStageArithmeticGate X P k) :=
    sourceStageArithmeticBoxGates data.low data.high
  have hOld : fromOld.map (SourceStageArithmeticGate.gate logs) = chart.gates := by
    simp only [fromOld, List.map_map, Function.comp_def, SourceStageArithmeticGate.gate, arithmetic.gate_eq]
    exact List.map_get_finRange _
  have hBox : box.map (SourceStageArithmeticGate.gate logs) = sourceStageBoxGates data.low data.high :=
    sourceStageArithmeticBoxGates_exact _ _ logs
  have hNew : (fromOld ++ box).map (SourceStageArithmeticGate.gate logs) = data.boxedChart.gates := by
    rw [List.map_append,hOld,hBox]
    rfl
  refine ⟨SourceStageRationalChartBounds.of_saved (fromOld ++ box) logs arithmetic.denominator_pos
    arithmetic.denominator_le hNew ?_ arithmetic.low_le arithmetic.high_le⟩
  intro a ha
  rcases List.mem_append.mp ha with hOld | hBox
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hOld
    exact ⟨trivial,arithmetic.coefficient_bounds i⟩
  · obtain ⟨_,hb⟩ := sourceStageArithmeticBoxGates_bounded data.low data.high (0 : P → Fin k → ℤ)
      samples arithmetic.denominator hH arithmetic.low_le arithmetic.high_le a hBox
    have hr : a.IsRational := by
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hBox
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      -- The cap constructors yield only rational records.
      rcases hi with rfl | rfl <;> trivial
    exact ⟨hr,hb⟩




end Erdos269Proof
end

/- Inlined local module SourceStageForwardProfile. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The fixed history profiles bound the actual scalar inputs and the next fitted child. -/
namespace Erdos269Proof

open Filter

noncomputable def sourceStagePhysicalForwardExponent (r dIn dOut : ℕ) (root : ℝ) : List ℝ → ℝ :=
  sourceStageForwardExponent dOut root dIn
    ((dIn : ℝ) * (8 * ((r : ℝ) + 1))) (3 * (dIn : ℝ) + 1)

theorem exists_sourceStagePhysicalForwardProfile (r : ℕ) :
    ∃ dIn dOut : ℕ, ∀ root : ℝ, 0 ≤ root →
      let F := sourceStagePhysicalForwardExponent r dIn dOut root
      ∀ᶠ Y : ℝ in atTop, ∀ history η, 0 ≤ η →
      ∀ f : SourceStageStepBounds,
        (f.amp : ℝ) ≤ Y ^ (2 : ℝ) → (f.slots : ℝ) ≤ Y ^ η →
        (f.step : ℝ) ≤ Y ^ ((6 * (r : ℝ) + 1) * η) →
      let A := F history + 8 * ((r : ℝ) + 1) * η + 3
      let X := Y ^ A
      let T := Y ^ ((dIn : ℝ) * A + 1)
      ∀ Qcap : ℝ, 0 ≤ Qcap → Qcap ≤ X →
      let box : ℤ := ⌈(f.amp : ℝ) * Y ^ (F history)⌉
      let reindex : ℤ := ⌈(r : ℝ) * ((r.factorial : ℝ) * (Y ^ (F history)) ^ r) *
        (Y ^ (F history) * (f.step : ℝ) + Y ^ (2 * F history + 3))⌉
      1 ≤ T ∧ X ≤ T ∧
      ((box + (f.slots : ℤ) * reindex : ℤ) : ℝ) ≤ T ∧
      max (Y ^ (F history)) ((f.amp : ℝ) * Y ^ (F history) +
        (f.slots : ℝ) * (Y ^ (F history) * (f.step : ℝ) +
          (r : ℝ) * Y ^ (F history) * (reindex : ℝ))) ≤ T ∧
      (∀ k ≤ r, ∀ q ≤ r, integerMatrixRepresentativeBound k q Qcap 1 ≤ T) ∧
      (∀ k ≤ r, ∀ q ≤ r, (integerKernelBasisBound k q Qcap : ℝ) ≤ T) ∧
      (∀ k ≤ r, (k : ℝ) * Qcap * ((k : ℝ) * ((r.factorial : ℝ) * X ^ r) * Y ^ (F history)) + 1 ≤ T) ∧
      ∀ k ≤ r, ∀ q ≤ r, ∀ l ≤ r,
        sourceStageChildHeight k q l T ≤ Y ^ (F (history ++ [η])) := by
  obtain ⟨dIn,hIn⟩ := exists_sourceStagePhysicalInputHeight_power r
  obtain ⟨dOut,hOut⟩ := exists_sourceStageForwardExponent_step r
  refine ⟨dIn,dOut,?_⟩
  intro root hroot
  let F := sourceStagePhysicalForwardExponent r dIn dOut root
  let charge := (dIn : ℝ) * (8 * ((r : ℝ) + 1))
  let reserve := 3 * (dIn : ℝ) + 1
  have hCharge : 0 ≤ charge := by unfold charge; positivity
  have hReserve : 0 < reserve := by unfold reserve; positivity
  have hF0 (history : List ℝ) : 0 ≤ F history := sourceStageForwardExponent_nonneg dOut hroot
    (Nat.cast_nonneg dIn) hCharge hReserve.le history
  filter_upwards [hIn,hOut hroot (Nat.cast_nonneg dIn) hCharge hReserve,
    eventually_ge_atTop (1 : ℝ)] with Y hIn hOut hY
  intro history η hη f hAmp hSlots hStep
  dsimp only
  intro Qcap hQ0 hQcap
  let A := F history + 8 * ((r : ℝ) + 1) * η + 3
  let X := Y ^ A
  let T := Y ^ ((dIn : ℝ) * A + 1)
  have hF := hF0 history
  have hA : 0 ≤ A := by unfold A; positivity
  have hT : 1 ≤ T := Real.one_le_rpow hY (by positivity)
  obtain ⟨hX,hB,hW,hAamp,hS,hC⟩ := sourceStage_live_scalar_input (r := r)
    hY hF hη f hAmp hSlots hStep
  obtain ⟨hPhysical,hSection,hKernel⟩ := hIn A Qcap hA hQ0 hQcap
  obtain ⟨_,_,_,hBox,hEnd⟩ := sourceStage_live_ceiling_bounds r hY hF hX f hB hW hAamp hS hC
  have hXHeight : X ≤ sourceStagePhysicalInputHeight r X := by
    have hX0 := zero_le_one.trans hX
    unfold sourceStagePhysicalInputHeight sourceStageReindexBound
    have h₁ : 0 ≤ X ^ 2 + 1 + X * (1 + 2 * (r : ℝ) * r.factorial * X ^ (r + 2)) := by positivity
    have h₂ : 0 ≤ X ^ 2 + X * (X ^ 2 + (r : ℝ) * X * (1 + 2 * (r : ℝ) * r.factorial * X ^ (r + 2))) := by
      positivity
    have h₃ : 0 ≤ (r : ℝ) ^ 2 * r.factorial * X ^ (r + 2) + 1 := by positivity
    linarith only [h₁,h₂,h₃]
  refine ⟨hT,hXHeight.trans hPhysical,hBox.trans hPhysical,hEnd.trans hPhysical,
    hSection,hKernel,?_,?_⟩
  · intro k hk
    exact (sourceStagePhysicalInputHeight_base r k hk hX hQ0 (by positivity)
      (Real.rpow_nonneg (zero_le_one.trans hY) _) hQcap le_rfl hB).trans hPhysical
  · intro k hk q hq l hl
    have htEq : (dIn : ℝ) * A + 1 =
        (dIn : ℝ) * F history + charge * max 0 η + reserve := by
      rw [max_eq_right hη]
      dsimp [A,charge,reserve]
      ring
    exact hOut history η T k hk q hq l hl (zero_le_one.trans hT) (by
      change Y ^ ((dIn : ℝ) * A + 1) ≤ Y ^ _
      exact Real.rpow_le_rpow_of_exponent_le hY (le_of_eq htEq))



theorem sourceStage_nominal_quotient_cap {X : Type*} {r k : ℕ} (_hk : k ≤ r)
    (R : SourceStageRows X k k) {Y η F : ℝ} (hY : 1 ≤ Y) (hη : 0 ≤ η)
    (rung : Fin k → ℕ) (hrow : ∀ i j, |R.row i (Pi.single j 1)| ≤ Y ^ F)
    (hconst : 2 * latticeCoordinateConstantSum k * (k : ℝ)^3 ≤ Y) :
    let w := fun i => sourceStageWidth Y η (-2 * η) (rung i)
    let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
    let M := ∑ i : Fin k, ∑ j : Fin k, |R.row i (Pi.single j 1)| / w i
    0 ≤ C * ((k : ℝ) * M) ∧ C * ((k : ℝ) * M) ≤
      Y ^ (F + 8 * ((r : ℝ) + 1) * η + 3) := by
  let w := fun i => sourceStageWidth Y η (-2 * η) (rung i)
  let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
  let M := ∑ i : Fin k, ∑ j : Fin k, |R.row i (Pi.single j 1)| / w i
  obtain ⟨hM,_,hcap⟩ := sourceStageNominalWidth_ratio_cap R hY hη rung hrow
  have hYp := zero_lt_one.trans_le hY
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (latticeCoordinateConstantSum_pos k).le)
    (Real.rpow_nonneg hYp.le _)
  have hkr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hRp := mul_nonneg hkr hη
  refine ⟨mul_nonneg hC (mul_nonneg (Nat.cast_nonneg _) hM), ?_⟩
  calc
    _ ≤ (2 * latticeCoordinateConstantSum k * (k : ℝ)^3) * Y ^ (F + 2 * η) := hcap
    _ ≤ Y * Y ^ (F + 2 * η) := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hYp.le _)
    _ = Y ^ ((1 : ℝ) + (F + 2 * η)) := by rw [Real.rpow_add hYp (1 : ℝ) (F + 2 * η), Real.rpow_one]
    _ ≤ _ := by
      exact Real.rpow_le_rpow_of_exponent_le hY (by nlinarith only [hη,hRp])

theorem sourceStageArithmeticBoxGates_isRational {X P : Type*} {k : ℕ}
    (low high : Fin k → ℤ) :
    ∀ a ∈ sourceStageArithmeticBoxGates (X := X) (P := P) low high, a.IsRational := by
  intro a ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl <;> trivial

theorem sourceStageArithmeticCellGates_isRational {X P J : Type*} {k : ℕ}
    (cells : Finset J) (low high : J → Fin k → ℤ) :
    ∀ a ∈ sourceStageArithmeticCellGates (X := X) (P := P) cells low high, a.IsRational := by
  intro a ha
  obtain ⟨j,_,ha'⟩ := List.mem_flatMap.mp ha
  exact sourceStageArithmeticBoxGates_isRational _ _ a ha'



theorem SourceStageRationalChartBounds.polarData_gate_eq {X F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {chart : SourceStageRawChart X k} {embed : X → F}
    {data : SourceStageContinuedData chart embed} {samples : Set X} {H : ℝ}
    (arithmetic : SourceStageRationalChartBounds chart data samples H)
    (time : F →L[ℝ] ℝ) (dir : F) (hdir : time dir = 1)
    (amp : ℕ) (shift : Fin chart.gates.length → ℝ) (height : (Fin k → ℝ) →L[ℝ] ℝ)
    (i : Fin chart.gates.length) :
    (arithmetic.coefficients i).gate (fun _ => 1) =
      (data.polarData time dir hdir amp shift height).parentGate i := by
  rw [arithmetic.gate_eq]
  symm
  exact chart.frozenPolarData_parentGate time dir hdir embed data.gateLinear data.low data.high
    data.integrality data.frozen amp shift height (fun i x => (data.gateLinear_apply i x).symm) i

def SourceStageRationalChartBounds.restrict_samples {X F : Type*}
    [AddCommGroup F] [Module ℝ F] {k : ℕ} {chart : SourceStageRawChart X k}
    {embed : X → F} {data : SourceStageContinuedData chart embed} {outer inner : Set X}
    {H : ℝ} (arithmetic : SourceStageRationalChartBounds chart data outer H)
    (hsub : inner ⊆ outer) : SourceStageRationalChartBounds chart data inner H where
  denominator := arithmetic.denominator
  denominator_pos := arithmetic.denominator_pos
  denominator_le := arithmetic.denominator_le
  coefficients := arithmetic.coefficients
  gate_eq := arithmetic.gate_eq
  coefficient_bounds := fun i =>
    ⟨(arithmetic.coefficient_bounds i).1, fun x hx => (arithmetic.coefficient_bounds i).2.1 x (hsub hx),
      (arithmetic.coefficient_bounds i).2.2⟩
  low_le := arithmetic.low_le
  high_le := arithmetic.high_le



end Erdos269Proof
end

/- Inlined local module SourceStageForwardLabelBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Bound the actual fitted label spans and training index by the same incoming budget. -/
namespace Erdos269Proof

open Filter

theorem sourceStagePhysicalForwardExponent_nonneg {r dIn dOut : ℕ} {root : ℝ}
    (hroot : 0 ≤ root) (history : List ℝ) :
    0 ≤ sourceStagePhysicalForwardExponent r dIn dOut root history := by
  apply sourceStageForwardExponent_nonneg dOut hroot <;> positivity

theorem sourceStage_forecast_label_input_bound {r M U : ℕ} {A H : ℤ} {Y F s p η : ℝ}
    (hY : 2 ≤ Y) (hF : 0 ≤ F) (hs : 0 ≤ s) (hp : 0 ≤ p) (hspan : s + p ≤ η)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hLater : ((A + H : ℤ) : ℝ) ≤ Y ^ s)
    (hU : (U : ℝ) ≤ Y ^ p) (hM : 2 * (M : ℝ) ≤ Y ^ p) :
    let X := Y ^ (F + 8 * ((r : ℝ) + 1) * η + 3)
    (U : ℝ) + 2 * (M : ℝ) * (H : ℝ) ≤ X ∧ 2 * (M : ℝ) * (A : ℝ) ≤ X := by
  let X := Y ^ (F + 8 * ((r : ℝ) + 1) * η + 3)
  have hY₁ : 1 ≤ Y := by linarith only [hY]
  have hYp := zero_lt_one.trans_le hY₁
  have hA₀ : 0 ≤ (A : ℝ) := by exact_mod_cast hA
  have hH₀ : 0 ≤ (H : ℝ) := by exact_mod_cast hH
  have hLater' : (A : ℝ) + (H : ℝ) ≤ Y ^ s := by simpa only [Int.cast_add] using hLater
  have hprod (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ Y ^ s) : 2 * (M : ℝ) * z ≤ Y ^ (s + p) := by
    rw [Real.rpow_add hYp, mul_comm (Y ^ s)]
    exact mul_le_mul hM hz' hz (Real.rpow_nonneg hYp.le _)
  have hUp := hU.trans (Real.rpow_le_rpow_of_exponent_le hY₁ (le_add_of_nonneg_left hs))
  have hHs := hprod _ hH₀ ((le_add_of_nonneg_left hA₀).trans hLater')
  have hAs := hprod _ hA₀ ((le_add_of_nonneg_right hH₀).trans hLater')
  have hη : 0 ≤ η := (add_nonneg hs hp).trans hspan
  have hrη := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hη
  have hX : Y ^ (1 + (s + p)) ≤ X := by
    apply Real.rpow_le_rpow_of_exponent_le hY₁
    nlinarith only [hF,hη,hrη,hspan]
  refine ⟨?_, hAs.trans ((Real.rpow_le_rpow_of_exponent_le hY₁ (by linarith)).trans hX)⟩
  calc
    _ ≤ 2 * Y ^ (s + p) := by linarith only [hUp,hHs]
    _ ≤ Y * Y ^ (s + p) := mul_le_mul_of_nonneg_right hY (Real.rpow_nonneg hYp.le _)
    _ = _ := by rw [Real.rpow_add hYp (1 : ℝ) (s + p), Real.rpow_one]
    _ ≤ X := hX

theorem eventually_sourceStage_forecast_index_input_bound (r : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ dim ≤ r, ∀ {F p η density : ℝ},
      0 ≤ F → 0 ≤ η → p ≤ η → 0 ≤ density → density ≤ Y ^ p →
      sourceStageIndexCap dim density ≤ Y ^ (F + 8 * ((r : ℝ) + 1) * η + 3) := by
  let C := (2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (1 : ℝ)] with Y hC hY
  intro dim hdim F p η density hF hη hp hdensity hdy
  have hrη := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hη
  calc
    _ ≤ C * Y ^ p := sourceStageIndexCap_le_of_density hdim hdy hdensity
    _ ≤ Y * Y ^ p := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (zero_le_one.trans hY) _)
    _ = Y ^ (1 + p) := by rw [Real.rpow_add (zero_lt_one.trans_le hY) (1 : ℝ) p, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by nlinarith only [hF,hη,hrη,hp])

theorem eventually_sourceStage_nominal_quotient_threshold (r : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ k ≤ r, 2 * latticeCoordinateConstantSum k * (k : ℝ) ^ 3 ≤ Y := by
  let f : Fin (r + 1) → ℝ := fun k => 2 * latticeCoordinateConstantSum k * (k.val : ℝ) ^ 3
  filter_upwards [eventually_ge_atTop
    ((Finset.univ : Finset (Fin (r + 1))).sup' Finset.univ_nonempty f)] with Y hY
  intro k hk
  let i : Fin (r + 1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact (Finset.le_sup' f (Finset.mem_univ i)).trans hY

theorem sourceStageChildHeight_one_le (k q l : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ sourceStageChildHeight k q l T := by
  have hF : 0 ≤ sourceStageFitFieldBound k T := by unfold sourceStageFitFieldBound; positivity
  have hB : 0 ≤ sourceStageFitBoxBound k q l T := by unfold sourceStageFitBoxBound; positivity
  have h₁ : 0 ≤ 2 * T ^ 4 + (k : ℝ) * (sourceStageFitFieldBound k T) ^ 2 := by positivity
  have h₂ : 0 ≤ sourceStageFitFieldBound k T + (q : ℝ) * k * (sourceStageFitFieldBound k T) ^ 3 := by
    positivity
  unfold sourceStageChildHeight
  linarith only [hB,h₁,h₂]







end Erdos269Proof

end

/- Inlined local module SourceStageForwardStoppedBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The stopped packet uses the minimum width of its actual nominal grid. -/
namespace Erdos269Proof

theorem sourceStage_stopped_rowRatio_bound {X : Type*} {k : ℕ}
    (R : SourceStageRows X k k) {Y η L H : ℝ} (hY : 1 ≤ Y) (hη : 0 ≤ η)
    (hH : 0 ≤ H) (rung : Fin k → ℕ)
    (hRow : ∀ i j, |R.row i (Pi.single j 1)| ≤ H) :
    ∀ i j, |R.row i (Pi.single j 1)| ≤
      sourceStageWidth Y η (-L - 2 * η) (rung i) * (H * Y ^ (L + 2 * η)) := by
  have hYp := zero_lt_one.trans_le hY
  intro i j
  have hpow : 1 ≤ sourceStageWidth Y η (-L - 2 * η) (rung i) * Y ^ (L + 2 * η) := by
    unfold sourceStageWidth
    rw [← Real.rpow_add hYp]
    apply Real.one_le_rpow hY
    nlinarith only [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) (rung i))]
  calc
    _ ≤ H := hRow i j
    _ ≤ H * (sourceStageWidth Y η (-L - 2 * η) (rung i) * Y ^ (L + 2 * η)) :=
      le_mul_of_one_le_right hH hpow
    _ = _ := by ring

theorem sourceStage_stopped_quotient_input_bound {r k : ℕ} {Y F η : ℝ}
    (hY : 1 ≤ Y) (hη : 0 ≤ η) (hConst : 2 * latticeCoordinateConstantSum k * (k : ℝ) ≤ Y) :
    let Qcap := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) *
      ((k : ℝ) * (Y ^ F * Y ^ (2 * η)))
    0 ≤ Qcap ∧ Qcap ≤ Y ^ (F + 8 * ((r : ℝ) + 1) * η + 3) := by
  have hY₀ := zero_le_one.trans hY
  have hYp := zero_lt_one.trans_le hY
  have hC : 0 ≤ 2 * latticeCoordinateConstantSum k := by
    have := latticeCoordinateConstantSum_pos k
    positivity
  have hK : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hFac : Y ^ (-(η / 2)) ≤ 1 := by
    rw [← Real.rpow_zero Y]
    exact Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hη])
  refine ⟨by positivity,?_⟩
  have hR := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hη
  calc
    _ = (2 * latticeCoordinateConstantSum k * (k : ℝ)) *
        (Y ^ (-(η / 2)) * (Y ^ F * Y ^ (2 * η))) := by ring
    _ ≤ Y * (Y ^ F * Y ^ (2 * η)) := by
      exact mul_le_mul hConst (mul_le_of_le_one_left (by positivity) hFac) (by positivity) hY₀
    _ = Y ^ (1 + (F + 2 * η)) := by
      rw [Real.rpow_add hYp (1 : ℝ) (F + 2 * η), Real.rpow_one, Real.rpow_add hYp F (2 * η)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by nlinarith only [hη,hR])

theorem eventually_sourceStage_stopped_quotient_threshold (r : ℕ) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ k ≤ r, 2 * latticeCoordinateConstantSum k * (k : ℝ) ≤ Y := by
  filter_upwards [eventually_sourceStage_nominal_quotient_threshold r] with Y hY
  intro k hk
  have hNat (n : ℕ) : n ≤ n ^ 3 := by
    by_cases h : n = 0
    · simp [h]
    · calc
        n = n ^ 1 := by simp
        _ ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h := latticeCoordinateConstantSum_pos k
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hNat k) (by positivity)).trans (hY k hk)





end Erdos269Proof

end

/- Inlined local module SourceStageUniformPolarLeaf. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Prepare frozen polar leaves uniformly over the spectral frame and internal row types. -/
namespace Erdos269Proof

open Filter
open scoped BigOperators

universe u v w

namespace SourceFrozenPolarData


theorem eventually_prepare_frozen_polar_leaf_spectral_uniform {r k : ℕ}
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1),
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
  filter_upwards [eventually_sourceStage_prepare_stopped_leaf_spectral_uniform (r := r) (k := k) hη,
    eventually_gt_atTop (0 : ℝ)] with Y hY hpos
  intro W _ time direction hdir P R ι _ _ _ _ M U₀ A H L envelope top D hEmbed grid G allowed hnonneg hLabel Q hQ hPeriod U e d B hBox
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
    hY W time direction hdir rows allowed leaf.bands width hposWidth centerTwice hreflect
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

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStagePreparePolarPacket. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The signed packet at an actual continued chart inherits the checked stopped-leaf certificates. -/

namespace Erdos269Proof

open Filter
open scoped BigOperators

universe u v w

namespace SourceFrozenPolarData


theorem eventually_prepare_frozen_polar_packet_uniform {r k : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {P : Type u} {R : Type v} {ι : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R] [DecidableEq ι]
        {M U₀ : ℕ} {A H : ℤ} {L envelope : ℝ} {top : ℕ}
        (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
        (hEmbed : D.embed = fun x : witnessIntegerLattice W => (x : W))
        (grid : D.PreclockGrid Y η L envelope top)
        (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)
        (good : SourceStageDomain (witnessIntegerLattice W))
        (hGood : ∀ x h m, good x h m → G.domain x h m)
        (allowed : ℤ → Prop) (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
        (hLabel : ∀ h m, sourceStageForecastLabelAt M U₀ A H h m → allowed m)
        (Q : ℕ) (hQ : 0 < Q) (hPeriod : D.integrality.HasOwnPeriod Q)
        (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ)
        (hBox : ∀ S ⊆ U, ∀ j, -B ≤ D.lowScaled j - sourceStageOffset d S j ∧
          D.highScaled j - sourceStageOffset d S j ≤ B)
        (clocks : grid.ClockSlots allowed U e d Q)
        (corner : ∀ S ⊆ U, ∀ x h m, good x h m → allowed m → D.Corner U e d S x h m)
        (cones endpoints widths slots : ℕ)
        (hCones : 2 ^ Fintype.card R * 2 ^ (2 ^ U.card) ≤ cones)
        (hEndpoints : k ≤ endpoints) (hWidths : k * top ≤ widths) (hSlots : U.card ≤ slots),
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W),
        roster.length ≤ sourceStagePacketArity cones endpoints widths slots ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow k ∧
          ∃ I : D.Basis, ∃ C : SourceStageClipCell U, ∃ bands, sourceStageEndpointCount bands ≤ endpoints + widths ∧
            SourceStageBandOrigins (D.polarBands I) bands U
              (fun j => (D.polarRows I (fun _ _ => ∅)).increment (e j) (d j)) ∧ ∃ S ⊆ U, D.PreparedStopped e d B Q G I C bands S t.2) ∧
        ∀ x h m, good x h m → allowed m →
          sourceStagePacketSum U (fun S => D.parentChart.count x
            (h + m * sourceStageOffset e S) ((D.amplifier : ℤ) * m)) = recursiveSourceRosterCount roster x h m := by
  filter_upwards [eventually_prepare_frozen_polar_leaf_uniform.{u, v, w} (k := k)
    W time direction hdir hη, eventually_gt_atTop (1 : ℝ)] with Y hY hpos
  intro P R ι _ _ _ _ _ M U₀ A H L envelope top D hEmbed grid G good hGood allowed hm hLabel Q hQ hPeriod U e d B hBox
    clocks corner cones endpoints widths slots hCones hEndpoints hWidths hSlots
  classical
  let geometry (I : D.Basis) (C : SourceStageClipCell U) : grid.StopResolver good allowed U e d I C :=
    ⟨fun _ => True, fun _ _ _ _ _ => Or.inl trivial⟩
  let pieces := grid.prepareSignedCones hpos hη hm hPeriod clocks geometry
  let valid (out : RecursiveSourceChart (witnessIntegerLattice W)) : Prop :=
    ∃ I : D.Basis, ∃ C : SourceStageClipCell U, ∃ bands, sourceStageEndpointCount bands ≤ endpoints + widths ∧
            SourceStageBandOrigins (D.polarBands I) bands U
              (fun j => (D.polarRows I (fun _ _ => ∅)).increment (e j) (d j)) ∧ ∃ S ⊆ U, D.PreparedStopped e d B Q G I C bands S out
  have hBounds := grid.prepareSignedCones_bounds hpos hη hm hPeriod clocks geometry
  apply sourceStage_full_bounded_packet pieces valid (D.amplifier : ℤ) D.parentChart.count
    cones endpoints widths slots (hBounds.1.trans hCones) hSlots
  · intro t ht
    exact ⟨(hBounds.2 t ht).1.trans hEndpoints, (hBounds.2 t ht).2.trans hWidths⟩
  · intro S hS x h m hg ha
    exact grid.prepareSignedCones_count hpos hη hm hPeriod clocks geometry S x h m (corner S hS x h m hg ha)
  · intro t ht
    change t ∈ grid.prepareSignedCones hpos hη hm hPeriod clocks geometry at ht
    obtain ⟨⟨I,C⟩, _, rfl⟩ := List.mem_map.mp ht
    intro leaf _ hstop hends horigin hwidth hmasks
    obtain ⟨S, hS, hMasks⟩ := hmasks
    obtain ⟨out, hRank, hPrepared, hCount⟩ :=
      hY D hEmbed grid G allowed (fun m h => (hm m h).1) hLabel Q hQ hPeriod U e d B hBox
        I C leaf hstop hwidth S hMasks
    exact ⟨out, hRank, ⟨I, C, leaf.bands, hends, horigin, S, hS, hPrepared⟩, fun x h m hg _ => hCount x h m (hGood x h m hg)⟩

theorem eventually_prepare_frozen_polar_packet {r k : ℕ} {P R ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R] [DecidableEq ι]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {M U₀ : ℕ} {A H : ℤ} {L envelope : ℝ} {top : ℕ}
        (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
        (hEmbed : D.embed = fun x : witnessIntegerLattice W => (x : W))
        (grid : D.PreclockGrid Y η L envelope top)
        (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)
        (good : SourceStageDomain (witnessIntegerLattice W))
        (hGood : ∀ x h m, good x h m → G.domain x h m)
        (allowed : ℤ → Prop) (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
        (hLabel : ∀ h m, sourceStageForecastLabelAt M U₀ A H h m → allowed m)
        (Q : ℕ) (hQ : 0 < Q) (hPeriod : D.integrality.HasOwnPeriod Q)
        (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ)
        (hBox : ∀ S ⊆ U, ∀ j, -B ≤ D.lowScaled j - sourceStageOffset d S j ∧
          D.highScaled j - sourceStageOffset d S j ≤ B)
        (clocks : grid.ClockSlots allowed U e d Q)
        (corner : ∀ S ⊆ U, ∀ x h m, good x h m → allowed m → D.Corner U e d S x h m)
        (cones endpoints widths slots : ℕ)
        (hCones : 2 ^ Fintype.card R * 2 ^ (2 ^ U.card) ≤ cones)
        (hEndpoints : k ≤ endpoints) (hWidths : k * top ≤ widths) (hSlots : U.card ≤ slots),
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W),
        roster.length ≤ sourceStagePacketArity cones endpoints widths slots ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow k ∧
          ∃ I : D.Basis, ∃ C : SourceStageClipCell U, ∃ bands, sourceStageEndpointCount bands ≤ endpoints + widths ∧
            SourceStageBandOrigins (D.polarBands I) bands U
              (fun j => (D.polarRows I (fun _ _ => ∅)).increment (e j) (d j)) ∧ ∃ S ⊆ U, D.PreparedStopped e d B Q G I C bands S t.2) ∧
        ∀ x h m, good x h m → allowed m →
          sourceStagePacketSum U (fun S => D.parentChart.count x
            (h + m * sourceStageOffset e S) ((D.amplifier : ℤ) * m)) = recursiveSourceRosterCount roster x h m := by
  filter_upwards [eventually_prepare_frozen_polar_packet_uniform (k := k) W time direction hdir hη] with Y hY
  exact hY (P := P) (R := R) (ι := ι)

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStageUniformPolarPacket. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A common packet threshold before the spectral span and physical tube are chosen. -/

namespace Erdos269Proof

open Filter
open scoped BigOperators

universe u v w

namespace SourceFrozenPolarData


theorem eventually_prepare_frozen_polar_packet_spectral_uniform {r k : ℕ} {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        {P : Type u} {R : Type v} {ι : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R] [DecidableEq ι]
        {M U₀ : ℕ} {A H : ℤ} {L envelope : ℝ} {top : ℕ}
        (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
        (hEmbed : D.embed = fun x : witnessIntegerLattice W => (x : W))
        (grid : D.PreclockGrid Y η L envelope top)
        (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)
        (good : SourceStageDomain (witnessIntegerLattice W))
        (hGood : ∀ x h m, good x h m → G.domain x h m)
        (allowed : ℤ → Prop) (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
        (hLabel : ∀ h m, sourceStageForecastLabelAt M U₀ A H h m → allowed m)
        (Q : ℕ) (hQ : 0 < Q) (hPeriod : D.integrality.HasOwnPeriod Q)
        (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ)
        (hBox : ∀ S ⊆ U, ∀ j, -B ≤ D.lowScaled j - sourceStageOffset d S j ∧
          D.highScaled j - sourceStageOffset d S j ≤ B)
        (clocks : grid.ClockSlots allowed U e d Q)
        (corner : ∀ S ⊆ U, ∀ x h m, good x h m → allowed m → D.Corner U e d S x h m)
        (cones endpoints widths slots : ℕ)
        (hCones : 2 ^ Fintype.card R * 2 ^ (2 ^ U.card) ≤ cones)
        (hEndpoints : k ≤ endpoints) (hWidths : k * top ≤ widths) (hSlots : U.card ≤ slots),
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W),
        roster.length ≤ sourceStagePacketArity cones endpoints widths slots ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow k ∧
          ∃ I : D.Basis, ∃ C : SourceStageClipCell U, ∃ bands, sourceStageEndpointCount bands ≤ endpoints + widths ∧
            SourceStageBandOrigins (D.polarBands I) bands U
              (fun j => (D.polarRows I (fun _ _ => ∅)).increment (e j) (d j)) ∧ ∃ S ⊆ U, D.PreparedStopped e d B Q G I C bands S t.2) ∧
        ∀ x h m, good x h m → allowed m →
          sourceStagePacketSum U (fun S => D.parentChart.count x
            (h + m * sourceStageOffset e S) ((D.amplifier : ℤ) * m)) = recursiveSourceRosterCount roster x h m := by
  filter_upwards [eventually_prepare_frozen_polar_leaf_spectral_uniform.{u, v, w} (r := r) (k := k) hη, eventually_gt_atTop (1 : ℝ)] with Y hY hpos
  intro W _ time direction hdir P R ι _ _ _ _ _ M U₀ A H L envelope top D hEmbed grid G good hGood allowed hm hLabel Q hQ hPeriod U e d B hBox
    clocks corner cones endpoints widths slots hCones hEndpoints hWidths hSlots
  classical
  let geometry (I : D.Basis) (C : SourceStageClipCell U) : grid.StopResolver good allowed U e d I C :=
    ⟨fun _ => True, fun _ _ _ _ _ => Or.inl trivial⟩
  let pieces := grid.prepareSignedCones hpos hη hm hPeriod clocks geometry
  let valid (out : RecursiveSourceChart (witnessIntegerLattice W)) : Prop :=
    ∃ I : D.Basis, ∃ C : SourceStageClipCell U, ∃ bands, sourceStageEndpointCount bands ≤ endpoints + widths ∧
            SourceStageBandOrigins (D.polarBands I) bands U
              (fun j => (D.polarRows I (fun _ _ => ∅)).increment (e j) (d j)) ∧ ∃ S ⊆ U, D.PreparedStopped e d B Q G I C bands S out
  have hBounds := grid.prepareSignedCones_bounds hpos hη hm hPeriod clocks geometry
  apply sourceStage_full_bounded_packet pieces valid (D.amplifier : ℤ) D.parentChart.count
    cones endpoints widths slots (hBounds.1.trans hCones) hSlots
  · intro t ht
    exact ⟨(hBounds.2 t ht).1.trans hEndpoints, (hBounds.2 t ht).2.trans hWidths⟩
  · intro S hS x h m hg ha
    exact grid.prepareSignedCones_count hpos hη hm hPeriod clocks geometry S x h m (corner S hS x h m hg ha)
  · intro t ht
    change t ∈ grid.prepareSignedCones hpos hη hm hPeriod clocks geometry at ht
    obtain ⟨⟨I,C⟩, _, rfl⟩ := List.mem_map.mp ht
    intro leaf _ hstop hends horigin hwidth hmasks
    obtain ⟨S, hS, hMasks⟩ := hmasks
    obtain ⟨out, hRank, hPrepared, hCount⟩ :=
      hY W time direction hdir D hEmbed grid G allowed (fun m h => (hm m h).1) hLabel Q hQ hPeriod U e d B hBox
        I C leaf hstop hwidth S hMasks
    exact ⟨out, hRank, ⟨I, C, leaf.bands, hends, horigin, S, hS, hPrepared⟩, fun x h m hg _ => hCount x h m (hGood x h m hg)⟩

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStageAdaptivePackets. -/
section



/-! Join the bounded active packets and passive label translates at one common source stage. -/

namespace Erdos269Proof

theorem sourceStage_scale_bounded_packet {X ι : Type*} (slots : Finset ι) (clock : ι → ℤ)
    (amp c : ℤ) (chart : RecursiveSourceChart X) (domain : SourceStageDomain X)
    (bound : ℕ) (valid : RecursiveSourceChart X → Prop)
    (packet : ∃ out : RecursiveSourceRoster X, out.length ≤ bound ∧ (∀ t ∈ out, valid t.2) ∧
      ∀ x h m, domain x h m → sourceStagePacketSum slots
        (fun S => chart.count x (h + m * sourceStageOffset clock S) (amp * m)) =
        recursiveSourceRosterCount out x h m) :
    ∃ out : RecursiveSourceRoster X, out.length ≤ bound ∧ (∀ t ∈ out, valid t.2) ∧
      ∀ x h m, domain x h m → sourceStagePacketSum slots
        (fun S => c * chart.count x (h + m * sourceStageOffset clock S) (amp * m)) =
        recursiveSourceRosterCount out x h m := by
  obtain ⟨out, hlen, hvalid, hcount⟩ := packet
  refine ⟨out.map (fun t => (c * t.1, t.2)), by simpa only [List.length_map] using hlen, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact hvalid p hp
  · intro x h m hd
    rw [sourceStagePacketSum_mul, hcount x h m hd]
    simp only [recursiveSourceRosterCount, List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]

theorem sourceStage_adaptive_link_from_packets {R X ι : Type*}
    (old : SourceStageAdaptiveState R X) (M U : ℕ) (A H A' H' ampCap stepCap : ℤ)
    (outer : Set X) (guard : X → ℤ → Prop) (amplifier : ℤ) (slots : Finset ι) (clock : ι → R → ℤ)
    (cones endpoints widths slotCap : ℕ) (valid : R → RecursiveSourceChart X → Prop)
    (hsub : outer ⊆ old.outer) (hAmp : 0 < amplifier ∧ amplifier ≤ ampCap)
    (hStep : 0 ≤ stepCap) (hClock : ∀ j ∈ slots, ∀ row, -stepCap ≤ clock j row ∧ clock j row < 0)
    (hScale : ampCap * A' ≤ A) (hShift : H' + A' * ((slots.card : ℤ) * stepCap) ≤ H)
    (hSlots : slots.card ≤ slotCap)
    (hpass : ∀ row (head : ℤ × RecursiveSourceChart X), head ∈ old.roster row →
      head.2.continuedRanksBelow 0 → ∀ S ⊆ slots,
      valid row (head.2.translateLabels (sourceStageOffset (fun j => clock j row) S) amplifier)) :
    let arity := sourceStagePacketArity cones endpoints widths slotCap
    let domain : SourceStageDomain X := fun x h m =>
      sourceStageForecastDomain outer M U A' H' x h m ∧ guard x m ∧ old.allGuards x (amplifier * m)
    (∀ row c k (chart : SourceStageRawChart X k), (c, .continued k chart) ∈ old.roster row →
      ∃ out : RecursiveSourceRoster X, out.length ≤ arity ∧
        (∀ t ∈ out, t.2.continuedRanksBelow k ∧ valid row t.2) ∧
        ∀ x h m, domain x h m → sourceStagePacketSum slots (fun S =>
          chart.count x (h + m * sourceStageOffset (fun j => clock j row) S) (amplifier * m)) =
          recursiveSourceRosterCount out x h m) →
    ∃ link : SourceStageAdaptiveLink (ι := ι) old M U arity A H A' H' ampCap stepCap,
      link.outer = outer ∧ link.guard = guard ∧ link.amplifier = amplifier ∧
      link.slots = slots ∧ link.clock = clock ∧ ∀ row t, t ∈ link.roster row → valid row t.2 := by
  classical
  dsimp only
  intro active
  let arity := sourceStagePacketArity cones endpoints widths slotCap
  let domain : SourceStageDomain X := fun x h m =>
    sourceStageForecastDomain outer M U A' H' x h m ∧ guard x m ∧ old.allGuards x (amplifier * m)
  let effect (row : R) (head : ℤ × RecursiveSourceChart X) x h m :=
    sourceStagePacketSum slots (fun S => head.1 *
      head.2.count x (h + m * sourceStageOffset (fun j => clock j row) S) (amplifier * m))
  let inherits (row : R) (head term : ℤ × RecursiveSourceChart X) :=
    valid row term.2 ∧ ∀ k (chart : SourceStageRawChart X k), term.2 = .continued k chart →
      ∃ (k₀ : ℕ) (prior : SourceStageRawChart X k₀), head.2 = .continued k₀ prior ∧ k < k₀
  have preparePassive (row : R) (head : ℤ × RecursiveSourceChart X) (hmem : head ∈ old.roster row)
      (passive : head.2.continuedRanksBelow 0) :
      ∃ out : RecursiveSourceRoster X, out.length ≤ arity ∧ (∀ term ∈ out, inherits row head term) ∧
        ∀ x h m, domain x h m → effect row head x h m = recursiveSourceRosterCount out x h m := by
    let out : RecursiveSourceRoster X := slots.powerset.toList.map (fun S =>
      ((-1 : ℤ) ^ (slots.card - S.card) * head.1,
        head.2.translateLabels (sourceStageOffset (fun j => clock j row) S) amplifier))
    have packet := sourceStage_bounded_passive_packet slots (fun j => clock j row)
      amplifier head.1 head.2 cones endpoints widths slotCap hSlots
    refine ⟨out, packet.1, ?_, fun x h m _ => packet.2 x h m⟩
    intro term ht
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
    refine ⟨hpass row head hmem passive S (Finset.mem_powerset.mp (Finset.mem_toList.mp hS)), ?_⟩
    intro k chart heq
    cases hHead : head.2 with
    | continued n prior =>
      rw [hHead] at passive
      exact (Nat.not_lt_zero n passive).elim
    | terminal n small table => simp [hHead, RecursiveSourceChart.translateLabels] at heq
    | deferred n chart => simp [hHead, RecursiveSourceChart.translateLabels] at heq
  have prepare (row : R) (head : ℤ × RecursiveSourceChart X) (hmem : head ∈ old.roster row) :
      ∃ out : RecursiveSourceRoster X, out.length ≤ arity ∧ (∀ term ∈ out, inherits row head term) ∧
        ∀ x h m, domain x h m → effect row head x h m = recursiveSourceRosterCount out x h m := by
    rcases head with ⟨c, t⟩
    cases t with
    | continued k chart =>
      obtain ⟨out, hlen, hvalid, hcount⟩ := sourceStage_scale_bounded_packet slots (fun j => clock j row)
        amplifier c (.continued k chart) domain arity (fun t => t.continuedRanksBelow k ∧ valid row t)
        (active row c k chart hmem)
      refine ⟨out, hlen, ?_, hcount⟩
      intro term ht
      refine ⟨(hvalid term ht).2, ?_⟩
      intro n q heq
      have hlt := (hvalid term ht).1
      rw [heq] at hlt
      exact ⟨k, chart, rfl, hlt⟩
    | terminal n small table => exact preparePassive row _ hmem trivial
    | deferred n chart => exact preparePassive row _ hmem trivial
  have joined (row : R) := sourceStage_sum_bounded_rosters (old.roster row) arity domain
    (effect row) (inherits row) (prepare row)
  choose roster hlen hvalid hexact using joined
  have hRank row c k (chart : SourceStageRawChart X k) (hr : (c, .continued k chart) ∈ roster row) :
      ∃ (c₀ : ℤ) (k₀ : ℕ) (prior : SourceStageRawChart X k₀), (c₀, .continued k₀ prior) ∈ old.roster row ∧ k < k₀ := by
    obtain ⟨prior, hprior, _, hinherit⟩ := hvalid row _ hr
    obtain ⟨k₀, raw, hraw, hk⟩ := hinherit k chart rfl
    exact ⟨prior.1, k₀, raw, by simpa only [← hraw] using hprior, hk⟩
  have hPre row S (hS : S ⊆ slots) x h m (hd : sourceStageForecastDomain outer M U A' H' x h m) :
      sourceStageForecastDomain old.outer M U A H x
        (h + m * sourceStageOffset (fun j => clock j row) S) (amplifier * m) := by
    have h := sourceStageForecastDomain_packet_prepend hsub slots (fun j => clock j row) hAmp
      hStep (E := (slots.card : ℤ) * stepCap) le_rfl
      (fun j hj => ⟨(hClock j hj row).1, (hClock j hj row).2.le⟩) S hS x h m hd
    exact sourceStage_forecast_mono_caps hScale hShift h
  have hCount row x h m (hd : sourceStageForecastDomain outer M U A' H' x h m)
      (hg : guard x m) (hold : old.allGuards x (amplifier * m)) :
      sourceStagePacketSum slots (fun S => recursiveSourceRosterCount (old.roster row) x
        (h + m * sourceStageOffset (fun j => clock j row) S) (amplifier * m)) =
        recursiveSourceRosterCount (roster row) x h m := by
    change sourceStagePacketSum slots (fun S => ((old.roster row).map (fun t =>
      t.1 * t.2.count x (h + m * sourceStageOffset (fun j => clock j row) S) (amplifier * m))).sum) = _
    rw [sourceStagePacketSum_list]
    exact hexact row x h m ⟨hd, hg, hold⟩
  exact ⟨⟨roster, outer, guard, amplifier, slots, clock, hsub, hAmp, hClock, hlen, hRank, hPre, hCount⟩,
    rfl, rfl, rfl, rfl, rfl, fun row t ht => Exists.elim (hvalid row t ht) (fun _ h => h.2.1)⟩

end Erdos269Proof

end

/- Inlined local module SourceStagePhysicalPacketPlan. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! One common adaptive stage assembles the exact physical plan of each selected incoming chart. -/

namespace Erdos269Proof

open Filter

structure SourceStagePhysicalPacketPlan {r k : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    (chart : SourceStageRawChart (witnessIntegerLattice W) k)
    (Y η : ℝ) (M U₀ : ℕ) (A H : ℤ) (amp : ℕ)
    {ι : Type*} [DecidableEq ι] (slots : Finset ι) (clock : ι → ℤ)
    (good : SourceStageDomain (witnessIntegerLattice W))
    (cones endpoints widths slotCap : ℕ)
    (valid : RecursiveSourceChart (witnessIntegerLattice W) → Prop) where
  chartData : SourceStageContinuedData chart (fun x : witnessIntegerLattice W => (x : W))
  shift : Fin chart.gates.length → ℝ
  height : (Fin k → ℝ) →L[ℝ] ℝ
  floor : ℝ
  envelope : ℝ
  top : ℕ
  grid : (chartData.polarData time direction hdir amp shift height).PreclockGrid Y η floor envelope top
  forecast : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H
  forecast_cover : ∀ x h m, good x h m → forecast.domain x h m
  allowed : ℤ → Prop
  allowed_bounds : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope
  label_allowed : ∀ h m, sourceStageForecastLabelAt M U₀ A H h m → allowed m
  reindex : ι → Fin k → ℤ
  period : ℕ
  positive_period : 0 < period
  period_dvd : chartData.period ∣ period
  box : ℤ
  box_bounds : ∀ S ⊆ slots, ∀ j,
    -box ≤ (chartData.polarData time direction hdir amp shift height).lowScaled j - sourceStageOffset reindex S j ∧
      (chartData.polarData time direction hdir amp shift height).highScaled j - sourceStageOffset reindex S j ≤ box
  clocks : grid.ClockSlots allowed slots clock reindex period
  corner : ∀ S ⊆ slots, ∀ x h m, good x h m → allowed m →
    (chartData.polarData time direction hdir amp shift height).Corner slots clock reindex S x h m
  cone_bound : 2 ^ chart.gates.length * 2 ^ (2 ^ slots.card) ≤ cones
  endpoint_bound : k ≤ endpoints
  width_bound : k * top ≤ widths
  slot_bound : slots.card ≤ slotCap
  next_resolve : ∀ I (C : SourceStageClipCell slots) bands S,
    sourceStageEndpointCount bands ≤ endpoints + widths →
    SourceStageBandOrigins ((chartData.polarData time direction hdir amp shift height).polarBands I) bands slots
      (fun j => ((chartData.polarData time direction hdir amp shift height).polarRows I (fun _ _ => ∅)).increment
        (clock j) (reindex j)) →
    S ⊆ slots → ∀ out,
    (chartData.polarData time direction hdir amp shift height).PreparedStopped
      clock reindex box period forecast I C bands S out →
    out.continuedRanksBelow k →
      ∃ child : RecursiveSourceChart (witnessIntegerLattice W), child.continuedRanksBelow k ∧ valid child ∧
        ∀ x h m, good x h m → out.count x h m = child.count x h m


theorem eventually_sourceStage_physical_packet {r k : ℕ} {ι : Type*} [DecidableEq ι]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (M U : ℕ) (A H : ℤ) (amp : ℕ)
        (slots : Finset ι) (clock : ι → ℤ)
        (good : SourceStageDomain (witnessIntegerLattice W))
        (cones endpoints widths slotCap : ℕ) (valid : RecursiveSourceChart (witnessIntegerLattice W) → Prop)
        (chart : SourceStageRawChart (witnessIntegerLattice W) k),
      SourceStagePhysicalPacketPlan W time direction hdir chart Y η M U A H amp slots clock good
        cones endpoints widths slotCap valid →
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W),
        roster.length ≤ sourceStagePacketArity cones endpoints widths slotCap ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid t.2) ∧
        ∀ x h m, good x h m → sourceStageForecastLabelAt M U A H h m →
          sourceStagePacketSum slots (fun S => chart.count x (h + m * sourceStageOffset clock S) ((amp : ℤ) * m)) =
            recursiveSourceRosterCount roster x h m := by
  filter_upwards [SourceFrozenPolarData.eventually_prepare_frozen_polar_packet_uniform (k := k)
    W time direction hdir hη] with Y hY
  intro M U A H amp slots clock good cones endpoints widths slotCap valid chart plan
  let D := plan.chartData.polarData time direction hdir amp plan.shift plan.height
  have hPeriod : D.integrality.HasOwnPeriod plan.period := plan.chartData.own_period.of_dvd plan.period_dvd
  have hCones : 2 ^ Fintype.card (Fin chart.gates.length) * 2 ^ (2 ^ slots.card) ≤ cones := by
    simpa only [Fintype.card_fin] using plan.cone_bound
  obtain ⟨out, hb, hv, hc⟩ :=
    hY D rfl plan.grid plan.forecast good plan.forecast_cover plan.allowed plan.allowed_bounds plan.label_allowed
      plan.period plan.positive_period hPeriod slots clock plan.reindex plan.box plan.box_bounds plan.clocks plan.corner
      cones endpoints widths slotCap hCones plan.endpoint_bound plan.width_bound plan.slot_bound
  obtain ⟨next, hn, hValid, hCount⟩ := sourceStage_replace_roster out good
    (fun t => t.continuedRanksBelow k ∧ valid t) (fun term ht => by
      obtain ⟨hr, I, C, bands, hEnds, hOrigin, S, hS, h⟩ := hv term ht
      obtain ⟨child, hRank, hChild, hEq⟩ := plan.next_resolve I C bands S hEnds hOrigin hS term.2 h hr
      exact ⟨child, ⟨hRank, hChild⟩, hEq⟩)
  refine ⟨next, hn.le.trans hb, hValid, ?_⟩
  intro x h m hg hm
  refine Eq.trans ?_ (hCount x h m hg)
  refine (sourceStagePacketSum_congr slots _ _ (fun S _ => ?_)).trans (hc x h m hg (plan.label_allowed h m hm))
  exact (plan.chartData.polarData_parent_count time direction hdir amp plan.shift plan.height
      x (h + m * sourceStageOffset clock S) ((amp : ℤ) * m)).symm

end Erdos269Proof

end

/- Inlined local module SourceStageUniformPhysicalLink. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Reuse the physical packet proof over the realized spectral subspace. -/

namespace Erdos269Proof

open Filter

universe v w


theorem eventually_sourceStage_physical_packet_spectral_uniform {r k : ℕ} {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        {ι : Type w} [DecidableEq ι] (M U : ℕ) (A H : ℤ) (amp : ℕ)
        (slots : Finset ι) (clock : ι → ℤ)
        (good : SourceStageDomain (witnessIntegerLattice W))
        (cones endpoints widths slotCap : ℕ) (valid : RecursiveSourceChart (witnessIntegerLattice W) → Prop)
        (chart : SourceStageRawChart (witnessIntegerLattice W) k),
      SourceStagePhysicalPacketPlan W time direction hdir chart Y η M U A H amp slots clock good
        cones endpoints widths slotCap valid →
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W),
        roster.length ≤ sourceStagePacketArity cones endpoints widths slotCap ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid t.2) ∧
        ∀ x h m, good x h m → sourceStageForecastLabelAt M U A H h m →
          sourceStagePacketSum slots (fun S => chart.count x (h + m * sourceStageOffset clock S) ((amp : ℤ) * m)) =
            recursiveSourceRosterCount roster x h m := by
  filter_upwards [SourceFrozenPolarData.eventually_prepare_frozen_polar_packet_spectral_uniform.{0, 0, w} (r := r) (k := k) hη] with Y hY
  intro W _ time direction hdir ι _ M U A H amp slots clock good cones endpoints widths slotCap valid chart plan
  let D := plan.chartData.polarData time direction hdir amp plan.shift plan.height
  have hPeriod : D.integrality.HasOwnPeriod plan.period := plan.chartData.own_period.of_dvd plan.period_dvd
  have hCones : 2 ^ Fintype.card (Fin chart.gates.length) * 2 ^ (2 ^ slots.card) ≤ cones := by
    simpa only [Fintype.card_fin] using plan.cone_bound
  obtain ⟨out, hb, hv, hc⟩ :=
    hY W time direction hdir D rfl plan.grid plan.forecast good plan.forecast_cover plan.allowed plan.allowed_bounds plan.label_allowed
      plan.period plan.positive_period hPeriod slots clock plan.reindex plan.box plan.box_bounds plan.clocks plan.corner
      cones endpoints widths slotCap hCones plan.endpoint_bound plan.width_bound plan.slot_bound
  obtain ⟨next, hn, hValid, hCount⟩ := sourceStage_replace_roster out good
    (fun t => t.continuedRanksBelow k ∧ valid t) (fun term ht => by
      obtain ⟨hr, I, C, bands, hEnds, hOrigin, S, hS, h⟩ := hv term ht
      obtain ⟨child, hRank, hChild, hEq⟩ := plan.next_resolve I C bands S hEnds hOrigin hS term.2 h hr
      exact ⟨child, ⟨hRank, hChild⟩, hEq⟩)
  refine ⟨next, hn.le.trans hb, hValid, ?_⟩
  intro x h m hg hm
  refine Eq.trans ?_ (hCount x h m hg)
  refine (sourceStagePacketSum_congr slots _ _ (fun S _ => ?_)).trans (hc x h m hg (plan.label_allowed h m hm))
  exact (plan.chartData.polarData_parent_count time direction hdir amp plan.shift plan.height
      x (h + m * sourceStageOffset clock S) ((amp : ℤ) * m)).symm


theorem eventually_sourceStage_physical_adaptive_link_spectral_uniform {r : ℕ} {η : ℝ} (hη : 0 < η) (rankCap : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        {R : Type v} {ι : Type w} [DecidableEq ι] (old : SourceStageAdaptiveState R (witnessIntegerLattice W))
        (M U : ℕ) (A H A' H' ampCap stepCap : ℤ)
        (outer : Set (witnessIntegerLattice W)) (guard : witnessIntegerLattice W → ℤ → Prop)
        (amp : ℕ) (slots : Finset ι) (clock : ι → R → ℤ)
        (cones endpoints widths slotCap : ℕ) (valid : R → RecursiveSourceChart (witnessIntegerLattice W) → Prop),
      outer ⊆ old.outer → (0 < (amp : ℤ) ∧ (amp : ℤ) ≤ ampCap) →
      0 ≤ stepCap → (∀ j ∈ slots, ∀ row, -stepCap ≤ clock j row ∧ clock j row < 0) →
      ampCap * A' ≤ A → H' + A' * ((slots.card : ℤ) * stepCap) ≤ H → slots.card ≤ slotCap →
      (∀ row (head : ℤ × RecursiveSourceChart (witnessIntegerLattice W)), head ∈ old.roster row →
        head.2.continuedRanksBelow 0 → ∀ S ⊆ slots,
        valid row (head.2.translateLabels (sourceStageOffset (fun j => clock j row) S) (amp : ℤ))) →
      let good : SourceStageDomain (witnessIntegerLattice W) := fun x h m =>
        sourceStageForecastDomain outer M U A' H' x h m ∧ guard x m ∧ old.allGuards x ((amp : ℤ) * m)
      (∀ row c k (chart : SourceStageRawChart (witnessIntegerLattice W) k),
        (c, .continued k chart) ∈ old.roster row → k ≤ rankCap ∧
        Nonempty (SourceStagePhysicalPacketPlan W time direction hdir chart Y η M U A' H' amp
          slots (fun j => clock j row) good cones endpoints widths slotCap (valid row))) →
      ∃ link : SourceStageAdaptiveLink (ι := ι) old M U (sourceStagePacketArity cones endpoints widths slotCap)
        A H A' H' ampCap stepCap,
        link.outer = outer ∧ link.guard = guard ∧ link.amplifier = (amp : ℤ) ∧
        link.slots = slots ∧ link.clock = clock ∧ ∀ row t, t ∈ link.roster row → valid row t.2 := by
  have hFinite := (eventually_all (ι := Fin (rankCap + 1))).mpr (fun k =>
    eventually_sourceStage_physical_packet_spectral_uniform.{w} (r := r) (k := k.val) hη)
  filter_upwards [hFinite] with Y hY
  intro W _ time direction hdir R ι _ old M U A H A' H' ampCap stepCap outer guard amp slots clock cones endpoints widths slotCap valid
    hsub hAmp hStep hClock hScale hShift hSlots hPass
  dsimp only
  intro active
  apply sourceStage_adaptive_link_from_packets old M U A H A' H' ampCap stepCap outer guard (amp : ℤ)
    slots clock cones endpoints widths slotCap valid hsub hAmp hStep hClock hScale hShift hSlots hPass
  intro row c k chart hc
  obtain ⟨hk, ⟨plan⟩⟩ := active row c k chart hc
  let domain : SourceStageDomain (witnessIntegerLattice W) := fun x h m =>
    sourceStageForecastDomain outer M U A' H' x h m ∧ guard x m ∧ old.allGuards x ((amp : ℤ) * m)
  obtain ⟨out, hb, hv, heq⟩ := hY ⟨k, Nat.lt_succ_of_le hk⟩ W time direction hdir M U A' H' amp
    slots (fun j => clock j row) domain cones endpoints widths slotCap (valid row) chart plan
  exact ⟨out, hb, hv, fun x h m hd => heq x h m hd hd.1.label⟩

end Erdos269Proof

end

/- Inlined local module SourceStageLiveOccurrenceTransport. -/
section


/-! Translate a certificate over actual live positions into the membership interface of assembly. -/

namespace Erdos269Proof

theorem SourceStageLiveOccurrence.forall_continued {R X : Type*} {old : SourceStageAdaptiveState R X}
    (P : (row : R) → (rank : ℕ) → SourceStageRawChart X rank → Prop)
    (all : ∀ e : SourceStageLiveOccurrence old, P e.row e.rank e.chart) :
    ∀ (row : R) (c : ℤ) (k : ℕ) (chart : SourceStageRawChart X k),
      (c, .continued k chart) ∈ old.roster row → P row k chart := by
  intro row c k chart hc
  obtain ⟨e, hr, ht⟩ := SourceStageLiveOccurrence.exists_of_continued_mem row c k chart hc
  have he : RecursiveSourceChart.continued e.rank e.chart = .continued k chart :=
    e.term_continued.symm.trans (congrArg Prod.snd ht)
  rw [← hr]
  injection he with hRank hChart
  subst k
  rw [← eq_of_heq hChart]
  exact all e

end Erdos269Proof

end

/- Inlined local module SourceForcingForecastConeBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Apply the prechosen numerical capacities to the exact prepared cone packet. -/
namespace Erdos269Proof

open scoped BigOperators

namespace SourceFrozenPolarData

variable {X F P R ι : Type*} {k : ℕ}
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R]
  (D : SourceFrozenPolarData X F P R k)

theorem forecast_preclock_grid {Y η L W envelope : ℝ} (hY : 1 ≤ Y) (hη : 0 < η)
    (hcap : ∀ I j, envelope * D.rowRadius I j ≤ Y ^ W) :
    Nonempty (D.PreclockGrid Y η L envelope (sourceForcingWidthBands L W η)) := by
  classical
  let top := sourceForcingWidthBands L W η
  have hslot (I : D.Basis) (j : Fin k) :
      ∃ b : ℕ, b ≤ top ∧ envelope * D.rowRadius I j ≤ sourceStageWidth Y η (-L - 2 * η) b :=
    ⟨top, le_rfl, (hcap I j).trans (sourceForcingWidthBands_top hY hη)⟩
  exact ⟨⟨fun I j => ⟨Nat.find (hslot I j), Nat.lt_succ_of_le (Nat.find_spec (hslot I j)).1⟩,
    fun I j => (Nat.find_spec (hslot I j)).2⟩⟩

namespace PreclockGrid

variable [DecidableEq R] [DecidableEq ι]
  {Y η L envelope : ℝ} {r top : ℕ} (grid : D.PreclockGrid Y η L envelope top)
  {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι}
  {e : ι → ℤ} {d : ι → Fin k → ℤ} {Q : ℕ}

theorem prepareSignedCones_forecast_bounds (B : SourceForcingPrefixCapacity)
    (hrank : k ≤ r) (hrows : Fintype.card R ≤ B.rows) (hslots : U.card ≤ B.slots r top)
    (hY : 1 < Y) (hη : 0 < η) (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
    (hperiod : D.integrality.HasOwnPeriod Q) (clocks : grid.ClockSlots allowed U e d Q)
    (stop : ∀ I C, grid.StopResolver good allowed U e d I C) :
    let pieces := grid.prepareSignedCones hY hη hm hperiod clocks stop
    pieces.length ≤ B.pieces r top ∧
      ∀ p ∈ pieces, sourceStageEndpointCount p.2.bands ≤ r ∧ (∑ j, p.2.tuple j) ≤ r * top := by
  obtain ⟨hlen, hwidth⟩ := grid.prepareSignedCones_bounds hY hη hm hperiod clocks stop
  refine ⟨hlen.trans ?_, fun p hp => ?_⟩
  · unfold SourceForcingPrefixCapacity.pieces SourceForcingPrefixCapacity.bases
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hrows)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hslots))
  · exact ⟨(hwidth p hp).1.trans hrank, (hwidth p hp).2.trans (Nat.mul_le_mul_right _ hrank)⟩

end PreclockGrid
end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStageLiveSchedule. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Realize a single common chamber, width grid and vector word on the actual continued roster. -/
namespace Erdos269Proof

open Filter
open scoped BigOperators

section LiveSchedule

variable {X F P : Type*} [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {r : ℕ} (old : SourceStageAdaptiveState (Fin r) X)
  {rows : SourceStageLiveOccurrence old → Type*}
  [∀ e, Fintype (rows e)] [∀ e, DecidableEq (rows e)]

noncomputable def sourceStageLiveGuards
    (data : ∀ e : SourceStageLiveOccurrence old,
      SourceFrozenPolarData X F P (rows e) e.rank) : Finset (SourceChamberForm P) :=
  letI := SourceStageLiveOccurrence.fintype old
  sourceStageRosterGuards (fun e => (data e).normals) (fun e => (data e).forms)

noncomputable abbrev sourceStageLiveVectorSlots
    (data : ∀ e : SourceStageLiveOccurrence old, SourceFrozenPolarData X F P (rows e) e.rank)
    (top : ℕ) : Finset (SourceStageVectorSlot data top) :=
  letI := SourceStageLiveOccurrence.fintype old
  sourceStageVectorSlots data top

theorem sourceStage_live_guards_set_amplifier
    (data : ∀ e : SourceStageLiveOccurrence old, SourceFrozenPolarData X F P (rows e) e.rank)
    (a : ℕ) :
    sourceStageLiveGuards old (fun e => { data e with amplifier := a }) =
      sourceStageLiveGuards old data := rfl

theorem sourceStage_live_guard_count
    (data : ∀ e : SourceStageLiveOccurrence old, SourceFrozenPolarData X F P (rows e) e.rank)
    (chartCap rowCap : ℕ) (hchart : (∑ row : Fin r, (old.roster row).length) ≤ chartCap)
    (hrows : ∀ e, Fintype.card (rows e) ≤ rowCap) :
    (sourceStageLiveGuards old data).card ≤ chartCap * (2 ^ rowCap * rowCap) := by
  letI := SourceStageLiveOccurrence.fintype old
  exact (sourceStage_roster_guards_card (fun e => (data e).normals) (fun e => (data e).forms) rowCap hrows).trans
    (Nat.mul_le_mul_right _ ((SourceStageLiveOccurrence.card_le old).trans hchart))

/-- The grid threshold is supplied before the live roster and the amplifier-dependent data. -/
theorem sourceStage_choose_live_schedule
    (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    (time : X → ℝ) (phase : X → P)
    (data : ∀ (a : ℕ) (e : SourceStageLiveOccurrence old), SourceFrozenPolarData X F P (rows e) e.rank)
    (Q : SourceStageLiveOccurrence old → ℕ) (hQ : ∀ e, 0 < Q e)
    (hrank : ∀ e : SourceStageLiveOccurrence old, e.rank ≤ r)
    {Y η L W s T₀ P₀ V M K : ℝ} (hY : 1 < Y) (hη : 0 < η)
    (returns : SourceStageGridReturns period Y η s)
    (hT : 0 < T₀) (hP : 0 < P₀) (hV : 1 ≤ V) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (htube : {x | |time x| ≤ T₀ ∧ ‖phase x‖ ≤ P₀} ⊆ old.outer)
    (hAmp : ∀ a e, (data a e).amplifier = a)
    (hGuards : ∀ a, sourceStageLiveGuards old (data a) = sourceStageLiveGuards old (data 1))
    (hWidth : ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ (129 * M * V) ^ (sourceStageLiveGuards old (data 1)).card →
      ∀ e I j, Y ^ s * (data a e).rowRadius I j ≤ Y ^ W)
    (ampCap stepCap : ℤ)
    (hAmpCap : (129 * M * V) ^ (sourceStageLiveGuards old (data 1)).card ≤ (ampCap : ℝ))
    (hClockCap : ∀ e i,
      (period e.row * ((Q e : ℝ) ^ r * Y ^ ((5 * r + 1) * η)) + Y ^ (-η)) / period i ≤ (stepCap : ℝ)) :
    ∃ chamber : SourceStageCommonChamber (sourceStageLiveGuards old (data 1)) T₀ P₀ V M K,
      let top := sourceForcingWidthBands L W η
      ∃ grid : ∀ e, (data chamber.amplifier e).PreclockGrid Y η L (Y ^ s) top,
      ∃ schedule : SourceStageVectorSchedule SourceStageLiveOccurrence.row period
          (data chamber.amplifier) Q Y η L s top grid,
        chamber.tube time phase ⊆ old.outer ∧
        (0 < (chamber.amplifier : ℤ) ∧ (chamber.amplifier : ℤ) ≤ ampCap) ∧
        (∀ e, (data chamber.amplifier e).amplifier = chamber.amplifier ∧
          sourceVertexGuards (data chamber.amplifier e).normals (data chamber.amplifier e).forms ⊆
            sourceStageLiveGuards old (data 1)) ∧
        ∀ a ∈ sourceStageLiveVectorSlots old (data chamber.amplifier) top, ∀ i,
          -stepCap ≤ schedule.clock a i ∧ schedule.clock a i < 0 := by
  classical
  letI := SourceStageLiveOccurrence.fintype old
  obtain ⟨chamber⟩ := sourceStage_choose_common_chamber (sourceStageLiveGuards old (data 1)) hT hP hV hM hK
  let top := sourceForcingWidthBands L W η
  have hgrid (e : SourceStageLiveOccurrence old) :
      Nonempty ((data chamber.amplifier e).PreclockGrid Y η L (Y ^ s) top) :=
    (data chamber.amplifier e).forecast_preclock_grid hY.le hη
      (hWidth chamber.amplifier chamber.amplifier_bounds.1 chamber.amplifier_bounds.2 e)
  let grid := fun e => Classical.choice (hgrid e)
  obtain ⟨schedule⟩ := sourceStage_vector_schedule_of_returns SourceStageLiveOccurrence.row period hY
    hrank returns (data chamber.amplifier) Q hQ grid
  refine ⟨chamber, grid, schedule, (chamber.tube_subset time phase).trans htube, ⟨?_, ?_⟩, ?_,
    schedule.backward_bounds hperiod stepCap hClockCap⟩
  · exact_mod_cast chamber.amplifier_bounds.1
  · exact_mod_cast chamber.amplifier_bounds.2.trans hAmpCap
  · intro e
    refine ⟨hAmp _ _, ?_⟩
    intro g hg
    have hSelected : g ∈ sourceStageLiveGuards old (data chamber.amplifier) :=
      sourceStage_roster_guards_contains (fun j => (data chamber.amplifier j).normals)
        (fun j => (data chamber.amplifier j).forms) e hg
    rw [hGuards chamber.amplifier] at hSelected
    exact hSelected

end LiveSchedule

end Erdos269Proof

end

/- Inlined local module SourceStageLivePhysicalPlan. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Use a chart's actual local clocks in the packet for the common source-stage vector roster. -/

namespace Erdos269Proof

noncomputable abbrev sourceStageLivePolarData {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    {old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)}
    (data : ∀ e : SourceStageLiveOccurrence old,
      SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W)))
    (amp : ℕ) (shift : ∀ e : SourceStageLiveOccurrence old, Fin e.chart.gates.length → ℝ)
    (height : ∀ e : SourceStageLiveOccurrence old, (Fin e.rank → ℝ) →L[ℝ] ℝ)
    (e : SourceStageLiveOccurrence old) :
    SourceFrozenPolarData (witnessIntegerLattice W) W time.toLinearMap.ker
      (Fin e.chart.gates.length) e.rank :=
  (data e).polarData time direction hdir amp (shift e) (height e)


noncomputable def SourceStageVectorSchedule.livePhysicalPlan
    {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    {old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)}
    [DecidableEq (SourceStageLiveOccurrence old)]
    (data : ∀ e : SourceStageLiveOccurrence old,
      SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W)))
    (amp : ℕ) (shift : ∀ e : SourceStageLiveOccurrence old, Fin e.chart.gates.length → ℝ)
    (height : ∀ e : SourceStageLiveOccurrence old, (Fin e.rank → ℝ) →L[ℝ] ℝ)
    {period : Fin r → ℝ} {Y η L s : ℝ} {top : ℕ}
    {grid : ∀ e, (sourceStageLivePolarData time direction hdir data amp shift height e).PreclockGrid Y η L (Y ^ s) top}
    (schedule : SourceStageVectorSchedule SourceStageLiveOccurrence.row period
      (sourceStageLivePolarData time direction hdir data amp shift height) (fun e => (data e).period) Y η L s top grid)
    (e : SourceStageLiveOccurrence old)
    {M U : ℕ} {A H : ℤ}
    (forecast : SourceStageForecastGeometry (k := e.rank) W time direction hdir Y η M U A H)
    (good : SourceStageDomain (witnessIntegerLattice W))
    (cover : ∀ x h m, good x h m → forecast.domain x h m)
    (label : ∀ h m, sourceStageForecastLabelAt M U A H h m → 0 ≤ m ∧ (m : ℝ) ≤ Y ^ s)
    (floor : ∀ I t, (∀ i, t i ≤ (grid e).initial I i) → (grid e).short I t →
      ∀ i, Y ^ (-L) ≤ (grid e).width (t i) * Y ^ η)
    (box : ℤ)
    (boxBounds : ∀ S ⊆ sourceStageLiveVectorSlots old
      (sourceStageLivePolarData time direction hdir data amp shift height) top, ∀ j,
      -box ≤ (sourceStageLivePolarData time direction hdir data amp shift height e).lowScaled j -
        sourceStageOffset (schedule.reindex e) S j ∧
      (sourceStageLivePolarData time direction hdir data amp shift height e).highScaled j -
        sourceStageOffset (schedule.reindex e) S j ≤ box)
    (corner : ∀ S ⊆ sourceStageLiveVectorSlots old
      (sourceStageLivePolarData time direction hdir data amp shift height) top, ∀ x h m, good x h m →
      0 ≤ m ∧ (m : ℝ) ≤ Y ^ s →
      (sourceStageLivePolarData time direction hdir data amp shift height e).Corner
        (sourceStageLiveVectorSlots old (sourceStageLivePolarData time direction hdir data amp shift height) top)
        (fun j => schedule.clock j e.row) (schedule.reindex e) S x h m)
    (budget : SourceForcingPrefixCapacity) (hrank : e.rank ≤ r)
    (hrows : e.chart.gates.length ≤ budget.rows)
    (hslot : (sourceStageLiveVectorSlots old (sourceStageLivePolarData time direction hdir data amp shift height) top).card ≤
      budget.slots r top)
    (valid : RecursiveSourceChart (witnessIntegerLattice W) → Prop)
    (replace : ∀ I (C : SourceStageClipCell (sourceStageLiveVectorSlots old
        (sourceStageLivePolarData time direction hdir data amp shift height) top)) bands S,
      sourceStageEndpointCount bands ≤ r + r * top →
      SourceStageBandOrigins ((sourceStageLivePolarData time direction hdir data amp shift height e).polarBands I)
        bands (sourceStageLiveVectorSlots old (sourceStageLivePolarData time direction hdir data amp shift height) top)
        (fun j => ((sourceStageLivePolarData time direction hdir data amp shift height e).polarRows I (fun _ _ => ∅)).increment
          (schedule.clock j e.row) (schedule.reindex e j)) →
      S ⊆ sourceStageLiveVectorSlots old (sourceStageLivePolarData time direction hdir data amp shift height) top →
      ∀ out, (sourceStageLivePolarData time direction hdir data amp shift height e).PreparedStopped
        (fun j => schedule.clock j e.row) (schedule.reindex e) box (data e).period forecast I C bands S out →
      out.continuedRanksBelow e.rank →
      ∃ child : RecursiveSourceChart (witnessIntegerLattice W), child.continuedRanksBelow e.rank ∧ valid child ∧
        ∀ x h m, good x h m → out.count x h m = child.count x h m) :
    SourceStagePhysicalPacketPlan W time direction hdir e.chart Y η M U A H amp
      (sourceStageLiveVectorSlots old (sourceStageLivePolarData time direction hdir data amp shift height) top)
      (fun j => schedule.clock j e.row) good (budget.pieces r top) r (r * top) (budget.slots r top) valid where
  chartData := data e
  shift := shift e
  height := height e
  floor := L
  envelope := Y ^ s
  top := top
  grid := grid e
  forecast := forecast
  forecast_cover := cover
  allowed := fun m => 0 ≤ m ∧ (m : ℝ) ≤ Y ^ s
  allowed_bounds := fun _ h => h
  label_allowed := label
  reindex := schedule.reindex e
  period := (data e).period
  positive_period := (data e).positive_period
  period_dvd := dvd_refl _
  box := box
  box_bounds := boxBounds
  clocks :=
    letI := SourceStageLiveOccurrence.fintype old
    schedule.clockSlots e _ (fun _ h => h) floor
  corner := corner
  cone_bound := by
    unfold SourceForcingPrefixCapacity.pieces SourceForcingPrefixCapacity.bases
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hrows)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hslot))
  endpoint_bound := hrank
  width_bound := Nat.mul_le_mul_right _ hrank
  slot_bound := hslot
  next_resolve := replace

end Erdos269Proof

end

/- Inlined local module SourceStageLivePhysicalLink. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Construct the numbered next link from the realized per-occurrence vector schedule and prepared plans. -/

namespace Erdos269Proof

open Filter


theorem eventually_sourceStage_live_physical_link {r : ℕ} {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        (old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)),
      ∀ [DecidableEq (SourceStageLiveOccurrence old)]
        (data : ∀ e : SourceStageLiveOccurrence old,
          SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W)))
        (amp : ℕ) (shift : ∀ e : SourceStageLiveOccurrence old, Fin e.chart.gates.length → ℝ)
        (height : ∀ e : SourceStageLiveOccurrence old, (Fin e.rank → ℝ) →L[ℝ] ℝ)
        (period : Fin r → ℝ) (L s : ℝ) (top : ℕ)
        (grid : ∀ e, (sourceStageLivePolarData time direction hdir data amp shift height e).PreclockGrid
          Y η L (Y ^ s) top),
      let D := sourceStageLivePolarData time direction hdir data amp shift height
      ∀ (schedule : SourceStageVectorSchedule SourceStageLiveOccurrence.row period D
        (fun e => (data e).period) Y η L s top grid)
        (M U : ℕ) (A H A' H' ampCap stepCap : ℤ)
        (outer : Set (witnessIntegerLattice W)) (guard : witnessIntegerLattice W → ℤ → Prop)
        (budget : SourceForcingPrefixCapacity)
        (valid : Fin r → RecursiveSourceChart (witnessIntegerLattice W) → Prop),
      let slots := sourceStageLiveVectorSlots old D top
      let good : SourceStageDomain (witnessIntegerLattice W) := fun x h m =>
        sourceStageForecastDomain outer M U A' H' x h m ∧ guard x m ∧ old.allGuards x ((amp : ℤ) * m)
      outer ⊆ old.outer → (0 < (amp : ℤ) ∧ (amp : ℤ) ≤ ampCap) →
      0 ≤ stepCap → (∀ a ∈ slots, ∀ row, -stepCap ≤ schedule.clock a row ∧ schedule.clock a row < 0) →
      ampCap * A' ≤ A → H' + A' * ((slots.card : ℤ) * stepCap) ≤ H → slots.card ≤ budget.slots r top →
      (∀ row (head : ℤ × RecursiveSourceChart (witnessIntegerLattice W)), head ∈ old.roster row →
        head.2.continuedRanksBelow 0 → ∀ S ⊆ slots,
        valid row (head.2.translateLabels (sourceStageOffset (fun a => schedule.clock a row) S) (amp : ℤ))) →
      (∀ e : SourceStageLiveOccurrence old, e.rank ≤ r ∧
        Nonempty (SourceStagePhysicalPacketPlan W time direction hdir e.chart Y η M U A' H' amp
          slots (fun a => schedule.clock a e.row) good (budget.pieces r top) r (r * top) (budget.slots r top)
          (valid e.row))) →
      ∃ link : SourceStageAdaptiveLink (ι := ℕ) old M U (budget.arity r top) A H A' H' ampCap stepCap,
        link.outer = outer ∧ link.guard = guard ∧ link.amplifier = (amp : ℤ) ∧
        link.slots.card = slots.card ∧
        (∃ encode : SourceStageVectorSlot D top ↪ ℕ, link.slots = slots.map encode ∧
          ∀ a, link.clock (encode a) = schedule.clock a) ∧
        ∀ row t, t ∈ link.roster row → valid row t.2 := by
  filter_upwards [eventually_sourceStage_physical_adaptive_link_spectral_uniform.{0, 0}
    (r := r) hη r] with Y hY
  intro W _ time direction hdir old _ data amp shift height period L s top grid
  dsimp only
  intro schedule M U A H A' H' ampCap stepCap outer guard budget valid hOuter hAmp hstep hClock hScale hShift
    hSlot hPassive hPlans
  letI := SourceStageLiveOccurrence.fintype old
  let D := sourceStageLivePolarData time direction hdir data amp shift height
  let slots := sourceStageLiveVectorSlots old D top
  let good : SourceStageDomain (witnessIntegerLattice W) := fun x h m =>
    sourceStageForecastDomain outer M U A' H' x h m ∧ guard x m ∧ old.allGuards x ((amp : ℤ) * m)
  have hActive := SourceStageLiveOccurrence.forall_continued (old := old)
    (fun row k c => k ≤ r ∧ Nonempty (SourceStagePhysicalPacketPlan W time direction hdir c Y η M U A' H' amp
        slots (fun a => schedule.clock a row) good (budget.pieces r top) r (r * top) (budget.slots r top) (valid row)))
    hPlans
  obtain ⟨link, hLinkOuter, hLinkGuard, hLinkAmp, hLinkSlots, hLinkClock, hLinkValid⟩ :=
    hY W time direction hdir old M U A H A' H' ampCap stepCap outer guard amp slots schedule.clock
      (budget.pieces r top) r (r * top) (budget.slots r top) valid hOuter hAmp hstep hClock hScale hShift hSlot
      hPassive hActive
  let encode := (Fintype.equivFin (SourceStageVectorSlot D top)).toEmbedding.trans Fin.valEmbedding
  let numbered := link.relabelSlots encode
  refine ⟨numbered, hLinkOuter, hLinkGuard, hLinkAmp, ?_, ⟨encode, ?_, ?_⟩, hLinkValid⟩
  · exact (link.relabelSlots_card encode).trans (congrArg Finset.card hLinkSlots)
  · exact congrArg (fun S => S.map encode) hLinkSlots
  · intro a
    exact (link.relabelSlots_clock encode a).trans (congrFun hLinkClock a)

end Erdos269Proof

end

/- Inlined local module SourceStageVectorReindexBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Quantitative bounds for the chosen integral reindexings and every aligned translated box. -/
namespace Erdos269Proof

open scoped BigOperators

private theorem sourceStage_linear_coordinate_bound {k : ℕ}
    (A : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (u : Fin k → ℝ)
    (matrixCap rowCap : ℝ) (hU : 0 ≤ rowCap)
    (hentries : ∀ i j, |A (Pi.single i 1) j| ≤ matrixCap)
    (hu : ∀ i, |u i| ≤ rowCap) (j : Fin k) :
    |A u j| ≤ (k : ℝ) * matrixCap * rowCap := by
  have hrep : u = ∑ i, u i • Pi.single i (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hvalue : A u j = ∑ i, u i * A (Pi.single i 1) j := by
    conv_lhs => rw [hrep]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hvalue]
  calc
    _ ≤ ∑ i, |u i * A (Pi.single i 1) j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, rowCap * matrixCap := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hu i) (hentries i j) (abs_nonneg _) hU
    _ = _ := by simp; ring

section Reindex

variable {X F P J : Type*} [Fintype J] [DecidableEq J]
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {rows : J → Type*} [∀ j, Fintype (rows j)] [∀ j, DecidableEq (rows j)] {rank : J → ℕ}

namespace SourceStageVectorSchedule

variable {r top : ℕ} {owner : J → Fin r} {period : Fin r → ℝ}
  {D : ∀ j, SourceFrozenPolarData X F P (rows j) (rank j)} {Q : J → ℕ}
  {Y η L s : ℝ} {grid : ∀ j, (D j).PreclockGrid Y η L (Y ^ s) top}
  (schedule : SourceStageVectorSchedule owner period D Q Y η L s top grid)

omit [Fintype J] [DecidableEq J] [(j : J) → DecidableEq (rows j)] in
theorem local_reindex_bound (a : SourceStageVectorSlot D top) (hsuffix : 1 ≤ Y ^ s)
    (H ownCap widthCap inverseCap : ℝ)
    (hH : 0 ≤ H) (hown : 0 ≤ ownCap) (hwidth : 0 ≤ widthCap) (hinverse : 0 ≤ inverseCap)
    (hclock : |(schedule.clock a (owner a.1) : ℝ)| ≤ H)
    (hOwn : ∀ i, |((D a.1).polarRows a.2.1 (fun _ _ => ∅)).own i| ≤ ownCap)
    (hWidth : ∀ i, (grid a.1).width (a.2.2 i).val * Y ^ (-2 * η) ≤ widthCap)
    (hInverse : ∀ i j, |((D a.1).polarNormal a.2.1).symm (Pi.single i 1) j| ≤ inverseCap) :
    ∀ j, |(schedule.localReindex a j : ℝ)| ≤
      (rank a.1 : ℝ) * inverseCap * (ownCap * H + widthCap) := by
  classical
  intro j
  by_cases hs : (grid a.1).short a.2.1 (fun i => (a.2.2 i).val)
  · let normal := (D a.1).polarNormal a.2.1
    let R := (D a.1).polarRows a.2.1 (fun _ _ => ∅)
    let c := schedule.clock a (owner a.1)
    let d := schedule.localReindex a
    let z : Fin (rank a.1) → ℝ := fun i => (d i : ℝ)
    have hN (i : Fin (rank a.1)) : |normal z i| ≤ ownCap * H + widthCap := by
      have hc := schedule.contracts a hs 1 (by norm_num) (by exact_mod_cast hsuffix) i
      have hi : |R.increment c d i| ≤ widthCap := by
        have hc' : |R.increment c d i| < (grid a.1).width (a.2.2 i).val * Y ^ (-2 * η) := by
          simpa only [Int.cast_one, one_mul] using hc
        exact hc'.le.trans (hWidth i)
      have hval : normal z i = R.own i * (c : ℝ) - R.increment c d i := by
        change R.row i z = _
        unfold SourceStageRows.increment
        ring
      rw [hval]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add (mul_le_mul (hOwn i) hclock (abs_nonneg _) hown) hi
    have h := sourceStage_linear_coordinate_bound normal.symm.toLinearMap (normal z)
      inverseCap (ownCap * H + widthCap) (by positivity) hInverse hN j
    simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h
  · rw [schedule.nonshort_zero a hs]
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity

theorem reindex_coordinate_cap (B : ℝ) (hB : 0 ≤ B)
    (hlocal : ∀ a : SourceStageVectorSlot D top, ∀ i, |(schedule.localReindex a i : ℝ)| ≤ B)
    (j : J) (a : SourceStageVectorSlot D top) (i : Fin (rank j)) :
    |(schedule.reindex j a i : ℝ)| ≤ B := by
  by_cases h : a.1 = j
  · subst j
    rw [schedule.reindex_own a]
    exact hlocal a i
  · simpa only [schedule.reindex_outerWord j a h, Pi.zero_apply, Int.cast_zero, abs_zero] using hB

end SourceStageVectorSchedule
end Reindex

theorem sourceStage_translated_box_cap {ι : Type*} {k : ℕ}
    (U : Finset ι) (d : ι → Fin k → ℤ) (low high : Fin k → ℤ)
    (boxCap reindexCap : ℤ) (hCap : 0 ≤ reindexCap)
    (hBox : ∀ i, -boxCap ≤ low i ∧ high i ≤ boxCap)
    (hReindex : ∀ a ∈ U, ∀ i, |d a i| ≤ reindexCap)
    (S : Finset ι) (hS : S ⊆ U) (i : Fin k) :
    -(boxCap + (U.card : ℤ) * reindexCap) ≤ low i - sourceStageOffset d S i ∧
      high i - sourceStageOffset d S i ≤ boxCap + (U.card : ℤ) * reindexCap := by
  have hcard : (S.card : ℤ) ≤ U.card := by exact_mod_cast Finset.card_le_card hS
  have hshift : |sourceStageOffset d S i| ≤ (U.card : ℤ) * reindexCap := by
    simp only [sourceStageOffset, Finset.sum_apply]
    calc
      _ ≤ ∑ a ∈ S, |d a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ S, reindexCap := Finset.sum_le_sum (fun a ha => hReindex a (hS ha) i)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard hCap
  have h := abs_le.mp hshift
  constructor <;> linarith [(hBox i).1, (hBox i).2, h.1, h.2]

end Erdos269Proof

end

/- Inlined local module SourceStageCornerBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Numeric caps for every shifted own label and aligned source point. -/
namespace Erdos269Proof

open scoped BigOperators

theorem sourceStage_shifted_own_cap {ι : Type*}
    (slots : Finset ι) (clock : ι → ℤ) (stepCap beforeCap mCap ownCap : ℤ)
    (hStep : 0 ≤ stepCap)
    (hclock : ∀ a ∈ slots, -stepCap ≤ clock a ∧ clock a ≤ 0)
    (hcap : beforeCap + mCap * ((slots.card : ℤ) * stepCap) ≤ ownCap)
    (S : Finset ι) (hS : S ⊆ slots) (h m : ℤ)
    (hh : -beforeCap ≤ h ∧ h ≤ -1) (hm : 0 ≤ m ∧ m ≤ mCap) :
    -ownCap ≤ h + m * sourceStageOffset clock S ∧ h + m * sourceStageOffset clock S ≤ -1 := by
  have hsum : -((slots.card : ℤ) * stepCap) ≤ sourceStageOffset clock S := by
    have hlo : (∑ _a ∈ S, -stepCap) ≤ ∑ a ∈ S, clock a :=
      Finset.sum_le_sum (fun a ha => (hclock a (hS ha)).1)
    have hcard : (S.card : ℤ) ≤ slots.card := by exact_mod_cast Finset.card_le_card hS
    have hc := mul_le_mul_of_nonneg_right hcard hStep
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg] at hlo
    unfold sourceStageOffset
    linarith
  have hnegative : sourceStageOffset clock S ≤ 0 :=
    Finset.sum_nonpos (fun a ha => (hclock a (hS ha)).2)
  have hBudget := mul_le_mul_of_nonneg_right hm.2
    (mul_nonneg (Nat.cast_nonneg slots.card) hStep)
  have hShift := mul_le_mul_of_nonneg_left hsum hm.1
  have hShift' := mul_nonpos_of_nonneg_of_nonpos hm.1 hnegative
  constructor <;> linarith [hh.1, hh.2]

theorem sourceStage_aligned_point_cap {ι : Type*} {k : ℕ}
    (slots : Finset ι) (d : ι → Fin k → ℤ) (low high : Fin k → ℤ)
    (boxCap reindexCap mCap pointCap : ℤ)
    (hboxCap : 0 ≤ boxCap) (hReindexCap : 0 ≤ reindexCap)
    (hBox : ∀ i, -boxCap ≤ low i ∧ high i ≤ boxCap)
    (hReindex : ∀ a ∈ slots, ∀ i, |d a i| ≤ reindexCap)
    (hCap : mCap * (boxCap + 2 * (slots.card : ℤ) * reindexCap) ≤ pointCap)
    (S : Finset ι) (hS : S ⊆ slots) (m : ℤ) (hm : 0 ≤ m ∧ m ≤ mCap)
    (z : Fin k → ℤ)
    (hz : z ∈ finiteAlignedClip (sourceStageIntegerBox low high m) (fun a => m • d a) S slots.powerset) :
    z ∈ sourceStageIntegerBox (fun _ => -pointCap) (fun _ => pointCap) 1 := by
  obtain ⟨T, hT, hw⟩ :=
    (mem_finiteAlignedClip (sourceStageIntegerBox low high m) (fun a => m • d a) S slots.powerset z).mp hz
  have ht := Finset.mem_powerset.mp hT
  have hoffset (P : Finset ι) (hP : P ⊆ slots) (i : Fin k) :
      -((slots.card : ℤ) * reindexCap) ≤ sourceStageOffset d P i ∧
        sourceStageOffset d P i ≤ (slots.card : ℤ) * reindexCap := by
    have h := sourceStage_translated_box_cap slots d (fun _ => 0) (fun _ => 0) 0 reindexCap
      hReindexCap (fun _ => by simp) hReindex P hP i
    simp only [zero_add, zero_sub] at h
    constructor <;> linarith [h.1, h.2]
  have hbudget := mul_le_mul_of_nonneg_right hm.2
    (show 0 ≤ boxCap + 2 * (slots.card : ℤ) * reindexCap by positivity)
  have hsum (P : Finset ι) : (∑ a ∈ P, m • d a) = m • sourceStageOffset d P := by
    rw [sourceStageOffset, Finset.smul_sum]
  rw [mem_sourceStageIntegerBox]
  intro i
  have hw' : z - (m • sourceStageOffset d S) + (m • sourceStageOffset d T) ∈
      sourceStageIntegerBox low high m := by simpa only [hsum, Finset.mem_coe] using hw
  have hi := (mem_sourceStageIntegerBox low high _ m).mp hw' i
  change m * low i ≤ z i - m * sourceStageOffset d S i + m * sourceStageOffset d T i ∧
    z i - m * sourceStageOffset d S i + m * sourceStageOffset d T i ≤ m * high i at hi
  have hlo := mul_le_mul_of_nonneg_left (hBox i).1 hm.1
  have hhi := mul_le_mul_of_nonneg_left (hBox i).2 hm.1
  have hSlo := mul_le_mul_of_nonneg_left (hoffset S hS i).1 hm.1
  have hShi := mul_le_mul_of_nonneg_left (hoffset S hS i).2 hm.1
  have hTlo := mul_le_mul_of_nonneg_left (hoffset T ht i).1 hm.1
  have hThi := mul_le_mul_of_nonneg_left (hoffset T ht i).2 hm.1
  simp only [one_mul]
  constructor <;> linarith [hi.1, hi.2]

end Erdos269Proof

end

/- Inlined local module SourceStageProspectivePerturbation. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Choose the corner perturbation on a finite rectangle before selecting any clock. -/
namespace Erdos269Proof

open scoped BigOperators

namespace SourceFrozenPolarData

variable {X E P R : Type*} {k : ℕ} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def cornerRhs (D : SourceFrozenPolarData X E P R k) (x : X) (h a : ℤ) (j : R) : ℝ :=
  (D.forms j).value (D.time (D.embed x)) (D.phase (D.embed x)) (h : ℝ) (a : ℝ)

end SourceFrozenPolarData

structure SourceStageProspectivePerturbation {X R E : Type*} {k : ℕ} [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rows : R → E →L[ℝ] ℝ) (tag : R → GateBoundary) (rhs : X → ℤ → ℤ → R → ℝ)
    (bases : Finset X) (origin : (Fin k → ℤ) → E) (ownCap oldScaleCap pointCap : ℤ) where
  gap : ℝ
  gap_pos : 0 < gap
  perturb : R → ℚ
  height : E →L[ℝ] ℝ
  height_generic : sourceHeightGeneric rows height
  perturb_small : ∀ j, |(perturb j : ℝ)| ≤ gap / 2
  perturb_sign : ∀ j, match tag j with
    | .strict => (perturb j : ℝ) < 0
    | .weak => 0 < (perturb j : ℝ)
  perturb_slack : ∀ I, Function.Bijective (sourceRowMap (fun j => (rows j).toLinearMap) I) →
    ∀ j ∉ I, 0 < |sourceSlack rows (fun i => (perturb i : ℝ)) I j| ∧
      |sourceSlack rows (fun i => (perturb i : ℝ)) I j| ≤ gap / 2
  point_margin : ∀ x ∈ bases, ∀ h ∈ Finset.Icc (-ownCap) (-1), ∀ a ∈ Finset.Icc 0 oldScaleCap,
    ∀ z ∈ sourceStageIntegerBox (fun _ => -pointCap) (fun _ => pointCap) 1, ∀ j,
      rhs x h a j - rows j (origin z) = 0 ∨ gap ≤ |rhs x h a j - rows j (origin z)|
  vertex_margin : ∀ x ∈ bases, ∀ h ∈ Finset.Icc (-ownCap) (-1), ∀ a ∈ Finset.Icc 0 oldScaleCap,
    ∀ I j, sourceSlack rows (rhs x h a) I j = 0 ∨ gap ≤ |sourceSlack rows (rhs x h a) I j|

theorem sourceStage_choose_prospective_perturbation {X R E : Type*} {k : ℕ}
    [Fintype R] [DecidableEq R] [Nonempty R] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rows : R → E →L[ℝ] ℝ) (tag : R → GateBoundary) (rhs : X → ℤ → ℤ → R → ℝ)
    (bases : Finset X) (origin : (Fin k → ℤ) → E) (ownCap oldScaleCap pointCap : ℤ) :
    Nonempty (SourceStageProspectivePerturbation rows tag rhs bases origin ownCap oldScaleCap pointCap) := by
  classical
  let testLabels := bases ×ˢ (Finset.Icc (-ownCap) (-1) ×ˢ Finset.Icc 0 oldScaleCap)
  let points : Finset (Fin k → ℤ) := sourceStageIntegerBox (fun _ => -pointCap) (fun _ => pointCap) 1
  let pointTests := testLabels.biUnion fun v => points.biUnion fun z =>
    (Finset.univ : Finset R).image fun j => rhs v.1 v.2.1 v.2.2 j - rows j (origin z)
  let vertexTests := testLabels.biUnion fun v =>
    (Finset.univ : Finset (Finset R × R)).image fun p => sourceSlack rows (rhs v.1 v.2.1 v.2.2) p.1 p.2
  obtain ⟨gap, hgap, hseparate⟩ := finite_source_positive_gap (pointTests ∪ vertexTests)
  obtain ⟨perturb, hsmall, hsign, hslack⟩ := sourcePerturbation_rational_grid rows tag hgap
  obtain ⟨height, hheight⟩ := sourceHeight_exists rows
  refine ⟨⟨gap, hgap, perturb, height, hheight, hsmall, hsign, hslack, ?_, ?_⟩⟩
  · intro x hx h hh a ha z hz j
    have hl : (x, h, a) ∈ testLabels := Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hh, ha⟩⟩
    exact hseparate _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(x,h,a), hl,
      Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩))
  · intro x hx h hh a ha I j
    have hl : (x, h, a) ∈ testLabels := Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hh, ha⟩⟩
    exact hseparate _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x,h,a), hl,
      Finset.mem_image.mpr ⟨(I,j), Finset.mem_univ _, rfl⟩⟩))

end Erdos269Proof

end

/- Inlined local module SourceStageActualCorner. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The actual guarded corner of a continued chart uses its single prospective perturbation. -/
namespace Erdos269Proof

namespace SourceStageContinuedData

variable {X E ι : Type*} {k : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {chart : SourceStageRawChart X k} {embed : X → E} (data : SourceStageContinuedData chart embed)
  (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1)

noncomputable def cornerSeed : SourceFrozenPolarData X E time.toLinearMap.ker (Fin chart.gates.length) k :=
  data.polarData time direction hdir 1 0 0

theorem choose_prospective_corner_perturbation (axes : SourceStageCapAxes chart data.low data.high)
    (hk : 0 < k) (bases : Finset X) (ownCap oldScaleCap pointCap : ℤ) :
    let seed := data.cornerSeed time direction hdir
    Nonempty (SourceStageProspectivePerturbation seed.normals seed.tag seed.cornerRhs bases
      (fun z j => (z j : ℝ)) ownCap oldScaleCap pointCap) := by
  let _ : Nonempty (Fin chart.gates.length) := ⟨axes.lower ⟨0, hk⟩⟩
  exact sourceStage_choose_prospective_perturbation _ _ _ bases _ ownCap oldScaleCap pointCap


theorem corner_of_prospective_perturbation
    (axes : SourceStageCapAxes chart data.low data.high)
    {guards : Finset (SourceChamberForm time.toLinearMap.ker)} {T₀ P₀ V M K : ℝ}
    (chamber : SourceStageCommonChamber guards T₀ P₀ V M K)
    (hV : 1 ≤ V) (hM : 1 ≤ M)
    (hguards : sourceVertexGuards (data.cornerSeed time direction hdir).normals
      (data.cornerSeed time direction hdir).forms ⊆ guards)
    (bases : Finset X) (ownCap oldScaleCap pointCap : ℤ)
    (perturb : SourceStageProspectivePerturbation
      (data.cornerSeed time direction hdir).normals (data.cornerSeed time direction hdir).tag
      (data.cornerSeed time direction hdir).cornerRhs bases (fun z j => (z j : ℝ))
      ownCap oldScaleCap pointCap)
    (slots : Finset ι) (clock : ι → ℤ) (d : ι → Fin k → ℤ)
    (stepCap beforeCap mCap boxCap reindexCap : ℤ)
    (hStep : 0 ≤ stepCap) (hBoxCap : 0 ≤ boxCap) (hReindexCap : 0 ≤ reindexCap)
    (hClock : ∀ a ∈ slots, -stepCap ≤ clock a ∧ clock a ≤ 0)
    (hReindex : ∀ a ∈ slots, ∀ i, |d a i| ≤ reindexCap)
    (hBox : ∀ i, -boxCap ≤ (chamber.amplifier : ℤ) * data.low i ∧
      (chamber.amplifier : ℤ) * data.high i ≤ boxCap)
    (hOwnCap : beforeCap + mCap * ((slots.card : ℤ) * stepCap) ≤ ownCap)
    (hOldScale : (chamber.amplifier : ℤ) * mCap ≤ oldScaleCap)
    (hPointCap : mCap * (boxCap + 2 * (slots.card : ℤ) * reindexCap) ≤ pointCap)
    (hOwnReal : (ownCap : ℝ) ≤ V) (hMReal : (mCap : ℝ) ≤ M)
    (good : SourceStageDomain X) (allowed : ℤ → Prop)
    (hgood : ∀ x h m, good x h m → allowed m →
      x ∈ bases ∧
      x ∈ chamber.tube (fun x => time (embed x)) (fun x => sourceChamberPhaseCoordinate time direction hdir (embed x)) ∧
      chamber.survives (fun x => time (embed x)) (fun x => sourceChamberPhaseCoordinate time direction hdir (embed x)) x m ∧
      (-beforeCap ≤ h ∧ h ≤ -1) ∧ 1 ≤ m ∧ m ≤ mCap) :
    let D := data.polarData time direction hdir chamber.amplifier (fun j => (perturb.perturb j : ℝ)) perturb.height
    ∀ S ⊆ slots, ∀ x h m, good x h m → allowed m → D.Corner slots clock d S x h m := by
  dsimp only
  intro S hS x h m hg ha
  obtain ⟨hb, ht, hclear, hh, hm⟩ := hgood x h m hg ha
  let D := data.polarData time direction hdir chamber.amplifier (fun j => (perturb.perturb j : ℝ)) perturb.height
  let H := h + m * sourceStageOffset clock S
  let a : ℤ := (chamber.amplifier : ℤ) * m
  have hm' : 0 ≤ m ∧ m ≤ mCap := ⟨(by norm_num : (0 : ℤ) ≤ 1).trans hm.1, hm.2⟩
  have hh' : -ownCap ≤ H ∧ H ≤ -1 :=
    sourceStage_shifted_own_cap slots clock stepCap beforeCap mCap ownCap
      hStep hClock hOwnCap S hS h m hh hm'
  have hH : H ∈ Finset.Icc (-ownCap) (-1) := Finset.mem_Icc.mpr hh'
  have hA : a ∈ Finset.Icc 0 oldScaleCap := Finset.mem_Icc.mpr
    ⟨mul_nonneg (Nat.cast_nonneg _) hm'.1,
      (mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg _)).trans hOldScale⟩
  have hV' : -V ≤ (H : ℝ) ∧ (H : ℝ) ≤ -1 :=
    ⟨(neg_le_neg hOwnReal).trans (by exact_mod_cast hh'.1), by exact_mod_cast hh'.2⟩
  have hM' : 1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ M :=
    ⟨by exact_mod_cast hm.1, (show (m : ℝ) ≤ (mCap : ℝ) by exact_mod_cast hm.2).trans hMReal⟩
  have hrhs : (data.cornerSeed time direction hdir).cornerRhs x H a =
      fun j => (D.forms j).value (D.time (embed x)) (D.phase (embed x))
        (H : ℝ) ((chamber.amplifier : ℝ) * (m : ℝ)) := by
    funext j
    simp only [SourceFrozenPolarData.cornerRhs, cornerSeed, D, SourceStageContinuedData.polarData,
      SourceStageRawChart.frozenPolarData, a, Int.cast_mul, Int.cast_natCast]
  change D.Corner slots clock d S x h m
  apply clipped_source_frozen_chamber_corner_of_perturbation D.normals D.forms guards hguards
    D.time D.phase (embed x) H m hV hM chamber.amplifier_bounds.1 ht hM' hV'
    (fun g hg hn => chamber.scale_choice hg hn) hclear D.tag (fun z j => (z j : ℝ))
    (sourceStageIntegerBox D.lowScaled D.highScaled m) (fun b => m • d b) slots.powerset S
    (Finset.mem_powerset.mpr hS)
    (∀ f ∈ D.parentMasks, f x H a) perturb.gap_pos D.shift perturb.perturb_small perturb.perturb_sign
    perturb.perturb_slack D.height perturb.height_generic
  · intro z hz j
    have hz' := sourceStage_aligned_point_cap slots d D.lowScaled D.highScaled boxCap reindexCap mCap pointCap
      hBoxCap hReindexCap hBox hReindex hPointCap S hS m hm' z hz
    have hp := perturb.point_margin x hb H hH a hA z hz' j
    rw [hrhs] at hp
    exact hp
  · intro I j
    have hp := perturb.vertex_margin x hb H hH a hA I j
    rw [hrhs] at hp
    exact hp
  · exact data.polarData_isCompact time direction hdir chamber.amplifier _ _ axes _
  · intro z _ hz
    exact data.polarData_raw_support time direction hdir chamber.amplifier _ _ axes x H m z hz

end SourceStageContinuedData

theorem sourceStage_forecast_before_corner_bounds {X : Type*} {outer : Set X} {M U : ℕ}
    {A H : ℤ} (hM : 0 < M) {x : X} {h m : ℤ}
    (hd : sourceStageForecastDomain outer M U A H x h m) :
    (-(U + 2 * M * H : ℤ) ≤ h ∧ h ≤ -1) ∧ 1 ≤ m ∧ m ≤ 2 * M * A := by
  obtain ⟨hlo, hhi, hm, hm'⟩ := sourceStageForecastDomain_bounds hM hd
  exact ⟨⟨by linarith, hhi⟩, by omega, hm'⟩

end Erdos269Proof

end
