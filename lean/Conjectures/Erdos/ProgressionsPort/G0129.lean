import Conjectures.Erdos.ProgressionsPort.G0115
import Conjectures.Erdos.ProgressionsPort.G0125

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CanonicalUnconditionedScalarTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped TensorProduct BigOperators Classical

universe u v

theorem exists_unconditioned_joint_scalar_transfer (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {I : Type u} {V : Type v} {J : Type*}
      [Fintype I] [Fintype J] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      (p epsilon P0 level budget : ℝ),
    2 ≤ p → 0 < epsilon → epsilon ≤ 1 → 0 ≤ P0 → 3 * p + 10 ≤ P0 →
    epsilon⁻¹ ≤ Real.exp P0 → Real.exp (-p) ≤ level → level ≤ 2 →
    (Fintype.card I : ℝ) ≤ p → 2 ≤ Fintype.card J →
    (Fintype.card J : ℝ) ≤ Real.exp P0 →
    (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    ∀ (_k0 : J) (D : ℕ) (anchor parLo parHi : J → ℤ) (hpar : ∀ j, parLo j < parHi j),
    0 < D → (D : ℝ) ≤ Real.exp P0 →
    ∀ (L C B A K c Cwidth : ℝ), 1 ≤ C → 0 ≤ B → 0 ≤ A → 0 ≤ K → 0 < c → 0 ≤ Cwidth →
    C ≤ Real.exp P0 → B ≤ Real.exp P0 → A ≤ Real.exp P0 → K ≤ Real.exp P0 →
    c⁻¹ ≤ Real.exp P0 → Cwidth ≤ Real.exp P0 →
    ∀ (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ),
    (∀ i, H i ≤ 2 * (N i : ℝ)) → (∀ i, (N i : ℝ) ≤ A * H i) →
    (∀ z ∈ translatedIntegerBox lo N, (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    ∀ h : (I → ℤ) → ℂ,
    (∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
    ResidueSliceUpperComparison h g.eval lo N budget level (Real.exp (-budget)) →
    ∀ (R : ℕ) (parMin : ℝ), 0 < parMin →
    (∀ j, parMin ≤ ((parHi j - parLo j : ℤ) : ℝ)) →
    (∀ j, parHi j - parLo j ≤ (R : ℤ)) → (R : ℝ) ≤ Cwidth * parMin → c * L ≤ parMin →
    (∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C) →
    (∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C) →
    ∀ (origin sourceLo sourceHi : Option J × I → ℤ) (_hsource : ∀ z, sourceLo z < sourceHi z),
    (∀ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1 ≤
      K * ((sourceHi z - sourceLo z : ℤ) : ℝ)) →
    (∀ z ∈ Fintype.piFinset (fun i => Finset.Ico (sourceLo i) (sourceHi i)), ∀ i,
      |(z i : ℝ) - (origin i : ℝ)| ≤ smoothPairCoefficientScale (H i.2) L i.1 / 2) →
    (∀ j i, |(sourceLo (some j,i) : ℝ)| ≤ B * H i / L) →
    (∀ j i, |(sourceHi (some j,i) : ℝ)| ≤ B * H i / L) →
    let m := Fintype.card (Option J × I)
    let n := Fintype.card I
    let d := Fintype.card J
    let Z := replacementCommonInputLog m n d P0
    let G := 2 * physicalPairCoefficientLog n d Z + 2
    let U := scalarInitialReferenceInput m n d p P0
    let pref := affineReferenceInput epsilon U
    let common := affineCommonReferenceBudget E epsilon U
    let b := adaptiveAffineCutoff ⌈(pref + 2) ^ E⌉₊ m n epsilon p
      (scalarTransferTail (3 * p)) Z (scalarTransferBaseAccuracy (3 * p)) Z
    let cellLog := scalarTransferCellLog common b p Z U
    let meshLog := scalarMeshLog G (P0 + 1) (scalarTransferAccuracyLog b p Z)
    scalarCombinedLogThreshold n d b p P0 Z G ((pref + 2) ^ E) cellLog meshLog ≤ budget →
    Real.exp budget ≤ L → (∀ i, Real.exp budget * L ^ (d + 1) ≤ H i) →
    ∀ (bases : Finset (I → ℤ)) (hbases : bases.Nonempty)
      (width : Option J × I → ℝ) (hwidth : ∀ z, 0 < width z)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z),
    (∀ z : J × I, 8 * (probabilityProfileLipschitz : ℝ) ≤ width (some z.1,z.2)) →
    ∀ _hframe : ∀ z : bases × rectangularWeightIndices 0 width 1, ∀ t,
      jointIntegerFrame (z.1.val,z.2.val) t.1 t.2 ∈ Finset.Ico (sourceLo t) (sourceHi t),
    ((∏ t, ((sourceHi t - sourceLo t : ℤ) : ℝ)) *
      ((bases.card : ℝ)⁻¹ * ∏ t : J × I, 2 / width (some t.1,t.2))) ≤ Real.exp p →
    (selectedJointReference bases hbases (fun _ : I => 1) {0} width hwidth hZ).eventProbability
      (fun z => Real.exp (-p) <
      (integerBoxUniformWeights parLo parHi hpar).mean (fun t =>
        realZeroExtendFinset (translatedIntegerBox lo N) (fun z => (h z).re)
          (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
        (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox lo N) (fun z => (g.eval z).re)
          (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-p) := by
  obtain ⟨E, hE, htransfer⟩ := exists_niltest_threshold_scalar_transfer.{u,v} s
  refine ⟨E, hE, ?_⟩
  intro I V J _ _ _ _ _ _ _ _ d0 nilmanifold p epsilon P0 level budget
    hp hepsilon hepsilon1 hP0 htarget hepsInv hlower hlevel hnP hJ hJlog hprofile g hcomplexity
    k0 D anchor parLo parHi hpar hD hDlog L C B A K c Cwidth hC hB hA hK hc hCwidth
    hClog hBlog hAlog hKlog hcinv hWidthlog lo N H hupper hratio hunit h hh hnoincrement
    R parMin hparMin hparSide hparWidth hwidthRatio hrelative hleft hright
    origin sourceLo sourceHi hsource hwinScale hW hsourceLo hsourceHi
    m n d Z G U pref common b cellLog meshLog hbudget hLexp hHexp
    bases hbases width hwidth hZ hscale hframe hframeBudget
  let reference := selectedJointReference bases hbases (fun _ : I => 1) {0} width hwidth hZ
  let frame := selectedJointFrameBoxMap bases width sourceLo sourceHi hframe
  have hdom := selectedJointReference_frame_box_domination bases hbases width hwidth hZ hscale
    sourceLo sourceHi hsource hframe hframeBudget
  have htail := htransfer nilmanifold p epsilon P0 level budget
    hp hepsilon hepsilon1 hP0 htarget hepsInv hlower hlevel hnP hJ hJlog hprofile g hcomplexity
    k0 D anchor parLo parHi hpar hD hDlog L C B A K c Cwidth hC hB hA hK hc hCwidth
    hClog hBlog hAlog hKlog hcinv hWidthlog lo N H hupper hratio hunit h hh hnoincrement
    R parMin hparMin hparSide hparWidth hwidthRatio hrelative hleft hright
    origin sourceLo sourceHi hsource hwinScale hW hsourceLo hsourceHi
    hbudget hLexp hHexp (reference.fiberLaw frame) hdom
  dsimp only [reference, frame] at htail
  rw [selectedJointReference_frame_box_eventProbability] at htail
  exact htail

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped TensorProduct BigOperators Classical

universe u v

theorem exists_unconditioned_trimmed_scalar_transfer (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {I : Type u} {V : Type v} {J : Type*}
      [Fintype I] [Fintype J] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      (p epsilon P0 level budget : ℝ),
    2 ≤ p → 0 < epsilon → epsilon ≤ 1 → 0 ≤ P0 → 3 * p + 10 ≤ P0 →
    epsilon⁻¹ ≤ Real.exp P0 → Real.exp (-p) ≤ level → level ≤ 2 →
    (Fintype.card I : ℝ) ≤ p → 2 ≤ Fintype.card J →
    (Fintype.card J : ℝ) ≤ Real.exp P0 →
    (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    ∀ (_k0 : J) (D : ℕ) (anchor parLo parHi : J → ℤ) (hpar : ∀ j, parLo j < parHi j),
    0 < D → (D : ℝ) ≤ Real.exp P0 →
    ∀ (L C B A K c Cwidth : ℝ), 1 ≤ C → 0 ≤ B → 0 ≤ A → 0 ≤ K → 0 < c → 0 ≤ Cwidth →
    C ≤ Real.exp P0 → B ≤ Real.exp P0 → A ≤ Real.exp P0 → K ≤ Real.exp P0 →
    c⁻¹ ≤ Real.exp P0 → Cwidth ≤ Real.exp P0 →
    ∀ (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ),
    (∀ i, H i ≤ 2 * (N i : ℝ)) → (∀ i, (N i : ℝ) ≤ A * H i) →
    (∀ z ∈ translatedIntegerBox lo N, (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    ∀ h : (I → ℤ) → ℂ,
    (∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
    ResidueSliceUpperComparison h g.eval lo N budget level (Real.exp (-budget)) →
    ∀ (R : ℕ) (parMin : ℝ), 0 < parMin →
    (∀ j, parMin ≤ ((parHi j - parLo j : ℤ) : ℝ)) →
    (∀ j, parHi j - parLo j ≤ (R : ℤ)) → (R : ℝ) ≤ Cwidth * parMin → c * L ≤ parMin →
    (∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C) →
    (∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C) →
    ∀ (width : Option J × I → ℝ) (hwidth : ∀ z, 0 < width z)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (margin : I → ℕ) (hmargin : ∀ i, 2 * margin i < N i),
    (∑ i, 2 * (margin i : ℝ) / N i) ≤ 1 / 2 →
    (∀ i, width (none,i) ≤ (margin i : ℝ)) →
    (∀ z : J × I, 8 * (probabilityProfileLipschitz : ℝ) ≤ width (some z.1,z.2)) →
    4 * ((Fintype.card (J × I) : ℝ) + 1) ≤ p →
    let sourceLo := jointFrameSourceLo width
    let sourceHi := jointFrameSourceHi N width
    ∀ (origin : Option J × I → ℤ),
    (∀ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1 ≤
      K * ((sourceHi z - sourceLo z : ℤ) : ℝ)) →
    (∀ z ∈ Fintype.piFinset (fun i => Finset.Ico (sourceLo i) (sourceHi i)), ∀ i,
      |(z i : ℝ) - (origin i : ℝ)| ≤ smoothPairCoefficientScale (H i.2) L i.1 / 2) →
    (∀ j i, |(sourceLo (some j,i) : ℝ)| ≤ B * H i / L) →
    (∀ j i, |(sourceHi (some j,i) : ℝ)| ≤ B * H i / L) →
    let m := Fintype.card (Option J × I)
    let n := Fintype.card I
    let d := Fintype.card J
    let Z := replacementCommonInputLog m n d P0
    let G := 2 * physicalPairCoefficientLog n d Z + 2
    let U := scalarInitialReferenceInput m n d p P0
    let pref := affineReferenceInput epsilon U
    let common := affineCommonReferenceBudget E epsilon U
    let b := adaptiveAffineCutoff ⌈(pref + 2) ^ E⌉₊ m n epsilon p
      (scalarTransferTail (3 * p)) Z (scalarTransferBaseAccuracy (3 * p)) Z
    let cellLog := scalarTransferCellLog common b p Z U
    let meshLog := scalarMeshLog G (P0 + 1) (scalarTransferAccuracyLog b p Z)
    scalarCombinedLogThreshold n d b p P0 Z G ((pref + 2) ^ E) cellLog meshLog ≤ budget →
    Real.exp budget ≤ L → (∀ i, Real.exp budget * L ^ (d + 1) ≤ H i) →
    (selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
      (fun z => Real.exp (-p) <
      (integerBoxUniformWeights parLo parHi hpar).mean (fun t =>
        realZeroExtendFinset (translatedIntegerBox lo N) (fun z => (h z).re)
          (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
        (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox lo N) (fun z => (g.eval z).re)
          (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-p) := by
  obtain ⟨E, hE, htransfer⟩ := exists_unconditioned_joint_scalar_transfer.{u,v} s
  refine ⟨E, hE, ?_⟩
  intro I V J _ _ _ _ _ _ _ _ d0 nilmanifold p epsilon P0 level budget
    hp hepsilon hepsilon1 hP0 htarget hepsInv hlower hlevel hnP hJ hJlog hprofile g hcomplexity
    k0 D anchor parLo parHi hpar hD hDlog L C B A K c Cwidth hC hB hA hK hc hCwidth
    hClog hBlog hAlog hKlog hcinv hWidthlog lo N H hupper hratio hunit h hh hnoincrement
    R parMin hparMin hparSide hparWidth hwidthRatio hrelative hleft hright
    width hwidth hZ margin hmargin hloss hroot hscale hpDim sourceLo sourceHi origin
    hwinScale hW hsourceLo hsourceHi
    m n d Z G U pref common b cellLog meshLog hbudget hLexp hHexp
  have hN (i : I) : 0 < N i := by have := hmargin i; omega
  have hsource : ∀ z, sourceLo z < sourceHi z :=
    jointFrameSource_nonempty N hN width (fun z => (hwidth z).le)
  have hframe := jointIntegerFrame_mem_sourceBox N margin (fun i => (hmargin i).le) width hroot
  have hwidthOne (z : J × I) : (1 : ℝ) ≤ width (some z.1,z.2) := by
    have hprofileOne : (1 : ℝ) ≤ (probabilityProfileLipschitz : ℝ) := by
      exact_mod_cast probabilityProfileLipschitz_one_le
    have hz := hscale z
    linarith
  have hframeBudget := jointFrameSource_volume_cap_le_exp N margin hmargin hloss width hwidthOne hpDim
  exact htransfer nilmanifold p epsilon P0 level budget
    hp hepsilon hepsilon1 hP0 htarget hepsInv hlower hlevel hnP hJ hJlog hprofile g hcomplexity
    k0 D anchor parLo parHi hpar hD hDlog L C B A K c Cwidth hC hB hA hK hc hCwidth
    hClog hBlog hAlog hKlog hcinv hWidthlog lo N H hupper hratio hunit h hh hnoincrement
    R parMin hparMin hparSide hparWidth hwidthRatio hrelative hleft hright
    origin sourceLo sourceHi hsource hwinScale hW hsourceLo hsourceHi
    hbudget hLexp hHexp (trimmedIntegerBox N margin) (trimmedIntegerBox_nonempty N margin hmargin)
    width hwidth hZ hscale hframe hframeBudget

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped TensorProduct BigOperators Classical

universe u v

theorem exists_unconditioned_trimmed_threshold_transfer (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {I : Type u} {V : Type v} {J : Type*}
      [Fintype I] [Fintype J] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      (p epsilon P0 level budget : ℝ),
    2 ≤ p → 0 < epsilon → epsilon ≤ 1 → 0 ≤ P0 → 3 * p + 10 ≤ P0 →
    epsilon⁻¹ ≤ Real.exp P0 → Real.exp (-p) ≤ level → level ≤ 2 →
    (Fintype.card I : ℝ) ≤ p → 2 ≤ Fintype.card J →
    (Fintype.card J : ℝ) ≤ Real.exp P0 →
    (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    ∀ (_k0 : J) (D : ℕ) (anchor parLo parHi : J → ℤ) (hpar : ∀ j, parLo j < parHi j),
    0 < D → (D : ℝ) ≤ Real.exp P0 →
    ∀ (L C B A K c Cwidth : ℝ), 1 ≤ C → 0 ≤ B → 0 ≤ A → 0 ≤ K → 0 < c → 0 ≤ Cwidth →
    C ≤ Real.exp P0 → B ≤ Real.exp P0 → A ≤ Real.exp P0 → K ≤ Real.exp P0 →
    c⁻¹ ≤ Real.exp P0 → Cwidth ≤ Real.exp P0 →
    ∀ (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ),
    (∀ i, H i ≤ 2 * (N i : ℝ)) → (∀ i, (N i : ℝ) ≤ A * H i) →
    (∀ z ∈ translatedIntegerBox lo N, (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    ∀ h : (I → ℤ) → ℂ,
    (∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
    ResidueSliceUpperComparison h g.eval lo N budget level (Real.exp (-budget)) →
    ∀ (R : ℕ) (parMin : ℝ), 0 < parMin →
    (∀ j, parMin ≤ ((parHi j - parLo j : ℤ) : ℝ)) →
    (∀ j, parHi j - parLo j ≤ (R : ℤ)) → (R : ℝ) ≤ Cwidth * parMin → c * L ≤ parMin →
    (∀ j, |((anchor j + (D : ℤ) * parLo j : ℤ) : ℝ) / L| ≤ C) →
    (∀ j, |((anchor j + (D : ℤ) * parHi j : ℤ) : ℝ) / L| ≤ C) →
    ∀ (width : Option J × I → ℝ) (hwidth : ∀ z, 0 < width z)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (margin : I → ℕ) (hmargin : ∀ i, 2 * margin i < N i),
    (∑ i, 2 * (margin i : ℝ) / N i) ≤ 1 / 2 →
    (∀ i, width (none,i) ≤ (margin i : ℝ)) →
    (∀ z : J × I, 8 * (probabilityProfileLipschitz : ℝ) ≤ width (some z.1,z.2)) →
    4 * ((Fintype.card (J × I) : ℝ) + 1) ≤ p →
    let sourceLo := jointFrameSourceLo width
    let sourceHi := jointFrameSourceHi N width
    ∀ (origin : Option J × I → ℤ),
    (∀ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1 ≤
      K * ((sourceHi z - sourceLo z : ℤ) : ℝ)) →
    (∀ z ∈ Fintype.piFinset (fun i => Finset.Ico (sourceLo i) (sourceHi i)), ∀ i,
      |(z i : ℝ) - (origin i : ℝ)| ≤ smoothPairCoefficientScale (H i.2) L i.1 / 2) →
    (∀ j i, |(sourceLo (some j,i) : ℝ)| ≤ B * H i / L) →
    (∀ j i, |(sourceHi (some j,i) : ℝ)| ≤ B * H i / L) →
    scalarInitialThreshold E (Fintype.card (Option J × I)) (Fintype.card I)
      (Fintype.card J) epsilon p P0 ≤ budget →
    Real.exp budget ≤ L → (∀ i, Real.exp budget * L ^ (Fintype.card J + 1) ≤ H i) →
    (selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
      (fun z => Real.exp (-p) <
      (integerBoxUniformWeights parLo parHi hpar).mean (fun t =>
        realZeroExtendFinset (translatedIntegerBox lo N) (fun z => (h z).re)
          (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
        (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox lo N) (fun z => (g.eval z).re)
          (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-p) := by
  obtain ⟨E, hE, htransfer⟩ := exists_unconditioned_trimmed_scalar_transfer.{u,v} s
  refine ⟨E, hE, ?_⟩
  intro I V J _ _ _ _ _ _ _ _ d0 nilmanifold p epsilon P0 level budget
    hp hepsilon hepsilon1 hP0 htarget hepsInv hlower hlevel hnP hJ hJlog hprofile g hcomplexity
    k0 D anchor parLo parHi hpar hD hDlog L C B A K c Cwidth hC hB hA hK hc hCwidth
    hClog hBlog hAlog hKlog hcinv hWidthlog lo N H hupper hratio hunit h hh hnoincrement
    R parMin hparMin hparSide hparWidth hwidthRatio hrelative hleft hright
    width hwidth hZ margin hmargin hloss hroot hscale hpDim sourceLo sourceHi origin
    hwinScale hW hsourceLo hsourceHi
    hbudget hLexp hHexp
  exact htransfer nilmanifold p epsilon P0 level budget
    hp hepsilon hepsilon1 hP0 htarget hepsInv hlower hlevel hnP hJ hJlog hprofile g hcomplexity
    k0 D anchor parLo parHi hpar hD hDlog L C B A K c Cwidth hC hB hA hK hc hCwidth
    hClog hBlog hAlog hKlog hcinv hWidthlog lo N H hupper hratio hunit h hh hnoincrement
    R parMin hparMin hparSide hparWidth hwidthRatio hrelative hleft hright
    width hwidth hZ margin hmargin hloss hroot hscale hpDim
    origin hwinScale hW hsourceLo hsourceHi hbudget hLexp hHexp

end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v
noncomputable section
local instance canonicalScalarTailFinDecidableEq (n : ℕ) : DecidableEq (Fin n) :=
  Classical.decEq _

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox

theorem exists_canonicalScalarTailApplication (s d : ℕ) (hd : 2 ≤ d) :
    ∃ E : ℕ, 2 ≤ E ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      (p epsilon P0 level budget σ : ℝ),
    2 ≤ p → 0 < epsilon → epsilon ≤ 1 → 0 ≤ P0 → 3 * p + 10 ≤ P0 →
    epsilon⁻¹ ≤ Real.exp P0 → Real.exp (-p) ≤ level → level ≤ 2 →
    (Fintype.card I : ℝ) ≤ p →
    (d : ℝ) ≤ Real.exp P0 → (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 →
    0 < σ → σ ≤ 1 →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    τ⁻¹ ≤ Real.exp P0 → canonicalJointFrameWindowConstant d τ ≤ Real.exp P0 →
    4 * ((Fintype.card (Fin d × I) : ℝ) + 1) ≤ p →
    0 ≤ budget →
    scalarInitialThreshold E (Fintype.card (Option (Fin d) × I))
      (Fintype.card I) d epsilon p P0 ≤ budget →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let L := Real.exp budget
    ∀ (parameters : Fin d → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ 2 * L) →
    ∀ (N : I → ℕ),
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := Fin d) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∀ (data : CanonicalScalarGeometryData d L Wsite τ parameters N),
    ∀ h : (I → ℤ) → ℂ,
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin data.hmargin) (fun _ : I => 1) {0}
          width data.hwidth data.hZ).eventProbability
        (fun z => Real.exp (-p) <
          (integerBoxUniformWeights (fun _ : Fin d => (0 : ℤ)) (fun j => (parameters j : ℤ)) data.hparam).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-p) := by
  let E := Classical.choose (exists_unconditioned_trimmed_threshold_transfer.{u,v} s)
  have hE : 2 ≤ E := (Classical.choose_spec
    (exists_unconditioned_trimmed_threshold_transfer.{u,v} s)).1
  refine ⟨E, hE, ?_⟩
  intro I V _ _ _ _ _ _ _ d0 nilmanifold p epsilon P0 level budget σ
    hp hepsilon hepsilon1 hP0 htargetP0 hepsP0 hlevel hlevel2 hnTarget hdP0 hprofile
    hσ hσ1 τ hτP0 hKP0 hframeDim hbudget0 hbudget g hg L parameters hlo hhi
    N hunit Wsite width margin data
  have hτ := data.hτ
  have hτ1 := data.hτ1
  have hbox := data.parameterBox
  have hparam := data.hparam
  have hLpos := hbox.2.1
  have hparSide := hbox.2.2.1
  have hparRadius := hbox.2.2.2.1
  have hrad := hbox.2.2.2.2.1
  have hrelative := hbox.2.2.2.2.2.1
  have hleft := hbox.2.2.2.2.2.2.1
  have hright := hbox.2.2.2.2.2.2.2.1
  have hwidth := data.hwidth
  have hmargin := data.hmargin
  have hZ := data.hZ
  intro h hh hupper
  as_aux_lemma =>
    have hboxGeometry := data.sourceGeometry
    have hroot := data.hroot
    have hloss := data.hloss
    have hscale := data.hscale
    have hPone : (1 : ℝ) ≤ Real.exp P0 := Real.one_le_exp_iff.mpr hP0
    have hPthree : (3 : ℝ) ≤ Real.exp P0 := by linarith only [htargetP0, hp, Real.add_one_le_exp P0]
    have htwoP0 : (2 : ℝ) ≤ Real.exp P0 := (by norm_num : (2 : ℝ) ≤ 3).trans hPthree
    have hK0 : 0 ≤ canonicalJointFrameWindowConstant d τ :=
      (by norm_num : (0 : ℝ) ≤ 2).trans (canonicalJointFrameWindowConstant_two_le d hτ hτ1)
    have htail := (Classical.choose_spec
      (exists_unconditioned_trimmed_threshold_transfer.{u,v} s)).2 nilmanifold p epsilon P0 level budget hp hepsilon hepsilon1 hP0
      htargetP0 hepsP0 hlevel hlevel2
      hnTarget (by simpa using hd) (by simpa only [Fintype.card_fin] using hdP0) hprofile
      g hg (⟨0, by omega⟩ : Fin d) 1 0 0 (fun j => (parameters j : ℤ)) hparam
      (by decide) (by simpa using hPone)
      L 2 1 1 (canonicalJointFrameWindowConstant d τ) 1 3
      (by norm_num) (by norm_num) (by norm_num) hK0 (by norm_num) (by norm_num)
      htwoP0 hPone hPone hKP0 (by simpa using hPone) hPthree
      0 N (fun i => 2 * (N i : ℝ)) (fun _ => le_rfl)
      (fun i => by nlinarith only [Nat.cast_nonneg (α := ℝ) (N i)]) hunit h hh hupper
      (canonicalScalarParameterRadius L) L hLpos hparSide hparRadius hrad hrelative
      (fun _ => by simpa only [Pi.zero_apply, mul_zero, add_zero, Int.cast_zero] using hleft)
      (fun j => by simpa using hright j)
      width hwidth hZ margin hmargin hloss hroot
      (fun z => by simpa only [residueProfileWidth, Nat.cast_one, div_one] using hscale (some z.1,z.2))
      hframeDim 0 hboxGeometry.1 (by simpa only [Fintype.mem_piFinset, Pi.zero_apply, width, Wsite, τ, L] using hboxGeometry.2.1)
      (fun j i => by simpa only [one_mul] using hboxGeometry.2.2.1 j i)
      (fun j i => by simpa only [one_mul] using hboxGeometry.2.2.2 j i)
      (by simpa only [Fintype.card_fin] using hbudget) le_rfl
      (by simpa only [Fintype.card_fin] using data.physicalSize)
    simp only [Pi.zero_apply, zero_add, Nat.cast_one, one_mul] at htail
    exact htail

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v
noncomputable section
local instance comparableScalarSliceFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox

theorem exists_comparableScalarSliceGeometryTransfer (s d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r) :
    ∃ E : ℕ, 2 ≤ E ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      (p epsilon P0 level budget σ density : ℝ),
    2 ≤ p → 0 < epsilon → epsilon ≤ 1 → 0 ≤ P0 → 3 * p + 10 ≤ P0 →
    epsilon⁻¹ ≤ Real.exp P0 → Real.exp (-p) ≤ level → level ≤ 2 →
    (Fintype.card I : ℝ) ≤ p →
    ((r*d : ℕ) : ℝ) ≤ Real.exp P0 → 2 * (r : ℝ) ≤ Real.exp P0 → (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 →
    0 < density → (density / 2)⁻¹ ≤ Real.exp P0 →
    4 * (r : ℝ) / density ≤ Real.exp P0 →
    0 < σ → σ ≤ 1 →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    τ⁻¹ ≤ Real.exp P0 → canonicalJointFrameWindowConstant (r*d) τ ≤ Real.exp P0 →
    4 * ((Fintype.card (Fin d × I) : ℝ) + 1) ≤ p →
    0 ≤ budget →
    scalarInitialThreshold E (Fintype.card (Option (Fin d) × I))
      (Fintype.card I) d epsilon p P0 ≤ budget →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let L := Real.exp budget
    ∀ (parameters : Fin d → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ (r : ℝ) * L) →
    ∀ (q : ℕ) (S : ResidueBoxSlice parameters q),
      0 < q → (q : ℝ) ≤ Real.exp P0 → 4 ≤ density * L →
      (∀ j, density * L / 2 ≤ (S.length j : ℝ)) →
    ∀ (N : I → ℕ), (∀ i, Real.exp ((((r*d : ℕ) : ℝ) + 4) * (budget + P0 + 20)) ≤ (N i : ℝ)) →
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := Fin d) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (hparam : ∀ j : Fin d, (0 : ℤ) < S.length j),
    ∀ h : (I → ℤ) → ℂ,
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
        (fun z => Real.exp (-p) <
          (integerBoxUniformWeights (fun _ : Fin d => (0 : ℤ)) (fun j => (S.length j : ℤ)) hparam).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => (S.start j : ℤ) + (q : ℤ) * (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => (S.start j : ℤ) + (q : ℤ) * (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-p) := by
  let E := Classical.choose (exists_unconditioned_trimmed_threshold_transfer.{u,v} s)
  have hE : 2 ≤ E := (Classical.choose_spec
    (exists_unconditioned_trimmed_threshold_transfer.{u,v} s)).1
  refine ⟨E, hE, ?_⟩
  intro I V _ _ _ _ _ _ _ d0 nilmanifold p epsilon P0 level budget σ density
    hp hepsilon hepsilon1 hP0 htargetP0 hepsP0 hlevel hlevel2 hnTarget hDP0 hratioP0 hprofile
    hdensity hdensityP0 hwidthP0 hσ hσ1 τ hτP0 hKP0 hframeDim hbudget0 hbudget
    g hg L parameters hlo hhi q S hq hqP0 hlong hlength N hN hunit Wsite width margin
  have data := comparableScalarGeometryData d r hd hr hP0 hbudget0 hDP0 hprofile hσ hσ1 hτP0
    parameters hlo hhi N hN
  have hratio : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  obtain ⟨hparam, hparMin, hparSide, hparWidth, hwidthRatio, hrelative, hleft, hright⟩ :=
    S.comparableScalarSliceParameterBox_bounds hq data.hL hdensity hratio hlong hhi hlength
  refine ⟨data.hwidth, data.hmargin, data.hZ, hparam, ?_⟩
  intro h hh hupper
  have hPone : (1 : ℝ) ≤ Real.exp P0 := Real.one_le_exp_iff.mpr hP0
  have hdD : d ≤ r*d := by have hh := Nat.mul_le_mul_right d hr; omega
  have hdP0 : (d : ℝ) ≤ Real.exp P0 :=
    (show (d : ℝ) ≤ ((r*d : ℕ) : ℝ) by exact_mod_cast hdD).trans hDP0
  have hK0 : 0 ≤ canonicalJointFrameWindowConstant (r*d) τ :=
    (by norm_num : (0 : ℝ) ≤ 2).trans
      (canonicalJointFrameWindowConstant_two_le (r*d) data.hτ data.hτ1)
  have htail := (Classical.choose_spec
    (exists_unconditioned_trimmed_threshold_transfer.{u,v} s)).2 nilmanifold p epsilon P0 level budget
    hp hepsilon hepsilon1 hP0 htargetP0 hepsP0 hlevel hlevel2
    hnTarget (by simpa using hd) (by simpa only [Fintype.card_fin] using hdP0) hprofile
    g hg (⟨0, by omega⟩ : Fin d) q (fun j => (S.start j : ℤ)) 0
    (fun j => (S.length j : ℤ)) hparam hq hqP0
    L (2 * (r : ℝ)) 1 1 (canonicalJointFrameWindowConstant (r*d) τ)
    (density / 2) (4 * (r : ℝ) / density)
    (by linarith) (by norm_num) (by norm_num) hK0 (by positivity) (by positivity)
    hratioP0 hPone hPone hKP0 hdensityP0 hwidthP0
    0 N (fun i => 2 * (N i : ℝ)) (fun _ => le_rfl)
    (fun i => by nlinarith only [Nat.cast_nonneg (α := ℝ) (N i)]) hunit h hh hupper
    ⌈(r : ℝ) * L⌉₊ (density * L / 2) hparMin hparSide hparWidth hwidthRatio hrelative
    hleft hright width data.hwidth data.hZ margin data.hmargin data.hloss data.hroot
    (fun z => by simpa only [residueProfileWidth, Nat.cast_one, div_one]
      using data.hscale (some z.1,z.2)) hframeDim 0
    data.sourceGeometry.1
    (by simpa only [Fintype.mem_piFinset, Pi.zero_apply, width, Wsite, τ, L]
      using data.sourceGeometry.2.1)
    (fun j i => by simpa only [one_mul] using data.sourceGeometry.2.2.1 j i)
    (fun j i => by simpa only [one_mul] using data.sourceGeometry.2.2.2 j i)
    (by simpa only [Fintype.card_fin] using hbudget) le_rfl
    (by simpa only [Fintype.card_fin] using data.physicalSize)
  exact htail

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v
noncomputable section
local instance classicalFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox

theorem exists_comparableScalarTailApplication (s d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r) :
    ∃ E : ℕ, 2 ≤ E ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      (p epsilon P0 level budget σ : ℝ),
    2 ≤ p → 0 < epsilon → epsilon ≤ 1 → 0 ≤ P0 → 3 * p + 10 ≤ P0 →
    epsilon⁻¹ ≤ Real.exp P0 → Real.exp (-p) ≤ level → level ≤ 2 →
    (Fintype.card I : ℝ) ≤ p →
    ((r*d : ℕ) : ℝ) ≤ Real.exp P0 → ((r : ℝ) + 1) ≤ Real.exp P0 → (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 →
    0 < σ → σ ≤ 1 →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    τ⁻¹ ≤ Real.exp P0 → canonicalJointFrameWindowConstant (r*d) τ ≤ Real.exp P0 →
    4 * ((Fintype.card (Fin d × I) : ℝ) + 1) ≤ p →
    0 ≤ budget →
    scalarInitialThreshold E (Fintype.card (Option (Fin d) × I))
      (Fintype.card I) d epsilon p P0 ≤ budget →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let L := Real.exp budget
    ∀ (parameters : Fin d → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ (r : ℝ) * L) →
    ∀ (N : I → ℕ),
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := Fin d) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∀ (data : ComparableScalarGeometryData d r L Wsite τ parameters N),
    ∀ h : (I → ℤ) → ℂ,
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin data.hmargin) (fun _ : I => 1) {0}
          width data.hwidth data.hZ).eventProbability
        (fun z => Real.exp (-p) <
          (integerBoxUniformWeights (fun _ : Fin d => (0 : ℤ)) (fun j => (parameters j : ℤ)) data.hparam).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-p) := by
  let E := Classical.choose (exists_unconditioned_trimmed_threshold_transfer.{u,v} s)
  have hE : 2 ≤ E := (Classical.choose_spec
    (exists_unconditioned_trimmed_threshold_transfer.{u,v} s)).1
  refine ⟨E, hE, ?_⟩
  intro I V _ _ _ _ _ _ _ d0 nilmanifold p epsilon P0 level budget σ
    hp hepsilon hepsilon1 hP0 htargetP0 hepsP0 hlevel hlevel2 hnTarget hDP0 hrPlusOneP0 hprofile
    hσ hσ1 τ hτP0 hKP0 hframeDim hbudget0 hbudget g hg L parameters hlo hhi
    N hunit Wsite width margin data
  have hτ := data.hτ
  have hτ1 := data.hτ1
  have hbox := data.parameterBox
  have hparam := data.hparam
  have hLpos := hbox.2.1
  have hparSide := hbox.2.2.1
  have hparRadius := hbox.2.2.2.1
  have hrad := hbox.2.2.2.2.1
  have hrelative := hbox.2.2.2.2.2.1
  have hleft := hbox.2.2.2.2.2.2.1
  have hright := hbox.2.2.2.2.2.2.2.1
  have hwidth := data.hwidth
  have hmargin := data.hmargin
  have hZ := data.hZ
  intro h hh hupper
  have hboxGeometry := data.sourceGeometry
  have hroot := data.hroot
  have hloss := data.hloss
  have hscale := data.hscale
  have hPone : (1 : ℝ) ≤ Real.exp P0 := Real.one_le_exp_iff.mpr hP0
  have hdD : d ≤ r*d := by have hh := Nat.mul_le_mul_right d hr; omega
  have hdP0 : (d : ℝ) ≤ Real.exp P0 := (show (d : ℝ) ≤ ((r*d : ℕ) : ℝ) by exact_mod_cast hdD).trans hDP0
  have hrP0 : (r : ℝ) ≤ Real.exp P0 := (le_add_of_nonneg_right zero_le_one).trans hrPlusOneP0
  have hPthree : (3 : ℝ) ≤ Real.exp P0 := by linarith only [htargetP0, hp, Real.add_one_le_exp P0]
  have htwoP0 : (2 : ℝ) ≤ Real.exp P0 := (by norm_num : (2 : ℝ) ≤ 3).trans hPthree
  have hK0 : 0 ≤ canonicalJointFrameWindowConstant (r*d) τ :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (canonicalJointFrameWindowConstant_two_le (r*d) hτ hτ1)
  have htail := (Classical.choose_spec
    (exists_unconditioned_trimmed_threshold_transfer.{u,v} s)).2 nilmanifold p epsilon P0 level budget hp hepsilon hepsilon1 hP0
    htargetP0 hepsP0 hlevel hlevel2
    hnTarget (by simpa using hd) (by simpa only [Fintype.card_fin] using hdP0) hprofile
    g hg (⟨0, by omega⟩ : Fin d) 1 0 0 (fun j => (parameters j : ℤ)) hparam
    (by decide) (by simpa using hPone)
    L (r : ℝ) 1 1 (canonicalJointFrameWindowConstant (r*d) τ) 1 ((r : ℝ)+1)
    (by exact_mod_cast (show 1 ≤ r by omega)) (by norm_num) (by norm_num) hK0 (by norm_num) (by positivity)
    hrP0 hPone hPone hKP0 (by simpa using hPone) hrPlusOneP0
    0 N (fun i => 2 * (N i : ℝ)) (fun _ => le_rfl)
    (fun i => by nlinarith only [Nat.cast_nonneg (α := ℝ) (N i)]) hunit h hh hupper
    (comparableScalarParameterRadius (r : ℝ) L) L hLpos hparSide hparRadius hrad hrelative
    (fun _ => by simpa only [Pi.zero_apply, mul_zero, add_zero, Int.cast_zero] using hleft)
    (fun j => by simpa using hright j)
    width hwidth hZ margin hmargin hloss hroot
    (fun z => by simpa only [residueProfileWidth, Nat.cast_one, div_one] using hscale (some z.1,z.2))
    hframeDim 0 hboxGeometry.1 (by simpa only [Fintype.mem_piFinset, Pi.zero_apply, width, Wsite, τ, L] using hboxGeometry.2.1)
    (fun j i => by simpa only [one_mul] using hboxGeometry.2.2.1 j i)
    (fun j i => by simpa only [one_mul] using hboxGeometry.2.2.2 j i)
    (by simpa only [Fintype.card_fin] using hbudget) le_rfl
    (by simpa only [Fintype.card_fin] using data.physicalSize)
  simp only [Pi.zero_apply, zero_add, Nat.cast_one, one_mul] at htail
  exact htail

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v
noncomputable section
local instance canonicalScalarGeometryTransferFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

theorem exists_canonicalScalarGeometryTransfer (s d : ℕ) (hd : 2 ≤ d) :
    ∃ E : ℕ, 2 ≤ E ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      (p epsilon P0 level budget σ : ℝ),
    2 ≤ p → 0 < epsilon → epsilon ≤ 1 → 0 ≤ P0 → 3 * p + 10 ≤ P0 →
    epsilon⁻¹ ≤ Real.exp P0 → Real.exp (-p) ≤ level → level ≤ 2 →
    (Fintype.card I : ℝ) ≤ p →
    (d : ℝ) ≤ Real.exp P0 → (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 →
    0 < σ → σ ≤ 1 →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    τ⁻¹ ≤ Real.exp P0 → canonicalJointFrameWindowConstant d τ ≤ Real.exp P0 →
    4 * ((Fintype.card (Fin d × I) : ℝ) + 1) ≤ p →
    0 ≤ budget →
    scalarInitialThreshold E (Fintype.card (Option (Fin d) × I))
      (Fintype.card I) d epsilon p P0 ≤ budget →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let L := Real.exp budget
    ∀ (parameters : Fin d → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ 2 * L) →
    ∀ (N : I → ℕ), (∀ i, Real.exp (((d : ℝ) + 4) * (budget + P0 + 20)) ≤ (N i : ℝ)) →
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := Fin d) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (hparam : ∀ j : Fin d, (0 : ℤ) < parameters j),
    ∀ h : (I → ℤ) → ℂ,
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
        (fun z => Real.exp (-p) <
          (integerBoxUniformWeights (fun _ : Fin d => (0 : ℤ)) (fun j => (parameters j : ℤ)) hparam).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-p) := by
  obtain ⟨E, hE, happly⟩ := exists_canonicalScalarTailApplication.{u,v} s d hd
  refine ⟨E, hE, ?_⟩
  intro I V _ _ _ _ _ _ _ d0 nilmanifold p epsilon P0 level budget σ
    hp hepsilon hepsilon1 hP0 htargetP0 hepsP0 hlevel hlevel2 hnTarget hdP0 hprofile
    hσ hσ1 τ hτP0 hKP0 hframeDim hbudget0 hbudget g hg L parameters hlo hhi
    N hN hunit Wsite width margin
  have data := canonicalScalarGeometryData d hd hP0 hbudget0 hdP0 hprofile hσ hσ1 hτP0
    parameters hlo hhi N hN
  refine ⟨data.hwidth, data.hmargin, data.hZ, data.hparam, ?_⟩
  exact happly nilmanifold p epsilon P0 level budget σ hp hepsilon hepsilon1 hP0
    htargetP0 hepsP0 hlevel hlevel2 hnTarget hdP0 hprofile hσ hσ1 hτP0 hKP0
    hframeDim hbudget0 hbudget g hg parameters hlo hhi N hunit data

end
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical TensorProduct
universe u v
noncomputable section

local instance canonicalUnconditionedScalarFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

attribute [local irreducible] integerBoxUniformWeights selectedJointReference trimmedIntegerBox
  scalarInitialThreshold Fintype.card

def CanonicalUnconditionedScalarTransferStatement (s d : ℕ) (epsilon : ℝ) : Prop :=
    ∃ A C F : ℕ, 3 ≤ A ∧ 2 ≤ C ∧ 2 ≤ F ∧
    ∀ {I : Type u} {V : Type v} [Fintype I] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      {p σ level : ℝ}, 2 ≤ p → (Fintype.card I : ℝ) ≤ p →
      0 < σ → σ ≤ 1 → σ⁻¹ ≤ Real.exp p → Real.exp (-p) ≤ level → level ≤ 2 →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    let target := 8 * ((d : ℝ) + 1) * (p + 1)
    let budget := (target + 2) ^ C
    let L := Real.exp budget
    ∀ (parameters : Fin d → ℕ),
      (∀ j, L ≤ (parameters j : ℝ)) → (∀ j, (parameters j : ℝ) ≤ 2 * L) →
    ∀ (N : I → ℕ), (∀ i, Real.exp ((p + F) ^ F) ≤ (N i : ℝ)) →
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N,
        (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    let τ := unconditionedSpatialTrimFraction (Fintype.card I) σ
    let Wsite := ∑ j, (parameters j : ℝ)
    let width := trimmedSpatialWidths (K := Fin d) Wsite τ N
    let margin := spatialTrimMargin τ N
    ∃ (hwidth : ∀ z, 0 < width z) (hmargin : ∀ i, 2 * margin i < N i)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (hparam : ∀ j : Fin d, (0 : ℤ) < parameters j),
    budget ≤ (p + F) ^ F ∧
    ∀ h : (I → ℤ) → ℂ,
      (∀ z ∈ translatedIntegerBox (0 : I → ℤ) N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
      ResidueSliceUpperComparison h g.eval 0 N budget level (Real.exp (-budget)) →
      (selectedJointReference (trimmedIntegerBox N margin)
        (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ).eventProbability
        (fun z => Real.exp (-target) <
          (integerBoxUniformWeights (fun _ : Fin d => (0 : ℤ)) (fun j => (parameters j : ℤ)) hparam).mean
            (fun t => realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N) (fun x => (h x).re)
              (smoothAffineSample (fun j => (t j).val)
                (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) -
              (1 + epsilon) * level * realZeroExtendFinset (translatedIntegerBox (0 : I → ℤ) N)
                (fun x => (g.eval x).re)
                (smoothAffineSample (fun j => (t j).val)
                  (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)))) ≤ Real.exp (-target)

theorem exists_canonical_unconditioned_scalar_transfer (s d : ℕ) (hd : 2 ≤ d)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1) :
    CanonicalUnconditionedScalarTransferStatement.{u,v} s d epsilon := by
  unfold CanonicalUnconditionedScalarTransferStatement
  obtain ⟨E, hE, hgeom⟩ := exists_canonicalScalarGeometryTransfer.{u,v} s d hd
  obtain ⟨A, C, F, hA, hC, hF, hselect⟩ :=
    exists_canonicalScalarSelectedBudget E d hE hepsilon hepsilon1
  refine ⟨A, C, F, hA, hC, hF, ?_⟩
  intro I V _ _ _ _ _ _ _ d0 nilmanifold p σ level hp hn hσ hσ1 hσinv hlevel hlevel2
    g hg target budget L parameters hlo hhi N hN hunit τ Wsite width margin
  let P0 := (A : ℝ) * (target + 1)
  obtain ⟨hpTarget, htarget, hnTarget, hframeDim, hP0, htargetP0,
    hepsP0, hprofile, hdP0, htwoP0, hτP0, hKP0, hbudget0, hthreshold,
    hNlog, hbudgetFinal⟩ := hselect (Fintype.card I) hp hn hσ hσinv
  have hframeDim' : 4 * ((Fintype.card (Fin d × I) : ℝ) + 1) ≤ target := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hframeDim
  have hthreshold' : scalarInitialThreshold E (Fintype.card (Option (Fin d) × I))
      (Fintype.card I) d epsilon target P0 ≤ budget := by
    have hc : Fintype.card (Option (Fin d) × I) = (d + 1) * Fintype.card I := by simp
    rw [hc]
    exact hthreshold
  have hNphysical (i) : Real.exp (((d : ℝ) + 4) * (budget + P0 + 20)) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr hNlog).trans (hN i)
  obtain ⟨hwidth, hmargin, hZ, hparam, htail⟩ :=
    hgeom (I := I) (V := V) nilmanifold target epsilon P0 level budget σ htarget hepsilon hepsilon1
      hP0 htargetP0 hepsP0 ((Real.exp_le_exp.mpr (neg_le_neg hpTarget)).trans hlevel)
      hlevel2 hnTarget hdP0 hprofile hσ hσ1 hτP0 hKP0 hframeDim' hbudget0 hthreshold'
      g (hg.mono hpTarget) parameters hlo hhi N hNphysical hunit
  exact ⟨hwidth, hmargin, hZ, hparam, hbudgetFinal, htail⟩

end
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnconditionedTrimmedSliceFamily
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def rectangularScalarDiscrepancy {I J : Type*}
    [Fintype I] [Fintype J] (parent : I → ℤ) (H : I → ℕ)
    (h g : (I → ℤ) → ℂ) (epsilon level : ℝ) (D : ℕ)
    (anchor parLo parHi : J → ℤ) (hpar : ∀ j, parLo j < parHi j)
    (z : Option J × I → ℤ) : ℝ :=
  (integerBoxUniformWeights parLo parHi hpar).mean (fun t =>
    realZeroExtendFinset (translatedIntegerBox parent H) (fun x => (h x).re)
      (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) z) -
    (1 + epsilon) * level *
      realZeroExtendFinset (translatedIntegerBox parent H) (fun x => (g x).re)
        (smoothAffineSample (fun j => anchor j + (D : ℤ) * (t j).val) z))

theorem exists_residue_slice_of_rectangular_scalar_family
    {C Ω I J : Type*} [Fintype C] [Fintype Ω] [Fintype I] [Fintype J]
    (outer : FiniteProbabilityWeights Ω) (source : Ω → Option J × I → ℤ)
    (parent : I → ℤ) (H : I → ℕ)
    (h g : C → (I → ℤ) → ℂ) (epsilon level budget : C → ℝ)
    (D : C → ℕ) (anchor parLo parHi : C → J → ℤ)
    (hpar : ∀ c j, parLo c j < parHi c j) (p : ℝ)
    (htransfer : ∀ c,
      ResidueSliceUpperComparison (h c) (g c) parent H (budget c) (level c)
          (Real.exp (-budget c)) →
      outer.eventProbability (fun z => Real.exp (-p) <
        rectangularScalarDiscrepancy parent H (h c) (g c) (epsilon c) (level c)
          (D c) (anchor c) (parLo c) (parHi c) (hpar c) (source z)) ≤ Real.exp (-p))
    (productive : Ω → Prop)
    (hmass : (Fintype.card C : ℝ) * Real.exp (-p) < outer.eventProbability productive)
    (hproductive : ∀ z, productive z → ∃ c, Real.exp (-p) <
      rectangularScalarDiscrepancy parent H (h c) (g c) (epsilon c) (level c)
        (D c) (anchor c) (parLo c) (parHi c) (hpar c) (source z)) :
    ∃ (c : C) (lo : I → ℤ) (N : I → ℕ) (M : ℕ) (u : I → ℤ),
      0 < M ∧ PhysicalSubbox parent H lo N ∧
      ResidueSliceLogCostLE H lo N M u (budget c) ∧
      Nonempty (IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) u) ∧
      (∀ i, 0 < residueIndexLength (lo i) (lo i + N i) M (u i)) ∧
      Real.exp (-budget c) < (physicalResidueMean (h c) lo N M u).re -
        level c * (physicalResidueMean (g c) lo N M u).re := by
  have hfailure : ∃ c, ¬ ResidueSliceUpperComparison (h c) (g c) parent H
      (budget c) (level c) (Real.exp (-budget c)) := by
    by_contra! hn
    have hu := outer.eventProbability_union_bound productive
      (fun c z => Real.exp (-p) <
        rectangularScalarDiscrepancy parent H (h c) (g c) (epsilon c) (level c)
          (D c) (anchor c) (parLo c) (parHi c) (hpar c) (source z)) hproductive
    have hb : outer.eventProbability productive ≤ (Fintype.card C : ℝ) * Real.exp (-p) := by
      apply hu.trans
      calc
        _ ≤ ∑ _c : C, Real.exp (-p) := Finset.sum_le_sum (fun c _ => htransfer c (hn c))
        _ = _ := by simp
    exact (not_lt_of_ge hb) hmass
  obtain ⟨c, hc⟩ := hfailure
  obtain ⟨lo, N, M, u, hM, hbox, hcost, hne, hlength, hscore⟩ :=
    exists_nonempty_residue_slice_of_not_upper (Real.exp_nonneg _) hc
  exact ⟨c, lo, N, M, u, hM, hbox, hcost, hne, hlength, hscore⟩

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_residue_slice_of_canonical_scalar_family
    {C Ω I J : Type*} [Fintype C] [Fintype Ω] [Fintype I] [Fintype J]
    (outer : FiniteProbabilityWeights Ω) (source : Ω → Option J × I → ℤ)
    (parent : I → ℤ) (H : I → ℕ)
    (h g : C → (I → ℤ) → ℂ) (epsilon level budget : C → ℝ)
    (D : C → ℕ) (anchor parLo parHi : C → J → ℤ)
    (hpar : ∀ c j, parLo c j < parHi c j) (d : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hcard : (Fintype.card C : ℝ) ≤ Real.exp p)
    (htransfer : ∀ c,
      ResidueSliceUpperComparison (h c) (g c) parent H (budget c) (level c)
          (Real.exp (-budget c)) →
      outer.eventProbability (fun z => Real.exp (-(8 * ((d : ℝ) + 1) * (p + 1))) <
        rectangularScalarDiscrepancy parent H (h c) (g c) (epsilon c) (level c)
          (D c) (anchor c) (parLo c) (parHi c) (hpar c) (source z)) ≤ Real.exp (-(8 * ((d : ℝ) + 1) * (p + 1))))
    (productive : Ω → Prop)
    (hmass : Real.exp (-p) ≤ outer.eventProbability productive)
    (hproductive : ∀ z, productive z → ∃ c, Real.exp (-(8 * ((d : ℝ) + 1) * (p + 1))) <
      rectangularScalarDiscrepancy parent H (h c) (g c) (epsilon c) (level c)
        (D c) (anchor c) (parLo c) (parHi c) (hpar c) (source z)) :
    ∃ (c : C) (lo : I → ℤ) (N : I → ℕ) (M : ℕ) (u : I → ℤ),
      0 < M ∧ PhysicalSubbox parent H lo N ∧
      ResidueSliceLogCostLE H lo N M u (budget c) ∧
      Nonempty (IntegerResidueBox lo (fun i => lo i + N i) (fun _ => (M : ℤ)) u) ∧
      (∀ i, 0 < residueIndexLength (lo i) (lo i + N i) M (u i)) ∧
      Real.exp (-budget c) < (physicalResidueMean (h c) lo N M u).re -
        level c * (physicalResidueMean (g c) lo N M u).re := by
  exact exists_residue_slice_of_rectangular_scalar_family outer source parent H h g
    epsilon level budget D anchor parLo parHi hpar (8 * ((d : ℝ) + 1) * (p + 1))
    htransfer productive (canonicalScalarFamilyMass d (Fintype.card C) hp hcard hmass) hproductive

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

namespace ResidueBoxSlice
variable {J : Type*} [Fintype J] [decJ : DecidableEq J] {N : J → ℕ} {q : ℕ}

noncomputable def scalarParameterEquiv (S : ResidueBoxSlice N q) :
    (∀ j, Finset.Ico (0 : ℤ) (S.length j : ℤ)) ≃ (∀ j, Fin (S.length j)) where
  toFun x j := ⟨(x j).val.toNat, by
    have := Finset.mem_Ico.mp (x j).property
    omega⟩
  invFun t j := ⟨((t j).val : ℤ), by
    exact Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast (t j).isLt⟩⟩
  left_inv x := by
    funext j
    apply Subtype.ext
    have := (Finset.mem_Ico.mp (x j).property).1
    exact Int.toNat_of_nonneg this
  right_inv t := by
    funext j
    apply Fin.ext
    simp

theorem scalarParameterEquiv_point (S : ResidueBoxSlice N q)
    (x : ∀ j, Finset.Ico (0 : ℤ) (S.length j : ℤ)) :
    (S.fullSlicePointInIntegerBox (S.scalarParameterEquiv x)).val =
      fun j => (S.start j : ℤ) + (q : ℤ) * (x j).val := by
  funext j
  have hj := (Finset.mem_Ico.mp (x j).property).1
  simp only [fullSlicePointInIntegerBox, point, scalarParameterEquiv,
    Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hj]

theorem rectangularScalarDiscrepancy_eq_fullSliceLaw
    {X : Type*} [Fintype X] (S : ResidueBoxSlice N q) (hlen : ∀ j, 0 < S.length j)
    (parent : X → ℤ) (H : X → ℕ) (h g : (X → ℤ) → ℂ)
    (epsilon level : ℝ) (frame : Option J × X → ℤ)
    (hinside : ∀ u : integerBox N,
      smoothAffineSample u.val frame ∈ translatedIntegerBox parent H) :
    rectangularScalarDiscrepancy parent H h g epsilon level q
      (fun j => (S.start j : ℤ)) 0 (fun j => (S.length j : ℤ))
      (fun j => by change (0 : ℤ) < (S.length j : ℤ); exact_mod_cast hlen j) frame =
    (S.fullSliceLaw hlen).mean (fun u =>
      (h (smoothAffineSample u.val frame)).re -
        (1 + epsilon) * level * (g (smoothAffineSample u.val frame)).re) := by
  have hdec : decJ = Classical.decEq J := Subsingleton.elim _ _
  subst decJ
  rw [rectangularScalarDiscrepancy, integerBoxUniformWeights_mean, S.fullSliceLaw_mean]
  apply Fintype.expect_equiv S.scalarParameterEquiv
  intro x
  rw [S.scalarParameterEquiv_point]
  have hi := hinside (S.fullSlicePointInIntegerBox (S.scalarParameterEquiv x))
  rw [S.scalarParameterEquiv_point] at hi
  rw [realZeroExtendFinset_on _ _ hi, realZeroExtendFinset_on _ _ hi]

end ResidueBoxSlice
end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped TensorProduct BigOperators Classical
universe u v

theorem exists_unconditioned_trimmed_slice_family (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ {I : Type u} {V : Type v} {J : Type*}
      [Fintype I] [Fintype J] [LieRing V] [LieAlgebra ℚ V]
      [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
      {d0 : ℕ} (nilmanifold : RationalFilteredNilmanifold V s d0)
      (p epsilon P0 level budget : ℝ),
    2 ≤ p → 0 < epsilon → epsilon ≤ 1 → 0 ≤ P0 → 3 * p + 10 ≤ P0 →
    epsilon⁻¹ ≤ Real.exp P0 → Real.exp (-p) ≤ level → level ≤ 2 →
    (Fintype.card I : ℝ) ≤ p → 2 ≤ Fintype.card J →
    (Fintype.card J : ℝ) ≤ Real.exp P0 →
    (probabilityProfileLipschitz : ℝ) ≤ Real.exp P0 →
    ∀ g : nilmanifold.Niltest (fun _ : I => 1), g.ComplexityLE p →
    ∀ {κ : Type*} [Fintype κ] (_k0 : J) (D : κ → ℕ)
      (anchor parLo parHi : κ → J → ℤ) (hpar : ∀ r j, parLo r j < parHi r j),
    (∀ r, 0 < D r) → (∀ r, (D r : ℝ) ≤ Real.exp P0) →
    ∀ (L C B A K c Cwidth : ℝ), 1 ≤ C → 0 ≤ B → 0 ≤ A → 0 ≤ K → 0 < c → 0 ≤ Cwidth →
    C ≤ Real.exp P0 → B ≤ Real.exp P0 → A ≤ Real.exp P0 → K ≤ Real.exp P0 →
    c⁻¹ ≤ Real.exp P0 → Cwidth ≤ Real.exp P0 →
    ∀ (lo : I → ℤ) (N : I → ℕ) (H : I → ℝ),
    (∀ i, H i ≤ 2 * (N i : ℝ)) → (∀ i, (N i : ℝ) ≤ A * H i) →
    (∀ z ∈ translatedIntegerBox lo N, (g.eval z).im = 0 ∧ 0 ≤ (g.eval z).re ∧ (g.eval z).re ≤ 1) →
    ∀ h : (I → ℤ) → ℂ,
    (∀ z ∈ translatedIntegerBox lo N, 0 ≤ (h z).re ∧ (h z).re ≤ 1) →
    ∀ (R : κ → ℕ) (parMin : κ → ℝ), (∀ r, 0 < parMin r) →
    (∀ r j, parMin r ≤ ((parHi r j - parLo r j : ℤ) : ℝ)) →
    (∀ r j, parHi r j - parLo r j ≤ (R r : ℤ)) →
    (∀ r, (R r : ℝ) ≤ Cwidth * parMin r) → (∀ r, c * L ≤ parMin r) →
    (∀ r j, |((anchor r j + (D r : ℤ) * parLo r j : ℤ) : ℝ) / L| ≤ C) →
    (∀ r j, |((anchor r j + (D r : ℤ) * parHi r j : ℤ) : ℝ) / L| ≤ C) →
    ∀ (width : Option J × I → ℝ) (hwidth : ∀ z, 0 < width z)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : I => 1) {0} width z)
      (margin : I → ℕ) (hmargin : ∀ i, 2 * margin i < N i),
    (∑ i, 2 * (margin i : ℝ) / N i) ≤ 1 / 2 →
    (∀ i, width (none,i) ≤ (margin i : ℝ)) →
    (∀ z : J × I, 8 * (probabilityProfileLipschitz : ℝ) ≤ width (some z.1,z.2)) →
    4 * ((Fintype.card (J × I) : ℝ) + 1) ≤ p →
    let sourceLo := jointFrameSourceLo width
    let sourceHi := jointFrameSourceHi N width
    ∀ (origin : Option J × I → ℤ),
    (∀ z : Option J × I, smoothPairCoefficientScale (H z.2) L z.1 ≤
      K * ((sourceHi z - sourceLo z : ℤ) : ℝ)) →
    (∀ z ∈ Fintype.piFinset (fun i => Finset.Ico (sourceLo i) (sourceHi i)), ∀ i,
      |(z i : ℝ) - (origin i : ℝ)| ≤ smoothPairCoefficientScale (H i.2) L i.1 / 2) →
    (∀ j i, |(sourceLo (some j,i) : ℝ)| ≤ B * H i / L) →
    (∀ j i, |(sourceHi (some j,i) : ℝ)| ≤ B * H i / L) →
    scalarInitialThreshold E (Fintype.card (Option J × I)) (Fintype.card I)
      (Fintype.card J) epsilon p P0 ≤ budget →
    Real.exp budget ≤ L → (∀ i, Real.exp budget * L ^ (Fintype.card J + 1) ≤ H i) →
    let outer := selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) (fun _ : I => 1) {0} width hwidth hZ
    ∀ productive : (trimmedIntegerBox N margin × rectangularWeightIndices 0 width 1) → Prop,
    (Fintype.card κ : ℝ) * Real.exp (-p) < outer.eventProbability productive →
    (∀ z, productive z → ∃ r, Real.exp (-p) <
      rectangularScalarDiscrepancy lo N h g.eval epsilon level
        (D r) (anchor r) (parLo r) (parHi r) (hpar r)
        (fun i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2)) →
    ∃ (cellLo : I → ℤ) (cellN : I → ℕ) (M : ℕ) (a : I → ℤ),
      0 < M ∧ PhysicalSubbox lo N cellLo cellN ∧
      ResidueSliceLogCostLE N cellLo cellN M a budget ∧
      Nonempty (IntegerResidueBox cellLo (fun i => cellLo i + cellN i) (fun _ => (M : ℤ)) a) ∧
      (∀ i, 0 < residueIndexLength (cellLo i) (cellLo i + cellN i) M (a i)) ∧
      Real.exp (-budget) < (physicalResidueMean h cellLo cellN M a).re -
        level * (physicalResidueMean g.eval cellLo cellN M a).re := by
  obtain ⟨E, hE, htransfer⟩ := exists_unconditioned_trimmed_threshold_transfer.{u,v} s
  refine ⟨E, hE, ?_⟩
  intro I V J _ _ _ _ _ _ _ _ d0 nilmanifold p epsilon P0 level budget
    hp hepsilon hepsilon1 hP0 htarget hepsInv hlower hlevel hnP hJ hJlog hprofile g hcomplexity
    κ _ k0 D anchor parLo parHi hpar hD hDlog
    L C B A K c Cwidth hC hB hA hK hc hCwidth
    hClog hBlog hAlog hKlog hcinv hWidthlog lo N H hupper hratio hunit h hh
    R parMin hparMin hparSide hparWidth hwidthRatio hrelative hleft hright
    width hwidth hZ margin hmargin hloss hroot hscale hpDim sourceLo sourceHi origin
    hwinScale hW hsourceLo hsourceHi hbudget hLexp hHexp
    outer productive hmass hproductive
  obtain ⟨r, cellLo, cellN, M, a, hM, hcell, hcost, hne, hlen, hscore⟩ :=
    exists_residue_slice_of_rectangular_scalar_family outer
      (fun z i => jointIntegerFrame (z.1.val,z.2.val) i.1 i.2) lo N
      (fun _ : κ => h) (fun _ : κ => g.eval)
      (fun _ => epsilon) (fun _ => level) (fun _ => budget)
      D anchor parLo parHi hpar p (fun r hnoincrement => by
        exact htransfer nilmanifold p epsilon P0 level budget
          hp hepsilon hepsilon1 hP0 htarget hepsInv hlower hlevel hnP hJ hJlog hprofile
          g hcomplexity k0 (D r) (anchor r) (parLo r) (parHi r) (hpar r) (hD r) (hDlog r)
          L C B A K c Cwidth hC hB hA hK hc hCwidth
          hClog hBlog hAlog hKlog hcinv hWidthlog lo N H hupper hratio hunit h hh hnoincrement
          (R r) (parMin r) (hparMin r) (hparSide r) (hparWidth r) (hwidthRatio r)
          (hrelative r) (hleft r) (hright r)
          width hwidth hZ margin hmargin hloss hroot hscale hpDim
          origin hwinScale hW hsourceLo hsourceHi hbudget hLexp hHexp)
      productive hmass hproductive
  exact ⟨cellLo, cellN, M, a, hM, hcell, hcost, hne, hlen, hscore⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RelativeSliceScalarMeshScore
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {J X : Type*} [Fintype J] [decJ : DecidableEq J] [Fintype X]
variable {N : J → ℕ} {q r s d : ℕ}

theorem relativeSlice_scalar_mesh_score
    (original : ResidueBoxSlice N q) (hOriginal : ∀ j, 0 < original.length j)
    (mesh : ResidueBoxSlice N r) (hMesh : ∀ j, 0 < mesh.length j)
    (P : PolynomialPatch X s d) (f : (X → ℤ) → ℝ)
    (parent : X → ℤ) (H : X → ℕ) (frame : Option J × X → ℤ)
    (hinside : ∀ u : integerBox N,
      smoothAffineSample u.val frame ∈ translatedIntegerBox parent H)
    (hf : ∀ x ∈ translatedIntegerBox parent H, f x ∈ Set.Icc (0 : ℝ) 1)
    {τ Λ δ η : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hΛ : Λ ∈ Set.Icc (0 : ℝ) 1)
    (hscore : δ ≤ (original.fullSliceLaw hOriginal).mean (fun u =>
      (f (smoothAffineSample u.val frame) - Λ) *
        P.value (fun i => (smoothAffineSample u.val frame i : ℝ))))
    (happrox : ∀ test : integerBox N → ℝ, (∀ u, |test u| ≤ 1) →
      |(original.fullSliceLaw hOriginal).mean test - (mesh.fullSliceLaw hMesh).mean test| ≤ η) :
    δ - η ≤ rectangularScalarDiscrepancy parent H
      (fun x => ((f x * P.value (fun i => (x i : ℝ)) : ℝ) : ℂ))
      (fun x => (P.value (fun i => (x i : ℝ)) : ℂ))
      (relativeScalarPassageSlack τ) ((1 - τ) * Λ) r
      (fun j => (mesh.start j : ℤ)) 0 (fun j => (mesh.length j : ℤ))
      (fun j => by change (0 : ℤ) < (mesh.length j : ℤ); exact_mod_cast hMesh j) frame := by
  have hdec : decJ = Classical.decEq J := Subsingleton.elim _ _
  subst decJ
  rw [mesh.rectangularScalarDiscrepancy_eq_fullSliceLaw hMesh parent H _ _ _ _ frame hinside]
  simp only [Complex.ofReal_re]
  apply relativeScalarPassage_mesh_score (original.fullSliceLaw hOriginal)
    (mesh.fullSliceLaw hMesh) (fun u => f (smoothAffineSample u.val frame))
    (fun u => P.value (fun i => (smoothAffineSample u.val frame i : ℝ)))
    hτ hτhalf hΛ.1 (fun u => (P.value_mem_Icc _).1) hscore
  apply happrox
  intro u
  have hf' := hf _ (hinside u)
  have hg := P.value_mem_Icc (fun i => (smoothAffineSample u.val frame i : ℝ))
  have hdiff : |f (smoothAffineSample u.val frame) - Λ| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hf'.1, hΛ.2], by linarith [hf'.2, hΛ.1]⟩
  rw [abs_mul, abs_of_nonneg hg.1]
  exact (mul_le_mul_of_nonneg_right hdiff hg.1).trans (by simpa using hg.2)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.DenseResidueScalarScoreNet
noncomputable section
namespace OAI

section

namespace Erdos3

abbrev DenseResidueSliceNetCode (X : Type*) (Q K : ℕ) :=
  Fin (Q + 1) × (X → Fin (Q + 1)) × (X → Fin (K + 1)) × (X → Fin (K + 1))

namespace DenseResidueSliceNetCode

variable {X : Type*} {Q K : ℕ}

def stride (c : DenseResidueSliceNetCode X Q K) : ℕ := c.1.val

def start (M : ℕ) (c : DenseResidueSliceNetCode X Q K) (i : X) : ℕ :=
  (c.2.1 i).val + c.stride * (M * (c.2.2.1 i).val)

def length (M : ℕ) (c : DenseResidueSliceNetCode X Q K) (i : X) : ℕ :=
  M * (c.2.2.2 i).val - M * (c.2.2.1 i).val

def Valid (N : X → ℕ) (H : ℝ) (M : ℕ) (c : DenseResidueSliceNetCode X Q K) : Prop :=
  0 < c.stride ∧
    (∀ i j, j < c.length M i → c.start M i + c.stride * j < N i) ∧
    ∀ i, H / 2 ≤ (c.length M i : ℝ)

def fullParent (N : X → ℕ) : ResidueBoxSlice N 1 where
  start _ := 0
  length := N
  inside i j hj := by simpa using hj

noncomputable def realize (N : X → ℕ) (H : ℝ) (M : ℕ)
    (c : DenseResidueSliceNetCode X Q K) : Σ q, ResidueBoxSlice N q := by
  classical
  exact if h : c.Valid N H M then
    ⟨c.stride, ⟨c.start M, c.length M, h.2.1⟩⟩ else ⟨1, fullParent N⟩

theorem realize_spec (N : X → ℕ) (H : ℝ) (M : ℕ)
    (hH : 0 < H) (hN : ∀ i, H ≤ (N i : ℝ)) (hQ : 1 ≤ Q)
    (c : DenseResidueSliceNetCode X Q K) :
    0 < (c.realize N H M).1 ∧ (c.realize N H M).1 ≤ Q ∧
      ∀ i, H / 2 ≤ ((c.realize N H M).2.length i : ℝ) := by
  classical
  let P (z : Σ q, ResidueBoxSlice N q) : Prop :=
    0 < z.1 ∧ z.1 ≤ Q ∧ ∀ i, H / 2 ≤ (z.2.length i : ℝ)
  change P (c.realize N H M)
  unfold realize
  split_ifs with hc
  · exact ⟨hc.1, Nat.le_of_lt_succ c.1.isLt, hc.2.2⟩
  · refine ⟨by norm_num, hQ, ?_⟩
    intro i
    change H / 2 ≤ (N i : ℝ)
    linarith [hN i]

theorem card [Fintype X] [DecidableEq X] (Q K : ℕ) :
    Fintype.card (DenseResidueSliceNetCode X Q K) =
      (Q + 1) * ((Q + 1) * (K + 1) ^ 2) ^ Fintype.card X := by
  simp only [DenseResidueSliceNetCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 _, pow_mul]
  ring

def meshCode {N : X → ℕ} {q : ℕ} (S : ResidueBoxSlice N q)
    (hq : 0 < q) (hqQ : q ≤ Q) (M : ℕ) (hM : 0 < M)
    (hlen : ∀ i, 2 * M < S.length i) (hbox : ∀ i, N i ≤ K * M) :
    DenseResidueSliceNetCode X Q K :=
  ⟨⟨q, Nat.lt_succ_of_le hqQ⟩,
    (fun i => ⟨S.start i % q, (Nat.mod_lt _ hq).trans_le (Nat.le_succ_of_le hqQ)⟩),
    (fun i => ⟨S.start i / q / M + 1, Nat.lt_succ_of_le
      ((denseResidueMeshInterval_code_bound (S.start i / q) (S.length i) M K hM (hlen i)
        ((S.residueIndex_endpoint_le hq (fun j => by have := hlen j; omega) i).trans
          (hbox i))).1)⟩),
    (fun i => ⟨(S.start i / q + S.length i) / M, Nat.lt_succ_of_le
      ((denseResidueMeshInterval_code_bound (S.start i / q) (S.length i) M K hM (hlen i)
        ((S.residueIndex_endpoint_le hq (fun j => by have := hlen j; omega) i).trans
          (hbox i))).2)⟩)⟩

theorem meshCode_valid {N : X → ℕ} {q : ℕ} (S : ResidueBoxSlice N q)
    (hq : 0 < q) (hqQ : q ≤ Q) (M : ℕ) (hM : 0 < M)
    (hlen : ∀ i, 2 * M < S.length i) (hbox : ∀ i, N i ≤ K * M)
    (H : ℝ) (h4 : (4 * M : ℕ) ≤ H) (hH : ∀ i, H ≤ (S.length i : ℝ)) :
    (meshCode S hq hqQ M hM hlen hbox).Valid N H M := by
  refine ⟨hq, ?_, ?_⟩
  · exact (S.meshRounded hq M hM hlen).inside
  · intro i
    change H / 2 ≤ ((S.meshRounded hq M hM hlen).length i : ℝ)
    obtain ⟨offset, _, hcontained, hloss⟩ := S.meshRounded_contained hq M hM hlen
    have hi : S.length i ≤ (S.meshRounded hq M hM hlen).length i + 2 * M := by
      have := hcontained i
      have := hloss i
      omega
    have hiR : (S.length i : ℝ) ≤ (S.meshRounded hq M hM hlen).length i + 2 * (M : ℝ) := by
      exact_mod_cast hi
    have h4R : 4 * (M : ℝ) ≤ H := by exact_mod_cast h4
    linarith [hH i]

theorem realize_meshCode {N : X → ℕ} {q : ℕ} (S : ResidueBoxSlice N q)
    (hq : 0 < q) (hqQ : q ≤ Q) (M : ℕ) (hM : 0 < M)
    (hlen : ∀ i, 2 * M < S.length i) (hbox : ∀ i, N i ≤ K * M)
    (H : ℝ) (h4 : (4 * M : ℕ) ≤ H) (hH : ∀ i, H ≤ (S.length i : ℝ)) :
    (meshCode S hq hqQ M hM hlen hbox).realize N H M =
      ⟨q, S.meshRounded hq M hM hlen⟩ := by
  classical
  rw [realize, dite_eq_left (meshCode_valid S hq hqQ M hM hlen hbox H h4 hH)]
  rfl

theorem exists_realize_meshRounded {N : X → ℕ} {q : ℕ} (S : ResidueBoxSlice N q)
    (hq : 0 < q) (hqQ : q ≤ Q) (M : ℕ) (hM : 0 < M)
    (hbox : ∀ i, N i ≤ K * M) (H : ℝ) (h4 : (4 * M : ℕ) ≤ H)
    (hH : ∀ i, H ≤ (S.length i : ℝ)) :
    ∃ (hlen : ∀ i, 2 * M < S.length i) (c : DenseResidueSliceNetCode X Q K),
      c.realize N H M = ⟨q, S.meshRounded hq M hM hlen⟩ := by
  have hlen (i : X) : 2 * M < S.length i := by
    have h4R : 4 * (M : ℝ) ≤ H := by exact_mod_cast h4
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hi : 2 * (M : ℝ) < S.length i := by linarith [hH i]
    exact_mod_cast hi
  exact ⟨hlen, meshCode S hq hqQ M hM hlen hbox,
    realize_meshCode S hq hqQ M hM hlen hbox H h4 hH⟩

end DenseResidueSliceNetCode
end Erdos3

end

section

namespace Erdos3

private theorem denseResidueCode_card_exp_bound (n Q K : ℕ) (T : ℝ)
    (hQ : ((Q + 1 : ℕ) : ℝ) ≤ Real.exp T)
    (hK : ((K + 1 : ℕ) : ℝ) ≤ Real.exp T) :
    (Fintype.card (DenseResidueSliceNetCode (Fin n) Q K) : ℝ) ≤
      Real.exp (((1 + 3 * n : ℕ) : ℝ) * T) := by
  rw [DenseResidueSliceNetCode.card, Fintype.card_fin]
  push_cast
  calc
    (Q + 1 : ℝ) * ((Q + 1 : ℝ) * (K + 1 : ℝ) ^ 2) ^ n ≤
        Real.exp T * (Real.exp T * (Real.exp T) ^ 2) ^ n := by
      push_cast at hQ hK
      gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring

theorem exists_denseResidueScalarNet_power_budget (n : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ (b δ ε : ℝ), 0 ≤ b →
      Real.exp (-b) ≤ δ → δ ≤ 1 → Real.exp (-b) ≤ ε → ε ≤ 1 →
      let Q := ⌈2 / δ⌉₊
      let K := denseResidueMeshCap n δ ε C
      Real.log (Fintype.card (DenseResidueSliceNetCode (Fin n) Q K) : ℝ) ≤ (b + 2) ^ E ∧
      (Fintype.card (DenseResidueSliceNetCode (Fin n) Q K) : ℝ) ≤ Real.exp ((b + 2) ^ E) ∧
      ((Q + 1 : ℕ) : ℝ) ≤ Real.exp ((b + 2) ^ E) ∧
      ((K + 1 : ℕ) : ℝ) ≤ Real.exp ((b + 2) ^ E) ∧
      16 * ((n : ℝ) + 1) / (ε * δ) ≤ Real.exp ((b + 2) ^ E) ∧
      (δ / 2)⁻¹ ≤ Real.exp ((b + 2) ^ E) ∧
      2 * C ≤ Real.exp ((b + 2) ^ E) ∧
      4 * C / δ ≤ Real.exp ((b + 2) ^ E) ∧
      (∀ L : ℝ, Real.exp ((b + 2) ^ E) ≤ L → 4 ≤ δ * L) ∧
      ∀ ρ : ℝ, Real.exp (-b) ≤ ρ →
        Real.log (2 * (Fintype.card (DenseResidueSliceNetCode (Fin n) Q K) : ℝ) / ρ) ≤
          (b + 2) ^ E := by
  obtain ⟨A, _, hmesh⟩ := exists_denseResidueMesh_exponential_budget n hC
  let P : Polynomial ℕ := Polynomial.C (1 + 3 * n) *
    (Polynomial.C A + 2 * Polynomial.X) + Polynomial.X + 2
  obtain ⟨E, hE, hP⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨E, hE, ?_⟩
  intro b δ ε hb hδ hδ1 hε hε1 Q K
  obtain ⟨hQ, hK, hL⟩ := hmesh b δ ε hb hδ hδ1 hε hε1
  let T := (A : ℝ) + 2 * b
  let U := ((1 + 3 * n : ℕ) : ℝ) * T
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTU : T ≤ U := by
    dsimp only [U]
    exact le_mul_of_one_le_left hT (by exact_mod_cast (show 1 ≤ 1 + 3 * n by omega))
  have hcost : U + b + 2 ≤ (b + 2) ^ E := by
    simpa [P, U, T] using hP b hb
  have hUcost : U ≤ (b + 2) ^ E := by linarith
  have hTcost := hTU.trans hUcost
  have hcard : (Fintype.card (DenseResidueSliceNetCode (Fin n) Q K) : ℝ) ≤ Real.exp U :=
    denseResidueCode_card_exp_bound n Q K T hQ hK
  have hcardpos : 0 < (Fintype.card (DenseResidueSliceNetCode (Fin n) Q K) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (DenseResidueSliceNetCode (Fin n) Q K))
  have hcardFinal := hcard.trans (Real.exp_le_exp.mpr hUcost)
  have hQFinal := hQ.trans (Real.exp_le_exp.mpr hTcost)
  have hKFinal := hK.trans (Real.exp_le_exp.mpr hTcost)
  have hLFinal := hL.trans (Real.exp_le_exp.mpr hTcost)
  have hδpos := (Real.exp_pos (-b)).trans_le hδ
  have hεpos := (Real.exp_pos (-b)).trans_le hε
  have hC0 : 0 ≤ C := by linarith
  have hhalf : (δ / 2)⁻¹ ≤ Real.exp ((b + 2) ^ E) := by
    rw [inv_div]
    exact (Nat.le_ceil (2 / δ)).trans
      ((by exact_mod_cast Nat.le_succ Q : (Q : ℝ) ≤ (Q + 1 : ℕ)).trans hQFinal)
  have hfour : 4 * C / δ ≤ Real.exp ((b + 2) ^ E) := by
    have harg : 16 * ((n : ℝ) + 1) * C / (ε * δ) ≤ ((K + 1 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil (16 * ((n : ℝ) + 1) * C / (ε * δ))
      dsimp only [K, denseResidueMeshCap]
      push_cast
      linarith
    apply (le_trans ?_ harg).trans hKFinal
    calc
      4 * C / δ ≤ 4 * C / (ε * δ) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hεpos hδpos)
          (mul_le_of_le_one_left hδpos.le hε1)
      _ ≤ 16 * ((n : ℝ) + 1) * C / (ε * δ) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg hεpos.le hδpos.le)
        nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hC0]
  have htwo : 2 * C ≤ Real.exp ((b + 2) ^ E) := by
    apply (le_trans ?_ hfour)
    apply (le_div_iff₀ hδpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hδ1 (by positivity : 0 ≤ 2 * C)]
  have hlarge (L : ℝ) (hLL : Real.exp ((b + 2) ^ E) ≤ L) : 4 ≤ δ * L := by
    have hbound := (div_le_iff₀ (mul_pos hεpos hδpos)).mp (hLFinal.trans hLL)
    have hLpos := (Real.exp_pos _).trans_le hLL
    have hεL := mul_le_of_le_one_left (mul_nonneg hδpos.le hLpos.le) hε1
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨(Real.log_le_iff_le_exp hcardpos).mpr hcardFinal, hcardFinal,
    hQFinal, hKFinal, hLFinal, hhalf, htwo, hfour, hlarge, ?_⟩
  intro ρ hρ
  have hρpos := (Real.exp_pos (-b)).trans_le hρ
  have hinv : ρ⁻¹ ≤ Real.exp b := by
    apply (inv_le_iff_one_le_mul₀' hρpos).mpr
    calc
      1 = Real.exp (-b) * Real.exp b := by rw [← Real.exp_add]; simp
      _ ≤ ρ * Real.exp b := mul_le_mul_of_nonneg_right hρ (Real.exp_nonneg _)
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  calc
    2 * (Fintype.card (DenseResidueSliceNetCode (Fin n) Q K) : ℝ) / ρ ≤
        Real.exp 2 * Real.exp U * Real.exp b := by
      rw [div_eq_mul_inv]
      gcongr
      linarith [Real.add_one_le_exp (2 : ℝ)]
    _ = Real.exp (U + b + 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((b + 2) ^ E) := Real.exp_le_exp.mpr hcost

end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {N : X → ℕ} {q : ℕ}

noncomputable def fullSliceSupport (S : ResidueBoxSlice N q) : Finset (integerBox N) :=
  Finset.univ.image S.fullSlicePointInIntegerBox

theorem fullSlicePointInIntegerBox_injective (S : ResidueBoxSlice N q) (hq : 0 < q) :
    Function.Injective S.fullSlicePointInIntegerBox := by
  intro u v he
  funext i
  apply Fin.ext
  have hi := congrArg (fun x : integerBox N => x.val i) he
  change ((S.start i + q * (u i).val : ℕ) : ℤ) =
    ((S.start i + q * (v i).val : ℕ) : ℤ) at hi
  have hi' : S.start i + q * (u i).val = S.start i + q * (v i).val := by
    exact_mod_cast hi
  exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hi')

theorem fullSliceSupport_card (S : ResidueBoxSlice N q) (hq : 0 < q) :
    S.fullSliceSupport.card = ∏ i, S.length i := by
  rw [fullSliceSupport, Finset.card_image_of_injective _
    (fullSlicePointInIntegerBox_injective S hq)]
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin]

theorem fullSliceSupport_nonempty (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 0 < S.length i) : S.fullSliceSupport.Nonempty := by
  let u : ∀ i, Fin (S.length i) := fun i => ⟨0, hlen i⟩
  exact ⟨S.fullSlicePointInIntegerBox u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩

theorem fullSliceLaw_mean_eq_support (S : ResidueBoxSlice N q)
    (hlen : ∀ i, 0 < S.length i) (hq : 0 < q) (f : integerBox N → ℝ) :
    (S.fullSliceLaw hlen).mean f = 𝔼 x ∈ S.fullSliceSupport, f x := by
  rw [fullSliceLaw_mean, fullSliceSupport,
    Finset.expect_image (fullSlicePointInIntegerBox_injective S hq).injOn]

theorem fullSliceSupport_subset (S T : ResidueBoxSlice N q) (offset : X → ℕ)
    (hstart : ∀ i, T.start i = S.start i + q * offset i)
    (hlength : ∀ i, offset i + T.length i ≤ S.length i) :
    T.fullSliceSupport ⊆ S.fullSliceSupport := by
  intro x hx
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  let v : ∀ i, Fin (S.length i) := fun i =>
    ⟨offset i + (u i).val, by have := (u i).isLt; have := hlength i; omega⟩
  apply Finset.mem_image.mpr
  refine ⟨v, Finset.mem_univ _, ?_⟩
  apply Subtype.ext
  funext i
  simp only [fullSlicePointInIntegerBox, point, v, hstart, Nat.mul_add, Nat.add_assoc]

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {N : X → ℕ} {q : ℕ}

theorem fullSliceLaw_mean_sub_le_of_coordinate_deficit
    (S T : ResidueBoxSlice N q) (hq : 0 < q)
    (hlenS : ∀ i, 0 < S.length i) (hlenT : ∀ i, 0 < T.length i)
    (offset : X → ℕ) (hstart : ∀ i, T.start i = S.start i + q * offset i)
    (hlength : ∀ i, offset i + T.length i ≤ S.length i)
    (η : ℝ) (hdeficit : ∀ i,
      ((S.length i - T.length i : ℕ) : ℝ) / (S.length i : ℝ) ≤ η)
    (f : integerBox N → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(S.fullSliceLaw hlenS).mean f - (T.fullSliceLaw hlenT).mean f| ≤
      2 * (Fintype.card X : ℝ) * η := by
  have hsub := fullSliceSupport_subset S T offset hstart hlength
  have hcard := Finset.card_le_card hsub
  have hcardpos : (0 : ℝ) < S.fullSliceSupport.card := by
    exact_mod_cast (fullSliceSupport_nonempty S hlenS).card_pos
  have hside (i) : T.length i ≤ S.length i := by have := hlength i; omega
  have hproduct := denseProductNatCardDeficit_le_card_mul S.length T.length
    hlenS hside η hdeficit
  have hratio : ((S.fullSliceSupport.card - T.fullSliceSupport.card : ℕ) : ℝ) /
      (S.fullSliceSupport.card : ℝ) ≤ (Fintype.card X : ℝ) * η := by
    rw [Nat.cast_sub hcard, sub_div, div_self (ne_of_gt hcardpos)]
    simpa only [fullSliceSupport_card S hq, fullSliceSupport_card T hq] using hproduct
  rw [fullSliceLaw_mean_eq_support S hlenS hq, fullSliceLaw_mean_eq_support T hlenT hq]
  have hmean := abs_expect_parent_sub_subset_le_abs S.fullSliceSupport T.fullSliceSupport
    (fullSliceSupport_nonempty T hlenT) hsub f (fun x _ => hf x)
  exact hmean.trans (by
    simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2))

theorem fullSliceLaw_mean_sub_le_of_length_loss
    (S T : ResidueBoxSlice N q) (hq : 0 < q)
    (hlenS : ∀ i, 0 < S.length i) (hlenT : ∀ i, 0 < T.length i)
    (offset : X → ℕ) (hstart : ∀ i, T.start i = S.start i + q * offset i)
    (hlength : ∀ i, offset i + T.length i ≤ S.length i)
    {H M : ℝ} (hH : 0 < H) (hM : 0 ≤ M)
    (hLower : ∀ i, H ≤ (S.length i : ℝ))
    (hLoss : ∀ i, ((S.length i - T.length i : ℕ) : ℝ) ≤ 2 * M)
    (f : integerBox N → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(S.fullSliceLaw hlenS).mean f - (T.fullSliceLaw hlenT).mean f| ≤
      4 * (Fintype.card X : ℝ) * M / H := by
  have hdeficit (i) : ((S.length i - T.length i : ℕ) : ℝ) / (S.length i : ℝ) ≤
      2 * M / H := by
    exact (div_le_div_of_nonneg_right (hLoss i) (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hH (hLower i))
  have h := fullSliceLaw_mean_sub_le_of_coordinate_deficit S T hq hlenS hlenT
    offset hstart hlength (2 * M / H) hdeficit f hf
  convert h using 1
  ring

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem fullSliceLaw_sigma_congr
    {X : Type*} [Fintype X] [DecidableEq X] {N : X → ℕ}
    (S T : Σ q, ResidueBoxSlice N q) (h : S = T)
    (hS : ∀ i, 0 < S.2.length i) (hT : ∀ i, 0 < T.2.length i) :
    S.2.fullSliceLaw hS = T.2.fullSliceLaw hT := by
  cases h
  rfl

theorem exists_denseResidueSliceLaw_net
    (X : Type*) [Fintype X] [DecidableEq X]
    {δ ε C : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 1 ≤ C) :
    let Q := ⌈2 / δ⌉₊
    let K := denseResidueMeshCap (Fintype.card X) δ ε C
    ∀ L : ℝ, 16 * ((Fintype.card X : ℝ) + 1) / (ε * δ) ≤ L →
    ∀ N : X → ℕ, (∀ i, L ≤ (N i : ℝ) ∧ (N i : ℝ) ≤ C * L) →
    ∃ (stride : DenseResidueSliceNetCode X Q K → ℕ)
      (slices : ∀ c, ResidueBoxSlice N (stride c))
      (hlen : ∀ c i, 0 < (slices c).length i),
      (∀ c, 0 < stride c ∧ stride c ≤ Q) ∧
      (∀ c i, δ * L / 2 ≤ ((slices c).length i : ℝ)) ∧
      ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ 2 / δ →
      ∀ (S : ResidueBoxSlice N q) (hS : ∀ i, 0 < S.length i),
        (∀ i, δ * (N i : ℝ) ≤ (S.length i : ℝ)) →
      ∃ c : DenseResidueSliceNetCode X Q K,
        ∀ (f : integerBox N → ℝ), (∀ x, |f x| ≤ 1) →
          |(S.fullSliceLaw hS).mean f - ((slices c).fullSliceLaw (hlen c)).mean f| ≤ ε / 2 := by
  intro Q K L hL N hN
  have hLpos : 0 < L :=
    (div_pos (by positivity) (mul_pos hε hδ)).trans_le hL
  have hH : 0 < δ * L := mul_pos hδ hLpos
  have hNlower : ∀ i, δ * L ≤ (N i : ℝ) :=
    fun i => (mul_le_of_le_one_left hLpos.le hδ₁).trans (hN i).1
  have hQ : 1 ≤ Q := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact ne_of_gt (Nat.ceil_pos.mpr (div_pos (by norm_num) hδ))
  let M := denseResidueMeshStep (Fintype.card X) δ ε L
  obtain ⟨hM, hcover, herror, htrim, hfour⟩ :=
    denseResidueMesh_budget (Fintype.card X) hδ hε hε₁ hC hL
  have hbox : ∀ i, N i ≤ K * M := by
    intro i
    exact_mod_cast (hN i).2.trans hcover
  have hfour' : ((4 * M : ℕ) : ℝ) ≤ δ * L := by exact_mod_cast hfour
  let family (c : DenseResidueSliceNetCode X Q K) := c.realize N (δ * L) M
  have hspec (c : DenseResidueSliceNetCode X Q K) :=
    c.realize_spec N (δ * L) M hH hNlower hQ
  have hlen (c : DenseResidueSliceNetCode X Q K) (i : X) :
      0 < (family c).2.length i := by
    exact_mod_cast (half_pos hH).trans_le ((hspec c).2.2 i)
  refine ⟨fun c => (family c).1, fun c => (family c).2, hlen,
    (fun c => ⟨(hspec c).1, (hspec c).2.1⟩), (fun c => (hspec c).2.2), ?_⟩
  intro q hq hqbound S hS hdense
  have hqQ : q ≤ Q := by
    exact_mod_cast hqbound.trans (Nat.le_ceil (2 / δ))
  have hSlower : ∀ i, δ * L ≤ (S.length i : ℝ) :=
    fun i => (mul_le_mul_of_nonneg_left (hN i).1 hδ.le).trans (hdense i)
  obtain ⟨hround, c, hc⟩ :=
    DenseResidueSliceNetCode.exists_realize_meshRounded S hq hqQ M hM hbox (δ * L)
      hfour' hSlower
  refine ⟨c, ?_⟩
  intro f hf
  obtain ⟨offset, hstart, hlength, hloss⟩ := S.meshRounded_contained hq M hM hround
  have hcompare := S.fullSliceLaw_mean_sub_le_of_length_loss
    (S.meshRounded hq M hM hround) hq hS (S.meshRounded_length_pos hq M hM hround)
    offset hstart hlength hH (Nat.cast_nonneg M) hSlower
    (fun i => by exact_mod_cast hloss i) f hf
  have herr := hcompare.trans herror
  have hlaw := fullSliceLaw_sigma_congr (family c)
    ⟨q, S.meshRounded hq M hM hround⟩ hc (hlen c)
    (S.meshRounded_length_pos hq M hM hround)
  rw [hlaw]
  exact herr

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_denseResidueScalarScore_net
    (J : Type*) [Fintype J] [DecidableEq J] [Nonempty J]
    {density accuracy ratio : ℝ} (hdensity : 0 < density) (hdensity₁ : density ≤ 1)
    (haccuracy : 0 < accuracy) (haccuracy₁ : accuracy ≤ 1) (hratio : 1 ≤ ratio) :
    let Q := ⌈2 / density⌉₊
    let K := denseResidueMeshCap (Fintype.card J) density accuracy ratio
    ∀ L : ℝ, 16 * ((Fintype.card J : ℝ) + 1) / (accuracy * density) ≤ L →
    ∀ N : J → ℕ, (∀ i, L ≤ (N i : ℝ) ∧ (N i : ℝ) ≤ ratio * L) →
    ∃ (stride : DenseResidueSliceNetCode J Q K → ℕ)
      (slices : ∀ c, ResidueBoxSlice N (stride c))
      (hlen : ∀ c i, 0 < (slices c).length i),
      (∀ c, 0 < stride c ∧ stride c ≤ Q) ∧
      (∀ c i, density * L / 2 ≤ ((slices c).length i : ℝ)) ∧
      ∀ {X : Type*} [Fintype X] {s d : ℕ} (P : PolynomialPatch X s d)
        (f : (X → ℤ) → ℝ) (parent : X → ℤ) (H : X → ℕ)
        (frame : Option J × X → ℤ),
      (∀ u : integerBox N, smoothAffineSample u.val frame ∈ translatedIntegerBox parent H) →
      (∀ x ∈ translatedIntegerBox parent H, f x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {τ Λ gain : ℝ}, 0 < τ → τ ≤ 1 / 2 → Λ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (q : ℕ), 0 < q → ∀ (original : ResidueBoxSlice N q)
        (hOriginal : ∀ j, 0 < original.length j),
      (∀ j, density * (N j : ℝ) ≤ original.length j) →
      gain ≤ (original.fullSliceLaw hOriginal).mean (fun u =>
        (f (smoothAffineSample u.val frame) - Λ) *
          P.value (fun i => (smoothAffineSample u.val frame i : ℝ))) →
      ∃ c, gain - accuracy / 2 ≤ rectangularScalarDiscrepancy parent H
        (fun x => ((f x * P.value (fun i => (x i : ℝ)) : ℝ) : ℂ))
        (fun x => (P.value (fun i => (x i : ℝ)) : ℂ))
        (relativeScalarPassageSlack τ) ((1 - τ) * Λ) (stride c)
        (fun j => ((slices c).start j : ℤ)) 0 (fun j => ((slices c).length j : ℤ))
        (fun j => by change (0 : ℤ) < ((slices c).length j : ℤ); exact_mod_cast hlen c j)
        frame := by
  intro Q K L hL N hN
  obtain ⟨stride, slices, hlen, hstride, hlength, hnet⟩ :=
    exists_denseResidueSliceLaw_net J hdensity hdensity₁ haccuracy haccuracy₁ hratio L hL N hN
  refine ⟨stride, slices, hlen, hstride, hlength, ?_⟩
  intro X _ s d P f parent H frame hinside hf τ Λ gain hτ hτhalf hΛ
    q hq original hOriginal hdense hscore
  have hLpos : 0 < L :=
    (div_pos (by positivity) (mul_pos haccuracy hdensity)).trans_le hL
  have hprod := (div_le_iff₀ (mul_pos haccuracy hdensity)).mp hL
  have hacc : L * (accuracy * density) ≤ L * density := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hdensity.le haccuracy₁) hLpos.le
  have htwo : 2 ≤ density * L := by
    have hn : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    nlinarith
  let j := Classical.choice (inferInstance : Nonempty J)
  have hlenj : 2 ≤ original.length j := by
    exact_mod_cast htwo.trans
      ((mul_le_mul_of_nonneg_left (hN j).1 hdensity.le).trans (hdense j))
  have hqbound : (q : ℝ) ≤ 2 / density :=
    (original.stride_lt_two_div_density hq hlenj hdensity (hdense j)).le
  obtain ⟨c, hc⟩ := hnet q hq hqbound original hOriginal hdense
  exact ⟨c, relativeSlice_scalar_mesh_score original hOriginal (slices c) (hlen c)
    P f parent H frame hinside hf hτ hτhalf hΛ hscore hc⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RelativeScalarNetPassageBudget
noncomputable section
namespace OAI

section

namespace Erdos3

private theorem exp_neg_add_two_lt_half (b : ℝ) :
    Real.exp (-(b + 2)) < Real.exp (-b) / 2 := by
  have htwo : (3 : ℝ) ≤ Real.exp 2 := by
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hmul : Real.exp (-(b + 2)) * Real.exp 2 = Real.exp (-b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith [Real.exp_pos (-(b + 2))]

theorem exists_relativeScalarNetPassage_power_budget (d r : ℕ) (hr : 1 ≤ r) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ (b density : ℝ), 2 ≤ b →
      Real.exp (-b) ≤ density → density ≤ 1 →
      let accuracy := Real.exp (-b)
      let Q := ⌈2 / density⌉₊
      let K := denseResidueMeshCap d density accuracy (r : ℝ)
      let p := (b + 2) ^ E
      let target := 8 * ((r * d : ℕ) + 1 : ℝ) * (p + 1)
      2 ≤ p ∧ b + 2 ≤ p ∧
      (Fintype.card (DenseResidueSliceNetCode (Fin d) Q K) : ℝ) ≤ Real.exp p ∧
      (Fintype.card (DenseResidueSliceNetCode (Fin d) Q K) : ℝ) *
        Real.exp (-target) < Real.exp (-b) ∧
      Real.exp (-target) < Real.exp (-b) - accuracy / 2 ∧
      (∀ (Λ τ : ℝ), Real.exp (-b) ≤ Λ → τ ≤ 1 / 2 →
        Real.exp (-p) ≤ (1 - τ) * Λ) ∧
      density⁻¹ ≤ Real.exp p ∧
      ((Q + 1 : ℕ) : ℝ) ≤ Real.exp p ∧
      (density / 2)⁻¹ ≤ Real.exp p ∧
      2 * (r : ℝ) ≤ Real.exp p ∧ 4 * (r : ℝ) / density ≤ Real.exp p ∧
      (∀ scalarbudget : ℝ, p ≤ scalarbudget →
        16 * ((d : ℝ) + 1) / (accuracy * density) ≤ Real.exp scalarbudget) ∧
      ∀ L : ℝ, Real.exp p ≤ L → 4 ≤ density * L := by
  obtain ⟨E, hE, hnet⟩ :=
    exists_denseResidueScalarNet_power_budget d (show (1 : ℝ) ≤ r by exact_mod_cast hr)
  refine ⟨E, hE, ?_⟩
  intro b density hb hdensity hdensity1 accuracy Q K p target
  have hb0 : 0 ≤ b := by linarith
  have haccuracy1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨_, hcard, hQ, _, hmesh, hhalf, hratio, hwidth, hlarge, _⟩ :=
    hnet b density accuracy hb0 hdensity hdensity1 le_rfl haccuracy1
  have hbase : 1 ≤ b + 2 := by linarith
  have hbp : b + 2 ≤ p := le_self_pow₀ hbase (by omega : E ≠ 0)
  have hp : 2 ≤ p := by linarith
  have htarget : b + 2 ≤ target := by
    have hrd := Nat.cast_nonneg (α := ℝ) (r * d)
    dsimp only [target]
    nlinarith
  have hsubtract : p - target < -b := by
    have hrd := Nat.cast_nonneg (α := ℝ) (r * d)
    dsimp only [target]
    nlinarith
  have hmass : (Fintype.card (DenseResidueSliceNetCode (Fin d) Q K) : ℝ) *
      Real.exp (-target) < Real.exp (-b) := by
    calc
      _ ≤ Real.exp p * Real.exp (-target) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = Real.exp (p - target) := by rw [← Real.exp_add]; rfl
      _ < Real.exp (-b) := Real.exp_lt_exp.mpr hsubtract
  have hgap : Real.exp (-target) < Real.exp (-b) - accuracy / 2 := by
    have hh := (Real.exp_le_exp.mpr (neg_le_neg htarget)).trans_lt
      (exp_neg_add_two_lt_half b)
    dsimp only [accuracy]
    linarith
  have hlevel (Λ τ : ℝ) (hΛ : Real.exp (-b) ≤ Λ) (hτ : τ ≤ 1 / 2) :
      Real.exp (-p) ≤ (1 - τ) * Λ := by
    have hh := (Real.exp_le_exp.mpr (neg_le_neg hbp)).trans_lt
      (exp_neg_add_two_lt_half b)
    have hΛ0 := (Real.exp_pos (-b)).le.trans hΛ
    have hΛhalf : Real.exp (-b) / 2 ≤ Λ / 2 := by linarith
    have hdiscount : Λ / 2 ≤ (1 - τ) * Λ := by nlinarith
    exact hh.le.trans (hΛhalf.trans hdiscount)
  have hdensity0 := (Real.exp_pos (-b)).trans_le hdensity
  have hinv : density⁻¹ ≤ Real.exp p := by
    apply (inv_le_iff_one_le_mul₀' hdensity0).mpr
    calc
      1 = Real.exp (-b) * Real.exp b := by rw [← Real.exp_add]; simp
      _ ≤ density * Real.exp b := mul_le_mul_of_nonneg_right hdensity (Real.exp_nonneg _)
      _ ≤ density * Real.exp p := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) hdensity0.le
  refine ⟨hp, hbp, hcard, hmass, hgap, hlevel, hinv, hQ, hhalf, hratio, hwidth, ?_, hlarge⟩
  intro scalarbudget hbudget
  exact hmesh.trans (Real.exp_le_exp.mpr hbudget)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PreparedScalarSpatialWidthPower
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedScalarSpatialWidthPower (s latePower : ℕ) :
    ∃ widthExponent : ℕ, 2 ≤ widthExponent ∧
      ∀ p : ℝ, 2 ≤ p → ∀ nX : ℕ, (nX : ℝ) ≤ p →
        ∀ S : ℕ, (S : ℝ) ≤ Real.exp ((p + 2) ^ latePower) →
          unconditionedSpatialWidthCutoff ((scalarNativeDimension s : ℝ) * S)
            (unconditionedSpatialTrimFraction nX (Real.exp (-p))) 1 ≤
              Real.exp ((p + 2) ^ widthExponent) := by
  obtain ⟨c, hc⟩ := exists_nat_ge (probabilityProfileLipschitz : ℝ)
  let Q : Polynomial ℕ := Polynomial.C (scalarNativeDimension s) +
    (Polynomial.X + 2) ^ latePower +
      2 * (2 * Polynomial.X + 33 + Polynomial.C c) + 16
  obtain ⟨widthExponent, hwidthExponent, hbudget⟩ :=
    exists_natPolynomial_fixed_power_budget Q
  refine ⟨widthExponent, hwidthExponent, ?_⟩
  intro p hp nX hnX S hS
  let t := (p + 2) ^ latePower
  let P : ℝ := 2 * p + 33 + c
  have hp0 : 0 ≤ p := by linarith
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hdim : (scalarNativeDimension s : ℝ) ≤
      Real.exp (scalarNativeDimension s : ℝ) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hW : (scalarNativeDimension s : ℝ) * S ≤
      Real.exp ((scalarNativeDimension s : ℝ) + t) := by
    calc
      _ ≤ Real.exp (scalarNativeDimension s : ℝ) * Real.exp t :=
        mul_le_mul hdim hS (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hτ : 0 < unconditionedSpatialTrimFraction nX (Real.exp (-p)) := by
    unfold unconditionedSpatialTrimFraction
    positivity
  have hτP : (unconditionedSpatialTrimFraction nX (Real.exp (-p)))⁻¹ ≤
      Real.exp P := by
    have h32 : (32 : ℝ) ≤ Real.exp 32 := by
      linarith [Real.add_one_le_exp (32 : ℝ)]
    have hnExp : (nX : ℝ) + 1 ≤ Real.exp (p + 1) := by
      linarith [Real.add_one_le_exp (p + 1)]
    calc
      _ = 32 * ((nX : ℝ) + 1) * Real.exp p := by
        simp [unconditionedSpatialTrimFraction, Real.exp_neg]
      _ ≤ Real.exp 32 * Real.exp (p + 1) * Real.exp p := by gcongr
      _ = Real.exp (2 * p + 33) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp P := Real.exp_le_exp.mpr
        (by dsimp only [P]; linarith [Nat.cast_nonneg (α := ℝ) c])
  have hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P := by
    have hcExp : (c : ℝ) ≤ Real.exp c :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    exact (hc.trans hcExp).trans
      (Real.exp_le_exp.mpr (by dsimp only [P]; linarith))
  apply (unconditionedSpatialWidthCutoff_le_exp hP
    (show 0 ≤ (scalarNativeDimension s : ℝ) + t by positivity)
    hW hτ hτP hprofile).trans
  apply Real.exp_le_exp.mpr
  simpa [Q, P, t, Polynomial.eval₂_pow] using hbudget p hp0

end Erdos3.VectorPolynomial

end

end OAI
end

