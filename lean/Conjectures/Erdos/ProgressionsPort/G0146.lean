import Conjectures.Erdos.ProgressionsPort.G0142
import Conjectures.Erdos.ProgressionsPort.G0143
import Conjectures.Erdos.ProgressionsPort.G0144

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFlexibleOriginalMesh
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

def AllocatedReferenceSelectedIdealAt (D Psp E e t : ℝ) (δ : ℝ≥0) (K : ℕ) : Prop :=
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  let error := allocatedReferenceIdealError m D Psp E
  let gainLog := allocatedProfileGainLog m D Psp w
  ∀ (_hmPsp : ((m + 1 : ℕ) : ℝ) ≤ Psp) (_hdimPsp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hGPsp : (Fintype.card G : ℝ) ≤ Psp)
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (_hσt : ∀ j, σ j ≤ t)
    {pNum : ℝ} (_hPspNum : Psp ≤ pNum)
    (_hcount : ∀ j : Fin m, (Fintype.card
      (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp pNum)
    (_herrorNum : profileReferenceErrorLog Psp E ≤ pNum)
    (_hRefineNum : (m + 1 : ℕ) * Psp + Psp ^ 2 + (dim + 1 : ℕ) ≤ pNum)
    (_hRP : ∀ j, R j ≤ Real.exp pNum) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp pNum)
    (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp pNum),
  let S := allocatedIdealScale (G := G) B U b hR hσ D pNum e w error
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  (S.value : ℝ) ≤ Real.exp lengthLog ∧
  ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1) (_hMkPsp : (Mk : ℝ) ≤ Real.exp Psp),
  ∃ (modulus : ℕ) (hmodulus : 0 < modulus),
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    modulus ≤ Mk ^ (m + 1) ∧
    (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
    (∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range) ∧
    ∃ (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
      (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0),
    (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (jetRows j) (s j) (hA j) (1 / (Mk : ℝ))) ∧
    ∀ (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets a.val.1 ↪ B a.val)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type*} [Fintype X] [DecidableEq X]
    (_hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (q : X → ℕ) (_hq : ∀ t, 0 < q t) (_hqPsp : ∀ t, (q t : ℝ) ≤ Real.exp Psp),
    let refined := residueRefinedPeriod modulus q
    ∃ hRefined : 0 < refined,
    let : NeZero refined := ⟨hRefined.ne'⟩
    (∀ t, q t * modulus ∣ refined) ∧
    (refined : ℝ) ≤ Real.exp ((m + 1 : ℕ) * Psp + Fintype.card X * Psp) ∧
    ∃ hsize : ∀ a, (Fintype.card (Fin dim) + 1) * refined ≤
      principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S) a,
    ∃ (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
    (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
    (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 →
      ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u jetRows j v) modulus = residue u r j) ∧
    (∀ (hσ1 : ∀ j, σ j ≤ 1) u r (z : AllocatedLongJetRows B U b S jets),
      |(allocatedLongResidueWeights B U b S refined hRefined r hsize).mean
          (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := jets) a) *
            allocatedLongJetDensity B U b hR hσ S x u v jetRows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u jetRows s hA modulus (residue u r) z| ≤
          physicalIdealErrorShare error (allocatedIdealVolumeEnvelope m D pNum)) ∧
    AllocatedFixedDataSourceAt B U b hR hσ S x jetRows X hMk selection hx modulus s hA
      q reference residue hb o bW d
      (physicalIdealErrorShare error (allocatedIdealVolumeEnvelope m D pNum)) ∧
    ∀ (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    {Rrank : ℝ}
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (_hτP : 1 / τ ≤ Real.exp pNum)
    (spatialMesh : ℝ) (_hspatialMesh : 0 < spatialMesh)
    {Dsp : ℝ}
    (_hDsp : Dsp ≤ Real.exp Psp) (_hWscale : W ≤ Dsp * (S.value : ℝ)),
    let input := allocatedActualProfileInput m D pNum e gainLog lengthLog
    let Pout := allocatedProfileFourierOutput input
    (∀ a, Real.exp ((Pout + K) ^ K) ≤ (N a : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun a => (N a : ℝ)) Rrank (U j) (p j)) →
    Real.exp ((Pout + K) ^ K) ≤ Rrank →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ w, ‖test w‖ ≤ 1) →
    ∀ Z : ℝ, 1 / 2 ≤ Z →
    allocatedRefinedReferenceTailBound (τ := τ) (ξ := ξ)
      B U b hR hσ S x jetRows X hMk selection hx modulus q reference hb o bW d
      N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test
      (physicalIdealErrorShare error (allocatedIdealVolumeEnvelope m D pNum))
      (Z * Real.exp (-E)) ∧
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus s hA q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z δ‖ ≤ Real.exp (-E)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))
local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_reference_chosen_ideal
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {D Psp E : ℝ} (hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (hPsp : 0 ≤ Psp) (hE : 0 ≤ E) :
    ∃ K : ℕ, 2 ≤ K ∧
      let target := profileReferenceErrorLog Psp E
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) hLayer A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) hLayer
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B hLayer a)) hLayer
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          AllocatedReferenceChosenIdealAt.{_, _, _, uGeom, uCover, uSpace}
            (G := G) (dim := dim) B D Psp E e t δ K := by
  let target := profileReferenceErrorLog Psp E
  have htarget : 0 ≤ target := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    dsimp [target, profileReferenceErrorLog]
    linarith
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  have hgain := allocatedProfileGainLog_nonneg m hdim.nonneg hPsp hw
  have he : 0 ≤ physicalIdealSmoothingLog (B := B)
      (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
      hLayer A T target (allocatedProfileGainLog m D Psp w) :=
    physicalIdealSmoothingLog_nonneg hLayer A T htarget hgain
  obtain ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcompare⟩ :=
    exists_allocated_reference_actual_ideal (G := G) (dim := dim)
      B ψ hψ hrange hzero hone A T hLip hTransition hdim hPsp hE
  exact ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1,
    allocatedReferenceActualIdealAt_chooseScale B hdim hPsp hE he hcompare⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))
local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_reference_prescribed_ideal
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {D Psp E : ℝ} (hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (hPsp : 0 ≤ Psp) (hE : 0 ≤ E) :
    ∃ K : ℕ, 2 ≤ K ∧
      let target := profileReferenceErrorLog Psp E
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) hLayer A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) hLayer
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B hLayer a)) hLayer
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          AllocatedReferencePrescribedIdealAt.{_, _, _, uGeom, uCover, uSpace}
            (G := G) (dim := dim) B D Psp E e t δ K := by
  let target := profileReferenceErrorLog Psp E
  have htarget : 0 ≤ target := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    dsimp [target, profileReferenceErrorLog]
    linarith
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  have hgain := allocatedProfileGainLog_nonneg m hdim.nonneg hPsp hw
  have he : 0 ≤ physicalIdealSmoothingLog (B := B)
      (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
      hLayer A T target (allocatedProfileGainLog m D Psp w) :=
    physicalIdealSmoothingLog_nonneg hLayer A T htarget hgain
  obtain ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcompare⟩ :=
    exists_allocated_reference_chosen_ideal (G := G) (dim := dim)
      B ψ hψ hrange hzero hone A T hLip hTransition hdim hPsp hE
  obtain ⟨Ktail, hKtail, htail⟩ :=
    exists_allocated_ideal_reference_tail.{uG, uI, uB, uGeom, uCover, uSpace} m dim
  exact ⟨max K Ktail, hK.trans (le_max_left _ _), δ, hδ, hδ1, hδeq, hδe, ht, ht1,
    allocatedReferenceChosenIdealAt_prescribeData B hdim hPsp hE he hK hKtail htail hcompare⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))

theorem allocatedReferenceChosenIdealAt_selectData
    {D Psp E e t : ℝ} {δ : ℝ≥0} {K Ktail : ℕ}
    (hdimensions : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (hPsp : 0 ≤ Psp) (hE : 0 ≤ E) (he : 0 ≤ e)
    (hK : 2 ≤ K) (hKtail : 2 ≤ Ktail)
    (htail : AllocatedIdealReferenceTailAt.{uG, uI, uB, uGeom, uCover, uSpace} m dim Ktail)
    (hcompare : AllocatedReferenceChosenIdealAt.{_, _, _, uGeom, uCover, uSpace}
      (G := G) (dim := dim) B D Psp E e t δ K) :
    AllocatedReferenceSelectedIdealAt.{_, _, _, uGeom, uCover, uSpace}
      (G := G) (dim := dim) B D Psp E e t δ (max K Ktail) := by
  have hprescribed := allocatedReferenceChosenIdealAt_prescribeData B hdimensions
    hPsp hE he hK hKtail htail hcompare
  intro hmPsp hdimPsp hGPsp J _ U b R σ hR hσ hσt pNum hPspNum hcount
    herrorNum hRefineNum hRP hRi hσi
  obtain ⟨hS, hdata⟩ := hprescribed hmPsp hdimPsp hGPsp U b hR hσ hσt
    hPspNum hcount herrorNum hRefineNum hRP hRi hσi
  refine ⟨hS, ?_⟩
  intro x Mk hMk selection hx hqDim hMkPsp
  obtain ⟨modulus, hmodulus, hmodulusM, hspatial, hperiod⟩ :=
    goodKernel_common_period selection x hx (m + 1) (by omega)
      (fun j : Fin m => j.val + 1) (fun j => by omega) jetRows
      (fun _ => Subtype.val_injective) (fun _ z => z.property)
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  exact ⟨modulus, hmodulus, hmodulusM, hspatial, hperiod,
    hdata x hMk selection hx hqDim hMkPsp modulus hmodulus hmodulusM hspatial hperiod⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))

def AllocatedCommonReferenceAt (p Psp E e t : ℝ) (δ : ℝ≥0) (K : ℕ) : Prop :=
  ∀ {c : ℝ} (_hc : 0 ≤ c) {J : Fin m → Type uGeom} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (_hσt : ∀ j, σ j ≤ t) (_hR1 : ∀ j, R j ≤ 1)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp c) (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp c),
    AllocatedReferenceAtScale.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim) B U b hR hσ
      (allocatedComparisonDimension m p) Psp E e (allocatedCommonScaleNumeric m p c Psp E) δ K

theorem allocatedReferencePrescribedIdealAt_commonScale
    {p Psp E e t : ℝ} {δ : ℝ≥0} {K : ℕ}
    (hp : 0 ≤ p) (hPsp : 0 ≤ Psp) (hE : 0 ≤ E)
    (hdim : dim ≤ m + 1) (hmPsp : ((m + 2 : ℕ) : ℝ) ≤ Psp) (hpPsp : p ≤ Psp)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hcompare : AllocatedReferencePrescribedIdealAt.{uG,uI,uB,uGeom,uCover,uSpace}
      (G := G) (dim := dim) B (allocatedComparisonDimension m p) Psp E e t δ K) :
    AllocatedCommonReferenceAt.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim) B p Psp E e t δ K := by
  intro c hc J _ U b R σ hR hσ hσt hR1 hRi hσi
  obtain ⟨hq, _, hcq, hPq, hcountq, herrorq, hrefineq⟩ :=
    allocatedCommonScaleNumeric_bounds m hp hc hPsp hE
  have hdim' : ((dim + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by
    exact_mod_cast (show dim + 1 ≤ m + 2 by omega)
  have hm' : ((m + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (show m + 1 ≤ m + 2 by omega)
  have hG : (Fintype.card G : ℝ) ≤ Psp :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans (hvars.trans hpPsp)
  have hcount := allocatedSiteScale_coefficient_count B hp hvars
  exact hcompare (hm'.trans hmPsp) (hdim'.trans hmPsp) hG U b hR hσ hσt
    hPq (fun j => (hcount j).trans (Real.exp_le_exp.mpr hcountq)) herrorq
    (by linarith) (fun j => (hR1 j).trans (Real.one_le_exp_iff.mpr hq))
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hcq))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hcq))

theorem exists_allocated_common_reference
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {p Psp E : ℝ} (hp : 0 ≤ p) (hPsp : 0 ≤ Psp) (hE : 0 ≤ E)
    (hdim : dim ≤ m + 1) (hmPsp : ((m + 2 : ℕ) : ℝ) ≤ Psp) (hpPsp : p ≤ Psp)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    ∃ K : ℕ, 2 ≤ K ∧
      let D := allocatedComparisonDimension m p
      let target := profileReferenceErrorLog Psp E
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) (layerSamplerDegree I n) A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B (layerSamplerDegree I n) a))
          (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          AllocatedCommonReferenceAt.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim) B p Psp E e t δ K := by
  have hdimensions := allocatedComparisonDimensions_of_primitive B jetRows
    (by simpa only [Fintype.card_fin] using hdim) (fun _ => Subtype.val_injective) hp hvars hI hn
  obtain ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcompare⟩ :=
    exists_allocated_reference_prescribed_ideal.{uG,uI,uB,uGeom,uCover,uSpace} B
      ψ hψ hrange hzero hone A T hLip hTransition hdimensions hPsp hE
  exact ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1,
    allocatedReferencePrescribedIdealAt_commonScale B hp hPsp hE hdim hmPsp hpPsp hvars hcompare⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))
local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_reference_selected_ideal
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {D Psp E : ℝ} (hdim : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (hPsp : 0 ≤ Psp) (hE : 0 ≤ E) :
    ∃ K : ℕ, 2 ≤ K ∧
      let target := profileReferenceErrorLog Psp E
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) hLayer A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) hLayer
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B hLayer a)) hLayer
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          AllocatedReferenceSelectedIdealAt.{_, _, _, uGeom, uCover, uSpace}
            (G := G) (dim := dim) B D Psp E e t δ K := by
  let target := profileReferenceErrorLog Psp E
  have htarget : 0 ≤ target := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    dsimp [target, profileReferenceErrorLog]
    linarith
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  have hgain := allocatedProfileGainLog_nonneg m hdim.nonneg hPsp hw
  have he : 0 ≤ physicalIdealSmoothingLog (B := B)
      (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
      hLayer A T target (allocatedProfileGainLog m D Psp w) :=
    physicalIdealSmoothingLog_nonneg hLayer A T htarget hgain
  obtain ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcompare⟩ :=
    exists_allocated_reference_chosen_ideal (G := G) (dim := dim)
      B ψ hψ hrange hzero hone A T hLip hTransition hdim hPsp hE
  obtain ⟨Ktail, hKtail, htail⟩ :=
    exists_allocated_ideal_reference_tail.{uG, uI, uB, uGeom, uCover, uSpace} m dim
  exact ⟨max K Ktail, hK.trans (le_max_left _ _), δ, hδ, hδ1, hδeq, hδe, ht, ht1,
    allocatedReferenceChosenIdealAt_selectData B hdim hPsp hE he hK hKtail htail hcompare⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))

def AllocatedCommonOriginalMeshAt (p Psp E e t : ℝ) (δ : ℝ≥0) (A T Kproj Kideal : ℕ) : Prop :=
  ∀ {c : ℝ} (_hc : 0 ≤ c) {J : Fin m → Type uGeom} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (_hσt : ∀ j, σ j ≤ t) (_hR1 : ∀ j, R j ≤ 1)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp c) (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp c),
    AllocatedOriginalPrescribedMeshAtScale.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim) B U b hR hσ
      (allocatedComparisonDimension m p) Psp E e (allocatedCommonScaleNumeric m p c Psp (E + 4)) δ A T Kproj Kideal

theorem allocatedOriginalPrescribedMeshAt_commonScale
    {p Psp E e t : ℝ} {δ : ℝ≥0} {A T Kproj Kideal : ℕ}
    (hp : 0 ≤ p) (hPsp : 0 ≤ Psp) (hE : 0 ≤ E)
    (hdim : dim ≤ m + 1) (hmPsp : ((m + 2 : ℕ) : ℝ) ≤ Psp) (hpPsp : p ≤ Psp)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (horiginal : AllocatedOriginalPrescribedMeshAt.{uG,uI,uB,uGeom,uCover,uSpace}
      (G := G) (dim := dim) B (allocatedComparisonDimension m p) Psp E e t δ A T Kproj Kideal) :
    AllocatedCommonOriginalMeshAt.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim)
      B p Psp E e t δ A T Kproj Kideal := by
  intro c hc J _ U b R σ hR hσ hσt hR1 hRi hσi
  have hE4 : 0 ≤ E + 4 := by linarith
  obtain ⟨hq, _, hcq, hPq, hcountq, herrorq, hrefineq⟩ :=
    allocatedCommonScaleNumeric_bounds m hp hc hPsp hE4
  have hdim' : ((dim + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by
    exact_mod_cast (show dim + 1 ≤ m + 2 by omega)
  have hm' : ((m + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (show m + 1 ≤ m + 2 by omega)
  have hG : (Fintype.card G : ℝ) ≤ Psp :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans (hvars.trans hpPsp)
  have hvarsGrowth : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp Psp :=
    (hvars.trans hpPsp).trans (by linarith [Real.add_one_le_exp Psp])
  have hcount := allocatedSiteScale_coefficient_count B hp hvars
  exact horiginal (hm'.trans hmPsp) (hdim'.trans hmPsp) hG hvarsGrowth U b hR hσ hσt
    hPq (fun j => (hcount j).trans (Real.exp_le_exp.mpr hcountq)) herrorq
    (by linarith) (fun j => (hR1 j).trans (Real.one_le_exp_iff.mpr hq))
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hcq))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hcq))

theorem exists_allocated_common_original_mesh
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {p Psp E : ℝ} (hp : 0 ≤ p) (hPsp : 0 ≤ Psp) (hE : 0 ≤ E)
    (hdim : dim ≤ m + 1) (hmPsp : ((m + 2 : ℕ) : ℝ) ≤ Psp) (hpPsp : p ≤ Psp)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    ∃ K : ℕ, 2 ≤ K ∧
      let D := allocatedComparisonDimension m p
      let target := profileReferenceErrorLog Psp (E + 4)
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) (layerSamplerDegree I n) A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B (layerSamplerDegree I n) a))
          (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          ∃ A₀ T₀ Kproj : ℕ, 2 ≤ A₀ ∧ 2 ≤ T₀ ∧ 2 ≤ Kproj ∧
            AllocatedCommonOriginalMeshAt.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim)
              B p Psp E e t δ A₀ T₀ Kproj K := by
  have hdimensions := allocatedComparisonDimensions_of_primitive B jetRows
    (by simpa only [Fintype.card_fin] using hdim) (fun _ => Subtype.val_injective) hp hvars hI hn
  have hE4 : 0 ≤ E + 4 := by linarith
  have htarget : 0 ≤ profileReferenceErrorLog Psp (E + 4) := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    unfold profileReferenceErrorLog
    linarith
  have hw : 0 ≤ (m * 2 ^ (m + 1) : ℕ) * Psp := mul_nonneg (Nat.cast_nonneg _) hPsp
  have hgain := allocatedProfileGainLog_nonneg m hdimensions.nonneg hPsp hw
  have he := physicalIdealSmoothingLog_nonneg (B := B)
    (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
    (layerSamplerDegree I n) A T htarget hgain
  obtain ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcompare⟩ :=
    exists_allocated_reference_prescribed_ideal.{uG,uI,uB,uGeom,uCover,uSpace} B
      ψ hψ hrange hzero hone A T hLip hTransition hdimensions hPsp hE4
  obtain ⟨A₀, T₀, Kproj, hA₀, hT₀, hKproj, horiginal⟩ :=
    allocatedReferencePrescribedIdealAt_original_mesh B hdimensions hPsp hE he ht1 hK hcompare
  exact ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1, A₀, T₀, Kproj, hA₀, hT₀, hKproj,
    allocatedOriginalPrescribedMeshAt_commonScale B hp hPsp hE hdim hmPsp hpPsp hvars horiginal⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uG uI uB uGeom uCover uSpace

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
variable {dim : ℕ}

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

section FixedScale

variable {J : Fin m → Type uGeom} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

def AllocatedOriginalResidueWeightedMeshAtScale (D Psp E e pNum : ℝ) (δ : ℝ≥0)
    (A T Kproj Kideal : ℕ) : Prop :=
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  let error := allocatedReferenceIdealError m D Psp (E + 4)
  let gainLog := allocatedProfileGainLog m D Psp w
  let S := allocatedIdealScale (G := G) B U b hR hσ D pNum e w error
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  let Pbase := allocatedIdealSourceBudget m D pNum e w error
  let l := allocatedSpatialLateLog (G := G) B Pbase Pbase
  let F := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
  let Q := allocatedSourceSamplingBudget m dim A Pbase E l F
  let K := max T (max Kproj Kideal)
  (S.value : ℝ) ≤ Real.exp lengthLog ∧
  ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1) (_hMkPsp : (Mk : ℝ) ≤ Real.exp Psp),
  ∃ (d : ℕ) (hd : 0 < d),
    let : NeZero d := ⟨hd.ne'⟩
    (d : ℝ) ≤ Real.exp ((Pbase + A) ^ A) ∧
  ∀ (modulus : ℕ) (hmodulus : 0 < modulus),
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    ∀ (_hmodulusSize : modulus ≤ Mk ^ (m + 1))
      (_hspatialPeriod : ∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection))
      (_hcoefficientPeriod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range),
    ∃ (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
      (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0),
    (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (jetRows j) (s j) (hA j) (1 / (Mk : ℝ))) ∧
    ∀ (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets a.val.1 ↪ B a.val)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Kcov : Fin m → Type uCover} [∀ j, Fintype (Kcov j)]
    (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type uSpace} [Fintype X] [DecidableEq X]
    (_hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (q : X → ℕ) (_hq : ∀ t, 0 < q t) (_hqPsp : ∀ t, (q t : ℝ) ≤ Real.exp Psp),
    let refined := residueRefinedPeriod modulus q
    ∃ hRefined : 0 < refined,
    let : NeZero refined := ⟨hRefined.ne'⟩
    (∀ t, q t * modulus ∣ refined) ∧
    (refined : ℝ) ≤ Real.exp ((m + 1 : ℕ) * Psp + Fintype.card X * Psp) ∧
    ∃ hsize : ∀ a, (Fintype.card (Fin dim) + 1) * refined ≤
      principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S) a,
    ∃ (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
    (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
    (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 →
      ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u jetRows j v) modulus = residue u r j) ∧
    let W := allocatedPhysicalRootBudget B U b S (fun _ => 0)
    let hW := allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
    let indices := PrincipalTupleIndex B (layerSamplerDegree I n)
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp (E + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp (E + 2)
    let mesh := normalizedTupleRadius X selection Mk Psp (E + 2) W / 4
    ∀ (small : ℝ) (_hsmall : 0 < small) (_hsmallMesh : small ≤ mesh)
    {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Q + K) ^ K) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Q + K) ^ K) ≤ rank)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (Z : ℝ) (_hZ : 1 / 2 ≤ Z),
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N) z,
    ‖allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
        (physicalCubeSiteTest test) Z poly hmem -
      allocatedWholeIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus q reference hb o bW d
        N hW small base cells (physicalCubeEuclideanSample U d poly hmem) (physicalCubeSiteTest test) Z δ‖ ≤
      Real.exp (-E)

theorem allocatedOriginalPrescribedMeshAtScale_residue_weighted
    {D Psp E e pNum : ℝ} {δ : ℝ≥0} {A T Kproj Kideal : ℕ}
    (horiginal : AllocatedOriginalPrescribedMeshAtScale.{uG,uI,uB,uGeom,uCover,uSpace}
      (G := G) (dim := dim) B U b hR hσ D Psp E e pNum δ A T Kproj Kideal) :
    AllocatedOriginalResidueWeightedMeshAtScale.{uG,uI,uB,uGeom,uCover,uSpace}
      (G := G) (dim := dim) B U b hR hσ D Psp E e pNum δ A T Kproj Kideal := by
  unfold AllocatedOriginalResidueWeightedMeshAtScale
  intro w error gainLog S lengthLog Pbase l F Q K
  obtain ⟨hS, horiginal⟩ := horiginal
  refine ⟨hS, ?_⟩
  intro x Mk hMk selection hx hqDim hMkPsp
  obtain ⟨d, hd, hdb, horiginal⟩ := horiginal x hMk selection hx hqDim hMkPsp
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro modulus hmodulus
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  intro _ hmodulusSize hspatialPeriod hcoefficientPeriod
  obtain ⟨s, hA, hinverse, horiginal⟩ := horiginal modulus hmodulus
    hmodulusSize hspatialPeriod hcoefficientPeriod
  refine ⟨s, hA, hinverse, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp Cinv hCinv hchart hsmall μ _ _ ν _ _
    X _ _ hXPsp q hq hqPsp refined
  obtain ⟨hRefined, hdiv, hRefinedBound, hsize, reference, residue, href, hresidue, horiginal⟩ :=
    horiginal block hb o bW C V hC hV hCp hVp Cinv hCinv hchart hsmall μ ν hXPsp q hq hqPsp
  let : NeZero (residueRefinedPeriod modulus q) := ⟨hRefined.ne'⟩
  refine ⟨hRefined, hdiv, hRefinedBound, hsize, reference, residue, href, hresidue, ?_⟩
  intro W hW indices ξ hξ mesh small hsmallMeshPos hsmallMesh τ hτ hτP N hN hsizeN poly hpoly hmem rank hrank hRank
    base cells hcells test htest Z hZ
  obtain ⟨hmass, he⟩ := horiginal small hsmallMeshPos hsmallMesh hτ hτP N hN hsizeN poly hpoly hmem hrank hRank
    base cells hcells test htest Z hZ
  refine ⟨hmass, ?_⟩
  have hid := allocatedRefinedIdealReference_residue_weighted (τ := τ) (ξ := ξ)
    B U b hR hσ S x jetRows X hMk selection hx modulus q reference residue hb o bW d
    N hW small base cells (physicalCubeEuclideanSample U d poly hmem) (physicalCubeSiteTest test) Z
    δ hcoefficientPeriod hRefined hsize href hresidue
  rw [hid] at he
  exact he

end FixedScale

def AllocatedCommonResidueWeightedOriginalMeshAt (p Psp E e t : ℝ) (δ : ℝ≥0) (A T Kproj Kideal : ℕ) : Prop :=
  ∀ {c : ℝ} (_hc : 0 ≤ c) {J : Fin m → Type uGeom} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (_hσt : ∀ j, σ j ≤ t) (_hR1 : ∀ j, R j ≤ 1)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp c) (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp c),
    AllocatedOriginalResidueWeightedMeshAtScale.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim) B U b hR hσ
      (allocatedComparisonDimension m p) Psp E e (allocatedCommonScaleNumeric m p c Psp (E + 4)) δ A T Kproj Kideal

theorem allocatedCommonOriginalMeshAt_residue_weighted
    {p Psp E e t : ℝ} {δ : ℝ≥0} {A T Kproj Kideal : ℕ}
    (horiginal : AllocatedCommonOriginalMeshAt.{uG,uI,uB,uGeom,uCover,uSpace}
      (G := G) (dim := dim) B p Psp E e t δ A T Kproj Kideal) :
    AllocatedCommonResidueWeightedOriginalMeshAt.{uG,uI,uB,uGeom,uCover,uSpace}
      (G := G) (dim := dim) B p Psp E e t δ A T Kproj Kideal := by
  intro c hc J _ U b R σ hR hσ hσt hR1 hRi hσi
  exact allocatedOriginalPrescribedMeshAtScale_residue_weighted B U b hR hσ
    (horiginal hc U b hR hσ hσt hR1 hRi hσi)

theorem exists_allocated_common_residue_weighted_original_mesh
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {p Psp E : ℝ} (hp : 0 ≤ p) (hPsp : 0 ≤ Psp) (hE : 0 ≤ E)
    (hdim : dim ≤ m + 1) (hmPsp : ((m + 2 : ℕ) : ℝ) ≤ Psp) (hpPsp : p ≤ Psp)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p) :
    ∃ K : ℕ, 2 ≤ K ∧
      let D := allocatedComparisonDimension m p
      let target := profileReferenceErrorLog Psp (E + 4)
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => jets a.1)
        (α := Fin dim) (layerSamplerDegree I n) A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B (layerSamplerDegree I n) a))
          (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          ∃ A₀ T₀ Kproj : ℕ, 2 ≤ A₀ ∧ 2 ≤ T₀ ∧ 2 ≤ Kproj ∧
            AllocatedCommonResidueWeightedOriginalMeshAt.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim)
              B p Psp E e t δ A₀ T₀ Kproj K := by
  obtain ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1, A₀, T₀, Kproj, hA₀, hT₀, hKproj, horiginal⟩ :=
    exists_allocated_common_original_mesh.{uG,uI,uB,uGeom,uCover,uSpace}
      (G := G) (dim := dim) B ψ hψ hrange hzero hone A T hLip hTransition
      hp hPsp hE hdim hmPsp hpPsp hvars hI hn
  exact ⟨K, hK, δ, hδ, hδ1, hδeq, hδe, ht, ht1, A₀, T₀, Kproj, hA₀, hT₀, hKproj,
    allocatedCommonOriginalMeshAt_residue_weighted B horiginal⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped ContDiff BigOperators Classical NNReal

universe uG uI uB uGeom uCover uSpace

theorem exists_uniform_allocated_flexible_original_mesh (m dim : ℕ) :
    ∃ K A₀ T₀ Kproj : ℕ, 2 ≤ K ∧ 2 ≤ A₀ ∧ 2 ≤ T₀ ∧ 2 ≤ Kproj ∧
    ∀ {G : Type uG} [Fintype G] [DecidableEq G]
      {I : Fin m → Type uI} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)]
    (ψ : ℝ → ℝ) (_hψ : ContDiff ℝ ∞ ψ) (_hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (_hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (_hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (_hLip : LipschitzWith A ψ) (_hTransition : LipschitzWith T Real.smoothTransition)
    {p Psp E : ℝ} (_hp : 0 ≤ p) (_hPsp : 0 ≤ Psp) (_hE : 0 ≤ E)
    (_hdim : dim ≤ m + 1) (_hmPsp : ((m + 2 : ℕ) : ℝ) ≤ Psp) (_hpPsp : p ≤ Psp)
    (_hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (_hn : ∀ j, (n j : ℝ) ≤ p),
      let D := allocatedComparisonDimension m p
      let target := profileReferenceErrorLog Psp (E + 4)
      let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
      let gainLog := allocatedProfileGainLog m D Psp w
      let ε := physicalIdealErrorShare target gainLog
      let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (a.1.val + 1))
        (α := Fin dim) (layerSamplerDegree I n) A T target gainLog
      ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
        (δ : ℝ) = booleanRegularizationRadius (B := B)
          (O := fun a : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (a.1.val + 1)) (α := Fin dim) (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T (ε / 2) ∧ (δ : ℝ)⁻¹ ≤ Real.exp e ∧
        let t := booleanMassPerturbationScale (B := B)
          (O := fun a : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (a.1.val + 1)) (α := Fin dim)
          ((G × Option (Fin dim)) ⊕ (Σ a, SamplerCoefficientSlot G B (layerSamplerDegree I n) a))
          (layerSamplerDegree I n)
          (unitProfilePrincipalSize (B := B)) (fun a => 2 * unitProfilePrincipalSize (B := B) a)
          A T m 1 (ε / 2)
        0 < t ∧ t ≤ 1 ∧
          ∀ (e' t' : ℝ), e ≤ e' → t' ≤ t →
            AllocatedCommonResidueWeightedOriginalMeshAt.{uG,uI,uB,uGeom,uCover,uSpace} (G := G) (dim := dim)
              B p Psp E e' t' δ A₀ T₀ Kproj K := by
  obtain ⟨K, hK, hreference⟩ :=
    exists_uniform_allocated_reference_prescribed_flexible.{uG,uI,uB,uGeom,uCover,uSpace} m dim
  obtain ⟨A₀, T₀, Kproj, hA₀, hT₀, hKproj, hfamily⟩ :=
    exists_allocated_ideal_density_source_family.{uSpace,uG,uI,uB,uGeom} m dim
  refine ⟨K, A₀, T₀, Kproj, hK, hA₀, hT₀, hKproj, ?_⟩
  intro G _ _ I _ n B _ ψ hψ hrange hzero hone A T hLip hTransition p Psp E
    hp hPsp hE hdim hmPsp hpPsp hvars hI hn
  let jets := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
  let jetRows := fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim))
  have hdimensions := allocatedComparisonDimensions_of_primitive B jetRows
    (by simpa only [Fintype.card_fin] using hdim) (fun _ => Subtype.val_injective) hp hvars hI hn
  have hE4 : 0 ≤ E + 4 := by linarith
  have htarget : 0 ≤ profileReferenceErrorLog Psp (E + 4) := by
    have hs := coefficientErrorSpatialLog_nonneg hPsp
    unfold profileReferenceErrorLog
    linarith
  have hw : 0 ≤ (m * 2 ^ (m + 1) : ℕ) * Psp := mul_nonneg (Nat.cast_nonneg _) hPsp
  have hgain := allocatedProfileGainLog_nonneg m hdimensions.nonneg hPsp hw
  have he := physicalIdealSmoothingLog_nonneg (B := B)
    (O := fun a : LayerSamplerAxis I n => jets a.1) (α := Fin dim)
    (layerSamplerDegree I n) A T htarget hgain
  obtain ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, hcompare⟩ :=
    hreference B
      ψ hψ hrange hzero hone A T hLip hTransition hdimensions hPsp hE4
  refine ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, ?_⟩
  intro e' t' hee htt
  have horiginal := allocatedReferencePrescribedIdealAt_original_mesh_of_family B
    hdimensions hPsp hE (he.trans hee) (htt.trans ht1) hK (hcompare e' t' hee htt)
    hT₀ hKproj hfamily
  intro c
  exact allocatedCommonOriginalMeshAt_residue_weighted B
    (allocatedOriginalPrescribedMeshAt_commonScale B hp hPsp hE hdim hmPsp hpPsp hvars horiginal)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedFullGridResidueWitness
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (q : ℕ)

local notation "tupleType" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
  (allocatedPrincipalSides B U b S)
local notation "tuples" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
local notation "labelType" => PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q
local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S

structure AllocatedFullGridResidueWitness (r : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q)) where
  representative : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
    (allocatedPrincipalSides B U b S)
  label_eq : principalResidueLabel q representative = r
  positive : 0 < (tuples).mass (Finset.univ.filter
    (fun y => principalResidueLabel q y = principalResidueLabel q representative))
  expansion : gridAxes → ScalarSiteExpansion.{0,0} (Finset (Fin dim))

theorem exists_allocated_full_grid_residue_witnesses
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B (Fin dim) (fun j : Fin m => (rowSets j : Type)) D)
    (hα : Fintype.card (Fin dim) ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hq : 0 < q) (hqv : (q : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E) (hδE : δ⁻¹ ≤ Real.exp E)
    (hsize : (Fintype.card (Fin dim) + 1) * q ≤ S.value)
    (hgamma : ∀ a : gridAxes, principalProfileSize (R (ig a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a).1 (ig a).2)) ≤ 1)
    (hσ1 : ∀ a : gridAxes, σ (ig a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope (Fin dim) L 1 0 q ≤ P)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hB : ∀ a : gridAxes, max
      (positiveModerateSpectrumBlockCount (ig a).1.val (rowSets (ig a).1).card
        ((layerTailDegree m + 2) * (rowSets (ig a).1).card))
      (uniformSpectrumBlockCount (ig a).1.val (rowSets (ig a).1).card
        (((ig a).1.val + 1) * (rowSets (ig a).1).card)) ≤
      Fintype.card (B ⟨(ig a).1, Sum.inr (ig a).2⟩)) :
    let O := allocatedMixedJointSiteLog m D p v (E + allocatedFullGridWindowLog D)
    ∃ W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
        AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val,
      ∀ r, (∀ a, ((W r).expansion a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (z : AllocatedFrozenJetRows B U b S (rowTypes)),
        ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
          ((∏ a : gridAxes, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q
            (principalResidueLabel q (W r).representative) (W r).positive a (z a)).toReal : ℝ) : ℂ) -
          allocatedFullGridSiteApproximation B U b S rowSets (W r).expansion z‖ ≤
            allocatedFullGridPointTolerance D δ := by
  have hreps (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    (tuples).exists_mem_positive_fiber (principalResidueLabel q) r.val r.property
  choose rep hrep using hreps
  have hc (r : AllocatedPositiveResidue (dim := dim) B U b S q) :
      0 < (tuples).mass (Finset.univ.filter
        (fun y => principalResidueLabel q y = principalResidueLabel q (rep r))) := by
    simpa only [hrep r] using r.property
  have hex (r : AllocatedPositiveResidue (dim := dim) B U b S q) :=
    exists_allocated_full_grid_site_approximation B U b hR hσ S rowSets q
      (principalResidueLabel q (rep r)) (hc r) hD hα hP hp hv hPp hq hqv
      (allocatedFullGridPointTolerance_pos (D := D) hδ)
      (add_nonneg hE (allocatedFullGridWindowLog_nonneg hD.nonneg))
      (allocatedFullGridPointTolerance_inv hδE) hsize hgamma hσ1 L hL hcP hsP hrows hB
  choose e hbounds herror using hex
  let W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
      AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val :=
    fun r => ⟨rep r, hrep r, hc r, e r⟩
  exact ⟨W, fun r => ⟨hbounds r, herror r⟩⟩

variable {r : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q)}
variable (w : AllocatedFullGridResidueWitness (dim := dim) B U b S q r)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) ((Sigma.fst (Subtype.val a)).val + 1)}) → ℝ) → ℝ)

noncomputable def allocatedFullGridResidueWitnessProfile : EuclideanJetLayers U (rowTypes) → ℂ :=
  allocatedFullGridSiteProfile B U b hR hσ S rowSets x hb o bW d q
    w.representative w.positive f w.expansion

noncomputable def allocatedSupportedFullGridResidueProfile
    (W : (r : (AllocatedPositiveResidue (dim := dim) B U b S q)) → AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
    (r : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q)) : EuclideanJetLayers U (rowTypes) → ℂ :=
  if hr : 0 < (tuples).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)) then
    allocatedFullGridResidueWitnessProfile B U b hR hσ S q (W ⟨r, hr⟩) x hb o bW d f
  else fun _ => 0

theorem allocatedSupportedFullGridResidueProfile_positive
    (W : (r : (AllocatedPositiveResidue (dim := dim) B U b S q)) → AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
    (r : (AllocatedPositiveResidue (dim := dim) B U b S q)) :
    allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f W r.val =
      allocatedFullGridResidueWitnessProfile B U b hR hσ S q (W r) x hb o bW d f := by
  unfold allocatedSupportedFullGridResidueProfile
  rw [dite_eq_left r.property]

theorem allocatedFullGridResidueWitnessProfile_error
    (hr : 0 < (tuples).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))) :
    (fun z => ((tuples).condition _ hr).complexMean (fun y =>
      (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y q f z : ℂ)) -
      allocatedFullGridResidueWitnessProfile B U b hR hσ S q w x hb o bW d f z) =
    allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows) hb o bW d q
      w.representative w.positive (fun _ => True) f
      (allocatedFullGridSelectedApproximation B U b S rowSets w.expansion)
      (allocatedFullGridNaturalVolume B U b S rowSets) := by
  rcases w with ⟨y₀, hy₀, hcell, e⟩
  subst r
  simpa only [allocatedFullGridResidueWitnessProfile, FiniteProbabilityWeights.complexMean_ofReal] using
    allocatedFullGridSiteProfile_error B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e

theorem allocatedSupportedFullGridResidueProfile_error
    (W : (r : AllocatedPositiveResidue (dim := dim) B U b S q) → AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
    (r : AllocatedPositiveResidue (dim := dim) B U b S q) :
    (fun z => ((tuples).condition _ r.property).complexMean (fun y =>
      (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y q f z : ℂ)) -
      allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f W r.val z) =
    allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows) hb o bW d q
      (W r).representative (W r).positive (fun _ => True) f
      (allocatedFullGridSelectedApproximation B U b S rowSets (W r).expansion)
      (allocatedFullGridNaturalVolume B U b S rowSets) := by
  rw [allocatedSupportedFullGridResidueProfile_positive]
  exact allocatedFullGridResidueWitnessProfile_error B U b hR hσ S q (W r) x hb o bW d f r.property

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedProductCutoffMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

def allocatedCutoffMassLog {A : Type*} [Semiring A] (D F : A) : A :=
  D * (D * (2 * D + F + 11)) + D * (D + F + 4) + 3

theorem allocatedCutoffMassLog_nonneg {D F : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) :
    0 ≤ allocatedCutoffMassLog D F := by
  unfold allocatedCutoffMassLog
  positivity

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable {D F : ℝ}
variable (hgeom : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)

include hgeom in
theorem allocatedUniformCutoffMass_exp_bound (r : ℝ≥0)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ D)
    (hF : 0 ≤ F) (hradius : 2 * (r : ℝ) ≤ Real.exp F)
    {η ε : ℝ} (hη : η ≤ 1) (hε : ε ≤ 1) :
    allocatedUniformGridVolumeCap B rowSets r *
      (2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowSets a.fst : Type _)) +
      2 * η + ε ≤ Real.exp (allocatedCutoffMassLog D F) := by
  have hD := hgeom.nonneg
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have height : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have hbinary : (2 : ℝ) ^ Fintype.card α ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (Fintype.card α) hgeom.cube
  have hblock (a : LayerSamplerAxis I n) : (Fintype.card (B a) : ℝ) ≤ D :=
    (Finset.single_le_sum (fun a _ => Nat.cast_nonneg (Fintype.card (B a)))
      (Finset.mem_univ a)).trans ((allocatedBlock_card_sum_le_variables (G := G) B).trans hvars)
  have hshort : (2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ)) ≤ Real.exp (D + F) := by
    calc
      _ ≤ Real.exp D * Real.exp F := mul_le_mul hbinary hradius (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hgridBase (a : LayerSamplerAxis I n) :
      2 * (((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) *
        (8 * ((Fintype.card (B a) : ℝ) + 1))) + 3 ≤ Real.exp (2 * D + F + 11) := by
    have hB : (Fintype.card (B a) : ℝ) + 1 ≤ Real.exp D := by
      linarith [hblock a, Real.add_one_le_exp D]
    have hinner : ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) *
        (8 * ((Fintype.card (B a) : ℝ) + 1)) ≤ Real.exp (2 * D + F + 7) := by
      calc
        _ ≤ Real.exp (D + F) * (Real.exp 7 * Real.exp D) := by gcongr
        _ = _ := by simp only [← Real.exp_add]; congr 1; ring
    exact (two_mul_add_three_exp_bound (by positivity) hinner).trans_eq (by congr 1; ring)
  have hgrid : allocatedUniformGridVolumeCap B rowSets r ≤
      Real.exp (D * (D * (2 * D + F + 11))) := by
    have hrow (j : Fin m) : ((rowSets j).card : ℝ) ≤ D := by
      simpa only [Fintype.card_coe] using hgeom.rows j
    have hpow (a : LayerSamplerAxis I n) := pow_le_exp_mul_of_le_exp
      (by positivity : 0 ≤ 2 * (((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) *
        (8 * ((Fintype.card (B a) : ℝ) + 1))) + 3)
      (hgridBase a) (by positivity) (rowSets a.fst).card (hrow a.fst)
    calc
      _ ≤ ∏ _a : LayerSamplerAxis I n, Real.exp (D * (2 * D + F + 11)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun a _ => hpow a)
      _ = Real.exp (D * (2 * D + F + 11)) ^ Fintype.card (LayerSamplerAxis I n) := by simp
      _ ≤ _ := pow_le_exp_mul_of_le_exp (Real.exp_pos _).le le_rfl (by positivity) _ hgeom.axes
  have hwindowBase : 2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1 ≤
      Real.exp (D + F + 4) := by
    apply le_trans _ (two_mul_add_three_exp_bound (add_nonneg hD hF) hshort)
    linarith
  have hwindow := pow_le_exp_mul_of_le_exp
    (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1)
    hwindowBase (by positivity)
    (Fintype.card (Σ a : LayerSamplerAxis I n, (rowSets a.fst : Type _))) hgeom.outputs
  have hmass : allocatedUniformGridVolumeCap B rowSets r *
      (2 * ((2 : ℝ) ^ Fintype.card α * (2 * (r : ℝ))) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowSets a.fst : Type _)) ≤
      Real.exp (D * (D * (2 * D + F + 11)) + D * (D + F + 4)) := by
    exact (mul_le_mul hgrid hwindow (by positivity) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  have hone : 1 ≤ Real.exp (D * (D * (2 * D + F + 11)) + D * (D + F + 4)) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hfour : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    _ ≤ 4 * Real.exp (D * (D * (2 * D + F + 11)) + D * (D + F + 4)) := by linarith
    _ ≤ Real.exp 3 * Real.exp (D * (D * (2 * D + F + 11)) + D * (D + F + 4)) :=
      mul_le_mul_of_nonneg_right hfour (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold allocatedCutoffMassLog; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

def allocatedProductCutoffMassLog {A : Type*} [Semiring A] (m : ℕ) (D c : A) : A :=
  allocatedCutoffMassLog D (8 * allocatedIdealCoverInputLog m D c + 14 + 2 * D + 2)

theorem allocatedProductCutoffMassLog_nonneg (m : ℕ) {D c : ℝ} (hD : 0 ≤ D) (hc : 0 ≤ c) :
    0 ≤ allocatedProductCutoffMassLog m D c :=
  allocatedCutoffMassLog_nonneg hD (allocatedProductChartLog_bounds m hD hc).2.1

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable {D c : ℝ}

local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets

theorem allocatedProductCutoffMass_exp_bound
    (hgeom : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ D)
    (hc : 0 ≤ c) (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ D) (hn : ∀ j, (n j : ℝ) ≤ D)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCc : ∀ j, C j ≤ Real.exp c)
    {η ε : ℝ} (hη : η ≤ 1) (hε : ε ≤ 1) :
    allocatedUniformGridVolumeCap B rowSets radius *
      (2 * ((2 : ℝ) ^ Fintype.card α * (2 * (radius : ℝ))) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowSets a.fst : Type _)) +
      2 * η + ε ≤ Real.exp (allocatedProductCutoffMassLog m D c) := by
  exact allocatedUniformCutoffMass_exp_bound B rowSets hgeom radius hvars
    (allocatedProductChartLog_bounds m hgeom.nonneg hc).2.1
    (allocatedProductIdealSiteRadius_exp_bound B rowSets hgeom hc hI hn C hC hCc) hη hε

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedCommonKernelLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem allocatedCommonScale_kernel_cutoff {dim : ℕ} [Nonempty (Fin dim)]
    {p c P e E Ebad T : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) (hEbad : 0 ≤ Ebad) (hT : 0 ≤ T)
    (hdim : (dim : ℝ) ≤ p) (hG : (Fintype.card G : ℝ) ≤ p)
    (hbudget : allocatedKernelPrimitiveBudget p Ebad T ≤ P)
    {M Dwin : ℕ} (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMT : (M : ℝ) ≤ Real.exp T) (hDwinP : (Dwin : ℝ) ≤ Real.exp p) :
    let cutoff := scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(Ebad + 1)))
    0 < cutoff ∧ (cutoff : ℝ) ≤ Real.exp P ∧
      cutoff ≤ (allocatedCommonScale (G := G) B U b hR hσ p c P e E).value := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hPq := (allocatedCommonScaleNumeric_bounds m hp hc hP hE).2.2.2.1
  obtain ⟨hpos, hcut, hscale⟩ := allocatedIdealScale_kernel_cutoff B U b hR hσ
    hp hEbad hT hD he (allocatedSiteKernelMaskLog_nonneg m hP)
    (allocatedReferenceIdealError_nonneg m hD hP hE) hdim hG (hbudget.trans hPq)
    hM hDwin hMT hDwinP
  exact ⟨hpos, hcut.trans (Real.exp_le_exp.mpr hbudget), hscale⟩

theorem allocatedCommonScale_affine_bad_probability [DecidableEq G]
    {dim : ℕ} [Nonempty (Fin dim)] {p c P e E Ebad T : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) (hEbad : 0 ≤ Ebad) (hT : 0 ≤ T)
    (hdim : (dim : ℝ) ≤ p) (hG : (Fintype.card G : ℝ) ≤ p)
    (hcard : dim * (dim + 2) ≤ Fintype.card G) (selection : Fin dim ↪ G)
    (hbudget : allocatedKernelPrimitiveBudget p Ebad T ≤ P)
    (M Dwin : ℕ) (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMT : (M : ℝ) ≤ Real.exp T) (hDwinP : (Dwin : ℝ) ≤ Real.exp p) :
    let S := allocatedCommonScale (G := G) B U b hR hσ p c P e E
    let cutoff := scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(Ebad + 1)))
    let hlarge := (allocatedCommonScale_kernel_cutoff B U b hR hσ hp hc hP he hE hEbad hT
      hdim hG hbudget hM hDwin hMT hDwinP).2.2
    ∀ (window : G → ℕ) (hwindow : ∀ g, window g ≤ S.value) (hDwindow : ∀ g, S.value ≤ Dwin * window g)
      (shift : G → ℤ) (moduli : G → Option (Fin dim) → ℕ)
      (residues : ∀ g i, ZMod (moduli g i))
      (hmoduli : ∀ g i, 0 < moduli g i) (hmoduliM : ∀ g i, moduli g i ≤ M),
    (FiniteProbabilityWeights.pi (fun g =>
      affineScalarCubeWindowWeights (Fin dim) S.value (window g) M Dwin (shift g) S.positive
        (hwindow g) (hDwindow g) (moduli g) (residues g) (hmoduli g) (hmoduliM g)
        (scalarKernelCutoff_window_size (Fin dim) G hM hDwin (Real.exp_pos _) hlarge (hDwindow g)))).eventProbability
      (fun x => ¬ GoodScalarKernelTuple selection (1 / (cutoff : ℝ)) cutoff x) ≤ Real.exp (-(Ebad + 1)) := by
  intro S cutoff hlarge window hwindow hDwindow shift moduli residues hmoduli hmoduliM
  exact affineKernel_explicit_probability_le_of_card_le (Fin dim) G
    (by simpa only [Fintype.card_fin] using hcard) selection hM hDwin (Real.exp_pos _) S.positive
    hlarge window hwindow hDwindow shift moduli residues hmoduli hmoduliM

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedGoodKernelIdealCoverError
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (M₀ : ℕ)
local notation "period" => kernelPeriodCandidate (m + 1)
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "L" => scalarSourceTransitionBound

variable {p₀ p₁ w e E : ℝ}
local notation "δ" => allocatedSitePrimitiveTolerance m p₁ w (allocatedIdealProfileLog m p₁ e) E
local notation "Λ" => allocatedSiteSpectrumLog m p₁ w (allocatedIdealProfileLog m p₁ e) E
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S

variable (hsize : (Fintype.card (Fin dim) + 1) * M₀ ^ (m + 1) ≤ S.value)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

include hsize in
theorem exists_allocated_good_kernel_ideal_cover_family
    (hw : 0 ≤ w) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (hp₀ : 0 ≤ p₀) (hcutoff : (M₀ : ℝ) ≤ Real.exp p₀)
    (hSourceLog : canonicalScalarSourceLog m p₀ ≤ p₁)
    (hmaskBudget : (m * 2 ^ (m + 1) : ℕ) * p₁ ≤ w)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hEbudget : E + 4 ≤ p₁)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩)) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M (witnesses t r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p₁) (_hσ1 : ∀ j, σ j ≤ 1)
    (Qsite : ℝ≥0) (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        (∀ a, ((witnesses t r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ t r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * Qsite) *
        (Real.toNNReal (Real.exp p₁) * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses t r).expansion k)
          (4 * commonSitePeriod (witnesses t r).expansion k)) (g t r k s) ∧ ∀ z, ‖g t r k s z‖ ≤ 1) ∧
      (∀ t r, (∑ k, ‖coverSiteCoefficient (witnesses t r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      (∀ t, allocatedResidueCoverCoefficientMass B U b S (period t) (witnesses t) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (selection : Fin dim ↪ G) {κ : ℝ}
        (_hx : GoodScalarKernelTuple selection κ M₀ x),
      ∃ t : Fin M₀,
        (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (period t : ℤ) ≤
          pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
        (∀ j, integerScalarLattice (rowTypes j) (period t : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w (allocatedIdealProfileLog m p₁ e) ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ (period t) f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel (period t))).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S (period t) (witnesses t) hb o bW d (g t) τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  exact exists_cutoff_mask_good_kernel_ideal_cover_family
    (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) (S := S) (M₀ := M₀)
    (hsize := hsize) (M := M) (p₀ := p₀) (p₁ := p₁) (w := w) (e := e) (E := E)
    hw he hE hdimSmall hvars hI hn₁ hJ hp₀ hcutoff hSourceLog
    ((mul_le_mul_of_nonneg_left
      ((canonicalScalarSourceLog_bounds m hp₀).2.trans hSourceLog)
      (Nat.cast_nonneg (m * 2 ^ (m + 1)))).trans hmaskBudget)
    hS₁ hEbudget hgamma hM hB

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFixedInitializedCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (M₀ : ℕ)
local notation "period" => kernelPeriodCandidate (m + 1)
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "L" => scalarSourceTransitionBound

variable {p e E : ℝ}
local notation "sourceParameter" => siteSourceParameter m p
local notation "maskLog" => siteSourceMaskLog m p
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S

variable (hsize : (Fintype.card (Fin dim) + 1) * M₀ ^ (m + 1) ≤ S.value)
local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

variable {K : ℕ}
variable (hSampling : ∀ inst : ∀ j : Fin m,
    Fintype {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)},
  @AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K
    (fun j => {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)})
    inst (fun _ => Subtype.val))

include hsize hSampling in
theorem initialized_good_kernel_ideal_cover_at_sampling
    (hp : 0 ≤ p) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn₁ : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hcutoff : (M₀ : ℝ) ≤ Real.exp p)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p)
    (hEp : E ≤ p)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ sitePeriods (witnesses t r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp sourceParameter) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp sourceParameter)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp sourceParameter) (_hσ1 : ∀ j, σ j ≤ 1)
    (Qsite : ℝ≥0) (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        (∀ a, ((witnesses t r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ t r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * Qsite) *
        (Real.toNNReal (Real.exp sourceParameter) * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses t r).expansion k)
          (4 * commonSitePeriod (witnesses t r).expansion k)) (g t r k s) ∧ ∀ z, ‖g t r k s z‖ ≤ 1) ∧
      (∀ t r, (∑ k, ‖coverSiteCoefficient (witnesses t r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      (∀ t, allocatedResidueCoverCoefficientMass B U b S (period t) (witnesses t) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (selection : Fin dim ↪ G) {κ : ℝ}
        (_hx : GoodScalarKernelTuple selection κ M₀ x),
      ∃ t : Fin M₀,
        (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (period t : ℤ) ≤
          pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
        (∀ j, integerScalarLattice (rowTypes j) (period t : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ (period t) f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel (period t))).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S (period t) (witnesses t) hb o bW d (g t) τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  obtain ⟨_, hpp₁, hp4, hSource⟩ := siteSourceParameter_bounds m hp
  have hw := siteSourceMaskLog_nonneg m hp
  have heP := Real.exp_le_exp.mpr hpp₁
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  have hblocks := allocatedUniformBlocks_spectrum_bound B rowSets hrowdim hBlocks
  have hgamma (a : activeAxes) : principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value :=
    principalProfileSize_le_natScale (hR _).le (hR1 _) _ S.value S.positive
  exact cutoff_mask_good_kernel_ideal_cover_at_sampling (hSampling := hSampling)
    (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) (S := S) (M₀ := M₀)
    (hsize := hsize) (M := sitePeriods) (p₀ := p) (p₁ := sourceParameter) (w := maskLog)
    hw he hE hdimSmall (hvars.trans hpp₁) (fun j => (hI j).trans hpp₁)
    (fun j => (hn₁ j).trans hpp₁) (fun j => (hJ j).trans hpp₁)
    hp hcutoff hSource (mul_le_mul_of_nonneg_left hpp₁ (Nat.cast_nonneg _)) (hS₁.trans heP) (by linarith) hgamma (fun _ => rfl)
    (fun a => hblocks (ig a.val))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedInitializedIdealCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (M₀ : ℕ)
local notation "period" => kernelPeriodCandidate (m + 1)
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "L" => scalarSourceTransitionBound

variable {p e E : ℝ}
local notation "sourceParameter" => siteSourceParameter m p
local notation "maskLog" => siteSourceMaskLog m p
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S

variable (hsize : (Fintype.card (Fin dim) + 1) * M₀ ^ (m + 1) ≤ S.value)
local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

include hsize in
theorem exists_initialized_good_kernel_ideal_cover_family
    (hp : 0 ≤ p) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn₁ : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hcutoff : (M₀ : ℝ) ≤ Real.exp p)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p)
    (hEp : E ≤ p)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ sitePeriods (witnesses t r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp sourceParameter) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp sourceParameter)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp sourceParameter) (_hσ1 : ∀ j, σ j ≤ 1)
    (Qsite : ℝ≥0) (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        (∀ a, ((witnesses t r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ t r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * Qsite) *
        (Real.toNNReal (Real.exp sourceParameter) * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses t r).expansion k)
          (4 * commonSitePeriod (witnesses t r).expansion k)) (g t r k s) ∧ ∀ z, ‖g t r k s z‖ ≤ 1) ∧
      (∀ t r, (∑ k, ‖coverSiteCoefficient (witnesses t r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      (∀ t, allocatedResidueCoverCoefficientMass B U b S (period t) (witnesses t) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (selection : Fin dim ↪ G) {κ : ℝ}
        (_hx : GoodScalarKernelTuple selection κ M₀ x),
      ∃ t : Fin M₀,
        (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (period t : ℤ) ≤
          pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
        (∀ j, integerScalarLattice (rowTypes j) (period t : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ (period t) f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel (period t))).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S (period t) (witnesses t) hb o bW d (g t) τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  obtain ⟨_, hpp₁, hp4, hSource⟩ := siteSourceParameter_bounds m hp
  have hw := siteSourceMaskLog_nonneg m hp
  have heP := Real.exp_le_exp.mpr hpp₁
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  have hblocks := allocatedUniformBlocks_spectrum_bound B rowSets hrowdim hBlocks
  have hgamma (a : activeAxes) : principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value :=
    principalProfileSize_le_natScale (hR _).le (hR1 _) _ S.value S.positive
  exact exists_allocated_good_kernel_ideal_cover_family
    (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) (S := S) (M₀ := M₀)
    (hsize := hsize) (M := sitePeriods) (p₀ := p) (p₁ := sourceParameter) (w := maskLog)
    hw he hE hdimSmall (hvars.trans hpp₁) (fun j => (hI j).trans hpp₁)
    (fun j => (hn₁ j).trans hpp₁) (fun j => (hJ j).trans hpp₁)
    hp hcutoff hSource le_rfl (hS₁.trans heP) (by linarith) hgamma (fun _ => rfl)
    (fun a => hblocks (ig a.val))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedGeometricInputBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule MeasureTheory

def allocatedUniformChartLog {A : Type*} [Semiring A] (p : A) : A := 20 * (p + 1) ^ 3

theorem allocatedUniformChartLog_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ allocatedUniformChartLog p := by unfold allocatedUniformChartLog; positivity

theorem exists_uniform_projected_chart {J : Type*} [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)]
    {p : ℝ} (hdim : (Fintype.card J : ℝ) ≤ p) :
    ∃ b : Basis (Fin (finrank ℝ Wᗮ)) ℝ Wᗮ,
      span ℤ (Set.range b) = projectedIntegerLattice W ∧
      (∀ z, ‖normalizedOrthogonalChart W b z‖ ≤ Real.exp (allocatedUniformChartLog p) * ‖z‖) ∧
      (∀ z, ‖(normalizedOrthogonalChart W b).symm z‖ ≤ Real.exp (allocatedUniformChartLog p) * ‖z‖) ∧
      0 ≤ mixedDensityCovolumeRatio W b ∧
      mixedDensityCovolumeRatio W b ≤ Real.exp (allocatedUniformChartLog p) := by
  have hn : finrank ℝ Wᗮ ≤ Fintype.card J := by
    simpa only [finrank_euclideanSpace] using Wᗮ.finrank_le
  have hnp : (finrank ℝ Wᗮ : ℝ) ≤ p := (Nat.cast_le.mpr hn).trans hdim
  have hlog : 20 * ((finrank ℝ Wᗮ : ℝ) + 1) ^ 3 ≤ allocatedUniformChartLog p := by
    unfold allocatedUniformChartLog
    gcongr
  have he := Real.exp_le_exp.mpr hlog
  obtain ⟨b, hb, _, hf, hi, _, hv⟩ := exists_quantitative_projected_chart W
  exact ⟨b, hb, fun z => (hf z).trans (mul_le_mul_of_nonneg_right he (norm_nonneg z)),
    fun z => (hi z).trans (mul_le_mul_of_nonneg_right he (norm_nonneg z)),
    (mixedDensityCovolumeRatio_pos W b).le, hv.trans he⟩

namespace VectorPolynomial

theorem exists_allocated_uniform_charts {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {p : ℝ} (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p) :
    ∃ b : ∀ j, Basis (Fin (finrank ℝ (euclideanSubspace (U j))ᗮ)) ℝ (euclideanSubspace (U j))ᗮ,
      (∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))) ∧
      (∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤
        Real.exp (allocatedUniformChartLog p) * ‖z‖) ∧
      (∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤
        Real.exp (allocatedUniformChartLog p) * ‖z‖) ∧
      (∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
        mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp (allocatedUniformChartLog p)) := by
  choose b hb hf hi hv0 hv using (fun j => exists_uniform_projected_chart (euclideanSubspace (U j)) (hJ j))
  exact ⟨b, hb, hf, hi, fun j => ⟨hv0 j, hv j⟩⟩

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

noncomputable def allocatedGeometryInput {A : Type*} [Semiring A]
    (m : ℕ) (p c s E : A) : A :=
  p + c + s + E + allocatedIdealCoverPrimitiveLog m p c

theorem allocatedGeometryInput_bounds (m : ℕ) {p c s E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hs : 0 ≤ s) (hE : 0 ≤ E) :
    let q := allocatedGeometryInput m p c s E
    0 ≤ q ∧ p ≤ q ∧ c ≤ q ∧ s ≤ q ∧ E ≤ q ∧ allocatedIdealCoverPrimitiveLog m p c ≤ q := by
  have hL := (allocatedIdealCoverPrimitiveRadius_bounds m hp hc).1
  dsimp only [allocatedGeometryInput]
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem exists_allocatedGeometryInput_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → allocatedGeometryInput m p p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedGeometryInput m Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedGeometryInput, allocatedIdealCoverPrimitiveLog, allocatedIdealCoverInputLog,
    allocatedSiteCoefficientLog, allocatedComparisonDimension, Polynomial.eval₂_pow] using hbound p hp

noncomputable def allocatedGeometrySourceInput {A : Type*} [Semiring A]
    (m : ℕ) (p c e E : A) : A :=
  allocatedGeometryInput m p c
    (allocatedSiteScaleLog m (allocatedGeometryInput m p c 0 E) e E) E

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {p c e E : ℝ}
local notation "radius" => allocatedIdealCoverPrimitiveRadius m p c
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (M₀ : ℕ)
local notation "period" => kernelPeriodCandidate (m + 1)
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "L" => scalarSourceTransitionBound

local notation "scaleInput" => allocatedGeometryInput m p c 0 E
local notation "scaleLog" => allocatedSiteScaleLog m scaleInput e E
local notation "inputParameter" => allocatedGeometrySourceInput m p c e E
local notation "sourceParameter" => siteSourceParameter m inputParameter
local notation "maskLog" => siteSourceMaskLog m inputParameter
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S

local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "chartCap" => (NNReal.mk (Real.exp c) (Real.exp_nonneg c))
local notation "geometryQ" => Real.toNNReal (8 * (allocatedComparisonDimension m p + 1))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

theorem exists_geometric_good_kernel_ideal_cover_family
    (hp : 0 ≤ p) (hc : 0 ≤ c) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn₁ : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hcutoff : (M₀ : ℝ) ≤ Real.exp p)
    (hScale : S = allocatedSiteScale (G := G) B U b hR hσ scaleInput e E)
    (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p)
    (hRadius : ∀ j, R j = radius)
    (hforward : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ Real.exp c * ‖z‖)
    (hinverse : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Real.exp c * ‖z‖)
    (hvolume : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp c)
    (hσ1 : ∀ j, σ j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ K : ℕ, 2 ≤ K ∧
      ∃ witnesses : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ sitePeriods (witnesses t r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))],
    ∃ g : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        (∀ a, ((witnesses t r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ t r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * geometryQ) *
        (Real.toNNReal (Real.exp sourceParameter) * ∑ j, chartCap * Fintype.card (J j)) * commonSitePeriod (witnesses t r).expansion k)
          (4 * commonSitePeriod (witnesses t r).expansion k)) (g t r k s) ∧ ∀ z, ‖g t r k s z‖ ≤ 1) ∧
      (∀ t r, (∑ k, ‖coverSiteCoefficient (witnesses t r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      (∀ t, allocatedResidueCoverCoefficientMass B U b S (period t) (witnesses t) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (selection : Fin dim ↪ G) {κ : ℝ}
        (_hx : GoodScalarKernelTuple selection κ M₀ x),
      ∃ t : Fin M₀,
        (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (period t : ℤ) ≤
          pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
        (∀ j, integerScalarLattice (rowTypes j) (period t : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ (period t) f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel (period t))).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S (period t) (witnesses t) hb o bW d (g t) τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  have hradius := allocatedIdealCoverPrimitiveRadius_bounds m hp hc
  obtain ⟨hq₀, hpq₀, _, _, _, hLq₀⟩ := allocatedGeometryInput_bounds m hp hc (le_refl 0) hE
  have hs₀ : 0 ≤ scaleLog := (allocatedSiteSourceLog_bounds m hq₀ he hE).1
  obtain ⟨hq, hpq, hcq, hsq, hEq, hLq⟩ := allocatedGeometryInput_bounds m hp hc hs₀ hE
  have hqSource := (siteSourceParameter_bounds m hq).2.1
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  have hRq₀ (j : Fin m) : (R j)⁻¹ ≤ Real.exp scaleInput := by
    rw [hRadius j]
    exact hradius.2.2.2.trans_le (Real.exp_le_exp.mpr hLq₀)
  have hS₁ : (S.value : ℝ) ≤ Real.exp scaleLog := by
    rw [hScale]
    exact allocatedSiteScale_upper (G := G) B U b hR hσ rows hrowdim
      (fun _ => Subtype.val_injective) hq₀ he hE (hvars.trans hpq₀)
      (fun j => (hI j).trans hpq₀) (fun j => (hn₁ j).trans hpq₀) hRq₀
      (fun j => (hσi j).trans (Real.exp_le_exp.mpr hpq₀))
  have hsize : (Fintype.card (Fin dim) + 1) * M₀ ^ (m + 1) ≤ S.value := by
    rw [hScale]
    exact allocatedSiteScale_period_window (G := G) B U b hR hσ hdimSmall hq₀ he hE
      (hcutoff.trans (Real.exp_le_exp.mpr hpq₀))
  have hdim := allocatedComparisonDimensions_of_primitive (G := G) B rows hrowdim
    (fun _ => Subtype.val_injective) hp hvars hI hn₁
  have hsmall := allocatedIdealCoverPrimitiveRadius_le (G := G) B rowSets hp hc hrowdim
    hvars hI hn₁ (fun _ => Real.exp c) (fun _ => (Real.exp_pos c).le) (fun _ => le_rfl)
  have hQsite (a : activeAxes) : 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ geometryQ := by
    have hcount := allocatedIntegerBlock_card_le B rowSets hdim (ig a.val).1 (ig a.val).2
    have hD := hdim.nonneg
    rw [Real.coe_toNNReal _ (by positivity)]
    simpa only [layerIntegerPrincipalSlots_card] using (show
      8 * ((Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩) : ℝ) + 1) ≤
        8 * (allocatedComparisonDimension m p + 1) by linarith)
  obtain ⟨K, hK, witnesses, hBounds, hgeometry⟩ := exists_initialized_good_kernel_ideal_cover_family
    (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) (S := S) (M₀ := M₀)
    (hsize := hsize) (p := inputParameter) hq he hE hdimSmall
    (hvars.trans hpq) (fun j => (hI j).trans hpq) (fun j => (hn₁ j).trans hpq)
    (fun j => (hJ j).trans hpq) (hcutoff.trans (Real.exp_le_exp.mpr hpq))
    (hS₁.trans (Real.exp_le_exp.mpr hsq)) hEq (fun j => (hRadius j).trans_le hradius.2.2.1) hBlocks
  refine ⟨K, hK, witnesses, hBounds, ?_⟩
  intro hb o Q _ bW d _ _
  have hRinv (j : Fin m) : (R j)⁻¹ ≤ Real.exp sourceParameter := by
    rw [hRadius j]
    exact hradius.2.2.2.trans_le (Real.exp_le_exp.mpr (hLq.trans hqSource))
  exact hgeometry hb o bW d (fun _ => chartCap) (fun _ => chartCap)
    hforward (fun j => ⟨(mixedDensityCovolumeRatio_pos _ _).le, hvolume j⟩)
    (fun _ => Real.exp_le_exp.mpr (hcq.trans hqSource))
    (fun _ => Real.exp_le_exp.mpr (hcq.trans hqSource)) hRinv hσ1 geometryQ hQsite
    (fun _ => Real.exp c) (fun _ => (Real.exp_pos c).le) hinverse (fun j => (hRadius j).trans_le (hsmall j))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {p c e E : ℝ}
local notation "radius" => allocatedIdealCoverPrimitiveRadius m p c
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

variable (M₀ : ℕ)
local notation "period" => kernelPeriodCandidate (m + 1)
local notation "P" => canonicalScalarSourceEnvelope m M₀
local notation "L" => scalarSourceTransitionBound

local notation "scaleInput" => allocatedGeometryInput m p c 0 E
local notation "scaleLog" => allocatedSiteScaleLog m scaleInput e E
local notation "inputParameter" => allocatedGeometrySourceInput m p c e E
local notation "sourceParameter" => siteSourceParameter m inputParameter
local notation "maskLog" => siteSourceMaskLog m inputParameter
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) E
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S

local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B (Fin dim) (ig (Subtype.val a)))
local notation "chartCap" => (NNReal.mk (Real.exp c) (Real.exp_nonneg c))
local notation "geometryQ" => Real.toNNReal (8 * (allocatedComparisonDimension m p + 1))
local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))

variable {K : ℕ}
variable (hSampling : ∀ inst : ∀ j : Fin m,
    Fintype {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)},
  @AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K
    (fun j => {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)})
    inst (fun _ => Subtype.val))

include hSampling in
theorem geometric_good_kernel_ideal_cover_at_sampling
    (hp : 0 ≤ p) (hc : 0 ≤ c) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn₁ : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hcutoff : (M₀ : ℝ) ≤ Real.exp p)
    (hScale : S = allocatedSiteScale (G := G) B U b hR hσ scaleInput e E)
    (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p)
    (hRadius : ∀ j, R j = radius)
    (hforward : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ Real.exp c * ‖z‖)
    (hinverse : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Real.exp c * ‖z‖)
    (hvolume : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp c)
    (hσ1 : ∀ j, σ j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (period t) r.val,
      (∀ t r, allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ sitePeriods (witnesses t r).expansion) ∧ ∀
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))],
    ∃ g : (t : Fin M₀) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period t)) →
        (∀ a, ((witnesses t r).expansion a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ t r k s, LipschitzWith (max (((Fintype.card activeAxes * siteLip) * geometryQ) *
        (Real.toNNReal (Real.exp sourceParameter) * ∑ j, chartCap * Fintype.card (J j)) * commonSitePeriod (witnesses t r).expansion k)
          (4 * commonSitePeriod (witnesses t r).expansion k)) (g t r k s) ∧ ∀ z, ‖g t r k s z‖ ≤ 1) ∧
      (∀ t r, (∑ k, ‖coverSiteCoefficient (witnesses t r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      (∀ t, allocatedResidueCoverCoefficientMass B U b S (period t) (witnesses t) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, (coefficientCap) a) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (selection : Fin dim ↪ G) {κ : ℝ}
        (_hx : GoodScalarKernelTuple selection κ M₀ x),
      ∃ t : Fin M₀,
        (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (period t : ℤ) ≤
          pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
            (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
        (∀ j, integerScalarLattice (rowTypes j) (period t : ℤ) ≤
          (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) ∧
      ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 → (τ : ℝ)⁻¹ ≤ Real.exp e → ∀
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m sourceParameter maskLog (allocatedIdealProfileLog m sourceParameter e) ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z),
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets τ
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let error := fun z : Option (Fin dim) × X → ℤ =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ (period t) f
          (physicalCubeRowSample U d (rows) p hmp (standardPhysicalCubeOutput z)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel (period t))).complexMean
        (allocatedSupportedIdealCoverValue B U b hR hσ S (period t) (witnesses t) hb o bW d (g t) τ x p hmp
          (standardPhysicalCubeOutput z))
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W (fun z => ‖error z‖) ≤ Real.exp (-E) ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error z * φ z)‖ ≤ Real.exp (-E) := by
  have hradius := allocatedIdealCoverPrimitiveRadius_bounds m hp hc
  obtain ⟨hq₀, hpq₀, _, _, _, hLq₀⟩ := allocatedGeometryInput_bounds m hp hc (le_refl 0) hE
  have hs₀ : 0 ≤ scaleLog := (allocatedSiteSourceLog_bounds m hq₀ he hE).1
  obtain ⟨hq, hpq, hcq, hsq, hEq, hLq⟩ := allocatedGeometryInput_bounds m hp hc hs₀ hE
  have hqSource := (siteSourceParameter_bounds m hq).2.1
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  have hRq₀ (j : Fin m) : (R j)⁻¹ ≤ Real.exp scaleInput := by
    rw [hRadius j]
    exact hradius.2.2.2.trans_le (Real.exp_le_exp.mpr hLq₀)
  have hS₁ : (S.value : ℝ) ≤ Real.exp scaleLog := by
    rw [hScale]
    exact allocatedSiteScale_upper (G := G) B U b hR hσ rows hrowdim
      (fun _ => Subtype.val_injective) hq₀ he hE (hvars.trans hpq₀)
      (fun j => (hI j).trans hpq₀) (fun j => (hn₁ j).trans hpq₀) hRq₀
      (fun j => (hσi j).trans (Real.exp_le_exp.mpr hpq₀))
  have hsize : (Fintype.card (Fin dim) + 1) * M₀ ^ (m + 1) ≤ S.value := by
    rw [hScale]
    exact allocatedSiteScale_period_window (G := G) B U b hR hσ hdimSmall hq₀ he hE
      (hcutoff.trans (Real.exp_le_exp.mpr hpq₀))
  have hdim := allocatedComparisonDimensions_of_primitive (G := G) B rows hrowdim
    (fun _ => Subtype.val_injective) hp hvars hI hn₁
  have hsmall := allocatedIdealCoverPrimitiveRadius_le (G := G) B rowSets hp hc hrowdim
    hvars hI hn₁ (fun _ => Real.exp c) (fun _ => (Real.exp_pos c).le) (fun _ => le_rfl)
  have hQsite (a : activeAxes) : 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ geometryQ := by
    have hcount := allocatedIntegerBlock_card_le B rowSets hdim (ig a.val).1 (ig a.val).2
    have hD := hdim.nonneg
    rw [Real.coe_toNNReal _ (by positivity)]
    simpa only [layerIntegerPrincipalSlots_card] using (show
      8 * ((Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩) : ℝ) + 1) ≤
        8 * (allocatedComparisonDimension m p + 1) by linarith)
  obtain ⟨witnesses, hBounds, hgeometry⟩ := initialized_good_kernel_ideal_cover_at_sampling (hSampling := hSampling)
    (B := B) (U := U) (b := b) (hR := hR) (hσ := hσ) (S := S) (M₀ := M₀)
    (hsize := hsize) (p := inputParameter) hq he hE hdimSmall
    (hvars.trans hpq) (fun j => (hI j).trans hpq) (fun j => (hn₁ j).trans hpq)
    (fun j => (hJ j).trans hpq) (hcutoff.trans (Real.exp_le_exp.mpr hpq))
    (hS₁.trans (Real.exp_le_exp.mpr hsq)) hEq (fun j => (hRadius j).trans_le hradius.2.2.1) hBlocks
  refine ⟨witnesses, hBounds, ?_⟩
  intro hb o Q _ bW d _ _
  have hRinv (j : Fin m) : (R j)⁻¹ ≤ Real.exp sourceParameter := by
    rw [hRadius j]
    exact hradius.2.2.2.trans_le (Real.exp_le_exp.mpr (hLq.trans hqSource))
  exact hgeometry hb o bW d (fun _ => chartCap) (fun _ => chartCap)
    hforward (fun j => ⟨(mixedDensityCovolumeRatio_pos _ _).le, hvolume j⟩)
    (fun _ => Real.exp_le_exp.mpr (hcq.trans hqSource))
    (fun _ => Real.exp_le_exp.mpr (hcq.trans hqSource)) hRinv hσ1 geometryQ hQsite
    (fun _ => Real.exp c) (fun _ => (Real.exp_pos c).le) hinverse (fun j => (hRadius j).trans_le (hsmall j))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedGeometricSourceBudget {A : Type*} [Semiring A]
    (m : ℕ) (p c e E : A) : A :=
  let q := allocatedGeometrySourceInput m p c e E
  q + siteSourceParameter m q + siteSourceMaskLog m q

theorem allocatedGeometricSourceBudget_controls (m : ℕ) {p c e E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (he : 0 ≤ e) (hE : 0 ≤ E) :
    let q := allocatedGeometrySourceInput m p c e E
    let B := allocatedGeometricSourceBudget m p c e E
    0 ≤ q ∧ q ≤ B ∧ siteSourceParameter m q ≤ B ∧ siteSourceMaskLog m q ≤ B := by
  have hscaleInput := (allocatedGeometryInput_bounds m hp hc (le_refl 0) hE).1
  have hscale := (allocatedSiteSourceLog_bounds m hscaleInput he hE).1
  have hq : 0 ≤ allocatedGeometrySourceInput m p c e E :=
    (allocatedGeometryInput_bounds m hp hc hscale hE).1
  have hparameter := (siteSourceParameter_bounds m hq).1
  have hmask := siteSourceMaskLog_nonneg m hq
  dsimp only [allocatedGeometricSourceBudget]
  exact ⟨hq, by linarith, by linarith, by linarith⟩

theorem map_allocatedGeometricSourceBudget {A B : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) (m : ℕ) (p c e E : A) :
    f (allocatedGeometricSourceBudget m p c e E) =
      allocatedGeometricSourceBudget m (f p) (f c) (f e) (f E) := by
  simp [map_ofNat, allocatedGeometricSourceBudget, allocatedGeometrySourceInput, allocatedGeometryInput,
    allocatedIdealCoverPrimitiveLog, allocatedIdealCoverInputLog, allocatedSiteCoefficientLog,
    siteSourceParameter, siteSourceMaskLog, canonicalScalarSourceLog,
    allocatedSiteScaleLog, allocatedSiteScaleNumeric, allocatedSiteKernelMaskLog,
    allocatedComparisonDimension, allocatedIdealScaleLog, allocatedIdealScaleInput,
    allocatedPhysicalIdealLengthEnvelope, allocatedTestLengthEnvelope, allocatedJointLengthEnvelope,
    allocatedTestEnvelope, allocatedFrontEnvelope, allocatedAccuracyEnvelope, allocatedTupleEnvelope,
    allocatedKernelEnvelope, allocatedIdealMeshEnvelope, allocatedIdealGridEnvelope,
    allocatedIdealRadiusEnvelope, allocatedProxyLipEnvelope, allocatedIdealLipEnvelope,
    allocatedSupportEnvelope, allocatedDensityEnvelope, kernelOutputEnvelope,
    kernelGeometryEnvelope, kernelInverseEnvelope]

theorem exists_allocatedGeometricSourceBudget_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → allocatedGeometricSourceBudget m p p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedGeometricSourceBudget m Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  have heval : poly.eval₂ (Nat.castRingHom ℝ) p = allocatedGeometricSourceBudget m p p p p := by
    simpa only [poly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using
      map_allocatedGeometricSourceBudget (Polynomial.eval₂RingHom (Nat.castRingHom ℝ) p)
        m Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  exact heval ▸ hbound p hp

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankPreparationProjectedAxisBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial

noncomputable def preparationHeight (p : ℝ) (depth : ℕ) : ℕ :=
  ⌊Real.exp ((p + 2) ^ budgetDepthExponent 38 depth)⌋₊

theorem preparationExponent_pos (depth : ℕ) : 1 ≤ budgetDepthExponent 38 depth := by
  induction depth with
  | zero => rfl
  | succ d ih => simp only [budgetDepthExponent]; omega

theorem preparationExponent_mono : Monotone (budgetDepthExponent 38) := by
  apply monotone_nat_of_le_succ
  intro d
  simp only [budgetDepthExponent]
  omega

theorem preparationHeight_pos {p : ℝ} (hp : 0 ≤ p) (depth : ℕ) :
    1 ≤ preparationHeight p depth := by
  apply Nat.le_floor
  norm_cast
  exact Real.one_le_exp (by positivity)

theorem preparationHeight_le_exp (p : ℝ) (depth : ℕ) :
    (preparationHeight p depth : ℝ) ≤ Real.exp ((p + 2) ^ budgetDepthExponent 38 depth) :=
  Nat.floor_le (Real.exp_nonneg _)

theorem preparationHeight_mono {p : ℝ} (hp : 0 ≤ p) : Monotone (preparationHeight p) := by
  intro d e hde
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  exact pow_le_pow_right₀ (by linarith) (preparationExponent_mono hde)

theorem rankCutDirectionHeight_le_preparationHeight (ambient columns rows H R depth : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (ha : (ambient : ℝ) ≤ p) (hc : (columns : ℝ) ≤ p)
    (hr : (rows : ℝ) + 1 ≤ p) (hH : H ≤ preparationHeight p depth)
    (hR : (R : ℝ) ≤ Real.exp p) :
    rankCutDirectionHeight ambient columns rows H R ≤ preparationHeight p (depth + 1) := by
  have hpq := le_power_budget hp (preparationExponent_pos depth)
  have hHp : (H : ℝ) ≤ Real.exp ((p + 2) ^ budgetDepthExponent 38 depth) :=
    (Nat.cast_le.mpr hH).trans (preparationHeight_le_exp p depth)
  have hbound := rankCutDirectionHeight_le_exp ambient columns rows H R
    (by positivity : 0 ≤ (p + 2) ^ budgetDepthExponent 38 depth)
    (ha.trans hpq) (hc.trans hpq) (hr.trans hpq) hHp
    (hR.trans (Real.exp_le_exp.mpr hpq))
  apply Nat.le_floor
  apply hbound.trans
  apply Real.exp_le_exp.mpr
  exact shifted_power_budget_le hp (budgetDepthExponent 38 depth) 38

namespace RankPreparationFamily

def PreparedHeights {I J : Type} {s : ℕ} (L : RankPreparationFamily I J s) (p : ℝ) (R : ℕ) : Prop :=
  ∀ i, (L i).Valid (i.val + 1) (preparationHeight p (s - 1 - i.val)) R

theorem PreparedHeights.descend {I J : Type} {s : ℕ} {L : RankPreparationFamily I J s}
    {p : ℝ} {R : ℕ} (hL : L.PreparedHeights p R) (hp : 0 ≤ p) (hR : 1 ≤ R)
    (upper lower : Fin s) (hlevel : upper.val = lower.val + 1)
    (a : (L upper).Coord → ℤ) (e : (L upper).Coord → ℚ) (l : MvPolynomial I ℝ)
    {He : ℕ} (ha : ∀ i, |(a i : ℝ)| ≤ R) (heH : ∀ i, RationalHeightLE (e i) He)
    (hHe : He ≤ preparationHeight p ((s - 1 - upper.val) + 1))
    (he : (fun i => (e i : ℝ)) ∈ (L upper).space)
    (hae : integerRowLinear a (fun i => (e i : ℝ)) = 1) (hl : l.totalDegree ≤ lower.val + 1) :
    (L.descend upper lower a e l).PreparedHeights p R := by
  have hne : upper ≠ lower := by intro h; rw [h] at hlevel; omega
  intro i
  apply (L.descend_valid upper lower hne (fun i => preparationHeight p (s - 1 - i.val))
    (fun _ => preparationHeight_pos hp _) hR hL a e l ha heH he hae hl i).mono_height
  split_ifs with hi
  · subst i
    apply max_le le_rfl
    have hd : s - 1 - lower.val = (s - 1 - upper.val) + 1 := by omega
    rwa [hd]
  · exact le_rfl

end RankPreparationFamily
end Erdos3

end

section

namespace Erdos3.RankPreparationFamily

open VectorPolynomial
open scoped BigOperators

variable {I J : Type} [Fintype J] [DecidableEq J] {j : ℕ}

noncomputable def initial (p : VectorPolynomial I ℝ (J → ℝ)) : RankPreparationFamily I J (j + 1) :=
  fun i => if i = Fin.last j then RankPreparationLayer.initial p else RankPreparationLayer.empty

theorem initial_potential (p : VectorPolynomial I ℝ (J → ℝ)) :
    (initial (j := j) p).potential = (j + 1) * Fintype.card J := by
  have hr : (fun i => (initial (j := j) p i).rank) = Pi.single (Fin.last j) (Fintype.card J) := by
    funext i
    by_cases hi : i = Fin.last j
    · subst i; simp [initial]
    · simp [initial, hi]
  unfold potential
  rw [hr, layerRankPotential_initial]

theorem initial_value (p : VectorPolynomial I ℝ (J → ℝ)) (x : I → ℝ) :
    (initial (j := j) p).value x = eval x p := by
  have hv (i : Fin (j + 1)) : (initial p i).value x = if i = Fin.last j then eval x p else 0 := by
    by_cases hi : i = Fin.last j <;> simp [initial, hi]
  unfold value
  simp only [hv, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem initial_sized (p : VectorPolynomial I ℝ (J → ℝ)) :
    (initial (j := j) p).Sized (Fintype.card J) 0 := by
  intro i
  by_cases hi : i = Fin.last j
  · simp only [initial, hi, ite_true]
    change Fintype.card J ≤ _ ∧ Fintype.card J ≤ _ ∧ Fintype.card PEmpty ≤ _
    simp
  · simp only [initial, hi, ite_false]
    change Fintype.card PEmpty ≤ _ ∧ Fintype.card PEmpty ≤ _ ∧ Fintype.card PEmpty ≤ _
    simp

theorem initial_heights (p : VectorPolynomial I ℝ (J → ℝ))
    {budget : ℝ} {R : ℕ} (hbudget : 0 ≤ budget) (hp : DegreeLE (fun _ => 1) (j + 1) p) :
    (initial (j := j) p).PreparedHeights budget R := by
  intro i
  by_cases hi : i = Fin.last j
  · subst i
    simpa only [initial, ite_true, Fin.val_last] using
      RankPreparationLayer.initial_valid p (preparationHeight_pos hbudget _) hp
  · simpa only [initial, hi, ite_false] using
      (RankPreparationLayer.empty_valid (I := I) (J := J) (i.val + 1)
        (preparationHeight budget (j + 1 - 1 - i.val)) R)

end Erdos3.RankPreparationFamily

end

section

namespace Erdos3

open scoped BigOperators
open VectorPolynomial

namespace RankPreparationLayer

theorem empty_samplingRank {I J : Type} (d : ℕ) (T : I → ℝ) (R : ℝ) :
    HasLayerSamplingRank d T R (empty : RankPreparationLayer I J).space
      (empty : RankPreparationLayer I J).poly := by
  intro a _ hw
  obtain ⟨w, hw⟩ := hw
  exact (hw (Finset.sum_eq_zero (fun j _ => j.elim))).elim

end RankPreparationLayer

namespace RankPreparationFamily

variable {I J : Type} {m q : ℕ}

noncomputable def pad (L : RankPreparationFamily I J m) (q : ℕ) :
    RankPreparationFamily I J q := fun j =>
  if hj : j.val < m then L ⟨j.val, hj⟩ else RankPreparationLayer.empty

@[simp] theorem pad_apply_lt (L : RankPreparationFamily I J m) (j : Fin q)
    (hj : j.val < m) : L.pad q j = L ⟨j.val, hj⟩ := by
  simp only [pad, dite_eq_left hj]

@[simp] theorem pad_apply_ge (L : RankPreparationFamily I J m) (j : Fin q)
    (hj : m ≤ j.val) : L.pad q j = RankPreparationLayer.empty := by
  simp only [pad, dite_eq_right (by omega : ¬j.val < m)]

@[simp] theorem pad_apply_castLE (L : RankPreparationFamily I J m) (hmq : m ≤ q)
    (j : Fin m) : L.pad q (j.castLE hmq) = L j := by
  simp only [pad, Fin.val_castLE, dite_eq_left j.isLt]

theorem pad_valid (L : RankPreparationFamily I J m) (H : ℕ → ℕ)
    (R : ℕ) (hL : ∀ j, (L j).Valid (j.val + 1) (H j.val) R) :
    ∀ j, (L.pad q j).Valid (j.val + 1) (H j.val) R := by
  intro j
  by_cases hj : j.val < m
  · simpa only [pad_apply_lt L j hj] using hL ⟨j.val, hj⟩
  · rw [pad_apply_ge L j (by omega)]
    exact RankPreparationLayer.empty_valid _ _ _

theorem PreparedHeights.pad {L : RankPreparationFamily I J m} {p : ℝ} {R : ℕ}
    (hL : L.PreparedHeights p R) (hmq : m ≤ q) (hp : 0 ≤ p) :
    (L.pad q).PreparedHeights p R := by
  intro j
  by_cases hj : j.val < m
  · rw [pad_apply_lt L j hj]
    exact (hL ⟨j.val, hj⟩).mono_height
      (preparationHeight_mono hp (by change m - 1 - j.val ≤ q - 1 - j.val; omega))
  · rw [pad_apply_ge L j (by omega)]
    exact RankPreparationLayer.empty_valid _ _ _

theorem pad_samplingRank (L : RankPreparationFamily I J m) (T : I → ℝ) (R : ℝ)
    (hL : ∀ j, HasLayerSamplingRank (j.val + 1) T R (L j).space (L j).poly) :
    ∀ j, HasLayerSamplingRank (j.val + 1) T R (L.pad q j).space
      (L.pad q j).poly := by
  intro j
  by_cases hj : j.val < m
  · rw [pad_apply_lt L j hj]
    exact hL ⟨j.val, hj⟩
  · rw [pad_apply_ge L j (by omega)]
    exact RankPreparationLayer.empty_samplingRank _ _ _

theorem pad_degreeLE (L : RankPreparationFamily I J m)
    (hL : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L j).poly) :
    ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (L.pad q j).poly := by
  intro j
  by_cases hj : j.val < m
  · rw [pad_apply_lt L j hj]
    exact hL ⟨j.val, hj⟩
  · rw [pad_apply_ge L j (by omega)]
    exact (RankPreparationLayer.empty_valid _ 0 0).1

theorem pad_coefficients_mem (L : RankPreparationFamily I J m)
    (hL : ∀ j α, coefficients (L j).poly α ∈ (L j).space) :
    ∀ j α, coefficients (L.pad q j).poly α ∈ (L.pad q j).space := by
  intro j
  by_cases hj : j.val < m
  · rw [pad_apply_lt L j hj]
    exact hL ⟨j.val, hj⟩
  · rw [pad_apply_ge L j (by omega)]
    exact (RankPreparationLayer.empty_valid 0 0 0).2.1

theorem pad_coordinate_card_le (L : RankPreparationFamily I J m) {M : ℕ}
    (hL : ∀ j, Fintype.card (L j).Coord ≤ M) :
    ∀ j, Fintype.card (L.pad q j).Coord ≤ M := by
  intro j
  by_cases hj : j.val < m
  · simpa only [pad_apply_lt L j hj] using hL ⟨j.val, hj⟩
  · rw [pad_apply_ge L j (by omega)]
    change Fintype.card PEmpty ≤ M
    simp

theorem Sized.pad {L : RankPreparationFamily I J m} {D t : ℕ}
    (hL : L.Sized D t) (hmq : m ≤ q) : (L.pad q).Sized D t := by
  intro j
  by_cases hj : j.val < m
  · rw [pad_apply_lt L j hj]
    obtain ⟨hc, hb, hr⟩ := hL ⟨j.val, hj⟩
    exact ⟨hc.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by omega)
      (by change m - 1 - j.val ≤ q - 1 - j.val; omega))), hb, hr⟩
  · rw [pad_apply_ge L j (by omega)]
    change Fintype.card PEmpty ≤ _ ∧ Fintype.card PEmpty ≤ _ ∧ Fintype.card PEmpty ≤ _
    simp

theorem pad_sum {V : Type*} [AddCommMonoid V]
    (L : RankPreparationFamily I J m) (hmq : m ≤ q)
    (f : RankPreparationLayer I J → V) (hf : f RankPreparationLayer.empty = 0) :
    (∑ j, f (L.pad q j)) = ∑ j, f (L j) := by
  symm
  apply Fintype.sum_of_injective (Fin.castLE hmq)
    (fun i j hij => Fin.ext (congrArg (fun k : Fin q => k.val) hij))
  · intro j hj
    have hge : m ≤ j.val := by
      by_contra hnot
      have hlt : j.val < m := by omega
      exact hj ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
    rw [pad_apply_ge L j hge, hf]
  · intro j
    rw [pad_apply_castLE]

@[simp] theorem pad_value [DecidableEq J] (L : RankPreparationFamily I J m)
    (hmq : m ≤ q) (x : I → ℝ) : (L.pad q).value x = L.value x :=
  pad_sum L hmq (fun layer => layer.value x) (RankPreparationLayer.empty_value x)

theorem pad_coordinate_card (L : RankPreparationFamily I J m) (hmq : m ≤ q) :
    Fintype.card (Σ j, (L.pad q j).Coord) = Fintype.card (Σ j, (L j).Coord) := by
  rw [Fintype.card_sigma, Fintype.card_sigma]
  exact pad_sum L hmq (fun layer => Fintype.card layer.Coord)
    (Fintype.card_eq_zero_iff.mpr ⟨fun i => i.elim⟩)

end RankPreparationFamily
end Erdos3

end

section

namespace Erdos3

open Module Submodule VectorPolynomial
open scoped BigOperators

namespace RankPreparationLayer

variable {I J : Type} (L : RankPreparationLayer I J)

noncomputable def euclideanEquiv : euclideanSubspace L.space ≃ₗ[ℝ] L.space :=
  (euclideanSubspaceArrayEquiv L.space).toLinearEquiv.trans
    (LinearEquiv.piUnique ℝ (fun _ : Unit => L.space))

theorem euclidean_finrank : finrank ℝ (euclideanSubspace L.space) = L.rank :=
  L.euclideanEquiv.finrank_eq

theorem rank_add_orthogonal_finrank :
    L.rank + finrank ℝ (euclideanSubspace L.space)ᗮ = Fintype.card L.Coord := by
  rw [← L.euclidean_finrank, Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace]

theorem lattice_full {d H R : ℕ} (hL : L.Valid d H R) (hH : 1 ≤ H) (hR : 1 ≤ R) :
    IsZLattice ℝ (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space)) :=
  jointRationalSpaceLattice_full L.basis L.rows hH hR hL.2.2.1 hL.2.2.2

theorem exists_uniform_chart {d H R : ℕ} (hL : L.Valid d H R) (hH : 1 ≤ H) (hR : 1 ≤ R)
    {p : ℝ} (hC : (Fintype.card L.Coord : ℝ) ≤ p) :
    ∃ b : Basis (Fin (finrank ℝ (euclideanSubspace L.space)ᗮ)) ℝ (euclideanSubspace L.space)ᗮ,
      span ℤ (Set.range b) = projectedIntegerLattice (euclideanSubspace L.space) ∧
      (∀ z, ‖normalizedOrthogonalChart (euclideanSubspace L.space) b z‖ ≤
        Real.exp (allocatedUniformChartLog p) * ‖z‖) ∧
      (∀ z, ‖(normalizedOrthogonalChart (euclideanSubspace L.space) b).symm z‖ ≤
        Real.exp (allocatedUniformChartLog p) * ‖z‖) ∧
      0 ≤ mixedDensityCovolumeRatio (euclideanSubspace L.space) b ∧
      mixedDensityCovolumeRatio (euclideanSubspace L.space) b ≤ Real.exp (allocatedUniformChartLog p) := by
  let := L.lattice_full hL hH hR
  exact exists_uniform_projected_chart (euclideanSubspace L.space) hC

end RankPreparationLayer

namespace RankPreparationFamily

variable {I J : Type} {s : ℕ} (L : RankPreparationFamily I J s)

theorem PreparedHeights.lattice_full {p : ℝ} {R : ℕ} (hL : L.PreparedHeights p R)
    (hp : 0 ≤ p) (hR : 1 ≤ R) (i : Fin s) :
    IsZLattice ℝ (latticeSection (standardEuclideanLattice (L i).Coord)
      (euclideanSubspace (L i).space)) :=
  (L i).lattice_full (hL i) (preparationHeight_pos hp _) hR

theorem PreparedHeights.coefficientTorus_compact {K : Type*} [Fintype K]
    {p : ℝ} {R : ℕ} (hL : L.PreparedHeights p R) (hp : 0 ≤ p) (hR : 1 ≤ R) :
    CompactSpace (CoefficientTorus (K := K) (fun i => (L i).space)) := by
  let := fun i => hL.lattice_full L hp hR i
  exact coefficientTorus_compact_of_lattice (fun i => (L i).space)

theorem PreparedHeights.exists_uniform_charts {p c : ℝ} {R : ℕ}
    (hL : L.PreparedHeights p R) (hp : 0 ≤ p) (hR : 1 ≤ R)
    (hC : ∀ i, (Fintype.card (L i).Coord : ℝ) ≤ c) :
    ∃ b : ∀ i, Basis (Fin (finrank ℝ (euclideanSubspace (L i).space)ᗮ)) ℝ
        (euclideanSubspace (L i).space)ᗮ,
      (∀ i, span ℤ (Set.range (b i)) = projectedIntegerLattice (euclideanSubspace (L i).space)) ∧
      (∀ i z, ‖normalizedOrthogonalChart (euclideanSubspace (L i).space) (b i) z‖ ≤
        Real.exp (allocatedUniformChartLog c) * ‖z‖) ∧
      (∀ i z, ‖(normalizedOrthogonalChart (euclideanSubspace (L i).space) (b i)).symm z‖ ≤
        Real.exp (allocatedUniformChartLog c) * ‖z‖) ∧
      (∀ i, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (L i).space) (b i) ∧
        mixedDensityCovolumeRatio (euclideanSubspace (L i).space) (b i) ≤
          Real.exp (allocatedUniformChartLog c)) := by
  let := fun i => hL.lattice_full L hp hR i
  exact exists_allocated_uniform_charts (fun i => (L i).space) hC

end RankPreparationFamily
end Erdos3

end

section

namespace Erdos3.RankPreparationLayer

open Module Submodule

variable {X J E : Type} [Fintype E] (L : RankPreparationLayer X J)
variable [IsZLattice ℝ
  (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space))]

noncomputable def integralCoordinateBasis
    (bW : Basis E ℤ
      (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space))) :
    Basis E ℝ L.space :=
  (bW.ofZLatticeBasis ℝ _).map L.euclideanEquiv

theorem integralCoordinateBasis_card
    (bW : Basis E ℤ
      (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space))) :
    Fintype.card E = L.rank :=
  (Module.finrank_eq_card_basis (L.integralCoordinateBasis bW)).symm

omit [Fintype E] in
theorem integralCoordinateBasis_integer
    (bW : Basis E ℤ
      (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space)))
    (i : L.Coord) (e : E) :
    ∃ z : ℤ, (L.integralCoordinateBasis bW e).val i = (z : ℝ) := by
  have h := (mem_standardEuclideanLattice L.Coord (bW e).val.val).mp (bW e).property i
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  change ((bW.ofZLatticeBasis ℝ _) e).val i = (z : ℝ)
  rw [Basis.ofZLatticeBasis_apply]
  exact hz.symm

noncomputable def integralCoordinateMatrix
    (bW : Basis E ℤ
      (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space))) :
    L.Coord → E → ℤ :=
  fun i e => Classical.choose (L.integralCoordinateBasis_integer bW i e)

omit [Fintype E] in
theorem integralCoordinateMatrix_cast [Fintype E]
    (bW : Basis E ℤ
      (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space)))
    (i : L.Coord) (e : E) :
    (L.integralCoordinateBasis bW e).val i = (L.integralCoordinateMatrix bW i e : ℝ) :=
  Classical.choose_spec (L.integralCoordinateBasis_integer bW i e)

end Erdos3.RankPreparationLayer

end

section

namespace Erdos3.RankPreparationLayer

open Module Submodule VectorPolynomial BohrLattice.MinkowskiSecondBox

variable {X J : Type} (L : RankPreparationLayer X J)

noncomputable def shortIntegralBasisNormBound (H R : ℕ) : ℝ :=
  (L.rank : ℝ) * L.rank.factorial * minkowskiSecondConstant L.rank *
    ((Fintype.card L.Coord : ℝ) *
      (jointSpaceGeneratorHeight (Fintype.card L.Coord) (Fintype.card L.Column)
        (Fintype.card L.Row) H R : ℝ) ^ (Fintype.card L.Coord * Fintype.card L.Coord))

theorem exists_short_integral_basis {d H R : ℕ}
    (hL : L.Valid d H R) (hH : 1 ≤ H) (hR : 1 ≤ R) :
    ∃ bW : Basis (Fin L.rank) ℤ
      (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space)),
      ∀ a, ‖(bW a).val‖ ≤ L.shortIntegralBasisNormBound H R := by
  let := L.lattice_full hL hH hR
  obtain ⟨P, hP, hspace⟩ := exists_jointRationalSpace_generators
    L.basis L.rows hH hR hL.2.2.1 hL.2.2.2
  obtain ⟨v, hvspan, hvmem, hvnorm⟩ :=
    exists_bounded_integral_span_of_rational_range P L.space hspace hP
  let o : OrthonormalBasis (Fin L.rank) ℝ (euclideanSubspace L.space) :=
    (stdOrthonormalBasis ℝ (euclideanSubspace L.space)).reindex
      (finCongr L.euclidean_finrank)
  obtain ⟨b, hbspan, _hbprod, hbnorm⟩ := exists_short_euclidean_lattice_basis
    (latticeSection (standardEuclideanLattice L.Coord) (euclideanSubspace L.space))
    o v hvspan hvmem hvnorm
  refine ⟨integerBasisOfReal _ b hbspan, ?_⟩
  intro a
  rw [integerBasisOfReal_apply]
  exact hbnorm a

end Erdos3.RankPreparationLayer

end

section

namespace Erdos3

open Module Submodule

theorem basisAxisScale_jointRationalSpace_le_exp
    {J C V K : Type*} [Fintype J] [Fintype C] [Fintype V]
    (B : Matrix J C ℚ) (A : Matrix V J ℚ) {H R : ℕ}
    (hH : 1 ≤ H) (hB : ∀ i j, RationalHeightLE (B i j) H)
    (hA : ∀ v j, RationalHeightLE (A v j) R)
    (b : Basis K ℝ (euclideanSubspace (VectorPolynomial.jointRationalSpace B A))ᗮ)
    (hb : span ℤ (Set.range b) =
      projectedIntegerLattice (euclideanSubspace (VectorPolynomial.jointRationalSpace B A)))
    {p : ℝ} (hp : 0 ≤ p)
    (hJ : (Fintype.card J : ℝ) ≤ p) (hC : (Fintype.card C : ℝ) ≤ p)
    (hV : (Fintype.card V : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hRp : (R : ℝ) ≤ Real.exp p)
    (i : K) :
    (basisAxisScale b i : ℝ) ≤ Real.exp ((p+2)^28) := by
  obtain ⟨Q, hQ, hQker⟩ :=
    VectorPolynomial.exists_jointRationalSpace_defining_matrix B A hH hB hA
  have hscale := basisAxisScale_le_of_rational_kernel Q _ hQker hQ b hb i
  have hrow : (Fintype.card (J ⊕ V) : ℝ) ≤ 2*p := by
    rw [Fintype.card_sum, Nat.cast_add]
    linarith only [hJ, hV]
  have hcol : (Fintype.card J : ℝ) ≤ 2*p := by linarith only [hJ, hp]
  have hheight :
      ((max (imageDefiningHeight (Fintype.card C) (Fintype.card J) H) R : ℕ) : ℝ) ≤
        Real.exp ((2*p+2)^10) := by
    apply (jointSpaceDefiningHeight_le_exp _ _ H R hp hJ hC hHp hRp).trans
    apply Real.exp_le_exp.mpr
    exact pow_le_pow_left₀ (show 0 ≤ p+2 by positivity) (show p+2 ≤ 2*p+2 by linarith only [hp]) 10
  have hceil := rationalKernelSeparationConstant_ceil_le_exp_power Q
    (show 0 ≤ 2*p by positivity) 10 (by decide) hrow hcol hheight hQ
  have hpower : (2*p+2)^14 ≤ (p+2)^28 := by
    calc
      _ ≤ ((p+2)^2)^14 := pow_le_pow_left₀ (show 0 ≤ 2*p+2 by positivity)
        (show 2*p+2 ≤ (p+2)^2 by nlinarith only [hp, sq_nonneg p]) 14
      _ = _ := by rw [← pow_mul]
  calc
    _ ≤ (⌈rationalKernelAxisBound Q
        (max (imageDefiningHeight (Fintype.card C) (Fintype.card J) H) R)⌉₊ : ℝ) :=
      Nat.cast_le.mpr hscale
    _ ≤ Real.exp ((2*p+2)^14) := hceil
    _ ≤ _ := Real.exp_le_exp.mpr hpower

namespace RankPreparationLayer

theorem basisAxisScale_le_exp {X J : Type} (L : RankPreparationLayer X J)
    {degree H R : ℕ} (hL : L.Valid degree H R) (hH : 1 ≤ H)
    {K : Type*} (b : Basis K ℝ (euclideanSubspace L.space)ᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice (euclideanSubspace L.space))
    {p : ℝ} (hp : 0 ≤ p)
    (hCoord : (Fintype.card L.Coord : ℝ) ≤ p)
    (hColumn : (Fintype.card L.Column : ℝ) ≤ p)
    (hRow : (Fintype.card L.Row : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hRp : (R : ℝ) ≤ Real.exp p)
    (i : K) :
    (basisAxisScale b i : ℝ) ≤ Real.exp ((p+2)^28) :=
  basisAxisScale_jointRationalSpace_le_exp L.basis L.rows hH hL.2.2.1 hL.2.2.2
    b hb hp hCoord hColumn hRow hHp hRp i

end RankPreparationLayer

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastPhysicalQuarterRecovery
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

variable {D E : Type*} [Fintype D] [Fintype E] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D))
variable (bW : Basis E ℤ (latticeSection (standardEuclideanLattice D) W))
variable (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)

theorem normalizedCoveredChart_of_integer_deck
    (M : ℕ) [NeZero M] (u : W) (x : W × (Fin n → ℤ)) (deck : E → ℤ)
    (hdeck : normalizedLatticeRepresentative W b hb x + (bW.equivFun.symm deck).val = u) :
    (QuotientAddGroup.mk ((M : ℝ)⁻¹ • u) : W ⧸
      (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) =
        normalizedCoveredChart W b hb bW M (x, integerResidueMap E M deck) := by
  have h := normalizedCoverLift_add_deck W bW b hb M (NeZero.pos M) x deck
  rw [hdeck] at h
  exact h.symm

theorem exists_forecast_individual_cover_transport
    (d : ℕ) [NeZero d] (u : W) (x : W × (Fin n → ℤ)) (r : E → ZMod d)
    (hchart : (QuotientAddGroup.mk ((d : ℝ)⁻¹ • u) : W ⧸
      (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) =
        normalizedCoveredChart W b hb bW d (x, r)) :
    ∃ deck : E → ℤ,
      normalizedLatticeRepresentative W b hb x + (bW.equivFun.symm deck).val = u ∧
      integerResidueMap E d deck = r ∧
      ∀ (M : ℕ) [NeZero M],
        (QuotientAddGroup.mk ((M : ℝ)⁻¹ • u) : W ⧸
          (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) =
            normalizedCoveredChart W b hb bW M (x, integerResidueMap E M deck) := by
  obtain ⟨deck, hdeck, hr⟩ := exists_covered_representative_offset W bW b hb d
    ((d : ℝ)⁻¹ • u) x r hchart
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [smul_smul, mul_inv_cancel₀ hd, one_smul] at hdeck
  exact ⟨deck, hdeck, hr, fun M _ =>
    normalizedCoveredChart_of_integer_deck W bW b hb M u x deck hdeck⟩

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "single" => (fun _ : Fin m => Unit)

include B S in
theorem exists_forecast_physical_quarter_recovery
    (r : ℝ≥0) (hr : 0 < r)
    (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j e, coefficients (p j) e ∈ U j) (t : X → ℝ)
    (hnonzero : allocatedBufferedTorusCutoff (R := R) U b o r hr
      (fun a : JetAmbientIndex single J => (eval t (p a.1) a.2.2 : UnitAddCircle)) ≠ 0) :
    ∃ (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, E j → ℤ),
      (∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (b j) (hb j)
          (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm (deck j)).val =
        BooleanCubeKernel.physicalEuclideanSitePoint U p hp t j) ∧
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) := by
  let y := BooleanCubeKernel.physicalSingleSiteValue U 1 p hp t
  let chart := mixedCoveredJetChart (O := single) U o b hb bW 1
  let region := mixedCoveredJetRegion (O := single) (E := E) U o b 1
    (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
  have hcut := allocatedBufferedTorusCutoff_eq_siteChart U b o r hr hR C hC hchart hbudget
    B S hb bW 1 y
  rw [BooleanCubeKernel.physicalSingleSiteValue_ambient] at hcut
  have hsite : allocatedBufferedSiteChartFactor B U b S o hb bW 1 r hr (fun _ => 1) y ≠ 0 := by
    rw [← hcut]
    exact_mod_cast hnonzero
  have hy : y ∈ chart '' region := by
    by_contra hnot
    exact hsite (restrictedComplexChartDensity_zero _ _ _ _ hnot)
  obtain ⟨z, hz, he⟩ := hy
  let w := fun j => mixedArrayRegroup (I j) (Fin (n j)) Unit (z.1 j) ()
  have hquarter (j : Fin m) (i : J j) :
      |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4 :=
    (hz j (mem_univ j) () (mem_univ ())).1 i
  have hcovered (j : Fin m) :
      (QuotientAddGroup.mk (((1 : ℕ) : ℝ)⁻¹ • BooleanCubeKernel.physicalEuclideanSitePoint U p hp t j) :
        euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
      normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) 1
        (orthonormalMixedChart (o j) (w j), z.2 j ()) := by
    exact (BooleanCubeKernel.physicalSingleSiteValue_eq_mk U p hp 1 t j).symm.trans
      (congrFun (congrFun he j) ()).symm
  have hlift (j : Fin m) : ∃ deck : E j → ℤ,
      normalizedLatticeRepresentative (euclideanSubspace (U j)) (b j) (hb j)
        (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm deck).val =
      BooleanCubeKernel.physicalEuclideanSitePoint U p hp t j := by
    obtain ⟨deck, hdeck, _⟩ := exists_forecast_individual_cover_transport
      (euclideanSubspace (U j)) (bW j) (b j) (hb j) 1
      (BooleanCubeKernel.physicalEuclideanSitePoint U p hp t j)
      (orthonormalMixedChart (o j) (w j)) (z.2 j ()) (hcovered j)
    exact ⟨deck, hdeck⟩
  choose deck hdeck using hlift
  exact ⟨w, deck, hdeck, hquarter⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.InhomogeneousFullChartLift
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def gradedPolynomialProjection (w : σ → ℕ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) :
    VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded) :=
  F.realGradedSymbolPolynomial b ω hF w (F.realSymbolOfGradedPolynomial b ω hF w P)

attribute [local irreducible] realChartSubstitute realGradedSymbolPolynomial
  realSymbolOfGradedPolynomial realSymbolHomogeneousPullback gradedPolynomialProjection

theorem coefficients_gradedPolynomialProjection (w : σ → ℕ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) (α : σ →₀ ℕ) :
    coefficients (F.gradedPolynomialProjection b ω hF w P) α =
      basisGradeProjection ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω
        (Finsupp.weight w α) (coefficients P α) := by
  apply ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr.injective
  ext i
  rw [basisGradeProjection_repr, gradedPolynomialProjection]
  by_cases hi : Finsupp.weight w α = ω i
  · rw [ite_eq_left hi.symm,
      F.realGradedSymbolPolynomial_coordinate b ω hF w _ ⟨(α, i), hi⟩,
      F.realSymbolOfGradedPolynomial_coordinate]
  · rw [ite_eq_right (Ne.symm hi),
      F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w _ α i hi]

theorem gradedPolynomialProjection_mem (w : σ → ℕ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) :
    F.gradedPolynomialProjection b ω hF w P ∈
      gradedPolynomialSubmodule ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω w := by
  rw [gradedPolynomialProjection]
  exact F.realGradedSymbolPolynomial_mem_gradedPolynomialSubmodule b ω hF w _

theorem gradedPolynomialProjection_eq_self (w : σ → ℕ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded))
    (hP : P ∈ gradedPolynomialSubmodule
      ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω w) :
    F.gradedPolynomialProjection b ω hF w P = P := by
  rw [gradedPolynomialProjection]
  exact F.realGradedSymbolPolynomial_ofGradedPolynomial b ω hF w P hP

theorem gradedPolynomialProjection_degreeLE (w u : σ → ℕ) (d : ℕ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded))
    (hP : DegreeLE u d P) :
    DegreeLE u d (F.gradedPolynomialProjection b ω hF w P) := by
  intro α hα
  rw [F.coefficients_gradedPolynomialProjection, hP α hα, map_zero]

theorem gradedPolynomialProjection_coefficientBound (w : σ → ℕ)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded))
    (hP : CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T M P) :
    CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T M
      (F.gradedPolynomialProjection b ω hF w P) := by
  intro α i
  rw [F.coefficients_gradedPolynomialProjection, basisGradeProjection_repr]
  split_ifs
  · exact hP α i
  · rw [abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

theorem realSymbolOfGradedPolynomial_homogeneousChart
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) :
    F.realSymbolOfGradedPolynomial b ω hF v (realChartSubstitute β p) =
      F.realSymbolHomogeneousPullback b ω hF w v β
        (F.realSymbolOfGradedPolynomial b ω hF w p) := by
  classical
  apply ((F.polynomialSymbolBasis b ω hF v).baseChange ℝ).repr.injective
  ext z
  rw [F.realSymbolOfGradedPolynomial_coordinate, realSymbolHomogeneousPullback,
    F.realSymbolOfGradedPolynomial_coordinate]
  rw [coefficients_realChartSubstitute, coefficients_realChartSubstitute]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr_of_eq_on_inter
  · intro γ hγ hγ'
    have hz : coefficients (F.realGradedSymbolPolynomial b ω hF w
        (F.realSymbolOfGradedPolynomial b ω hF w p)) γ = 0 := Finsupp.notMem_support_iff.mp hγ'
    by_cases h : Finsupp.weight w γ = ω z.val.2
    · have he := F.realGradedSymbolPolynomial_coordinate b ω hF w
        (F.realSymbolOfGradedPolynomial b ω hF w p) ⟨(γ, z.val.2), h⟩
      rw [hz, map_zero, Finsupp.zero_apply, F.realSymbolOfGradedPolynomial_coordinate] at he
      rw [← he, mul_zero]
    · rw [(isWeightedHomogeneous_aeval_monomial w v β hβ γ (1 : ℝ)).coeff_eq_zero _
        (fun he => h (he.symm.trans z.property)), zero_mul]
  · intro γ hγ hγ'
    have hz : coefficients p γ = 0 := Finsupp.notMem_support_iff.mp hγ'
    by_cases h : Finsupp.weight w γ = ω z.val.2
    · rw [F.realGradedSymbolPolynomial_coordinate b ω hF w _ ⟨(γ, z.val.2), h⟩,
        F.realSymbolOfGradedPolynomial_coordinate, hz, map_zero, Finsupp.zero_apply, mul_zero]
    · rw [F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w _ γ z.val.2 h, mul_zero]
  · intro γ hγ hγ'
    have hz := z.property
    by_cases h : Finsupp.weight w γ = ω z.val.2
    · rw [F.realGradedSymbolPolynomial_coordinate b ω hF w _ ⟨(γ, z.val.2), h⟩,
        F.realSymbolOfGradedPolynomial_coordinate]
    · have ha : Finsupp.weight v z.val.1 ≠ Finsupp.weight w γ :=
        fun he => h (he.symm.trans hz)
      rw [(isWeightedHomogeneous_aeval_monomial w v β hβ γ (1 : ℝ)).coeff_eq_zero _ ha]
      simp only [zero_mul]

theorem gradedPolynomialProjection_realChartSubstitute
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) :
    F.gradedPolynomialProjection b ω hF v (realChartSubstitute β P) =
      realChartSubstitute β (F.gradedPolynomialProjection b ω hF w P) := by
  rw [gradedPolynomialProjection, gradedPolynomialProjection,
    F.realSymbolOfGradedPolynomial_homogeneousChart b ω hF w v β hβ]
  exact F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v β hβ _

theorem FullChartControlledFactors.exists_graded_degree_bounded_chart
    {m : ℕ} {X L ι : Type} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    {budget : ℝ} (h : FullChartControlledFactors F b ω hF J poly N left right budget) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
      ∃ Echart : PolynomialGroup (X ⊕ (Σ j, J j))
          F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot,
        F.realGradedSymbolPolynomialHom b ω hF (fullTaggedVariableWeight (X := X) J) left =
          realPolynomialChartSubstitution
            F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot
            (normalizedRealPolynomialChart (fun i => (N i : ℝ))
              (fullTaggedMajorTopCoordinates J poly)) Echart ∧
        CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) (fun _ => 1)
          (Real.exp budget) Echart.coord ∧
        Echart.coord ∈ gradedPolynomialSubmodule
          ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω
          (fullTaggedVariableWeight (X := X) J) ∧
        DegreeLE (fullTaggedVariableWeight (X := X) J) s Echart.coord ∧
        DegreeLE (fun _ => 1) s Echart.coord ∧
        CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) q
          (F.realGradedSymbolPolynomialHom b ω hF
            (fullTaggedVariableWeight (X := X) J) right).coord := by
  obtain ⟨q, hq, hqB, E, hchart, hbound, hweighted, hdegree, hgrid⟩ :=
    FullChartControlledFactors.exists_degree_bounded_chart F b ω hF J poly N left right h
  let w := fullTaggedVariableWeight (X := X) J
  let E' : PolynomialGroup (X ⊕ (Σ j, J j))
      F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot :=
    ⟨F.gradedPolynomialProjection b ω hF w E.coord⟩
  refine ⟨q, hq, hqB, E', ?_, ?_, F.gradedPolynomialProjection_mem b ω hF w E.coord,
    F.gradedPolynomialProjection_degreeLE b ω hF w w s E.coord hweighted,
    F.gradedPolynomialProjection_degreeLE b ω hF w (fun _ => 1) s E.coord hdegree, hgrid⟩
  · apply NilpotentLieBCHGroup.ext
    have he := congrArg NilpotentLieBCHGroup.coord hchart
    rw [realPolynomialChartSubstitution_coord] at he
    change F.realGradedSymbolPolynomial b ω hF w left.coord =
      realChartSubstitute
        (normalizedRealPolynomialChart (fun i => (N i : ℝ))
          (fullTaggedMajorTopCoordinates J poly))
        (F.gradedPolynomialProjection b ω hF w E.coord)
    have hgraded := F.realGradedSymbolPolynomial_mem_gradedPolynomialSubmodule
      b ω hF w left.coord
    rw [← F.gradedPolynomialProjection_realChartSubstitute b ω hF w w _
      (fullTaggedMajorChart_homogeneous J poly (fun i => (N i : ℝ))) E.coord,
      ← he]
    exact (F.gradedPolynomialProjection_eq_self b ω hF w _ hgraded).symm
  · exact F.gradedPolynomialProjection_coefficientBound b ω hF w _
      (fun _ => zero_lt_one) (Real.exp_pos budget).le E.coord hbound

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

variable {σ τ : Type*} {ι L : Type} [Fintype σ]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

attribute [local irreducible] realChartSubstitute realSymbolOfGradedPolynomial
  realGradedSymbolPolynomial realSymbolHomogeneousPullback

omit [Fintype σ] in

theorem exists_inhomogeneous_chart_lift_algebraic
    (w : σ → ℕ) (v : τ → ℕ) (E : F.RealPolynomialSymbolGroup w)
    (f : σ → MvPolynomial σ ℝ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded))
    (hgraded : P ∈ gradedPolynomialSubmodule
      ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω w)
    (hchart : (F.realGradedSymbolPolynomialHom b ω hF w E).coord =
      realChartSubstitute f P)
    (β δ : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (hδ : ∀ i, δ i ∈ weightedSupportLE v (w i))
    (htop : ∀ i, MvPolynomial.weightedHomogeneousComponent v (w i) (δ i) =
      MvPolynomial.aeval β (f i)) :
    ∃ e : (F.realification.adaptedPolynomialFiltration v).Group,
      e.coord.val = realChartSubstitute δ (VectorPolynomial.map
        (((F.gradedBasisSplitting b ω hF).toLinearMap.baseChange ℝ).restrictScalars ℚ) P) ∧
      F.realPolynomialSymbolHom b ω hF v e =
        F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ E := by
  let Y : F.RealPolynomialSymbolGroup w := ⟨F.realSymbolOfGradedPolynomial b ω hF w P⟩
  have hY : F.realGradedSymbolPolynomial b ω hF w Y.coord = P :=
    F.realGradedSymbolPolynomial_ofGradedPolynomial b ω hF w P hgraded
  let S := (F.gradedBasisSplitting b ω hF).toLinearMap.baseChange ℝ
  have hlog : (F.realPolynomialSymbolLift b ω hF w Y).coord.val =
      VectorPolynomial.map (S.restrictScalars ℚ) P := by
    rw [F.realPolynomialSymbolLift_log, F.realSymbolRepresentative_eq_map, hY]
  let e := F.weightedAdaptedRealChartHom w v δ hδ
    (F.realPolynomialSymbolLift b ω hF w Y)
  have he : e.coord.val = realChartSubstitute δ
      (VectorPolynomial.map (S.restrictScalars ℚ) P) := by
    change realChartSubstitute δ (F.realPolynomialSymbolLift b ω hF w Y).coord.val = _
    rw [hlog]
  refine ⟨e, he, ?_⟩
  rw [F.realPolynomialSymbolHom_weightedAdaptedRealChart,
      F.realPolynomialSymbolHom_lift]
  apply F.realGradedSymbolPolynomialHom_injective b ω hF v
  apply NilpotentLieBCHGroup.ext
  change F.realGradedSymbolPolynomial b ω hF v
      (F.realSymbolHomogeneousPullback b ω hF w v _ Y.coord) =
      F.realGradedSymbolPolynomial b ω hF v
        (F.realSymbolHomogeneousPullback b ω hF w v β E.coord)
  rw [F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v _
      (fun _ => MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v β hβ, hY]
  change realChartSubstitute _ P =
      realChartSubstitute β (F.realGradedSymbolPolynomialHom b ω hF w E).coord
  rw [hchart, realChartSubstitute_comp]
  exact congrArg (fun z => realChartSubstitute z P) (funext htop)

theorem polynomialSlowBound_inhomogeneous_chart_lift
    {υ : Type*} (v : τ → ℕ) (u : υ → ℕ)
    (e : (F.realification.adaptedPolynomialFiltration v).Group)
    (δ : σ → MvPolynomial τ ℝ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded))
    (he : e.coord.val = realChartSubstitute δ (VectorPolynomial.map
      (((F.gradedBasisSplitting b ω hF).toLinearMap.baseChange ℝ).restrictScalars ℚ) P))
    (γ : τ → MvPolynomial υ ℝ) (hγ : ∀ i, γ i ∈ weightedSupportLE u (v i))
    (T : υ → ℝ) (hT : ∀ i, 0 < T i) {A B : ℝ} {d : ℕ}
    (hbound : CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ)
      (fun _ => 1) A P) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hdegree : DegreeLE (fun _ : σ => 1) d P)
    (hmass : ∀ i, realPolynomialMass
      (scaleMvPolynomialAxes T (MvPolynomial.aeval γ (δ i))) ≤ B) :
    F.PolynomialSlowBound b u T
      (((Fintype.card σ : ℝ) + 1) ^ d * A * B ^ d)
      (F.weightedAdaptedRealChartHom v u γ hγ e) := by
  change CoefficientBound (b.baseChange ℝ) T _ (realChartSubstitute γ e.coord.val)
  rw [he, realChartSubstitute_comp]
  exact CoefficientBound.realChartSubstitute_sharp (b.baseChange ℝ) T hT _
    ((F.coefficientBound_gradedBasisSplitting b ω hF _ _ P).mpr hbound)
    hA hB (hdegree.map _) hmass

theorem exists_inhomogeneous_chart_lift
    (w : σ → ℕ) (v : τ → ℕ) (E : F.RealPolynomialSymbolGroup w)
    (f : σ → MvPolynomial σ ℝ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded))
    (hgraded : P ∈ gradedPolynomialSubmodule
      ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω w)
    (hchart : (F.realGradedSymbolPolynomialHom b ω hF w E).coord =
      realChartSubstitute f P)
    (β δ : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (hδ : ∀ i, δ i ∈ weightedSupportLE v (w i))
    (htop : ∀ i, MvPolynomial.weightedHomogeneousComponent v (w i) (δ i) =
      MvPolynomial.aeval β (f i))
    (T : τ → ℝ) (hT : ∀ i, 0 < T i) {A B : ℝ} {d : ℕ}
    (hbound : CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ)
      (fun _ => 1) A P) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hdegree : DegreeLE (fun _ : σ => 1) d P)
    (hmass : ∀ i, realPolynomialMass (scaleMvPolynomialAxes T (δ i)) ≤ B) :
    ∃ e : (F.realification.adaptedPolynomialFiltration v).Group,
      e.coord.val = realChartSubstitute δ (VectorPolynomial.map
        (((F.gradedBasisSplitting b ω hF).toLinearMap.baseChange ℝ).restrictScalars ℚ) P) ∧
      F.realPolynomialSymbolHom b ω hF v e =
        F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ E ∧
      F.PolynomialSlowBound b v T
        (((Fintype.card σ : ℝ) + 1) ^ d * A * B ^ d) e := by
  obtain ⟨e, he, hsymbol⟩ := F.exists_inhomogeneous_chart_lift_algebraic b ω hF
    w v E f P hgraded hchart β δ hβ hδ htop
  refine ⟨e, he, hsymbol, ?_⟩
  change CoefficientBound (b.baseChange ℝ) T _ e.coord.val
  rw [he]
  exact CoefficientBound.realChartSubstitute_sharp (b.baseChange ℝ) T hT δ
    ((F.coefficientBound_gradedBasisSplitting b ω hF _ _ P).mpr hbound)
    hA hB (hdegree.map _) hmass

theorem FullChartControlledFactors.exists_inhomogeneous_left_lift
    {m : ℕ} {X : Type} [Fintype X]
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (left right : F.RealPolynomialSymbolGroup
      (fullTaggedVariableWeight (X := X) J))
    {budget : ℝ} (h : FullChartControlledFactors F b ω hF J poly N left right budget)
    (v : τ → ℕ) (β δ : (X ⊕ (Σ j, J j)) → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v
      (fullTaggedVariableWeight (X := X) J i))
    (hδ : ∀ i, δ i ∈ weightedSupportLE v
      (fullTaggedVariableWeight (X := X) J i))
    (htop : ∀ i, MvPolynomial.weightedHomogeneousComponent v
      (fullTaggedVariableWeight (X := X) J i) (δ i) =
      MvPolynomial.aeval β (normalizedRealPolynomialChart (fun i => (N i : ℝ))
        (fullTaggedMajorTopCoordinates J poly) i)) :
    ∃ (P : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] F.AssociatedGraded))
      (e : (F.realification.adaptedPolynomialFiltration v).Group),
      CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ)
        (fun _ => 1) (Real.exp budget) P ∧
      P ∈ gradedPolynomialSubmodule ((F.associatedGradedBasis b ω hF).baseChange ℝ) ω
        (fullTaggedVariableWeight (X := X) J) ∧
      DegreeLE (fullTaggedVariableWeight (X := X) J) s P ∧
      DegreeLE (fun _ => 1) s P ∧
      e.coord.val = realChartSubstitute δ (VectorPolynomial.map
        (((F.gradedBasisSplitting b ω hF).toLinearMap.baseChange ℝ).restrictScalars ℚ) P) ∧
      F.realPolynomialSymbolHom b ω hF v e = F.realSymbolHomogeneousPullbackHom b ω hF
        (fullTaggedVariableWeight (X := X) J) v β hβ left := by
  obtain ⟨q, hq, hqB, E, hchart, hbound, hgraded, hweighted, hdegree, hgrid⟩ :=
    FullChartControlledFactors.exists_graded_degree_bounded_chart
      F b ω hF J poly N left right h
  have hc := congrArg NilpotentLieBCHGroup.coord hchart
  rw [realPolynomialChartSubstitution_coord] at hc
  obtain ⟨e, he, hsymbol⟩ := F.exists_inhomogeneous_chart_lift_algebraic b ω hF
    _ v left _ E.coord hgraded hc β δ hβ hδ htop
  exact ⟨E.coord, e, hbound, hgraded, hweighted, hdegree, he, hsymbol⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SymbolCoordinateFreezeBounds
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {I R : Type*} [CommRing R]

theorem freezePolynomial_zero_eq_killCompl (keep : I → Prop) :
    freezePolynomial keep (0 : {i // ¬keep i} → R) =
      MvPolynomial.killCompl (f := (Subtype.val : {i // keep i} → I)) Subtype.val_injective := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  simp only [freezePolynomial, MvPolynomial.killCompl, aeval_X]
  by_cases hi : keep i
  · have hr : i ∈ Set.range (Subtype.val : {i // keep i} → I) := ⟨⟨i, hi⟩, rfl⟩
    simp only [frozenCoordinate, dite_eq_left hi, dite_eq_left hr]
    congr 1
    exact (Equiv.ofInjective_symm_apply Subtype.val_injective ⟨i, hi⟩).symm
  · have hr : i ∉ Set.range (Subtype.val : {i // keep i} → I) := by
      rintro ⟨⟨j, hj⟩, rfl⟩
      exact hi hj
    simp only [frozenCoordinate, dite_eq_right hi, dite_eq_right hr, Pi.zero_apply, map_zero]

theorem coeff_freezePolynomial_zero (keep : I → Prop) (P : MvPolynomial I R)
    (α : {i // keep i} →₀ ℕ) :
    (freezePolynomial keep (0 : {i // ¬keep i} → R) P).coeff α =
      P.coeff (α.mapDomain Subtype.val) := by
  rw [freezePolynomial_zero_eq_killCompl]
  exact MvPolynomial.coeff_killCompl Subtype.val_injective

theorem coeff_aeval_frozenCoordinate_zero (keep : I → Prop) (P : MvPolynomial I R)
    (α : {i // keep i} →₀ ℕ) :
    (aeval (frozenCoordinate keep (0 : {i // ¬keep i} → R)) P).coeff α =
      P.coeff (α.mapDomain Subtype.val) :=
  coeff_freezePolynomial_zero keep P α

end Erdos3

end

section

namespace Erdos3
open Module
open scoped Classical

namespace VectorPolynomial

variable {I ι V : Type*} [LieRing V] [LieAlgebra ℚ V] [LieAlgebra ℝ V]
  [IsScalarTower ℚ ℝ V]

theorem coordinate_coeff_realChartSubstitute_freeze_zero
    (keep : I → Prop) (b : Basis ι ℝ V) (P : VectorPolynomial I ℚ V)
    (α : {i // keep i} →₀ ℕ) (i : ι) :
    b.repr (coefficients (realChartSubstitute (frozenCoordinate keep 0) P) α) i =
      b.repr (coefficients P (α.mapDomain Subtype.val)) i := by
  have h := congrArg (fun Q : MvPolynomial {i // keep i} ℝ => Q.coeff α)
    (coordinate_realChartSubstitute_for_grid (frozenCoordinate keep 0) (b.coord i) P)
  rw [coeff_aeval_frozenCoordinate_zero] at h
  simpa only [coeff_coordinate, LinearMap.toAddMonoidHom_coe, Basis.coord_apply] using h

theorem CoefficientBound.freeze_zero
    (keep : I → Prop) (b : Basis ι ℝ V) (T : I → ℝ) {M : ℝ}
    {P : VectorPolynomial I ℚ V} (hP : CoefficientBound b T M P) :
    CoefficientBound b (fun i : {i // keep i} => T i.val) M
      (Erdos3.VectorPolynomial.realChartSubstitute (frozenCoordinate keep 0) P) := by
  intro α i
  rw [coordinate_coeff_realChartSubstitute_freeze_zero]
  have hscale : monomialScale T (α.mapDomain Subtype.val) =
      monomialScale (fun i : {i // keep i} => T i.val) α :=
    Finsupp.prod_mapDomain_index_inj Subtype.val_injective
  simpa only [hscale] using hP (α.mapDomain Subtype.val) i

end VectorPolynomial

namespace NilpotentLieFiltration
open VectorPolynomial

attribute [local irreducible] realChartSubstitute realGradedSymbolPolynomial
  realSymbolHomogeneousPullback realGradedSymbolPolynomialHom

variable {I ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem symbolSlowBound_freeze_zero
    (keep : I → Prop) (T : I → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) (E : F.RealPolynomialSymbolGroup (fun _ : I => 1))
    (hE : F.SymbolSlowBound b ω hF (fun _ : I => 1) T M E) :
    F.SymbolSlowBound b ω hF (fun _ : {i // keep i} => 1)
      (fun i => T i.val) M
      (F.realSymbolHomogeneousPullbackHom b ω hF (fun _ : I => 1)
        (fun _ : {i // keep i} => 1) (frozenCoordinate keep 0)
        (frozenCoordinate_zero_homogeneous keep) E) := by
  have hbound : CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T M
      (F.realGradedSymbolPolynomialHom b ω hF (fun _ : I => 1) E).coord :=
    (F.symbolSlowBound_iff_gradedCoefficientBound b ω hF (fun _ : I => 1)
      T hT hM E).mp hE
  have hfrozen := CoefficientBound.freeze_zero keep
    ((F.associatedGradedBasis b ω hF).baseChange ℝ) T hbound
  exact F.symbolSlowBound_homogeneousPullback_of_coefficientBound b ω hF
    (fun _ : I => 1) (fun _ : {i // keep i} => 1) (frozenCoordinate keep 0)
    (frozenCoordinate_zero_homogeneous keep) E (fun i => T i.val) M hfrozen

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoundedCertifiedFullChartMajorIteration
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {m : ℕ} {X : Type} {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}

structure CertifiedFullChartFiniteHistory
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (fast : Submodule ℚ F.AssociatedGraded)
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
    (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
    (Utag : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (N : X → ℕ) (Bphase : ℝ) (n : ℕ) where
  slow : ℕ → VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))
  rat : ℕ → VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))
  q : ℕ → ℕ
  K : Set (X ⊕ (Σ j, J j) → ℝ)
  certificate : RationalTaggedConstraintCertificate J Kinitial K Bphase
    (n * (Fintype.card η * m))
  subset : K ⊆ Kinitial
  dilation : ∀ t ∈ K, ∀ r : ℚ,
    (fun i => (r : ℝ) ^ fullTaggedVariableWeight J i * t i) ∈ K
  retained : ∀ t ∈ Kinitial, (∀ j, (fun a => t (Sum.inr ⟨j, a⟩)) ∈ Utag j) → t ∈ K
  slow_bound : ∀ j < n, ∀ α i, |basis.coord i (coefficients (slow j) α)| ≤ Real.exp Bphase
  q_pos : ∀ j < n, 0 < q j
  q_bound : ∀ j < n, (q j : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * Bphase)
  rat_grid : ∀ j < n, ∀ α,
    (fun i => basis.coord i (coefficients (rat j) α)) ∈ realDenominatorGrid (q j)
  invariant :
    let outer := F.restrictedMajorOuterFactors b ω hF (fullTaggedVariableWeight J) fast lift
      (fun j => realChartSubstitute (normalizedRealPolynomialChart (fun i => (N i : ℝ))
        (fullTaggedMajorTopCoordinates J poly)) (slow j)) rat n
    ∀ t ∈ K, ∀ j ≤ n,
      F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) j t
        (outer.1⁻¹ * Z * outer.2⁻¹).coord ∈ fast.baseChange ℝ

namespace CertifiedFullChartFiniteHistory

variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
variable (J : Fin m → Type) [∀ j, Fintype (J j)]
variable (fast : Submodule ℚ F.AssociatedGraded)
variable (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
variable (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
variable (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
variable (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (N : X → ℕ) (Bphase : ℝ)

local notation "wt" => fullTaggedVariableWeight (X := X) J
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)
local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase

noncomputable def outer {n : ℕ} (H : State n) :
    F.RealPolynomialSymbolGroup wt × F.RealPolynomialSymbolGroup wt :=
  F.restrictedMajorOuterFactors b ω hF wt fast lift
    (fun j => realChartSubstitute chart (H.slow j)) H.rat n

noncomputable def initial
    (hK : ∀ t ∈ Kinitial, ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ Kinitial) :
    State 0 where
  slow := fun _ => 0
  rat := fun _ => 0
  q := fun _ => 1
  K := Kinitial
  certificate := by simpa using RationalTaggedConstraintCertificate.empty (J := J) Kinitial Bphase
  subset := fun _ ht => ht
  dilation := hK
  retained := fun _ ht _ => ht
  slow_bound := fun j hj => (Nat.not_lt_zero j hj).elim
  q_pos := fun j hj => (Nat.not_lt_zero j hj).elim
  q_bound := fun j hj => (Nat.not_lt_zero j hj).elim
  rat_grid := fun j hj => (Nat.not_lt_zero j hj).elim
  invariant := by
    dsimp only
    intro t ht j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    rw [F.realSymbolGradeEvaluation_zero]
    exact Submodule.zero_mem _

variable {F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase}

noncomputable def mono_bound {n : ℕ} (H : State n) {B' : ℝ} (hBB' : Bphase ≤ B') :
    CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z Kinitial Utag poly N B' n where
  slow := H.slow
  rat := H.rat
  q := H.q
  K := H.K
  certificate := H.certificate.monoB hBB'
  subset := H.subset
  dilation := H.dilation
  retained := H.retained
  slow_bound := fun j hj α i => (H.slow_bound j hj α i).trans (Real.exp_le_exp.mpr hBB')
  q_pos := H.q_pos
  q_bound := fun j hj => (H.q_bound j hj).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBB' (Nat.cast_nonneg _)))
  rat_grid := H.rat_grid
  invariant := H.invariant

theorem outer_mono_bound {n : ℕ} (H : State n) {B' : ℝ} (hBB' : Bphase ≤ B') :
    (H.mono_bound hBB').outer = H.outer := by
  dsimp only [outer, mono_bound]

theorem mono_bound_K {n : ℕ} (H : State n) {B' : ℝ} (hBB' : Bphase ≤ B') :
    (H.mono_bound hBB').K = H.K := rfl

theorem invariant_outer {n : ℕ} (H : State n) :
    ∀ t ∈ H.K, ∀ j ≤ n,
      F.realSymbolGradeEvaluation b ω hF wt j t
        (H.outer.1⁻¹ * Z * H.outer.2⁻¹).coord ∈ fast.baseChange ℝ := by
  dsimp only [outer]
  have h := H.invariant
  dsimp only at h
  with_reducible exact h

noncomputable def toUncertified {n : ℕ} (H : State n) :
    FullChartFiniteHistory F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase n where
  slow := H.slow
  rat := H.rat
  q := H.q
  K := H.K
  subset := H.subset
  dilation := H.dilation
  retained := H.retained
  slow_bound := H.slow_bound
  q_pos := H.q_pos
  q_bound := H.q_bound
  rat_grid := H.rat_grid
  invariant := H.invariant

@[simp] theorem outer_toUncertified {n : ℕ} (H : State n) :
    FullChartFiniteHistory.outer F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase
      H.toUncertified = H.outer := by
  dsimp only [FullChartFiniteHistory.outer, outer, toUncertified]

@[simp] theorem toUncertified_K {n : ℕ} (H : State n) : H.toUncertified.K = H.K := rfl

theorem exists_step {n : ℕ} (H : State n) (budget : ℝ) (hbudget : budget ≤ Bphase)
    (hdata : CertifiedFullChartGradeCorrectionData F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N budget) :
    ∃ Hnext : State (n + 1),
      (∀ j < n, Hnext.slow j = H.slow j ∧ Hnext.rat j = H.rat j ∧ Hnext.q j = H.q j) ∧
      Hnext.K ⊆ H.K := by
  classical
  unfold CertifiedFullChartGradeCorrectionData at hdata
  obtain ⟨pS, pR, q, K', hq, hqB, hsub, hdilate, hretain, hcap, hgrid, hnext, _, hcert⟩ := hdata
  let slow' := Function.update H.slow n pS
  let rat' := Function.update H.rat n pR
  let q' := Function.update H.q n q
  have hslow (j : ℕ) (hj : j < n) : slow' j = H.slow j :=
    Function.update_of_ne (Nat.ne_of_lt hj) _ _
  have hrat (j : ℕ) (hj : j < n) : rat' j = H.rat j :=
    Function.update_of_ne (Nat.ne_of_lt hj) _ _
  have hqold (j : ℕ) (hj : j < n) : q' j = H.q j :=
    Function.update_of_ne (Nat.ne_of_lt hj) _ _
  have hprefix : F.restrictedMajorOuterFactors b ω hF wt fast lift
      (fun j => realChartSubstitute chart (slow' j)) rat' n = H.outer := by
    apply F.restrictedMajorOuterFactors_congr
    · intro j hj
      rw [hslow j hj]
    · exact hrat
  have houter : F.restrictedMajorOuterFactors b ω hF wt fast lift
      (fun j => realChartSubstitute chart (slow' j)) rat' (n + 1) =
      (H.outer.1 * F.restrictedMajorCorrection b ω hF wt fast lift (n + 1)
        (realChartSubstitute chart pS),
       F.restrictedMajorCorrection b ω hF wt fast lift (n + 1) pR * H.outer.2) := by
    rw [restrictedMajorOuterFactors, hprefix]
    simp only [slow', rat', Function.update_self]
  have hcapB : ∀ α i, |basis.coord i (coefficients pS α)| ≤ Real.exp Bphase :=
    fun α i => (hcap α i).trans (Real.exp_le_exp.mpr hbudget)
  have hqBB : (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * Bphase) :=
    hqB.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _)))
  let Hnext : State (n + 1) := {
    slow := slow'
    rat := rat'
    q := q'
    K := K'
    certificate := by
      simpa only [Nat.succ_mul] using H.certificate.trans (hcert.monoB hbudget)
    subset := fun t ht => H.subset (hsub ht)
    dilation := hdilate
    retained := fun t ht hU => hretain t (H.retained t ht hU) hU
    slow_bound := by
      intro j hj α i
      by_cases hjn : j = n
      · subst j
        simpa only [slow', Function.update_self] using hcapB α i
      · rw [hslow j (by omega)]
        exact H.slow_bound j (by omega) α i
    q_pos := by
      intro j hj
      by_cases hjn : j = n
      · subst j
        simpa only [q', Function.update_self] using hq
      · rw [hqold j (by omega)]
        exact H.q_pos j (by omega)
    q_bound := by
      intro j hj
      by_cases hjn : j = n
      · subst j
        simpa only [q', Function.update_self] using hqBB
      · rw [hqold j (by omega)]
        exact H.q_bound j (by omega)
    rat_grid := by
      intro j hj α
      by_cases hjn : j = n
      · subst j
        simpa only [rat', q', Function.update_self] using hgrid α
      · rw [hrat j (by omega), hqold j (by omega)]
        exact H.rat_grid j (by omega) α
    invariant := by
      dsimp only
      rw [houter]
      with_reducible exact hnext }
  exact ⟨Hnext, fun j hj => ⟨hslow j hj, hrat j hj, hqold j hj⟩, hsub⟩

end CertifiedFullChartFiniteHistory
end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem exists_certified_full_chart_grade_correction_of_major_correlation
    (m k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L M ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
      (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
      (_hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast)
      (_hsection : ∀ y, fast.mkQ (lift y) = y)
      (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
      (_hK₀ : ∀ t ∈ K₀, ∀ r : ℚ,
        (fun i => (r : ℝ) ^ fullTaggedVariableWeight (X := X) J i * t i) ∈ K₀)
      (_hlower : ∀ t ∈ K₀, ∀ j < k,
        F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight (X := X) J) j t
          (left⁻¹ * Z * right⁻¹).coord ∈ fast.baseChange ℝ)
      (D : RationalFilteredNilmanifold M t e) (_htk : t < k)
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (U : ∀ j, Submodule ℝ (J j → ℝ)) (p Rrank : ℝ),
      FullChartMajorCorrelation F b ω hF J k fast basis Z left right D N poly U p Rrank C →
      CertifiedFullChartGradeCorrectionData F b ω hF J k fast basis lift
        Z left right K₀ U poly N ((p + C) ^ C) := by
  obtain ⟨C, hC, hmatching⟩ := exists_full_restricted_grade_major_matching m k hk
  refine ⟨C, hC, ?_⟩
  intro X L M ι η _ _ _ _ _ _ _ s t e _ _ _ _ F b ω hF J _ fast basis lift hfast hsection
    Z left right K₀ hK₀ hlower D htk N poly U p Rrank hcorrelation
  obtain ⟨periodCap, coverCap, Lip, W, R, Ψ, c, β, hpoly, hcoeff, hβ,
    hp, hR, hRcap, hdim, hmod, hcover, hLip, hΨ, hN, hRrank, hrank, hcorr⟩ := hcorrelation
  have hdetected := hmatching F b ω hF J fast basis lift hfast hsection
    Z left right K₀ hK₀ hlower W D htk R N poly hpoly U hcoeff Ψ c β hβ
    p Rrank hp hR hRcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr
  have hchart := fullChartDetectedMajorGradeConclusion_of_fullTagged F b ω hF J k fast
    basis lift Z left right K₀ U poly c N ((p + C) ^ C) hdetected
  exact certifiedFullChartGradeCorrectionData_of_detected F b ω hF J k fast basis lift
    Z left right K₀ U poly N ((p + C) ^ C) c hK₀ hchart

attribute [local instance] FullChartMajorCorrelationWitness.lie
  FullChartMajorCorrelationWitness.algebra FullChartMajorCorrelationWitness.topology
  FullChartMajorCorrelationWitness.topologicalAdd FullChartMajorCorrelationWitness.continuousSMul
  FullChartMajorCorrelationWitness.hausdorff

theorem exists_certified_full_chart_grade_correction_of_major_correlation_witness
    (m k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
      (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
      (_hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast)
      (_hsection : ∀ y, fast.mkQ (lift y) = y)
      (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
      (_hK₀ : ∀ t ∈ K₀, ∀ r : ℚ,
        (fun i => (r : ℝ) ^ fullTaggedVariableWeight (X := X) J i * t i) ∈ K₀)
      (_hlower : ∀ t ∈ K₀, ∀ j < k,
        F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight (X := X) J) j t
          (left⁻¹ * Z * right⁻¹).coord ∈ fast.baseChange ℝ)
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (U : ∀ j, Submodule ℝ (J j → ℝ)) (p Rrank : ℝ),
      Nonempty (FullChartMajorCorrelationWitness F b ω hF J k fast basis
        Z left right N poly U p Rrank C) →
      CertifiedFullChartGradeCorrectionData F b ω hF J k fast basis lift
        Z left right K₀ U poly N ((p + C) ^ C) := by
  obtain ⟨C, hC, hstep⟩ := exists_certified_full_chart_grade_correction_of_major_correlation m k hk
  refine ⟨C, hC, ?_⟩
  intro X L ι η _ _ _ _ _ s F b ω hF J _ fast basis lift hfast hsection
    Z left right K₀ hK₀ hlower N poly U p Rrank hwitness
  obtain ⟨witness⟩ := hwitness
  exact hstep F b ω hF J fast basis lift hfast hsection Z left right K₀ hK₀ hlower
    witness.model witness.lower N poly U p Rrank witness.correlation

def CertifiedBundledFullChartControlledCorrelationSourceStages
    {m : ℕ} {X L ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (fast : Submodule ℚ F.AssociatedGraded)
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
    (Utag : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (pPhase : ℕ → ℝ) (Rrank : ℝ) (Cphase : ℕ → ℕ) (controlBudget constraintBudget : ℕ → ℝ) : Prop :=
  ∀ n < s,
    ∀ (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (K : Set (X ⊕ (Σ j, J j) → ℝ)),
      K ⊆ Kinitial →
      (∀ t ∈ K, ∀ r : ℚ,
        (fun i => (r : ℝ) ^ fullTaggedVariableWeight (X := X) J i * t i) ∈ K) →
      (∀ t ∈ Kinitial, (∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ Utag j) → t ∈ K) →
      (∀ t ∈ K, ∀ j < n + 1,
        F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight (X := X) J) j t
          (left⁻¹ * Z * right⁻¹).coord ∈ fast.baseChange ℝ) →
      RationalTaggedConstraintCertificate J Kinitial K (constraintBudget n)
        (n * (Fintype.card η * m)) →
      FullChartControlledFactors F b ω hF J poly N left right (controlBudget n) →
      Nonempty (FullChartMajorCorrelationWitness F b ω hF J (n + 1) fast basis
        Z left right N poly Utag (pPhase n) Rrank (Cphase n))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_bounded_certified_full_chart_major_iteration (m s a : ℕ) :
    ∃ (Cphase : ℕ → ℕ) (Ccontrol : ℕ), (∀ n, 2 ≤ Cphase n) ∧ 2 ≤ Ccontrol ∧
    ∀ {X L ι Γ : Type} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype Γ]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded) (v : Γ → F.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v) = fast)
      (H : ℕ) (_hHpos : 1 ≤ H)
      (_hv : ∀ i j, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr (v j) i) H)
      (p₀ : ℝ) (_hp₀ : 0 ≤ p₀)
      (_hrows : (Fintype.card ι : ℝ) ≤ p₀) (_hcols : (Fintype.card Γ : ℝ) ≤ p₀)
      (_hH : (H : ℝ) ≤ Real.exp p₀)
      (_hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast),
      ∃ d : ℕ, d ≤ Fintype.card ι ∧
        ∃ (eQ : Basis (Fin d) ℚ (F.AssociatedGraded ⧸ fast))
          (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded) (qS : ℕ),
          Function.RightInverse lift fast.mkQ ∧
          Function.RightInverse (lift.baseChange ℝ) (fast.mkQ.baseChange ℝ) ∧
          0 < qS ∧ (qS : ℝ) ≤ Real.exp ((p₀ + 2) ^ 47) ∧
          (∀ i j, |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
            (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Real.exp ((p₀ + 2) ^ 45)) ∧
          (∀ j, (fun i => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
            (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS) ∧
          (∀ j i, RationalHeightLE (((eQ.coord j).comp fast.mkQ)
            (F.associatedGradedBasis b ω hF i)) ⌈Real.exp ((p₀ + 2) ^ 7)⌉₊) ∧
      ∀ (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
        (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
        (_hKinitial : ∀ t ∈ Kinitial, ∀ r : ℚ,
          (fun i => (r : ℝ) ^ fullTaggedVariableWeight (X := X) J i * t i) ∈ Kinitial)
        (Utag : ∀ j, Submodule ℝ (J j → ℝ))
        (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
        (pPhase Bpast : ℕ → ℝ) (Rrank : ℝ) (_hBpast : ∀ n ≤ s, 0 ≤ Bpast n)
        (_hBmono : Monotone Bpast)
        (_hphaseBudget : ∀ n < s, (pPhase n + Cphase n) ^ Cphase n ≤ Bpast (n + 1))
        (Hcontrol : ℕ) (pControl : ℕ → ℝ),
        1 ≤ Hcontrol → (∀ n ≤ s, 0 ≤ pControl n) →
        (∀ n ≤ s, (Fintype.card ι : ℝ) ≤ pControl n) →
        (∀ n ≤ s, (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ pControl n) →
        (∀ n ≤ s, (Hcontrol : ℝ) ≤ Real.exp (pControl n)) →
        (∀ i j z, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr
          ⁅F.associatedGradedBasis b ω hF i, F.associatedGradedBasis b ω hF j⁆ z) Hcontrol) →
        (∀ n ≤ s, Real.exp ((p₀ + 2) ^ 47) * Real.exp ((s : ℝ) * d * Bpast n) ≤
          Real.exp (pControl n)) →
        (∀ n ≤ s, (d : ℝ) * Real.exp ((p₀ + 2) ^ 45) * Real.exp (Bpast n) ≤
          Real.exp ((pControl n + 2) ^ a)) →
        CertifiedBundledFullChartControlledCorrelationSourceStages F b ω hF J fast (eQ.baseChange ℝ) Z
          Kinitial Utag poly N pPhase Rrank Cphase (fun n => (pControl n + Ccontrol) ^ Ccontrol) Bpast →
        ∃ history : CertifiedFullChartFiniteHistory F b ω hF J fast (eQ.baseChange ℝ) lift
          Z Kinitial Utag poly N (Bpast s) s,
          FullChartControlledFactors F b ω hF J poly N history.outer.1 history.outer.2
            ((pControl s + Ccontrol) ^ Ccontrol) ∧
          ∀ t ∈ history.K,
            eval₂ t (F.realGradedSymbolPolynomial b ω hF (fullTaggedVariableWeight J)
              (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈ fast.baseChange ℝ := by
  classical
  choose Cphase hCphase hstep using
    (fun n : ℕ => exists_certified_full_chart_grade_correction_of_major_correlation_witness
      m (n + 1) (Nat.zero_lt_succ n))
  obtain ⟨Ccontrol, hCcontrol, hprefix⟩ := exists_restricted_chart_prefix_control s a
  refine ⟨Cphase, Ccontrol, hCphase, hCcontrol, ?_⟩
  intro X L ι Γ _ _ _ _ _ _ F b ω hF J _ fast v hspan H hHpos hv
    p₀ hp₀ hrows hcols hH hfast
  obtain ⟨d, hd, eQ, lift, qS, hsection, hsectionR, hqS, hqSB, hentry, hgrid, hcoord⟩ :=
    exists_bounded_submodule_quotient_section_with_coordinates (F.associatedGradedBasis b ω hF)
      fast v hspan hHpos hv hp₀ hrows hcols hH
  refine ⟨d, hd, eQ, lift, qS, hsection, hsectionR, hqS, hqSB, hentry, hgrid, hcoord, ?_⟩
  intro Z Kinitial hKinitial Utag poly N pPhase Bpast Rrank
    hBpast hBmono hphaseBudget Hcontrol pControl hHcontrol hpControl hι hσ hHexp hstructure
    hdenbudget hcost hsource
  have hcontrol : ∀ n ≤ s,
      ∀ history : CertifiedFullChartFiniteHistory F b ω hF J fast (eQ.baseChange ℝ) lift
        Z Kinitial Utag poly N (Bpast n) n,
      FullChartControlledFactors F b ω hF J poly N history.outer.1 history.outer.2
        ((pControl n + Ccontrol) ^ Ccontrol) := by
    intro n hn history
    have hdenbudget' : (qS : ℝ) *
        Real.exp ((s : ℝ) * (Fintype.card (Fin d) : ℝ) * Bpast n) ≤ Real.exp (pControl n) := by
      simpa only [Fintype.card_fin] using
        (mul_le_mul_of_nonneg_right hqSB (Real.exp_nonneg _)).trans (hdenbudget n hn)
    have hcost' : (Fintype.card (Fin d) : ℝ) * Real.exp ((p₀ + 2) ^ 45) *
        Real.exp (Bpast n) ≤ Real.exp ((pControl n + 2) ^ a) := by
      simpa only [Fintype.card_fin] using hcost n hn
    obtain ⟨q, hq, hqB, _hdiv, Echart, hE, hEbound, hRgrid⟩ :=
      hprefix F b ω hF (fullTaggedVariableWeight J) (fullTaggedVariableWeight_pos J)
        Hcontrol (pControl n) hHcontrol (hpControl n hn) (hι n hn) (hσ n hn) (hHexp n hn) hstructure
        fast lift (eQ.baseChange ℝ) (Real.exp ((p₀ + 2) ^ 45)) (Bpast n) qS (hBpast n hn) hqS
        hdenbudget' hcost' hentry hgrid
        (normalizedRealPolynomialChart (fun i => (N i : ℝ)) (fullTaggedMajorTopCoordinates J poly))
        (fullTaggedMajorChart_homogeneous J poly (fun i => (N i : ℝ)))
        history.slow history.rat history.q n hn history.q_pos history.q_bound
        history.slow_bound history.rat_grid
    unfold FullChartControlledFactors CertifiedFullChartFiniteHistory.outer
    with_reducible exact ⟨q, hq, hqB, Echart, hE, hEbound, hRgrid⟩
  have hexists : ∀ n ≤ s,
      Nonempty (CertifiedFullChartFiniteHistory F b ω hF J fast (eQ.baseChange ℝ) lift
        Z Kinitial Utag poly N (Bpast n) n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨CertifiedFullChartFiniteHistory.initial F b ω hF J fast (eQ.baseChange ℝ) lift
        Z Kinitial Utag poly N (Bpast 0) hKinitial⟩
    | succ n ih =>
      intro hn
      obtain ⟨history⟩ := ih (by omega)
      have hlower : ∀ t ∈ history.K, ∀ j < n + 1,
          F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) j t
            (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord ∈ fast.baseChange ℝ := by
        intro t ht j hj
        with_reducible exact history.invariant_outer t ht j (by omega)
      have hcorr := hsource n (by omega) history.outer.1 history.outer.2 history.K
        history.subset history.dilation history.retained hlower history.certificate (hcontrol n (by omega) history)
      have hdata := hstep n F b ω hF J fast (eQ.baseChange ℝ) lift hfast hsection
        Z history.outer.1 history.outer.2 history.K history.dilation hlower
        N poly Utag (pPhase n) Rrank hcorr
      let larger := history.mono_bound (hBmono (Nat.le_succ n))
      have hdata' : CertifiedFullChartGradeCorrectionData F b ω hF J (n + 1) fast
          (eQ.baseChange ℝ) lift Z larger.outer.1 larger.outer.2 larger.K Utag poly N
          ((pPhase n + Cphase n) ^ Cphase n) := by
        simpa only [larger, CertifiedFullChartFiniteHistory.outer_mono_bound,
          CertifiedFullChartFiniteHistory.mono_bound_K] using hdata
      obtain ⟨next, _⟩ := larger.exists_step ((pPhase n + Cphase n) ^ Cphase n)
        (hphaseBudget n (by omega)) hdata'
      exact ⟨next⟩
  obtain ⟨history⟩ := hexists s le_rfl
  refine ⟨history, hcontrol s le_rfl history, ?_⟩
  intro t ht
  apply (F.restricted_symbol_grade_terminal b ω hF (fullTaggedVariableWeight J)
    fast hfast _ t).mpr
  with_reducible exact history.invariant_outer t ht

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FullChartPrescribedPolynomialLifts
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

attribute [local irreducible] realPolynomialSymbolLift realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom weightedAdaptedRealChartHom realChartSubstitute

variable {s m : ℕ} {X τ ι L : Type} [Fintype X]
  [LieRing L] [LieAlgebra ℚ L]
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (J : Fin m → Type) [∀ j, Fintype (J j)]

local notation "wt" => fullTaggedVariableWeight (X := X) J

theorem FullChartControlledFactors.exists_prescribed_full_lifts
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (left right : F.RealPolynomialSymbolGroup wt)
    {budget : ℝ} (h : FullChartControlledFactors F b ω hF J poly N left right budget)
    (v : τ → ℕ) (β δ : (X ⊕ (Σ j, J j)) → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (wt i))
    (hδ : ∀ i, δ i ∈ weightedSupportLE v (wt i))
    (htop : ∀ i, weightedHomogeneousComponent v (wt i) (δ i) =
      MvPolynomial.aeval β (normalizedRealPolynomialChart (fun i => (N i : ℝ))
        (fullTaggedMajorTopCoordinates J poly) i))
    (D : ℕ) (hD : 0 < D) (hgrid : ∀ i, realPolynomialCoefficientGrid D (β i)) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
      ∃ e r : (F.realification.adaptedPolynomialFiltration v).Group,
        F.realPolynomialSymbolHom b ω hF v e =
          F.realSymbolHomogeneousPullbackHom b ω hF wt v β hβ left ∧
        F.realPolynomialSymbolHom b ω hF v r =
          F.realSymbolHomogeneousPullbackHom b ω hF wt v β hβ right ∧
        F.PolynomialRationalGrid b v (q * D ^ s) r ∧
        0 < q * D ^ s ∧
        ∀ {υ : Type*} (u : υ → ℕ) (γ : τ → MvPolynomial υ ℝ)
          (hγ : ∀ i, γ i ∈ weightedSupportLE u (v i))
          (T : υ → ℝ), (∀ i, 0 < T i) →
          ∀ B : ℝ, 1 ≤ B →
          (∀ i, realPolynomialMass (scaleMvPolynomialAxes T (MvPolynomial.aeval γ (δ i))) ≤ B) →
          F.PolynomialSlowBound b u T
            (((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s * Real.exp budget * B ^ s)
            (F.weightedAdaptedRealChartHom v u γ hγ e) := by
  obtain ⟨P, e, hbound, _, _, hdegree, he, hsymbol⟩ :=
    FullChartControlledFactors.exists_inhomogeneous_left_lift
      F b ω hF J poly N left right h v β δ hβ hδ htop
  obtain ⟨q, hq, hqB, _, _, _, hright⟩ := h
  let R := F.realSymbolHomogeneousPullbackHom b ω hF wt v β hβ right
  have hR : F.SymbolRationalGrid b ω hF v (q * D ^ s) R :=
    F.symbolRationalGrid_homogeneousPullback_rational_of_coefficientGrid b ω hF wt v
      (fullTaggedVariableWeight_pos J) β hβ q D hgrid right hright
  let r := F.realPolynomialSymbolLift b ω hF v R
  have hr : F.PolynomialRationalGrid b v (q * D ^ s) r := by
    unfold PolynomialRationalGrid
    dsimp only [r]
    rw [F.realPolynomialSymbolLift_log]
    exact F.realSymbolRepresentative_rational_coefficients b ω hF v (q * D ^ s) R hR
  refine ⟨q, hq, hqB, e, r, hsymbol, F.realPolynomialSymbolHom_lift b ω hF v R,
    hr, Nat.mul_pos hq (pow_pos hD s), ?_⟩
  intro υ u γ hγ T hT B hB hmass
  exact F.polynomialSlowBound_inhomogeneous_chart_lift b ω hF v u e δ P he γ hγ
    T hT hbound (Real.exp_pos _).le hB hdegree hmass

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialCoordinateFreezeBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)

attribute [local irreducible] weightedAdaptedRealChartHom realChartSubstitute

theorem polynomialRationalGrid_integerChart
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℤ)
    (hβ : ∀ i, MvPolynomial.map (Int.castRingHom ℝ) (β i) ∈ weightedSupportLE v (w i))
    (q : ℕ) (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialRationalGrid b w q g) :
    F.PolynomialRationalGrid b v q
      (F.weightedAdaptedRealChartHom w v
        (fun i => MvPolynomial.map (Int.castRingHom ℝ) (β i)) hβ g) := by
  classical
  obtain ⟨z, hz⟩ := hg
  have hc : CoefficientGrid (b.baseChange ℝ) q g.coord.val := by
    intro α
    exact ⟨fun i => z (α, i), funext (fun i => congrFun hz (α, i))⟩
  have ho : CoefficientGrid (b.baseChange ℝ) q
      (F.weightedAdaptedRealChartHom w v
        (fun i => MvPolynomial.map (Int.castRingHom ℝ) (β i)) hβ g).coord.val := by
    rw [F.weightedAdaptedRealChartHom_coord]
    exact CoefficientGrid.realChartSubstitute_integral (b.baseChange ℝ) q g.coord.val hc
      (fun i => MvPolynomial.map (Int.castRingHom ℝ) (β i))
      (fun i => realPolynomialCoefficientGrid_intCast (β i))
  choose a ha using ho
  exact ⟨fun z => a z.1 z.2, funext (fun z => congrFun (ha z.1) z.2)⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

attribute [local irreducible] weightedAdaptedRealChartHom realChartSubstitute

noncomputable def polynomialCoordinateFreezeZeroHom (keep : σ → Prop) :
    (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group →*
      (F.realification.adaptedPolynomialFiltration (fun _ : {i // keep i} => 1)).Group :=
  F.weightedAdaptedRealChartHom (fun _ : σ => 1) (fun _ : {i // keep i} => 1)
    (frozenCoordinate keep (0 : {i // ¬keep i} → ℝ))
    (frozenCoordinate_support keep 0)

@[simp] theorem polynomialCoordinateFreezeZeroHom_coord (keep : σ → Prop)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    ((F.polynomialCoordinateFreezeZeroHom keep g).coord :
        VectorPolynomial {i // keep i} ℚ (ℝ ⊗[ℚ] L)) =
      realChartSubstitute (frozenCoordinate keep 0)
        (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := by
  exact F.weightedAdaptedRealChartHom_coord _ _ _ _ g

theorem polynomialCoordinateFreezeZeroHom_coordinate (keep : σ → Prop) (b : Basis ι ℚ L)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (α : {i // keep i} →₀ ℕ) (i : ι) :
    (b.baseChange ℝ).repr
        (coefficients ((F.polynomialCoordinateFreezeZeroHom keep g).coord :
          VectorPolynomial {i // keep i} ℚ (ℝ ⊗[ℚ] L)) α) i =
      (b.baseChange ℝ).repr
        (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
          (α.mapDomain Subtype.val)) i := by
  rw [F.polynomialCoordinateFreezeZeroHom_coord]
  exact coordinate_coeff_realChartSubstitute_freeze_zero keep (b.baseChange ℝ) _ α i

theorem polynomialSlowBound_freeze_zero (keep : σ → Prop) (b : Basis ι ℚ L)
    (T : σ → ℝ) {M : ℝ}
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (hg : F.PolynomialSlowBound b (fun _ : σ => 1) T M g) :
    F.PolynomialSlowBound b (fun _ : {i // keep i} => 1)
      (fun i => T i.val) M (F.polynomialCoordinateFreezeZeroHom keep g) := by
  intro α i
  rw [F.polynomialCoordinateFreezeZeroHom_coordinate]
  have hscale : monomialScale T (α.mapDomain Subtype.val) =
      monomialScale (fun i : {i // keep i} => T i.val) α :=
    Finsupp.prod_mapDomain_index_inj Subtype.val_injective
  simpa only [hscale] using hg (α.mapDomain Subtype.val) i

theorem polynomialCoordinateFreezeZeroHom_coeff_zero (keep : σ → Prop) (b : Basis ι ℚ L)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    coefficients ((F.polynomialCoordinateFreezeZeroHom keep g).coord :
        VectorPolynomial {i // keep i} ℚ (ℝ ⊗[ℚ] L)) 0 =
      coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 := by
  apply (b.baseChange ℝ).repr.injective
  ext i
  simpa only [Finsupp.mapDomain_zero] using
    F.polynomialCoordinateFreezeZeroHom_coordinate keep b g 0 i

theorem polynomialCoordinateFreezeZeroHom_zero_constant (keep : σ → Prop) (b : Basis ι ℚ L)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (hg : coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0) :
    coefficients ((F.polynomialCoordinateFreezeZeroHom keep g).coord :
        VectorPolynomial {i // keep i} ℚ (ℝ ⊗[ℚ] L)) 0 = 0 := by
  rw [F.polynomialCoordinateFreezeZeroHom_coeff_zero keep b g, hg]

theorem polynomialRationalGrid_freeze_zero (keep : σ → Prop) (b : Basis ι ℚ L)
    (q : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (hg : F.PolynomialRationalGrid b (fun _ : σ => 1) q g) :
    F.PolynomialRationalGrid b (fun _ : {i // keep i} => 1) q
      (F.polynomialCoordinateFreezeZeroHom keep g) := by
  classical
  have hcast : (fun i => MvPolynomial.map (Int.castRingHom ℝ)
      (frozenCoordinate keep (0 : {i // ¬keep i} → ℤ) i)) =
      frozenCoordinate keep (0 : {i // ¬keep i} → ℝ) := by
    funext i
    by_cases hi : keep i <;> simp [frozenCoordinate, hi]
  have hsupport : ∀ i, MvPolynomial.map (Int.castRingHom ℝ)
      (frozenCoordinate keep (0 : {i // ¬keep i} → ℤ) i) ∈
        weightedSupportLE (fun _ : {i // keep i} => 1) 1 := by
    intro i
    rw [congrFun hcast i]
    exact frozenCoordinate_support keep 0 i
  simpa only [polynomialCoordinateFreezeZeroHom, hcast] using
    F.polynomialRationalGrid_integerChart b (fun _ : σ => 1)
      (fun _ : {i // keep i} => 1) (frozenCoordinate keep (0 : {i // ¬keep i} → ℤ))
      hsupport q g hg

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.TerminalChartSlowEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

variable {m : ℕ} {X : Type}
variable {ι L η : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
variable (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
variable (fast : Submodule ℚ F.AssociatedGraded)
variable (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
variable (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
variable (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
variable (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (N : X → ℕ) (budget : ℝ)

local notation "wt" => fullTaggedVariableWeight (X := X) J
local notation "quotientReal" => ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)

def FullChartAdmissibleStageCorrection
    (q : ℕ) (K' : Set (X ⊕ (Σ j, J j) → ℝ))
    (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal ×
      VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal) : Prop :=
      (∀ α, Finsupp.weight wt α ≠ k → coefficients pair.1 α = 0) ∧
      (∀ α, Finsupp.weight wt α ≠ k → coefficients pair.2 α = 0) ∧
      (∀ i, (coordinate (basis.coord i).toAddMonoidHom pair.1).totalDegree ≤ k) ∧
      (∀ i, (coordinate (basis.coord i).toAddMonoidHom pair.2).totalDegree ≤ k) ∧
      0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget) ∧
      K' ⊆ K₀ ∧
      (∀ t ∈ K', ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ K') ∧
      (∀ t ∈ K₀, (∀ j, (fun a => t (Sum.inr ⟨j, a⟩)) ∈ Utag j) → t ∈ K') ∧
      (∀ α i, |basis.coord i (coefficients pair.1 α)| ≤ Real.exp budget) ∧
      (∀ α, (fun i => basis.coord i (coefficients pair.2 α)) ∈ realDenominatorGrid q) ∧
      (∀ t ∈ K', ∀ j ≤ k,
        F.realSymbolGradeEvaluation b ω hF wt j t
          ((left * F.restrictedMajorCorrection b ω hF wt fast lift k
              (realChartSubstitute chart pair.1))⁻¹ * Z *
            (F.restrictedMajorCorrection b ω hF wt fast lift k pair.2 * right)⁻¹).coord ∈
          fast.baseChange ℝ) ∧
      (∃ (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J k) k))
        (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ quotientReal),
        pair.1 = lowTaggedVectorExtend J k slow ∧ pair.2 = lowTaggedVectorExtend J k rat ∧
        K' = fullTaggedGradedBaseIntersection J k K₀
          (fun i => majorPhaseDetectedRealBase J k (detectedfast i))) ∧
      RationalTaggedConstraintCertificate J K₀ K' budget (Fintype.card η * m) ∧
      ∀ t ∈ K', eval₂ t
        (F.realSymbolGradeQuotientPolynomial b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord) =
        eval₂ t (realChartSubstitute chart pair.1) + eval₂ t pair.2

theorem CertifiedFullChartDetectedDecomposition.exists_admissible_stage
    (h : CertifiedFullChartDetectedDecomposition F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget) :
    ∃ (q : ℕ) (K' : Set (X ⊕ (Σ j, J j) → ℝ))
      (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal ×
        VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal),
      FullChartAdmissibleStageCorrection F b ω hF J k fast basis lift
        Z left right K₀ Utag poly N budget q K' pair := by
  obtain ⟨pS, pR, q, K', hpair⟩ := CertifiedFullChartDetectedDecomposition.exists_homogeneous
    (F := F) (b := b) (ω := ω) (hF := hF) (fast := fast) (lift := lift)
    (J := J) (k := k) (basis := basis) (Z := Z) (left := left) (right := right)
    (K₀ := K₀) (Utag := Utag) (poly := poly) (N := N) (budget := budget) h
  refine ⟨q, K', (pS, pR), ?_⟩
  unfold FullChartAdmissibleStageCorrection
  with_reducible exact hpair

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] realSymbolGradeEvaluation restrictedMajorCorrection
  realSymbolGradeQuotientPolynomial outer

variable {m : ℕ} {X : Type} {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}

variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
variable (J : Fin m → Type) [∀ j, Fintype (J j)]
variable (fast : Submodule ℚ F.AssociatedGraded)
variable (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
variable (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
variable (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
variable (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (N : X → ℕ) (Bphase : ℝ)

local notation "wt" => fullTaggedVariableWeight (X := X) J
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)
local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase

variable {F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase}

theorem exists_append_admissible {n : ℕ} (H : State n)
    (budget : ℝ) (hbudget : budget ≤ Bphase) (q : ℕ)
    (K' : Set (X ⊕ (Σ j, J j) → ℝ))
    (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
      VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair) :
    ∃ Hnext : State (n + 1),
      Hnext.slow = Function.update H.slow n pair.1 ∧
      Hnext.rat = Function.update H.rat n pair.2 ∧
      Hnext.q = Function.update H.q n q ∧ Hnext.K = K' := by
  let pS := pair.1
  let pR := pair.2
  have hq := hpair.2.2.2.2.1
  have hqB := hpair.2.2.2.2.2.1
  have hsub := hpair.2.2.2.2.2.2.1
  have hdilate := hpair.2.2.2.2.2.2.2.1
  have hretain := hpair.2.2.2.2.2.2.2.2.1
  have hcap := hpair.2.2.2.2.2.2.2.2.2.1
  have hgrid := hpair.2.2.2.2.2.2.2.2.2.2.1
  have hnext := hpair.2.2.2.2.2.2.2.2.2.2.2.1
  have hcert := hpair.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let slow' := Function.update H.slow n pS
  let rat' := Function.update H.rat n pR
  let q' := Function.update H.q n q
  have hslow (j : ℕ) (hj : j < n) : slow' j = H.slow j :=
    Function.update_of_ne (Nat.ne_of_lt hj) _ _
  have hrat (j : ℕ) (hj : j < n) : rat' j = H.rat j :=
    Function.update_of_ne (Nat.ne_of_lt hj) _ _
  have hqold (j : ℕ) (hj : j < n) : q' j = H.q j :=
    Function.update_of_ne (Nat.ne_of_lt hj) _ _
  have hprefix : F.restrictedMajorOuterFactors b ω hF wt fast lift
      (fun j => realChartSubstitute chart (slow' j)) rat' n = H.outer := by
    unfold outer
    apply F.restrictedMajorOuterFactors_congr
    · intro j hj
      rw [hslow j hj]
    · exact hrat
  have houter : F.restrictedMajorOuterFactors b ω hF wt fast lift
      (fun j => realChartSubstitute chart (slow' j)) rat' (n + 1) =
      (H.outer.1 * F.restrictedMajorCorrection b ω hF wt fast lift (n + 1)
        (realChartSubstitute chart pS),
       F.restrictedMajorCorrection b ω hF wt fast lift (n + 1) pR * H.outer.2) := by
    rw [restrictedMajorOuterFactors, hprefix]
    simp only [slow', rat', Function.update_self]
  have hcapB : ∀ α i, |basis.coord i (coefficients pS α)| ≤ Real.exp Bphase :=
    fun α i => (hcap α i).trans (Real.exp_le_exp.mpr hbudget)
  have hqBB : (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * Bphase) :=
    hqB.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _)))
  let Hnext : State (n + 1) := {
    slow := slow'
    rat := rat'
    q := q'
    K := K'
    certificate := by
      simpa only [Nat.succ_mul] using H.certificate.trans (hcert.monoB hbudget)
    subset := fun t ht => H.subset (hsub ht)
    dilation := hdilate
    retained := fun t ht hU => hretain t (H.retained t ht hU) hU
    slow_bound := by
      intro j hj α i
      by_cases hjn : j = n
      · subst j
        simpa only [slow', Function.update_self] using hcapB α i
      · rw [hslow j (by omega)]
        exact H.slow_bound j (by omega) α i
    q_pos := by
      intro j hj
      by_cases hjn : j = n
      · subst j
        simpa only [q', Function.update_self] using hq
      · rw [hqold j (by omega)]
        exact H.q_pos j (by omega)
    q_bound := by
      intro j hj
      by_cases hjn : j = n
      · subst j
        simpa only [q', Function.update_self] using hqBB
      · rw [hqold j (by omega)]
        exact H.q_bound j (by omega)
    rat_grid := by
      intro j hj α
      by_cases hjn : j = n
      · subst j
        simpa only [rat', q', Function.update_self] using hgrid α
      · rw [hrat j (by omega), hqold j (by omega)]
        exact H.rat_grid j (by omega) α
    invariant := by
      dsimp only
      rw [houter]
      with_reducible exact hnext }
  exact ⟨Hnext, rfl, rfl, rfl, rfl⟩

noncomputable def append_admissible {n : ℕ} (H : State n) (budget : ℝ) (hbudget : budget ≤ Bphase) (q : ℕ)
  (K' : Set (X ⊕ (Σ j, J j) → ℝ))
  (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
    VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
    Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair) : State (n + 1) :=
  Classical.choose (exists_append_admissible H budget hbudget q K' pair hpair)

@[simp] theorem append_admissible_slow
    {n : ℕ} (H : State n) (budget : ℝ) (hbudget : budget ≤ Bphase) (q : ℕ)
  (K' : Set (X ⊕ (Σ j, J j) → ℝ))
  (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
    VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
    Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair) :
    (H.append_admissible budget hbudget q K' pair hpair).slow =
      Function.update H.slow n pair.1 :=
  (Classical.choose_spec (exists_append_admissible H budget hbudget q K' pair hpair)).1

@[simp] theorem append_admissible_rat
    {n : ℕ} (H : State n) (budget : ℝ) (hbudget : budget ≤ Bphase) (q : ℕ)
  (K' : Set (X ⊕ (Σ j, J j) → ℝ))
  (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
    VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
    Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair) :
    (H.append_admissible budget hbudget q K' pair hpair).rat =
      Function.update H.rat n pair.2 :=
  (Classical.choose_spec (exists_append_admissible H budget hbudget q K' pair hpair)).2.1

@[simp] theorem append_admissible_q
    {n : ℕ} (H : State n) (budget : ℝ) (hbudget : budget ≤ Bphase) (q : ℕ)
  (K' : Set (X ⊕ (Σ j, J j) → ℝ))
  (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
    VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
    Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair) :
    (H.append_admissible budget hbudget q K' pair hpair).q =
      Function.update H.q n q :=
  (Classical.choose_spec (exists_append_admissible H budget hbudget q K' pair hpair)).2.2.1

theorem append_admissible_K
    {n : ℕ} (H : State n) (budget : ℝ) (hbudget : budget ≤ Bphase) (q : ℕ)
  (K' : Set (X ⊕ (Σ j, J j) → ℝ))
  (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
    VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
    Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair) :
    (H.append_admissible budget hbudget q K' pair hpair).K = K' :=
  (Classical.choose_spec (exists_append_admissible H budget hbudget q K' pair hpair)).2.2.2

theorem append_admissible_prefix
    {n : ℕ} (H : State n) (budget : ℝ) (hbudget : budget ≤ Bphase) (q : ℕ)
  (K' : Set (X ⊕ (Σ j, J j) → ℝ))
  (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
    VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
    Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair) (j : ℕ) (hj : j < n) :
    (H.append_admissible budget hbudget q K' pair hpair).slow j = H.slow j ∧
    (H.append_admissible budget hbudget q K' pair hpair).rat j = H.rat j ∧
    (H.append_admissible budget hbudget q K' pair hpair).q j = H.q j := by
  simp only [CertifiedFullChartFiniteHistory.append_admissible_slow,
    CertifiedFullChartFiniteHistory.append_admissible_rat, CertifiedFullChartFiniteHistory.append_admissible_q,
    Function.update_of_ne (Nat.ne_of_lt hj), and_self]

@[simp] theorem append_admissible_entry
    {n : ℕ} (H : State n) (budget : ℝ) (hbudget : budget ≤ Bphase) (q : ℕ)
  (K' : Set (X ⊕ (Σ j, J j) → ℝ))
  (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
    VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
    Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair) :
    (H.append_admissible budget hbudget q K' pair hpair).slow n = pair.1 ∧
    (H.append_admissible budget hbudget q K' pair hpair).rat n = pair.2 ∧
    (H.append_admissible budget hbudget q K' pair hpair).q n = q := by
  simp only [CertifiedFullChartFiniteHistory.append_admissible_slow,
    CertifiedFullChartFiniteHistory.append_admissible_rat, CertifiedFullChartFiniteHistory.append_admissible_q,
    Function.update_self, and_self]

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

variable {m : ℕ} {X : Type} {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
  (fast : Submodule ℚ F.AssociatedGraded)
  (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
  (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
  (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ) (budget : ℝ)

theorem exists_fullChart_admissible_stage_branches
    {past p : ℝ} {blocks : ℕ}
    (hprevious : RationalTaggedConstraintCertificate J Set.univ K₀ past blocks)
    (hp : 0 ≤ p) (hpast : past ≤ p) (hbudget : budget ≤ p)
    (hm : (m : ℝ) ≤ p) (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hblocks : ((blocks + Fintype.card η * m : ℕ) : ℝ) ≤ p) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget + (p + 8) ^ 8) ∧
      ∃ branches : Fin n → ℕ × Set ((X ⊕ (Σ j, J j)) → ℝ),
        (∀ i, 0 < (branches i).1 ∧
          (branches i).1 ≤ ⌊Real.exp ((Fintype.card η : ℝ) * budget)⌋₊ ∧
          RationalTaggedConstraintCertificate J Set.univ (branches i).2 p
            (blocks + Fintype.card η * m)) ∧
        ∀ q K' pair, FullChartAdmissibleStageCorrection F b ω hF J k fast basis lift
          Z left right K₀ Utag poly N budget q K' pair →
          ∃ i, branches i = (q, K') := by
  obtain ⟨n, hn, branches, hvalid, hcover⟩ :=
    exists_finite_rational_stage_branches Set.univ p ((Fintype.card η : ℝ) * budget)
      hp (blocks + Fintype.card η * m) hm hJ hblocks
  refine ⟨n, hn, branches, hvalid, ?_⟩
  intro q K' pair hpair
  rcases hpair with ⟨_, _, _, _, hq, hqB, _, _, _, _, _, _, _, hcertificate, _⟩
  exact hcover q K' hq hqB
    ((hprevious.monoB hpast).trans (hcertificate.monoB hbudget))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

theorem FullChartAdmissibleStageCorrection.mono_budget
    {m : ℕ} {X : Type} {ι L η : Type*}
    [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
    {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
    {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
    {J : Fin m → Type} [∀ j, Fintype (J j)] {k : ℕ}
    {fast : Submodule ℚ F.AssociatedGraded}
    {basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))}
    {lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded}
    {Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    {K₀ : Set (X ⊕ (Σ j, J j) → ℝ)}
    {Utag : ∀ j, Submodule ℝ (J j → ℝ)}
    {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)} {N : X → ℕ}
    {budget budget' : ℝ} {q : ℕ} {K' : Set (X ⊕ (Σ j, J j) → ℝ)}
    {pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
      VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))}
    (h : FullChartAdmissibleStageCorrection F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget q K' pair)
    (hle : budget ≤ budget') :
    FullChartAdmissibleStageCorrection F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget' q K' pair := by
  obtain ⟨hShom, hRhom, hSdeg, hRdeg, hq, hqbound, hsub, hdilation, hretain,
    hslow, hgrid, hnext, horigin, hcertificate, hidentity⟩ := h
  refine ⟨hShom, hRhom, hSdeg, hRdeg, hq, ?_, hsub, hdilation, hretain,
    ?_, hgrid, hnext, horigin, hcertificate.monoB hle, hidentity⟩
  · exact hqbound.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (Fintype.card η))))
  · exact fun α i => (hslow α i).trans (Real.exp_le_exp.mpr hle)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeQuotientPolynomial realSymbolGradeEvaluation restrictedMajorCorrection

variable {m : ℕ} {X : Type}
variable {ι L η : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
variable (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
variable (fast : Submodule ℚ F.AssociatedGraded)
variable (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
variable (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
variable (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
variable (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (N : X → ℕ) (budget : ℝ)

local notation "wt" => fullTaggedVariableWeight (X := X) J
local notation "quotientReal" => ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)

noncomputable def fullChartStageCountConstant (k a : ℕ) : ℕ :=
  Classical.choose (exists_finite_primitive_correction_budget k a)

theorem fullChartStageCountConstant_ge_two (k a : ℕ) :
    2 ≤ fullChartStageCountConstant k a :=
  (Classical.choose_spec (exists_finite_primitive_correction_budget k a)).1

private theorem certified_basis_envelope {p : ℝ} (hp : 0 ≤ p) {a : ℕ} (ha : 254 ≤ a) :
    Real.exp (((p + 2) ^ 2 + 2) ^ 63) ≤ Real.exp ((p + a) ^ a) ∧
      Real.exp ((p + 2) ^ 254) ≤ Real.exp ((p + a) ^ a) := by
  have hbase : 1 ≤ p + 2 := by linarith
  have hshift : p + 2 ≤ p + a := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
    linarith
  have hpow (n : ℕ) (hn : n ≤ a) : (p + 2) ^ n ≤ (p + a) ^ a :=
    (pow_le_pow_right₀ hbase hn).trans (pow_le_pow_left₀ (by positivity) hshift a)
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr (hpow 254 ha)⟩
  exact (show ((p + 2) ^ 2 + 2) ^ 63 ≤ (p + 2) ^ 252 by
    simpa using shifted_power_budget_le hp 2 63).trans (hpow 252 (by omega))

private theorem vector_correction_cover_on_set
    {A B V α : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V] [IsScalarTower ℚ ℝ V]
    (Kbase : Submodule ℝ (B → ℝ)) (K : Set (A ⊕ B → ℝ))
    (hset : K = {t | (fun z => t (Sum.inr z)) ∈ Kbase})
    (f₁ f₂ f₃ : α → VectorPolynomial (A ⊕ B) ℚ V)
    (admissible : α → Prop) {count : ℕ} (candidate : Fin count → α)
    (hcover : ∀ a, admissible a → ∃ j, ∀ (u : A → ℝ) (v : B → ℝ), v ∈ Kbase →
      eval₂ (Sum.elim u v) (f₁ (candidate j)) = eval₂ (Sum.elim u v) (f₁ a) ∧
      eval₂ (Sum.elim u v) (f₂ (candidate j)) = eval₂ (Sum.elim u v) (f₂ a) ∧
      eval₂ (Sum.elim u v) (f₃ (candidate j)) = eval₂ (Sum.elim u v) (f₃ a)) :
    ∀ a, admissible a → ∃ j, ∀ t ∈ K,
      eval₂ t (f₁ (candidate j)) = eval₂ t (f₁ a) ∧
      eval₂ t (f₂ (candidate j)) = eval₂ t (f₂ a) ∧
      eval₂ t (f₃ (candidate j)) = eval₂ t (f₃ a) := by
  intro a ha
  obtain ⟨j, hj⟩ := hcover a ha
  refine ⟨j, ?_⟩
  intro t ht
  have ht' : (fun z => t (Sum.inr z)) ∈ Kbase := by
    rw [hset] at ht
    exact ht
  have h := hj (fun i => t (Sum.inl i)) (fun z => t (Sum.inr z)) ht'
  have heq : Sum.elim (fun i => t (Sum.inl i)) (fun z => t (Sum.inr z)) = t := by
    funext i
    cases i <;> rfl
  simpa only [heq] using h

theorem exists_full_chart_finite_stage_representatives [Fintype X]
    (q : ℕ) (K' : Set (X ⊕ (Σ j, J j) → ℝ))
    (p : ℝ) (blocks a : ℕ) (ha : 254 ≤ a)
    (hcert : RationalTaggedConstraintCertificate J Set.univ K' p blocks)
    (hp : 0 ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p) (hblocks : (blocks : ℝ) ≤ p)
    (hretained : ∀ point, (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ Utag j) → point ∈ K')
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) (hq : 0 < q)
    (hqcap : (q : ℝ) ≤ Real.exp ((p + a) ^ a))
    (hbudget : budget ≤ (p + a) ^ a) :
    ∃ count : ℕ, (count : ℝ) ≤
        Real.exp ((p + fullChartStageCountConstant k a) ^ fullChartStageCountConstant k a) ∧
      ∃ candidate : Fin count →
        (VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal ×
          VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal),
        (∀ j, FullChartAdmissibleStageCorrection F b ω hF J k fast basis lift
          Z left right K₀ Utag poly N budget q K' (candidate j)) ∧
        ∀ pair, FullChartAdmissibleStageCorrection F b ω hF J k fast basis lift
          Z left right K₀ Utag poly N budget q K' pair →
          ∃ j, ∀ t ∈ K',
            eval₂ t (candidate j).1 = eval₂ t pair.1 ∧
            eval₂ t (candidate j).2 = eval₂ t pair.2 ∧
            eval₂ t (realChartSubstitute chart (candidate j).1) =
              eval₂ t (realChartSubstitute chart pair.1) := by
  obtain ⟨n, Kbase, e, matrix, d, _, hdim, _, _, _, _, he, _, hd, hdCap, hegrid, hset, hret⟩ :=
    hcert.exists_certified_chart_basis_budget hp hJ hblocks
  let L := Real.exp (((p + 2) ^ 2 + 2) ^ 63)
  let M := Real.exp budget
  let admissible := FullChartAdmissibleStageCorrection F b ω hF J k fast basis lift
    Z left right K₀ Utag poly N budget q K'
  have hA := fullTaggedMajorTopCoordinates_coefficients_mem J poly Utag hpoly Kbase
    (hret Utag hretained)
  have hdegree : ∀ pair, admissible pair → ∀ i,
      (coordinate (basis.coord i).toAddMonoidHom pair.1).totalDegree ≤ k ∧
      (coordinate (basis.coord i).toAddMonoidHom pair.2).totalDegree ≤ k := by
    intro pair h i
    unfold admissible FullChartAdmissibleStageCorrection at h
    exact ⟨h.2.2.1 i, h.2.2.2.1 i⟩
  have hcap : ∀ pair, admissible pair → ∀ i ex,
      |basis.coord i (coefficients pair.1 ex)| ≤ M := by
    intro pair h i ex
    unfold admissible FullChartAdmissibleStageCorrection at h
    exact h.2.2.2.2.2.2.2.2.2.1 ex i
  have hgrid : ∀ pair, admissible pair → ∀ ex,
      (fun i => basis.coord i (coefficients pair.2 ex)) ∈ realDenominatorGrid q := by
    intro pair h ex
    unfold admissible FullChartAdmissibleStageCorrection at h
    exact h.2.2.2.2.2.2.2.2.2.2.1 ex
  have hidentity : ∀ pair, admissible pair → ∀ (u : X → ℝ) (v : (Σ j, J j) → ℝ),
      v ∈ Kbase → eval₂ (Sum.elim u v)
        (F.realSymbolGradeQuotientPolynomial b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord) =
      eval₂ (Sum.elim u v) (realChartSubstitute chart pair.1) + eval₂ (Sum.elim u v) pair.2 := by
    intro pair h u v hv
    unfold admissible FullChartAdmissibleStageCorrection at h
    have ht : Sum.elim u v ∈ K' := by
      rw [hset]
      exact hv
    with_reducible exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Sum.elim u v) ht
  obtain ⟨count, hcount, candidate, hvalid, hcover⟩ := exists_finite_vector_correction_representatives
    Kbase e basis (fun i => (N i : ℝ)) (fun i => by exact_mod_cast hN i)
    (fullTaggedMajorTopCoordinates J poly) hA
    (F.realSymbolGradeQuotientPolynomial b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord)
    k q d hq hd L M (Real.exp_nonneg budget) he hegrid
    Prod.fst Prod.snd admissible hdegree hcap hgrid hidentity
  refine ⟨count, ?_, candidate, hvalid, ?_⟩
  · have hI : (Fintype.card (Σ j, Fin (n j)) : ℝ) ≤ p :=
      (Nat.cast_le.mpr hdim).trans hJ
    have henvelope := certified_basis_envelope hp ha
    have hcountbudget :=
      (Classical.choose_spec (exists_finite_primitive_correction_budget k a)).2
        (Fintype.card X) (Fintype.card (Σ j, J j)) (Fintype.card (Σ j, Fin (n j)))
        (Fintype.card η) q d p L M hp hX hJ hI hη hqcap
        (hdCap.trans henvelope.2) henvelope.1 (Real.exp_nonneg budget)
        (Real.exp_le_exp.mpr hbudget)
    apply (Nat.cast_le.mpr hcount).trans
    simpa only [Fintype.card_sum, fullChartStageCountConstant] using hcountbudget
  · with_reducible
      exact vector_correction_cover_on_set (V := quotientReal) Kbase K' hset Prod.fst Prod.snd
        (fun pair => realChartSubstitute chart pair.1) admissible candidate hcover

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] realSymbolGradeEvaluation restrictedMajorCorrection
  realSymbolGradeQuotientPolynomial outer realChartSubstitute

variable {m : ℕ} {X : Type} {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}

variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
variable (J : Fin m → Type) [∀ j, Fintype (J j)]
variable (fast : Submodule ℚ F.AssociatedGraded)
variable (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
variable (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
variable (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
variable (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (N : X → ℕ) (Bphase : ℝ)

local notation "wt" => fullTaggedVariableWeight (X := X) J
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)
local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase

variable {F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase}

structure StageBounds (cap cumulative : ℕ → ℝ) {n : ℕ} (H : State n) : Prop where
  certificate : RationalTaggedConstraintCertificate J Kinitial H.K (cumulative n)
    (n * (Fintype.card η * m))
  slow_bound : ∀ j < n, ∀ α i,
    |basis.coord i (coefficients (H.slow j) α)| ≤ Real.exp (cap j)
  q_bound : ∀ j < n, (H.q j : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * cap j)

theorem StageBounds.initial (cap cumulative : ℕ → ℝ)
    (hK : ∀ t ∈ Kinitial, ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ Kinitial) :
    StageBounds cap cumulative
      (initial F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase hK) where
  certificate := by
    unfold CertifiedFullChartFiniteHistory.initial
    simpa only [Nat.zero_mul] using
      RationalTaggedConstraintCertificate.empty (J := J) Kinitial (cumulative 0)
  slow_bound := fun j hj => (Nat.not_lt_zero j hj).elim
  q_bound := fun j hj => (Nat.not_lt_zero j hj).elim

theorem StageBounds.of_admissible_child {n : ℕ}
    {cap cumulative : ℕ → ℝ} {H : State n} (hH : StageBounds cap cumulative H)
    (Hnext : State (n + 1))
    (hprefix : ∀ j < n, Hnext.slow j = H.slow j ∧ Hnext.rat j = H.rat j ∧ Hnext.q j = H.q j)
    (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N (cap n) (Hnext.q n) Hnext.K
        (Hnext.slow n, Hnext.rat n))
    (hmono : cumulative n ≤ cumulative (n + 1)) (hcap : cap n ≤ cumulative (n + 1)) :
    StageBounds cap cumulative Hnext := by
  have hcoeff := hpair.2.2.2.2.2.2.2.2.2.1
  have hq := hpair.2.2.2.2.2.1
  have hcert := hpair.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.succ_mul] using
      (hH.certificate.monoB hmono).trans (hcert.monoB hcap)
  · intro j hj α i
    by_cases h : j = n
    · subst j
      exact hcoeff α i
    · rw [(hprefix j (by omega)).1]
      exact hH.slow_bound j (by omega) α i
  · intro j hj
    by_cases h : j = n
    · subst j
      exact hq
    · rw [(hprefix j (by omega)).2.2]
      exact hH.q_bound j (by omega)

noncomputable def StageBounds.to_budget {n : ℕ}
    {cap cumulative : ℕ → ℝ} {H : State n} (hH : StageBounds cap cumulative H)
    (hcap : ∀ j < n, cap j ≤ cumulative n) :
    CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z Kinitial Utag poly N
      (cumulative n) n where
  slow := H.slow
  rat := H.rat
  q := H.q
  K := H.K
  certificate := hH.certificate
  subset := H.subset
  dilation := H.dilation
  retained := H.retained
  slow_bound := fun j hj α i => (hH.slow_bound j hj α i).trans (Real.exp_le_exp.mpr (hcap j hj))
  q_pos := H.q_pos
  q_bound := fun j hj => (hH.q_bound j hj).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcap j hj) (Nat.cast_nonneg _)))
  rat_grid := H.rat_grid
  invariant := H.invariant

theorem StageBounds.to_budget_K {n : ℕ}
    {cap cumulative : ℕ → ℝ} {H : State n} (hH : StageBounds cap cumulative H)
    (hcap : ∀ j < n, cap j ≤ cumulative n) : (hH.to_budget hcap).K = H.K := rfl

theorem StageBounds.to_budget_outer {n : ℕ}
    {cap cumulative : ℕ → ℝ} {H : State n} (hH : StageBounds cap cumulative H)
    (hcap : ∀ j < n, cap j ≤ cumulative n) :
    outer F b ω hF J fast basis lift Z Kinitial Utag poly N (cumulative n)
      (hH.to_budget hcap) = H.outer := by
  unfold outer
  apply F.restrictedMajorOuterFactors_congr
  · intro j hj
    unfold StageBounds.to_budget
    rfl
  · intro j hj
    unfold StageBounds.to_budget
    rfl

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

attribute [local irreducible] realSymbolGradeEvaluation restrictedMajorCorrection
  realSymbolGradeQuotientPolynomial CertifiedFullChartFiniteHistory.outer
  FullChartControlledFactors

theorem exists_certified_full_chart_history_control (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {X ι η L : Type} [Fintype X] [Fintype ι] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L] {m : ℕ}
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
      (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
      (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
      (Utag : ∀ j, Submodule ℝ (J j → ℝ))
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
      (Bphase B p : ℝ) (H qS : ℕ) (n : ℕ),
      1 ≤ H → 0 ≤ p → 0 ≤ Bphase → 0 < qS → n ≤ s →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr
        ⁅F.associatedGradedBasis b ω hF i, F.associatedGradedBasis b ω hF j⁆ z) H) →
      (qS : ℝ) * Real.exp ((s : ℝ) * (Fintype.card η : ℝ) * Bphase) ≤ Real.exp p →
      (Fintype.card η : ℝ) * B * Real.exp Bphase ≤ Real.exp ((p + 2) ^ a) →
      (∀ i j, |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (lift.baseChange ℝ (basis j)) i| ≤ B) →
      (∀ j, (fun i => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (lift.baseChange ℝ (basis j)) i) ∈ realDenominatorGrid qS) →
      ∀ history : CertifiedFullChartFiniteHistory F b ω hF J fast basis lift
        Z Kinitial Utag poly N Bphase n,
      FullChartControlledFactors F b ω hF J poly N history.outer.1 history.outer.2
        ((p + C) ^ C) := by
  obtain ⟨C, hC, hprefix⟩ := exists_restricted_chart_prefix_control s a
  refine ⟨C, hC, ?_⟩
  intro X ι η L _ _ _ _ _ m F b ω hF J _ fast basis lift Z Kinitial Utag poly N
    Bphase B p H qS n hH hp hBphase hqS hn hι hσ hHp hstructure hden hcost hentry hgrid history
  obtain ⟨q, hq, hqbound, _, Echart, hE, hEbound, hRgrid⟩ :=
    hprefix F b ω hF (fullTaggedVariableWeight J) (fullTaggedVariableWeight_pos J)
      H p hH hp hι hσ hHp hstructure fast lift basis B Bphase qS hBphase hqS
      hden hcost hentry hgrid
      (normalizedRealPolynomialChart (fun i => (N i : ℝ)) (fullTaggedMajorTopCoordinates J poly))
      (fullTaggedMajorChart_homogeneous J poly (fun i => (N i : ℝ)))
      history.slow history.rat history.q n hn history.q_pos history.q_bound
      history.slow_bound history.rat_grid
  unfold FullChartControlledFactors CertifiedFullChartFiniteHistory.outer
  with_reducible exact ⟨q, hq, hqbound, Echart, hE, hEbound, hRgrid⟩

namespace CertifiedFullChartFiniteHistory
variable {X ι η L : Type} [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s m : ℕ}
  {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}

  {J : Fin m → Type} [∀ j, Fintype (J j)]
  {fast : Submodule ℚ F.AssociatedGraded}
  {basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))}
  {lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded}
  {Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
  {Kinitial : Set (X ⊕ (Σ j, J j) → ℝ)}
  {Utag : ∀ j, Submodule ℝ (J j → ℝ)}
  {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)} {N : X → ℕ} {Bphase : ℝ}

theorem terminal_mem_fast
    (history : CertifiedFullChartFiniteHistory F b ω hF J fast basis lift
      Z Kinitial Utag poly N Bphase s)
    (hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast) :
    ∀ t ∈ history.K,
      eval₂ t (F.realGradedSymbolPolynomial b ω hF (fullTaggedVariableWeight J)
        (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈ fast.baseChange ℝ := by
  intro t ht
  apply (F.restricted_symbol_grade_terminal b ω hF (fullTaggedVariableWeight J)
    fast hfast _ t).mpr
  with_reducible exact history.invariant_outer t ht

end CertifiedFullChartFiniteHistory
end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

namespace CertifiedFullChartFiniteHistory

variable {m s : ℕ} {X ι η L : Type} [Fintype η] [LieRing L] [LieAlgebra ℚ L]
  {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
  {J : Fin m → Type} [∀ j, Fintype (J j)]
  {W : LieSubalgebra ℚ F.AssociatedGraded}
  {basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ W.toSubmodule))}
  {lift : (F.AssociatedGraded ⧸ W.toSubmodule) →ₗ[ℚ] F.AssociatedGraded}
  {Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
  {Kinitial : Set (X ⊕ (Σ j, J j) → ℝ)}
  {Utag : ∀ j, Submodule ℝ (J j → ℝ)}
  {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)} {N : X → ℕ} {Bphase : ℝ}

local notation "wt" => fullTaggedVariableWeight (X := X) J

theorem globalRestriction_terminal_mem_pointwise
    (history : CertifiedFullChartFiniteHistory F b ω hF J W.toSubmodule basis lift
      Z Kinitial Utag poly N Bphase s)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (β : (X ⊕ (Σ j, J j)) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE wt (wt i))
    (g : (F.realification.adaptedPolynomialFiltration wt).Group)
    (hZ : F.realPolynomialSymbolHom b ω hF wt g = Z)
    (htop : ∀ t : X ⊕ (Σ j, J j) → ℝ,
      (fun i => MvPolynomial.eval t (weightedHomogeneousComponent wt (wt i) (β i))) ∈ history.K) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF wt wt
      (fun i => weightedHomogeneousComponent wt (wt i) (β i))
      (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    ((pull history.outer.1)⁻¹ *
      F.realPolynomialSymbolHom b ω hF wt (F.weightedAdaptedRealChartHom wt wt β hβ g) *
      (pull history.outer.2)⁻¹).coord ∈
        realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF wt W) := by
  intro pull
  rw [F.realPolynomialSymbolHom_weightedAdaptedRealChart b ω hF wt wt β hβ g, hZ]
  change ((pull history.outer.1)⁻¹ * pull Z * (pull history.outer.2)⁻¹).coord ∈ _
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
  exact F.realSymbolHomogeneousPullback_mem_of_range b ω hF wt wt _ _ W history.K _
    (history.terminal_mem_fast hW) htop

theorem nonempty_globalMarkedNativeFactors [Fintype ι]
    (history : CertifiedFullChartFiniteHistory F b ω hF J W.toSubmodule basis lift
      Z Kinitial Utag poly N Bphase s)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (β : (X ⊕ (Σ j, J j)) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE wt (wt i))
    (g : (F.realification.adaptedPolynomialFiltration wt).Group)
    (hZ : F.realPolynomialSymbolHom b ω hF wt g = Z)
    (htop : ∀ t : X ⊕ (Σ j, J j) → ℝ,
      (fun i => MvPolynomial.eval t (weightedHomogeneousComponent wt (wt i) (β i))) ∈ history.K) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF wt wt
      (fun i => weightedHomogeneousComponent wt (wt i) (β i))
      (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    Nonempty (GlobalMarkedNativeFactors F b ω hF wt W
      (F.weightedAdaptedRealChartHom wt wt β hβ g)
      (pull history.outer.1) (pull history.outer.2)) := by
  intro pull
  exact F.nonempty_globalMarkedNativeFactors b ω hF wt W _ _ _
    (fullTaggedVariableWeight_pos J)
    (history.globalRestriction_terminal_mem_pointwise hW β hβ g hZ htop)

end CertifiedFullChartFiniteHistory
end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

attribute [local irreducible] realPolynomialSymbolLift realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom weightedAdaptedRealChartHom realChartSubstitute
  symbolPointwiseSubalgebra realificationLieSubalgebra
  PolynomialRationalGrid PolynomialSlowBound

theorem exists_controlled_terminal_globalMarkedNativeFactors (s a : ℕ) :
    ∃ Ce Cr : ℕ, 2 ≤ Ce ∧ 2 ≤ Cr ∧
    ∀ {m : ℕ} {X ι η L : Type} [Fintype X] [Fintype ι] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (W : LieSubalgebra ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ W.toSubmodule)))
      (lift : (F.AssociatedGraded ⧸ W.toSubmodule) →ₗ[ℚ] F.AssociatedGraded)
      (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
      (Utag : ∀ j, Submodule ℝ (J j → ℝ))
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
      (Bphase budget : ℝ)
      (history : CertifiedFullChartFiniteHistory F b ω hF J W.toSubmodule basis lift
        Z Kinitial Utag poly N Bphase s),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule →
      FullChartControlledFactors F b ω hF J poly N history.outer.1 history.outer.2 budget →
    ∀ (β δ : (X ⊕ (Σ j, J j)) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ)
      (hβ : ∀ i, β i ∈ weightedSupportLE
        (fullTaggedVariableWeight (X := X) J) (fullTaggedVariableWeight (X := X) J i))
      (_hδ : ∀ i, δ i ∈ weightedSupportLE
        (fullTaggedVariableWeight (X := X) J) (fullTaggedVariableWeight (X := X) J i)),
      (∀ i, weightedHomogeneousComponent (fullTaggedVariableWeight (X := X) J)
        (fullTaggedVariableWeight (X := X) J i) (δ i) =
        MvPolynomial.aeval
          (fun j => weightedHomogeneousComponent (fullTaggedVariableWeight (X := X) J)
            (fullTaggedVariableWeight (X := X) J j) (β j))
          (normalizedRealPolynomialChart (fun i => (N i : ℝ))
            (fullTaggedMajorTopCoordinates J poly) i)) →
      (∀ t : X ⊕ (Σ j, J j) → ℝ,
        (fun i => MvPolynomial.eval t
          (weightedHomogeneousComponent (fullTaggedVariableWeight (X := X) J)
            (fullTaggedVariableWeight (X := X) J i) (β i))) ∈ history.K) →
    ∀ (D H : ℕ) (p : ℝ), 0 < D → 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → Real.exp budget * (D : ℝ) ^ s ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      (∀ i, realPolynomialCoefficientGrid D
        (weightedHomogeneousComponent (fullTaggedVariableWeight (X := X) J)
          (fullTaggedVariableWeight (X := X) J i) (β i))) →
      ∃ q n : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
        0 < n ∧ (n : ℝ) ≤ Real.exp ((p + Cr) ^ Cr) ∧ q * D ^ s ∣ n ∧
        ∀ g : (F.realification.adaptedPolynomialFiltration
          (fullTaggedVariableWeight (X := X) J)).Group,
        F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight (X := X) J) g = Z →
        let pull := F.realSymbolHomogeneousPullbackHom b ω hF
          (fullTaggedVariableWeight (X := X) J) (fullTaggedVariableWeight (X := X) J)
          (fun i => weightedHomogeneousComponent (fullTaggedVariableWeight (X := X) J)
            (fullTaggedVariableWeight (X := X) J i) (β i))
          (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        ∃ A : GlobalMarkedNativeFactors F b ω hF (fullTaggedVariableWeight (X := X) J) W
          (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight (X := X) J)
            (fullTaggedVariableWeight (X := X) J) β hβ g)
          (pull history.outer.1) (pull history.outer.2),
          F.PolynomialRationalGrid b (fullTaggedVariableWeight (X := X) J) n A.right ∧
          ∀ {τ : Type*} [Fintype τ] (v : τ → ℕ), (∀ i, 0 < v i) →
            (Fintype.card τ : ℝ) ≤ p →
            ∀ (γ : (X ⊕ (Σ j, J j)) → MvPolynomial τ ℝ)
              (hγ : ∀ i, γ i ∈ weightedSupportLE v (fullTaggedVariableWeight (X := X) J i))
              (T : τ → ℝ), (∀ i, 0 < T i) →
            ∀ B : ℝ, 1 ≤ B →
              (∀ i, realPolynomialMass (scaleMvPolynomialAxes T (MvPolynomial.aeval γ (δ i))) ≤ B) →
              (((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s *
                Real.exp budget * B ^ s ≤ Real.exp ((p + 2) ^ a)) →
              F.PolynomialSlowBound b v T (Real.exp ((p + Ce) ^ Ce))
                (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight (X := X) J)
                  v γ hγ A.left) := by
  obtain ⟨Ce, Cr, hCe, hCr, hnormalize⟩ :=
    exists_chartwise_controlled_globalMarkedNativeFactors s a
  refine ⟨Ce, Cr, hCe, hCr, ?_⟩
  intro m X ι η L _ _ _ _ _ F b ω hF J _ W basis lift Z Kinitial Utag poly N
    Bphase budget history hW hcontrol β δ hβ hδ hδtop htop D H p hD hH hp
    hι hσ hHp hden hbracket hgrid
  let w := fullTaggedVariableWeight (X := X) J
  let βtop := fun i => weightedHomogeneousComponent w (w i) (β i)
  have hβtop : ∀ i, (βtop i).IsWeightedHomogeneous w (w i) :=
    fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _
  let pull := F.realSymbolHomogeneousPullbackHom b ω hF w w βtop hβtop
  obtain ⟨q, hq, hqB, e₀, r₀, he₀, hr₀, hrGrid, hl, heSlow⟩ :=
    FullChartControlledFactors.exists_prescribed_full_lifts F b ω hF J poly N
      history.outer.1 history.outer.2 hcontrol w βtop δ hβtop hδ hδtop D hD hgrid
  have hlp : ((q * D ^ s : ℕ) : ℝ) ≤ Real.exp p := by
    calc
      ((q * D ^ s : ℕ) : ℝ) = (q : ℝ) * (D : ℝ) ^ s := by simp only [Nat.cast_mul, Nat.cast_pow]
      _ ≤ Real.exp budget * (D : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right hqB (pow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ Real.exp p := hden
  obtain ⟨n, hn, hnp, hln, hfactor⟩ := hnormalize F b ω hF w
    (fullTaggedVariableWeight_pos J) H (q * D ^ s) p hH hl hp hι hσ hHp hlp hbracket
  refine ⟨q, n, hq, hqB, hn, hnp, hln, ?_⟩
  intro g hZ
  change ∃ A : GlobalMarkedNativeFactors F b ω hF w W
      (F.weightedAdaptedRealChartHom w w β hβ g)
      (pull history.outer.1) (pull history.outer.2), _
  have hfast := history.globalRestriction_terminal_mem_pointwise hW β hβ g hZ htop
  change ((pull history.outer.1)⁻¹ *
    F.realPolynomialSymbolHom b ω hF w (F.weightedAdaptedRealChartHom w w β hβ g) *
    (pull history.outer.2)⁻¹).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF w W) at hfast
  have hresult := hfactor W
    (F.weightedAdaptedRealChartHom w w β hβ g) e₀ r₀
    (pull history.outer.1) (pull history.outer.2) he₀ hr₀ hfast hrGrid
  apply Exists.elim hresult
  intro A hA
  refine ⟨A, hA.1, ?_⟩
  intro τ _ v hv hτ γ hγ T hT B hB hmass hbudget
  apply hA.2 v hv hτ γ hγ T hT
  exact F.polynomialSlowBound_mono b v T hT hbudget _
    (heSlow v γ hγ T hT B hB hmass)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial

theorem realPolynomialMass_constant_specialization {σ τ : Type*}
    (T : τ → ℝ) (x : σ → ℝ) (P : MvPolynomial σ ℝ) :
    realPolynomialMass (scaleMvPolynomialAxes T
      (MvPolynomial.aeval (fun i => (MvPolynomial.C (x i) : MvPolynomial τ ℝ)) P)) =
      |MvPolynomial.eval x P| := by
  have hC : MvPolynomial.aeval (fun i => (MvPolynomial.C (x i) : MvPolynomial τ ℝ)) P =
      MvPolynomial.C (MvPolynomial.eval x P) := by
    simpa only [Function.comp_def, MvPolynomial.aeval_eq_eval] using
      (MvPolynomial.aeval_C_comp_left (R := ℝ) x P :
        MvPolynomial.aeval (MvPolynomial.C (σ := τ) ∘ x) P =
          MvPolynomial.C (MvPolynomial.aeval x P))
  rw [hC]
  have hscale : scaleMvPolynomialAxes T (MvPolynomial.C (MvPolynomial.eval x P)) =
      MvPolynomial.C (MvPolynomial.eval x P) := by
    apply MvPolynomial.funext
    intro y
    rw [scaleMvPolynomialAxes_eval, MvPolynomial.eval_C, MvPolynomial.eval_C]
  rw [hscale, realPolynomialMass_C]

namespace NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local irreducible] weightedAdaptedRealChartHom realChartSubstitute

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)
    (w : σ → ℕ)

theorem weightedAdaptedRealChartHom_constantChart
    (v : τ → ℕ) (x : σ → ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.weightedAdaptedRealChartHom w v
      (fun i => (MvPolynomial.C (x i) : MvPolynomial τ ℝ))
      (fun i => weightedSupportLE_C v (w i) (x i)) g =
      F.realification.adaptedConstantGroupHom v
        (F.adaptedPolynomialRealValueHom w x g) := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  rw [F.weightedAdaptedRealChartHom_coord, F.realification.adaptedConstantGroupHom_log]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro t
  simp only [map_sub, eval₂_realChartSubstitute, MvPolynomial.eval_C,
    VectorPolynomial.eval₂_monomial, Finsupp.prod_zero_index, one_smul,
    F.adaptedPolynomialRealValueHom_coord, sub_self]

theorem polynomialSlowBound_constantChart_value
    (v : τ → ℕ) (T : τ → ℝ) (bound : ℝ) (x : σ → ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hslow : F.PolynomialSlowBound b v T bound
      (F.weightedAdaptedRealChartHom w v
        (fun i => (MvPolynomial.C (x i) : MvPolynomial τ ℝ))
        (fun i => weightedSupportLE_C v (w i) (x i)) g)) (i : ι) :
    |(b.baseChange ℝ).repr (F.adaptedPolynomialRealValueHom w x g).coord i| ≤ bound := by
  rw [F.weightedAdaptedRealChartHom_constantChart] at hslow
  simpa only [F.realification.adaptedConstantGroupHom_log, coefficients_monomial,
    Finsupp.single_eq_same, monomialScale_zero, div_one] using hslow 0 i

theorem value_bound_of_terminal_chart_control [Fintype σ]
    (δ : σ → MvPolynomial σ ℝ) (p budget : ℝ) (a Ce : ℕ) (hp : 0 ≤ p)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hcharts : ∀ {τ : Type*} [Fintype τ] (v : τ → ℕ), (∀ i, 0 < v i) →
      (Fintype.card τ : ℝ) ≤ p →
      ∀ (γ : σ → MvPolynomial τ ℝ)
        (hγ : ∀ i, γ i ∈ weightedSupportLE v (w i))
        (T : τ → ℝ), (∀ i, 0 < T i) →
      ∀ mass : ℝ, 1 ≤ mass →
        (∀ i, realPolynomialMass (scaleMvPolynomialAxes T
          (MvPolynomial.aeval γ (δ i))) ≤ mass) →
        (((Fintype.card σ : ℝ) + 1) ^ s * Real.exp budget * mass ^ s ≤
          Real.exp ((p + 2) ^ a)) →
        F.PolynomialSlowBound b v T (Real.exp ((p + Ce) ^ Ce))
          (F.weightedAdaptedRealChartHom w v γ hγ g))
    (x : σ → ℝ) (mass : ℝ) (hmass : 1 ≤ mass)
    (hpoint : ∀ i, |MvPolynomial.eval x (δ i)| ≤ mass)
    (hbudget : ((Fintype.card σ : ℝ) + 1) ^ s * Real.exp budget * mass ^ s ≤
      Real.exp ((p + 2) ^ a)) (i : ι) :
    |(b.baseChange ℝ).repr (F.adaptedPolynomialRealValueHom w x g).coord i| ≤
      Real.exp ((p + Ce) ^ Ce) := by
  apply F.polynomialSlowBound_constantChart_value b w (fun _ : PEmpty => 1)
    (fun _ => 1) _ x g
  apply hcharts (fun _ : PEmpty => 1) (fun i => PEmpty.elim i)
    (by simpa only [Fintype.card_pempty, Nat.cast_zero] using hp)
    (fun i => MvPolynomial.C (x i))
    (fun i => weightedSupportLE_C (fun _ : PEmpty => 1) (w i) (x i))
    (fun _ => 1) (fun i => PEmpty.elim i) mass hmass
    (fun i => ?_) hbudget
  simpa only [realPolynomialMass_constant_specialization] using hpoint i

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CommonRefilteredFactorsSymbolTransport
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

theorem realPolynomialSymbolHom_frozenChart_independent
    (w : σ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (keep : τ → Prop) (fixed fixed' : {i // ¬keep i} → ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
      (F.weightedAdaptedRealChartHom w (fun _ : {i // keep i} => 1)
        (fun i => freezePolynomial keep fixed (β i))
        (fun i => freezePolynomial_support keep fixed (hβ i)) g) =
    F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
      (F.weightedAdaptedRealChartHom w (fun _ : {i // keep i} => 1)
        (fun i => freezePolynomial keep fixed' (β i))
        (fun i => freezePolynomial_support keep fixed' (hβ i)) g) := by
  rw [F.realPolynomialSymbolHom_weightedAdaptedRealChart,
    F.realPolynomialSymbolHom_weightedAdaptedRealChart]
  have htop : (fun i => weightedHomogeneousComponent (fun _ : {i // keep i} => 1) (w i)
      (freezePolynomial keep fixed (β i))) =
      (fun i => weightedHomogeneousComponent (fun _ : {i // keep i} => 1) (w i)
        (freezePolynomial keep fixed' (β i))) := by
    funext i
    exact freezePolynomial_top_independent keep fixed fixed'
      ((mem_weightedSupportLE_one_iff _ _).mp (hβ i))
  congr 1
  congr 1

theorem realSymbolFactorization_frozenChart_change_fiber
    (w : σ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (keep : τ → Prop) (fixed fixed' : {i // ¬keep i} → ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (E P R : F.RealPolynomialSymbolGroup (fun _ : {i // keep i} => 1))
    (hfactor : E * P * R = F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
      (F.weightedAdaptedRealChartHom w (fun _ : {i // keep i} => 1)
        (fun i => freezePolynomial keep fixed (β i))
        (fun i => freezePolynomial_support keep fixed (hβ i)) g)) :
    E * P * R = F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
      (F.weightedAdaptedRealChartHom w (fun _ : {i // keep i} => 1)
        (fun i => freezePolynomial keep fixed' (β i))
        (fun i => freezePolynomial_support keep fixed' (hβ i)) g) :=
  hfactor.trans (F.realPolynomialSymbolHom_frozenChart_independent b ω hF w β hβ keep fixed fixed' g)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped Classical

variable {σ R : Type*} [CommRing R]

noncomputable def nestedFrozenCoordinate
    (keepLong keepLater : σ → Prop)
    (fixed : {i : {i // keepLong i} // ¬keepLater i.val} → R)
    (i : {i // keepLong i}) : MvPolynomial {i // keepLater i} R :=
  if hi : keepLater i.val then X ⟨i.val, hi⟩ else C (fixed ⟨i, hi⟩)

theorem nestedFrozenCoordinate_support
    (keepLong keepLater : σ → Prop)
    (fixed : {i : {i // keepLong i} // ¬keepLater i.val} → R)
    (i : {i // keepLong i}) :
    nestedFrozenCoordinate keepLong keepLater fixed i ∈ weightedSupportLE (fun _ : {i : σ // keepLater i} => 1) 1 := by
  by_cases hi : keepLater i.val
  · simp only [nestedFrozenCoordinate, dite_eq_left hi]
    exact weightedSupportLE_X (R := R) (fun _ : {i : σ // keepLater i} => 1) ⟨i.val, hi⟩
  · simp only [nestedFrozenCoordinate, dite_eq_right hi]
    exact weightedSupportLE_C (fun _ : {i : σ // keepLater i} => 1) 1 (fixed ⟨i, hi⟩)

def nestedFrozenVariableEquiv
    (keepLong keepLater : σ → Prop) (hsub : ∀ i, keepLater i → keepLong i) :
    {i // keepLater i} ≃ {i : {i // keepLong i} // keepLater i.val} where
  toFun i := ⟨⟨i.val, hsub i.val i.property⟩, i.property⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem nestedFrozenCoordinate_eq_freeze_reindex
    (keepLong keepLater : σ → Prop) (hsub : ∀ i, keepLater i → keepLong i)
    (fixed : {i : {i // keepLong i} // ¬keepLater i.val} → R) :
    (fun i => aeval
      (fun j => X ((nestedFrozenVariableEquiv keepLong keepLater hsub).symm j))
      (frozenCoordinate (fun i : {i // keepLong i} => keepLater i.val) fixed i)) =
      nestedFrozenCoordinate keepLong keepLater fixed := by
  funext i
  by_cases hi : keepLater i.val <;>
    simp [frozenCoordinate, nestedFrozenCoordinate, nestedFrozenVariableEquiv, hi]

theorem frozenCoordinate_zero_comp_nested
    (keepLong keepLater : σ → Prop) (hsub : ∀ i, keepLater i → keepLong i) :
    (fun i => aeval (nestedFrozenCoordinate keepLong keepLater (0 : {i : {i // keepLong i} // ¬keepLater i.val} → R))
      (frozenCoordinate keepLong (0 : {i // ¬keepLong i} → R) i)) =
      frozenCoordinate keepLater (0 : {i // ¬keepLater i} → R) := by
  funext i
  by_cases hlater : keepLater i
  · have hlong := hsub i hlater
    simp [frozenCoordinate, nestedFrozenCoordinate, hlater, hlong]
  · by_cases hlong : keepLong i <;>
      simp [frozenCoordinate, nestedFrozenCoordinate, hlater, hlong]

theorem nestedFrozenCoordinate_top_independent
    (keepOriginal keepLater : σ → Prop)
    (fixed fixed' : {i : {i // keepOriginal i} // ¬keepLater i.val} → R)
    (i : {i // keepOriginal i}) :
    weightedHomogeneousComponent (fun _ : {i // keepLater i} => 1) 1
      (nestedFrozenCoordinate keepOriginal keepLater fixed i) =
    weightedHomogeneousComponent (fun _ : {i // keepLater i} => 1) 1
      (nestedFrozenCoordinate keepOriginal keepLater fixed' i) := by
  by_cases hi : keepLater i.val
  · simp only [nestedFrozenCoordinate, dite_eq_left hi]
  · simp only [nestedFrozenCoordinate, dite_eq_right hi]
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_C (R := R) _ _),
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_C (R := R) _ _)]
    norm_num

theorem nestedFrozenCoordinate_zero_comp
    (keepOriginal keepLong keepLater : σ → Prop)
    (hsub : ∀ i, keepLater i → keepLong i) :
    (fun i => aeval
      (nestedFrozenCoordinate keepLong keepLater
        (0 : {i : {i // keepLong i} // ¬keepLater i.val} → R))
      (nestedFrozenCoordinate keepOriginal keepLong
        (0 : {i : {i // keepOriginal i} // ¬keepLong i.val} → R) i)) =
    nestedFrozenCoordinate keepOriginal keepLater
      (0 : {i : {i // keepOriginal i} // ¬keepLater i.val} → R) := by
  funext i
  by_cases hlater : keepLater i.val
  · have hlong := hsub i.val hlater
    simp [nestedFrozenCoordinate, hlater, hlong]
  · by_cases hlong : keepLong i.val <;>
      simp [nestedFrozenCoordinate, hlater, hlong]

namespace NilpotentLieFiltration

open Module VectorPolynomial

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

theorem weightedAdaptedRealChartHom_nested_zero
    (keepLong keepLater : σ → Prop) (hsub : ∀ i, keepLater i → keepLong i)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    F.weightedAdaptedRealChartHom (fun _ : σ => 1) (fun _ : {i // keepLater i} => 1)
      (frozenCoordinate keepLater 0) (frozenCoordinate_support keepLater 0) g =
    F.weightedAdaptedRealChartHom (fun _ : {i // keepLong i} => 1)
      (fun _ : {i // keepLater i} => 1) (nestedFrozenCoordinate keepLong keepLater 0)
      (nestedFrozenCoordinate_support keepLong keepLater 0)
      (F.weightedAdaptedRealChartHom (fun _ : σ => 1) (fun _ : {i // keepLong i} => 1)
        (frozenCoordinate keepLong 0) (frozenCoordinate_support keepLong 0) g) := by
  have hcomp := F.weightedAdaptedRealChartHom_comp
    (fun _ : σ => 1) (fun _ : {i // keepLong i} => 1) (fun _ : {i // keepLater i} => 1)
    (frozenCoordinate keepLong 0) (nestedFrozenCoordinate keepLong keepLater 0)
    (frozenCoordinate_support keepLong 0) (nestedFrozenCoordinate_support keepLong keepLater 0)
    (weightedRealChart_comp_support _ _ _ _ _
      (frozenCoordinate_support keepLong 0) (nestedFrozenCoordinate_support keepLong keepLater 0)) g
  simpa only [frozenCoordinate_zero_comp_nested keepLong keepLater hsub] using hcomp

theorem realPolynomialSymbolHom_nested_frozenCoordinate
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (keepLong keepLater : σ → Prop) (hsub : ∀ i, keepLater i → keepLong i)
    (fixed : {i // ¬keepLater i} → ℝ)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group) :
    F.realPolynomialSymbolHom b ω hF (fun _ : {i // keepLater i} => 1)
      (F.weightedAdaptedRealChartHom (fun _ : σ => 1) (fun _ : {i // keepLater i} => 1)
        (frozenCoordinate keepLater fixed) (frozenCoordinate_support keepLater fixed) g) =
    F.realPolynomialSymbolHom b ω hF (fun _ : {i // keepLater i} => 1)
      (F.weightedAdaptedRealChartHom (fun _ : {i // keepLong i} => 1)
        (fun _ : {i // keepLater i} => 1) (nestedFrozenCoordinate keepLong keepLater 0)
        (nestedFrozenCoordinate_support keepLong keepLater 0)
        (F.weightedAdaptedRealChartHom (fun _ : σ => 1) (fun _ : {i // keepLong i} => 1)
          (frozenCoordinate keepLong 0) (frozenCoordinate_support keepLong 0) g)) := by
  rw [← F.weightedAdaptedRealChartHom_nested_zero keepLong keepLater hsub g]
  simpa only [freezePolynomial, aeval_X] using
    F.realPolynomialSymbolHom_frozenChart_independent b ω hF (fun _ : σ => 1)
      (fun i => X i) (fun i => weightedSupportLE_X (R := ℝ) (fun _ : σ => 1) i)
      keepLater fixed 0 g

theorem weightedAdaptedRealChartHom_nested_nested_zero
    (keepOriginal keepLong keepLater : σ → Prop)
    (hsub : ∀ i, keepLater i → keepLong i)
    (g : (F.realification.adaptedPolynomialFiltration
      (fun _ : {i // keepOriginal i} => 1)).Group) :
    F.weightedAdaptedRealChartHom (fun _ : {i // keepOriginal i} => 1)
      (fun _ : {i // keepLater i} => 1)
      (nestedFrozenCoordinate keepOriginal keepLater 0)
      (nestedFrozenCoordinate_support keepOriginal keepLater 0) g =
    F.weightedAdaptedRealChartHom (fun _ : {i // keepLong i} => 1)
      (fun _ : {i // keepLater i} => 1) (nestedFrozenCoordinate keepLong keepLater 0)
      (nestedFrozenCoordinate_support keepLong keepLater 0)
      (F.weightedAdaptedRealChartHom (fun _ : {i // keepOriginal i} => 1)
        (fun _ : {i // keepLong i} => 1) (nestedFrozenCoordinate keepOriginal keepLong 0)
        (nestedFrozenCoordinate_support keepOriginal keepLong 0) g) := by
  have hcomp := F.weightedAdaptedRealChartHom_comp
    (fun _ : {i // keepOriginal i} => 1) (fun _ : {i // keepLong i} => 1)
    (fun _ : {i // keepLater i} => 1)
    (nestedFrozenCoordinate keepOriginal keepLong 0)
    (nestedFrozenCoordinate keepLong keepLater 0)
    (nestedFrozenCoordinate_support keepOriginal keepLong 0)
    (nestedFrozenCoordinate_support keepLong keepLater 0)
    (weightedRealChart_comp_support _ _ _ _ _
      (nestedFrozenCoordinate_support keepOriginal keepLong 0)
      (nestedFrozenCoordinate_support keepLong keepLater 0)) g
  simpa only [nestedFrozenCoordinate_zero_comp keepOriginal keepLong keepLater hsub] using hcomp

theorem realPolynomialSymbolHom_nested_frozenCoordinate_independent
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (keepOriginal keepLater : σ → Prop)
    (fixed fixed' : {i : {i // keepOriginal i} // ¬keepLater i.val} → ℝ)
    (g : (F.realification.adaptedPolynomialFiltration
      (fun _ : {i // keepOriginal i} => 1)).Group) :
    F.realPolynomialSymbolHom b ω hF (fun _ : {i // keepLater i} => 1)
      (F.weightedAdaptedRealChartHom (fun _ : {i // keepOriginal i} => 1)
        (fun _ : {i // keepLater i} => 1)
        (nestedFrozenCoordinate keepOriginal keepLater fixed)
        (nestedFrozenCoordinate_support keepOriginal keepLater fixed) g) =
    F.realPolynomialSymbolHom b ω hF (fun _ : {i // keepLater i} => 1)
      (F.weightedAdaptedRealChartHom (fun _ : {i // keepOriginal i} => 1)
        (fun _ : {i // keepLater i} => 1)
        (nestedFrozenCoordinate keepOriginal keepLater fixed')
        (nestedFrozenCoordinate_support keepOriginal keepLater fixed') g) := by
  rw [F.realPolynomialSymbolHom_weightedAdaptedRealChart,
    F.realPolynomialSymbolHom_weightedAdaptedRealChart]
  have htop :
      (fun i => weightedHomogeneousComponent (fun _ : {i // keepLater i} => 1) 1
        (nestedFrozenCoordinate keepOriginal keepLater fixed i)) =
      (fun i => weightedHomogeneousComponent (fun _ : {i // keepLater i} => 1) 1
        (nestedFrozenCoordinate keepOriginal keepLater fixed' i)) := by
    funext i
    exact nestedFrozenCoordinate_top_independent keepOriginal keepLater fixed fixed' i
  congr 1
  congr 1

theorem realPolynomialSymbolHom_nested_nested_frozenCoordinate
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (keepOriginal keepLong keepLater : σ → Prop)
    (hsub : ∀ i, keepLater i → keepLong i)
    (fixed : {i : {i // keepOriginal i} // ¬keepLater i.val} → ℝ)
    (g : (F.realification.adaptedPolynomialFiltration
      (fun _ : {i // keepOriginal i} => 1)).Group) :
    F.realPolynomialSymbolHom b ω hF (fun _ : {i // keepLater i} => 1)
      (F.weightedAdaptedRealChartHom (fun _ : {i // keepOriginal i} => 1)
        (fun _ : {i // keepLater i} => 1)
        (nestedFrozenCoordinate keepOriginal keepLater fixed)
        (nestedFrozenCoordinate_support keepOriginal keepLater fixed) g) =
    F.realPolynomialSymbolHom b ω hF (fun _ : {i // keepLater i} => 1)
      (F.weightedAdaptedRealChartHom (fun _ : {i // keepLong i} => 1)
        (fun _ : {i // keepLater i} => 1) (nestedFrozenCoordinate keepLong keepLater 0)
        (nestedFrozenCoordinate_support keepLong keepLater 0)
        (F.weightedAdaptedRealChartHom (fun _ : {i // keepOriginal i} => 1)
          (fun _ : {i // keepLong i} => 1) (nestedFrozenCoordinate keepOriginal keepLong 0)
          (nestedFrozenCoordinate_support keepOriginal keepLong 0) g)) := by
  rw [← F.weightedAdaptedRealChartHom_nested_nested_zero keepOriginal keepLong keepLater hsub g]
  exact F.realPolynomialSymbolHom_nested_frozenCoordinate_independent
    b ω hF keepOriginal keepLater fixed 0 g

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

theorem HasCommonRefilteredOrbitFactors.freeze
    (keep : σ → Prop) [DecidablePred keep]
    (fixed : {i // ¬keep i} → ℝ) (side : σ → ℝ) (q : ℝ) (l : ℕ)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (h : F.HasCommonRefilteredOrbitFactors b ω hF side q l W g) :
    F.HasCommonRefilteredOrbitFactors b ω hF (fun i : {i // keep i} => side i.val)
      q l W (F.weightedAdaptedRealChartHom (fun _ : σ => 1)
        (fun _ : {i // keep i} => 1) (frozenCoordinate keep fixed)
        (frozenCoordinate_support keep fixed) g) := by
  classical
  obtain ⟨left, middle, right, hprod, hmid, hleft, hright, hleft0, hright0, _⟩ := h
  let pull := F.polynomialCoordinateFreezeZeroHom keep
  let actual := F.weightedAdaptedRealChartHom (fun _ : σ => 1)
    (fun _ : {i // keep i} => 1) (frozenCoordinate keep fixed)
    (frozenCoordinate_support keep fixed) g
  let adjusted := (pull left)⁻¹ * actual * (pull right)⁻¹
  let symbol := F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
  have hfiber : symbol actual = symbol (pull g) := by
    symm
    simpa only [symbol, actual, pull, polynomialCoordinateFreezeZeroHom,
      freezePolynomial, aeval_X] using
      F.realPolynomialSymbolHom_frozenChart_independent b ω hF (fun _ : σ => 1)
        (fun i => X i) (fun i => weightedSupportLE_X (R := ℝ) (fun _ : σ => 1) i)
        keep 0 fixed g
  have hcancel : (pull left)⁻¹ * pull g * (pull right)⁻¹ = pull middle := by
    rw [← hprod, map_mul, map_mul]
    group
  have hadjusted : symbol adjusted = symbol (pull middle) := by
    calc
      _ = symbol ((pull left)⁻¹ * pull g * (pull right)⁻¹) := by
        simp only [adjusted, map_mul, map_inv, hfiber]
      _ = _ := congrArg symbol hcancel
  have hactual : pull left * adjusted * pull right = actual := by
    dsimp only [adjusted]
    group
  have he0 := F.polynomialCoordinateFreezeZeroHom_zero_constant keep b left hleft0
  have hr0 := F.polynomialCoordinateFreezeZeroHom_zero_constant keep b right hright0
  refine ⟨pull left, adjusted, pull right, hactual, ?_,
    F.polynomialSlowBound_freeze_zero keep b side left hleft,
    F.polynomialRationalGrid_freeze_zero keep b l right hright, he0, hr0, ?_⟩
  · change ∀ t, VectorPolynomial.eval₂ t (F.realGradedSymbolPolynomial b ω hF
      (fun _ : {i // keep i} => 1) (symbol adjusted).coord) ∈ _
    rw [hadjusted]
    apply (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF
      (fun _ : {i // keep i} => 1) W _).mp
    have hsymbol := F.realPolynomialSymbolHom_homogeneousChart b ω hF
      (fun _ : σ => 1) (fun _ : {i // keep i} => 1) (frozenCoordinate keep 0)
      (frozenCoordinate_zero_homogeneous keep) middle (pull middle)
      (F.polynomialCoordinateFreezeZeroHom_coord keep middle)
    change (F.realPolynomialSymbolHom b ω hF (fun _ : {i // keep i} => 1)
      (pull middle)).coord ∈ _
    rw [hsymbol]
    apply F.realSymbolHomogeneousPullback_mem_pointwise b ω hF
    exact (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF
      (fun _ : σ => 1) W _).mpr hmid
  · exact F.realification.polynomial_factor_middle_constant
      (fun _ : {i // keep i} => 1) actual (pull left) adjusted (pull right)
      hactual he0 hr0

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

attribute [local irreducible] realPolynomialSymbolHom

theorem HasCommonRefilteredOrbitFactors.of_symbol_eq
    (side : σ → ℝ) (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g actual : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (h : F.HasCommonRefilteredOrbitFactors b ω hF side q l W g)
    (hsymbol : F.realPolynomialSymbolHom b ω hF (fun _ : σ => 1) actual =
      F.realPolynomialSymbolHom b ω hF (fun _ : σ => 1) g) :
    F.HasCommonRefilteredOrbitFactors b ω hF side q l W actual := by
  obtain ⟨left, middle, right, hprod, hmid, hleft, hright, hleft0, hright0, _⟩ := h
  let adjusted := left⁻¹ * actual * right⁻¹
  let symbol := F.realPolynomialSymbolHom b ω hF (fun _ : σ => 1)
  have hcancel : left⁻¹ * g * right⁻¹ = middle := by
    rw [← hprod]
    group
  have hadjusted : symbol adjusted = symbol middle := by
    calc
      _ = symbol (left⁻¹ * g * right⁻¹) := by
        simp only [adjusted, map_mul, map_inv, show symbol actual = symbol g from hsymbol]
      _ = _ := congrArg symbol hcancel
  have hactual : left * adjusted * right = actual := by
    dsimp only [adjusted]
    group
  refine ⟨left, adjusted, right, hactual, ?_, hleft, hright, hleft0, hright0, ?_⟩
  · change ∀ t, eval₂ t (F.realGradedSymbolPolynomial b ω hF
      (fun _ : σ => 1) (symbol adjusted).coord) ∈ _
    rw [hadjusted]
    exact hmid
  · exact F.realification.polynomial_factor_middle_constant
      (fun _ : σ => 1) actual left adjusted right hactual hleft0 hright0

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeIntegerChartNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem integerSampledRealChart_freeze_support {σ τ : Type*}
    (w : σ → ℕ) (β : σ → MvPolynomial τ ℤ)
    (hβ : ∀ i, integerSampledRealChart β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (keep : τ → Prop) (fixed : {i // ¬keep i} → ℤ) :
    ∀ i, integerSampledRealChart (fun z => freezePolynomial keep fixed (β z)) i ∈
      weightedSupportLE (fun _ : {i // keep i} => 1) (w i) := by
  intro i
  change MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed (β i)) ∈ _
  rw [freezePolynomial_map]
  exact freezePolynomial_support keep (fun j => (fixed j : ℝ)) (hβ i)

end Erdos3.VectorPolynomial

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open Module VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct

attribute [local irreducible] realChartSubstitute polynomialOrbitRealChart
  weightedAdaptedRealChartHom realPolynomialSymbolHom

variable {L σ τ : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  (Q : D.Niltest w) (v : τ → ℕ) (β : σ → MvPolynomial τ ℤ)
  (hβ : ∀ i, integerSampledRealChart β i ∈ weightedSupportLE v (w i))

noncomputable def integerChartPullback : D.Niltest v :=
  Q.withOrbit (D.filtration.polynomialOrbitRealChart w v (integerSampledRealChart β) hβ Q.orbit)

@[simp] theorem integerChartPullback_orbit :
    (Q.integerChartPullback v β hβ).orbit =
      D.filtration.polynomialOrbitRealChart w v (integerSampledRealChart β) hβ Q.orbit := rfl

@[simp] theorem integerChartPullback_observable :
    (Q.integerChartPullback v β hβ).observable = Q.observable := rfl

@[simp] theorem integerChartPullback_normBound :
    (Q.integerChartPullback v β hβ).normBound = Q.normBound := rfl

@[simp] theorem integerChartPullback_lipBound :
    (Q.integerChartPullback v β hβ).lipBound = Q.lipBound := rfl

@[simp] theorem integerChartPullback_complexity (p : ℝ) :
    (Q.integerChartPullback v β hβ).ComplexityLE p ↔ Q.ComplexityLE p := Iff.rfl

theorem integerChartPullback_complexity_of {p : ℝ} (hQ : Q.ComplexityLE p) :
    (Q.integerChartPullback v β hβ).ComplexityLE p := hQ

@[simp] theorem integerChartPullback_unitIntervalValued :
    (Q.integerChartPullback v β hβ).UnitIntervalValued ↔ Q.UnitIntervalValued := Iff.rfl

@[simp] theorem integerChartPullback_eval (t : τ → ℤ) :
    (Q.integerChartPullback v β hβ).eval t =
      Q.eval (fun i => MvPolynomial.eval t (β i)) := by
  change Q.observable (QuotientGroup.mk
    (D.filtration.realification.polynomialOrbitEval v t
      (D.filtration.polynomialOrbitRealChart w v (integerSampledRealChart β) hβ Q.orbit))) = _
  rw [← D.filtration.realification.polynomialOrbitRealEval_integer,
    D.filtration.polynomialOrbitRealChart_realEval]
  simp only [integerSampledRealChart_eval]
  rw [D.filtration.realification.polynomialOrbitRealEval_integer]
  rfl

theorem integerChartPullback_vertical (η : L →ₗ[ℚ] ℚ)
    (hQ : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
      Q.observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          Q.observable x) :
    ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
      (Q.integerChartPullback v β hβ).observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          (Q.integerChartPullback v β hβ).observable x := hQ

theorem integerChartPullback_polynomialCoordinates :
    D.filtration.realification.polynomialOrbitCoordinates v
      (Q.integerChartPullback v β hβ).orbit =
    D.filtration.weightedAdaptedRealChartHom w v (integerSampledRealChart β) hβ
      (D.filtration.realification.polynomialOrbitCoordinates w Q.orbit) := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change (D.filtration.polynomialOrbitRealChart w v (integerSampledRealChart β) hβ Q.orbit).log =
    ((D.filtration.weightedAdaptedRealChartHom w v (integerSampledRealChart β) hβ
      (D.filtration.realification.polynomialOrbitCoordinates w Q.orbit)).coord :
        VectorPolynomial τ ℚ (ℝ ⊗[ℚ] L))
  rw [polynomialOrbitRealChart_log, weightedAdaptedRealChartHom_coord,
    polynomialOrbitCoordinates_log]

theorem integerChartPullback_orbit_eq_of_orbit_eq (R : D.Niltest w)
    (hQR : Q.orbit = R.orbit) :
    (Q.integerChartPullback v β hβ).orbit = (R.integerChartPullback v β hβ).orbit := by
  simp only [integerChartPullback_orbit, hQR]

theorem integerChartPullback_symbol {κ : Type*} (b : Basis κ ℚ L) (ω : κ → ℕ)
    (hF : ∀ k, D.filtration.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i})) :
    (Q.integerChartPullback v β hβ).symbol b ω hF =
      D.filtration.realPolynomialSymbolHom b ω hF v
        (D.filtration.weightedAdaptedRealChartHom w v (integerSampledRealChart β) hβ
          (D.filtration.realification.polynomialOrbitCoordinates w Q.orbit)) := by
  change D.filtration.realPolynomialSymbolHom b ω hF v
    (D.filtration.realification.polynomialOrbitCoordinates v
      (Q.integerChartPullback v β hβ).orbit) = _
  rw [integerChartPullback_polynomialCoordinates]

theorem integerChartPullback_frozen_symbol_independent
    (hβ₁ : ∀ i, integerSampledRealChart β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (keep : τ → Prop) (fixed fixed' : {i // ¬keep i} → ℤ)
    (hfreeze : ∀ i, integerSampledRealChart (fun z => freezePolynomial keep fixed (β z)) i ∈
      weightedSupportLE (fun _ : {i // keep i} => 1) (w i))
    (hfreeze' : ∀ i, integerSampledRealChart (fun z => freezePolynomial keep fixed' (β z)) i ∈
      weightedSupportLE (fun _ : {i // keep i} => 1) (w i))
    {κ : Type*} (b : Basis κ ℚ L) (ω : κ → ℕ)
    (hF : ∀ k, D.filtration.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i})) :
    (Q.integerChartPullback (fun _ : {i // keep i} => 1)
      (fun z => freezePolynomial keep fixed (β z)) hfreeze).symbol b ω hF =
    (Q.integerChartPullback (fun _ : {i // keep i} => 1)
      (fun z => freezePolynomial keep fixed' (β z)) hfreeze').symbol b ω hF := by
  rw [integerChartPullback_symbol, integerChartPullback_symbol]
  have hcast (a : {i // ¬keep i} → ℤ)
      (ha : ∀ i, integerSampledRealChart (fun z => freezePolynomial keep a (β z)) i ∈
        weightedSupportLE (fun _ : {i // keep i} => 1) (w i)) :
      D.filtration.weightedAdaptedRealChartHom w (fun _ : {i // keep i} => 1)
        (integerSampledRealChart (fun z => freezePolynomial keep a (β z))) ha
        (D.filtration.realification.polynomialOrbitCoordinates w Q.orbit) =
      D.filtration.weightedAdaptedRealChartHom w (fun _ : {i // keep i} => 1)
        (fun i => freezePolynomial keep (fun j => (a j : ℝ)) (integerSampledRealChart β i))
        (fun i => freezePolynomial_support keep (fun j => (a j : ℝ)) (hβ₁ i))
        (D.filtration.realification.polynomialOrbitCoordinates w Q.orbit) := by
    apply NilpotentLieBCHGroup.ext
    apply Subtype.ext
    simp only [weightedAdaptedRealChartHom_coord]
    apply congrArg (fun chart => realChartSubstitute chart Q.orbit.log)
    funext i
    exact freezePolynomial_map (Int.castRingHom ℝ) keep a (β i)
  rw [hcast fixed hfreeze, hcast fixed' hfreeze']
  exact D.filtration.realPolynomialSymbolHom_frozenChart_independent b ω hF w
    (integerSampledRealChart β) hβ₁ keep (fun i => (fixed i : ℝ))
    (fun i => (fixed' i : ℝ))
    (D.filtration.realification.polynomialOrbitCoordinates w Q.orbit)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeChartPairSymbolCompatibility
noncomputable section
namespace OAI

universe universeLevel

section

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct

variable {L M : Type universeLevel} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M s e)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {σ₀ σ τ ι κ : Type*} {w₀ : σ₀ → ℕ} {w : σ → ℕ}

theorem pairOrbitSymbol_withOrbit_integerChartPullback_eq
    (v : τ → ℕ) (β : σ → MvPolynomial τ ℤ)
    (hβ : ∀ i, integerSampledRealChart β i ∈ weightedSupportLE v (w i))
    (reference : D.Niltest w₀) (p : D.filtration.realification.PolynomialOrbit v)
    (selected ambient : E.Niltest w) (horbit : selected.orbit = ambient.orbit)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i})) :
    pairOrbitSymbol D E (reference.withOrbit p).orbit
      (selected.integerChartPullback v β hβ).orbit b ω hF =
    pairOrbitSymbol D E p (ambient.integerChartPullback v β hβ).orbit b ω hF := by
  change pairOrbitSymbol D E p (selected.integerChartPullback v β hβ).orbit b ω hF = _
  rw [selected.integerChartPullback_orbit_eq_of_orbit_eq v β hβ ambient horbit]

theorem pairOrbitSymbol_withOrbit_integerChartPullback
    (v : τ → ℕ) (β : σ → MvPolynomial τ ℤ)
    (hβ : ∀ i, integerSampledRealChart β i ∈ weightedSupportLE v (w i))
    (reference : D.Niltest w₀) (p : D.filtration.realification.PolynomialOrbit v)
    (selected ambient : E.Niltest w)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i})) :
    pairOrbitSymbol D E (reference.withOrbit p).orbit
      ((selected.withOrbit ambient.orbit).integerChartPullback v β hβ).orbit b ω hF =
    pairOrbitSymbol D E p (ambient.integerChartPullback v β hβ).orbit b ω hF := rfl

theorem pairOrbitSymbol_withOrbit_frozen_integerChartPullback_eq
    (β : σ → MvPolynomial τ ℤ)
    (hβ : ∀ i, integerSampledRealChart β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (keep : τ → Prop) (fixed fixed' : {i // ¬keep i} → ℤ)
    (hfreeze : ∀ i, integerSampledRealChart (fun z => freezePolynomial keep fixed (β z)) i ∈
      weightedSupportLE (fun _ : {i // keep i} => 1) (w i))
    (hfreeze' : ∀ i, integerSampledRealChart (fun z => freezePolynomial keep fixed' (β z)) i ∈
      weightedSupportLE (fun _ : {i // keep i} => 1) (w i))
    (reference : D.Niltest w₀)
    (p : D.filtration.realification.PolynomialOrbit (fun _ : {i // keep i} => 1))
    (selected ambient : E.Niltest w) (horbit : selected.orbit = ambient.orbit)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (c : Basis κ ℚ M) (ν : κ → ℕ)
    (hE : ∀ k, E.filtration.layer k = Submodule.span ℚ (c '' {i | k ≤ ν i})) :
    pairOrbitSymbol D E (reference.withOrbit p).orbit
      (selected.integerChartPullback (fun _ : {i // keep i} => 1)
        (fun z => freezePolynomial keep fixed (β z)) hfreeze).orbit b ω hF =
    pairOrbitSymbol D E p
      (ambient.integerChartPullback (fun _ : {i // keep i} => 1)
        (fun z => freezePolynomial keep fixed' (β z)) hfreeze').orbit b ω hF := by
  rw [pairOrbitSymbol_withOrbit_integerChartPullback_eq D E
    (fun _ : {i // keep i} => 1) (fun z => freezePolynomial keep fixed (β z))
    hfreeze reference p selected ambient horbit b ω hF]
  have lift (Q Q' : E.Niltest (fun _ : {i // keep i} => 1))
      (heq : Q.symbol c ν hE = Q'.symbol c ν hE) :
      pairOrbitSymbol D E p Q.orbit b ω hF = pairOrbitSymbol D E p Q'.orbit b ω hF := by
    apply pairOrbitSymbol_eq_of_right_symbol_eq D E b ω hF c ν hE
    exact heq
  exact lift
    (ambient.integerChartPullback (fun _ : {i // keep i} => 1)
      (fun z => freezePolynomial keep fixed (β z)) hfreeze)
    (ambient.integerChartPullback (fun _ : {i // keep i} => 1)
      (fun z => freezePolynomial keep fixed' (β z)) hfreeze')
    (ambient.integerChartPullback_frozen_symbol_independent
      β hβ keep fixed fixed' hfreeze hfreeze' c ν hE)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

