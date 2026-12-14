import Conjectures.Erdos.ProgressionsPort.G0126
import Conjectures.Erdos.ProgressionsPort.G0131
import Conjectures.Erdos.ProgressionsPort.G0133

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedTestUniformNormalizedComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m dim : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {P : ℝ} {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
  EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) → ℝ)

def allocatedTestUniformConstructedTupleTail (A Amass : ℕ) : Prop :=
  let O := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
  let rows := fun j => (Subtype.val : O j → Finset (Fin dim))
  let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
    Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
  ∀ (_hm : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    {X : Type*} [Fintype X] [DecidableEq X]
    {Pmass : ℝ} (_hQ : allocatedJetFourierBudget m dim A P ≤ Pmass)
    (_hX : (Fintype.card X : ℝ) ≤ Pmass)
    (_hXdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
    {Rrank W τ ξ₀ ρ C₀ δ mesh Z : ℝ}
    (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ₀) (_hξ1 : ξ₀ ≤ 1) (_hρ : 0 < ρ)
    (_hτP : 1 / τ ≤ Real.exp Pmass) (_hstride : ∀ t, (stride t : ℝ) ≤ Real.exp Pmass)
    (_hsize : ∀ t, Real.exp ((Pmass + Amass) ^ Amass) ≤ (N t : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (poly j))
    (_hRank : Real.exp ((Pmass + Amass) ^ Amass) ≤ Rrank)
    (_hspatial : ∀ t, 8 * (1 + W) * (stride t : ℝ) * ρ ≤ (ξ₀ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (_hC₀ : 1 ≤ C₀) (_hLC : (S.value : ℝ) ≤ C₀) (_hWC : W ≤ C₀)
    (_hmeshSize : anisotropicSpatialMeshThreshold selection
      (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (_hδ : 0 ≤ δ)
    (_hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ * ρ)
    (_hmesh : 0 < mesh) (_hZ : 0 < Z) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ₀ N) z)
    {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
    (bW : ∀ j, Basis (Kcov j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    {Pc E T η : ℝ} (_hPc : 0 ≤ Pc) (_hE : 0 ≤ E) (_hT : 0 ≤ T) (_hη : 0 < η) (_hη1 : η ≤ 1)
    (_hMP : (M : ℝ) ≤ Real.exp Pc) (_hRupper : ∀ j, R j ≤ Real.exp Pc)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp Pc) (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp Pc)
    (_hcountc : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp Pc)
    (_hηE : η⁻¹ ≤ Real.exp E) (_hstridec : ∀ t, (stride t : ℝ) ≤ Real.exp T)
    (_hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B (Fin dim) O Pc E
      ((m+1 : ℕ)*Pc + Fintype.card X*T)) ≤ S.value),
    ∃ (hN : ∀ t, 0 < N t) (modulus : ℕ) (hmodulus : 0 < modulus),
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    modulus ≤ M^(m+1) ∧
    (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
    (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
    ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
      (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
    let refined := residueRefinedPeriod modulus stride
    (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
    ∃ hRefined : 0 < refined,
    let : NeZero refined := ⟨hRefined.ne'⟩
    (∀ t, stride t * modulus ∣ refined) ∧
    (refined : ℝ) ≤ Real.exp ((m+1 : ℕ)*Pc + Fintype.card X*T) ∧
    ∃ hlengths : ∀ t, (Fintype.card (Fin dim)+1)*refined ≤
      principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S) t,
    ∃ (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
          (allocatedPrincipalSides B U b S) →
        (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod refined) →
        PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
          (allocatedPrincipalSides B U b S))
      (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
          (allocatedPrincipalSides B U b S) →
        (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod refined) →
        ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
    (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
    (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hlengths).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue u r j) ∧
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1),
    allocatedRefinedTupleMassEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
      stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass
      (physicalCubeEuclideanSample U d poly hmem) test cap Z η

def allocatedTestUniformConstructedScalarTupleTail (A Amass : ℕ) : Prop :=
  let O := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
  let rows := fun j => (Subtype.val : O j → Finset (Fin dim))
  let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
    Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
  ∀ (_hm : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    {X : Type*} [Fintype X] [DecidableEq X]
    {Perr Pmass : ℝ} (_hPerr : P ≤ Perr)
    (_hQ : allocatedScalarSamplingBudget m dim A P Perr ≤ Pmass)
    {δf ε : ℝ} (_hδf : 0 < δf) (_hδfP : δf⁻¹ ≤ Real.exp Perr)
    (_hε : 0 < ε) (_hεP : 1 / ε ≤ Real.exp Pmass)
    (_hX : (Fintype.card X : ℝ) ≤ Pmass)
    (_hXdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
    {Rrank W τ ξ₀ ρ C₀ δ mesh Z : ℝ}
    (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ₀) (_hξ1 : ξ₀ ≤ 1) (_hρ : 0 < ρ)
    (_hτP : 1 / τ ≤ Real.exp Pmass) (_hstride : ∀ t, (stride t : ℝ) ≤ Real.exp Pmass)
    (_hsize : ∀ t, Real.exp ((Pmass + Amass) ^ Amass) ≤ (N t : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (poly j))
    (_hRank : Real.exp ((Pmass + Amass) ^ Amass) ≤ Rrank)
    (_hspatial : ∀ t, 8 * (1 + W) * (stride t : ℝ) * ρ ≤ (ξ₀ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (_hC₀ : 1 ≤ C₀) (_hLC : (S.value : ℝ) ≤ C₀) (_hWC : W ≤ C₀)
    (_hmeshSize : anisotropicSpatialMeshThreshold selection
      (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
    (_hδ : 0 ≤ δ)
    (_hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ * ρ)
    (_hmesh : 0 < mesh) (_hZ : 0 < Z) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ₀ N) z)
    {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
    (bW : ∀ j, Basis (Kcov j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    {Pc E T η : ℝ} (_hPc : 0 ≤ Pc) (_hPcErr : Pc ≤ Perr) (_hE : 0 ≤ E) (_hT : 0 ≤ T) (_hη : 0 < η) (_hη1 : η ≤ 1)
    (_hMP : (M : ℝ) ≤ Real.exp Pc) (_hRupper : ∀ j, R j ≤ Real.exp Pc)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp Pc) (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp Pc)
    (_hcountc : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp Pc)
    (_hηE : η⁻¹ ≤ Real.exp E) (_hstridec : ∀ t, (stride t : ℝ) ≤ Real.exp T)
    (_hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B (Fin dim) O Pc E
      ((m+1 : ℕ)*Pc + Fintype.card X*T)) ≤ S.value),
    ∃ (hN : ∀ t, 0 < N t) (modulus : ℕ) (hmodulus : 0 < modulus),
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    modulus ≤ M^(m+1) ∧
    (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
    (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
    ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
      (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
    let refined := residueRefinedPeriod modulus stride
    (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
    ∃ hRefined : 0 < refined,
    let : NeZero refined := ⟨hRefined.ne'⟩
    (∀ t, stride t * modulus ∣ refined) ∧
    (refined : ℝ) ≤ Real.exp ((m+1 : ℕ)*Pc + Fintype.card X*T) ∧
    ∃ hlengths : ∀ t, (Fintype.card (Fin dim)+1)*refined ≤
      principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S) t,
    ∃ (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
          (allocatedPrincipalSides B U b S) →
        (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod refined) →
        PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
          (allocatedPrincipalSides B U b S))
      (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
          (allocatedPrincipalSides B U b S) →
        (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod refined) →
        ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
    (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
    (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hlengths).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue u r j) ∧
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1),
    let Aerr := coefficientDeckPeriodCap O Kcov modulus
    let Cψ := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / S.value) ^ dim) ^ Fintype.card X
    let Merr := η * Aerr *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    allocatedRefinedTupleScalarEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
      stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass
      (physicalCubeEuclideanSample U d poly hmem) test cap Z (Cψ * (Vsp * (Merr + 2 * δf + ε)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uX uQ

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [instI : ∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type uB) [∀ a, Fintype (B a)] [instB : ∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {P : ℝ} {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
  EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) → ℝ)

theorem allocatedTestUniformConstructedScalarTail_of_original (A Amass K : ℕ)
    (hAmass : 2 ≤ Amass) (hK : 2 ≤ K)
    (hscalar : allocatedPrimitiveScalarStatement.{uG, uI, uB, uJ, uQ, uX} m dim K)
    (hP : 0 ≤ P) (hL : (S.value : ℝ) ≤ Real.exp P) (hdim : dim ≤ m + 1)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hdata : allocatedTestUniformConstructedTupleTail.{uG, uI, uB, uJ, uX, uQ}
      B U b S x (P := P) hM selection hx hb o hR hσ C V d g A Amass) :
    allocatedTestUniformConstructedScalarTupleTail.{uG, uI, uB, uJ, uX, uQ}
      B U b S x (P := P) hM selection hx hb o hR hσ C V d g
      A (max Amass K) := by

  have hinstI : instI = (fun j => Classical.typeDecidableEq (I j)) := Subsingleton.elim _ _
  have hinstB : instB = (fun a => Classical.typeDecidableEq (B a)) := Subsingleton.elim _ _
  subst instI instB
  unfold allocatedPrimitiveScalarStatement at hscalar
  unfold allocatedTestUniformConstructedTupleTail at hdata
  unfold allocatedTestUniformConstructedScalarTupleTail
  intro O rows cap hm₀ hvars hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ Perr Pmass hPerr hQtotal
    δf ε hδf hδfP hε hεP hX hXdim poly hpoly hmem N stride hs Rrank W τ ξ₀ ρ C₀ δ mesh Z
    hW hτ hξ hξ1 hρ hτP hstride hsize hrank hRank hspatial hρ8 hρshift hbudget hC₀ hLC hWC
    hmeshSize hδ hρmove hmesh hZ base cells hmass Kcov _ bW Pc E T η
    hPc hPcErr hE hT hη hη1 hMP hRupper hRi hσi hcountc hηE hstridec hlarge
  obtain ⟨hBudget, hJet, hError, _hPerrBudget⟩ :=
    allocatedScalarSamplingBudget_bounds m dim A hP (hP.trans hPerr)
  have hQ := hJet.trans hQtotal
  have hQerr := hError.trans hQtotal
  have hPmass : 0 ≤ Pmass := hBudget.trans hQtotal
  have hold : Real.exp ((Pmass + Amass) ^ Amass) ≤
      Real.exp ((Pmass + (max Amass K : ℕ)) ^ max Amass K) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hPmass (by omega) (le_max_left _ _))
  have hnew : Real.exp ((Pmass + K) ^ K) ≤
      Real.exp ((Pmass + (max Amass K : ℕ)) ^ max Amass K) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hPmass (by omega) (le_max_right _ _))
  have hsampling := hdata (X := X) (Pmass := Pmass)
    (Rrank := Rrank) (W := W) (τ := τ) (ξ₀ := ξ₀) (ρ := ρ)
    (C₀ := C₀) (δ := δ) (mesh := mesh) (Z := Z)
    hm₀ hvars hRP hσP hcount hI hn hJ hAP hCP hVP hQ hX hXdim
    poly hpoly hmem N stride hs hW hτ hξ hξ1 hρ hτP hstride
  have hspatialData := hsampling (fun t => hold.trans (hsize t)) hrank (hold.trans hRank) hspatial hρ8
    hρshift hbudget hC₀ hLC hWC hmeshSize hδ hρmove hmesh hZ
  obtain ⟨hN, modulus, hmodulus, hrest⟩ := hspatialData base cells hmass bW
    hPc hE hT hη hη1 hMP hRupper hRi hσi hcountc hηE hstridec hlarge
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hrest⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ := hrest
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod, s, hsA, hi,
    hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  intro test htest
  let ηNN : ℝ≥0 := ⟨η, hη.le⟩
  have hηNN : ηNN ≤ 1 := hη1
  have he := Real.exp_le_exp.mpr hPerr
  dsimp only
  rw [← Real.coe_toNNReal (coefficientDeckPeriodCap O Kcov modulus)
    (coefficientDeckPeriodCap_nonneg O Kcov modulus)]
  have hkernel := hscalar (G := G) (I := I) (n := n) (J := J) (Q := Kcov) (X := X) (M := M)
    B U b hR hσ S x hb o bW d C V hC hV ν hM selection hx modulus
    hmod (hspatialPeriod _) hperiod stride hs
  have hgeometry := hkernel (W := W) (τ := τ) (ξ := ξ₀) (ρ := ρ) (mesh := mesh)
    (P := Pmass) (Perr := Perr) (Rrank := Rrank) (ε := ε)
    reference N hN hW hτ hξ hξ1 hρ hspatial hρ8 hρshift
    hbudget hmesh base cells hmass poly hpoly hmem test htest hPmass hX hXdim hτP hstride
    hε hεP (fun t => hnew.trans (hsize t)) hrank (hnew.trans hRank)
  have hbudgetData := hgeometry (δf := δf)
    (hP.trans hPerr) hdim (hvars.trans hPerr) (fun j => (hI j).trans hPerr)
    (fun j => (hn j).trans hPerr) (fun j => (hJ j).trans hPerr)
    (hMP.trans (Real.exp_le_exp.mpr hPcErr)) (hL.trans he)
    (fun j => (hCP j).trans he) (fun j => (hVP j).trans he) hQerr
    ηNN hηNN hδf hδfP
  have hcomparisonRule := hbudgetData s hsA residue g C₀ δ cap Z hZ
  have hresult := hcomparisonRule (hcompare test htest)
  exact hresult

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedTestUniformActualScalarTupleComparison (m dim : ℕ) :
    allocatedTestUniformActualScalarTupleStatement m dim true := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedTestUniformActualTupleComparison m dim
  obtain ⟨K, hK, hscalar⟩ := exists_allocated_primitive_scalar_tuple_comparison m dim
  unfold allocatedTestUniformActualScalarTupleStatement
  refine ⟨A, max Amass K,
    hA, hAmass.trans (le_max_left _ _), ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hactual B U b S x hP hG hL hM selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, ?_⟩
  exact allocatedTestUniformConstructedScalarTail_of_original B U b S x hM selection hx hb o hR hσ C V d g
    A Amass K hAmass hK hscalar hP hL hdim hC hV ν hdata

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedTestUniformActualNormalizedTupleComparison (m dim : ℕ) :
    allocatedTestUniformActualNormalizedTupleStatement m dim true := by
  obtain ⟨A, Ac, hA, hAc, hactual⟩ := allocatedTestUniformActualScalarTupleComparison m dim
  obtain ⟨An, hAn, hnorm⟩ := exists_allocated_narrow_normalization m
  unfold allocatedTestUniformActualNormalizedTupleStatement
  refine ⟨A, max Ac An, hA, hAc.trans (le_max_left _ _), ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hactual B U b S x hP hG hL hM selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  let _ := coefficientTorus_compact_of_lattice (K := LayerSamplerVariables G I n B) U
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, ?_⟩
  intro hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ p Etarget hp hEtarget
    hvarsp hIp hnp hJp hXp hCp hMp D hD Perr Pmass hPerr hAccuracy hQ
    hnormdim poly hpoly hmem N stride hs Rrank W τ ξ₀ ρ C₀ δ mesh
    hW hτ hξ hξ1 hρ hWScale hWP hξP hτP hstride hsize hrank hRank hspatial hρ8
    hρshift hbudget hC₀ hLC hWC hmeshSize hδ hρmove hmesh base cells hcells bases hbases
    Kcov _ bW Pc T hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge
    widths baseDensity Z
  obtain ⟨hBudget, _, _, hPerrBudget⟩ :=
    allocatedScalarSamplingBudget_bounds m dim A hP (hP.trans hPerr)
  have hPmass : 0 ≤ Pmass := hBudget.trans hQ
  have hXcard : Fintype.card X ≤ Fintype.card (Option (LayerSamplerVariables G I n B) × X) :=
    Fintype.card_le_of_injective (fun t : X => ((none : Option (LayerSamplerVariables G I n B)), t))
      (fun _ _ h => congrArg Prod.snd h)
  have hX : (Fintype.card X : ℝ) ≤ Pmass := (Nat.cast_le.mpr hXcard).trans hnormdim
  have hvarsDim : Fintype.card (Fin dim) ≤ Fintype.card (LayerSamplerVariables G I n B) :=
    Fintype.card_le_of_embedding
      (selection.trans (Function.Embedding.inl : G ↪ LayerSamplerVariables G I n B))
  have hdimCard : Fintype.card (Option (Fin dim) × X) ≤
      Fintype.card (Option (LayerSamplerVariables G I n B) × X) := by
    simp only [Fintype.card_prod, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hvarsDim 1)
  have hXdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass :=
    (Nat.cast_le.mpr hdimCard).trans hnormdim
  have hErrMass : Perr ≤ Pmass := hPerrBudget.trans hQ
  have hPMass : P ≤ Pmass := hPerr.trans hErrMass
  have hexp := Real.exp_le_exp.mpr hPMass
  have hcompCut : Real.exp ((Pmass + Ac) ^ Ac) ≤
      Real.exp ((Pmass + (max Ac An : ℕ)) ^ max Ac An) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hPmass (by omega) (le_max_left _ _))
  have hnormCut : Real.exp ((Pmass + An) ^ An) ≤
      Real.exp ((Pmass + (max Ac An : ℕ)) ^ max Ac An) :=
    Real.exp_le_exp.mpr (shifted_power_self_mono hPmass (by omega) (le_max_right _ _))
  have hsmallDensity := allocatedPhysicalChartRadius_density_small B (Fin dim) Cinv R
    hCinv (fun j => (hR j).le) hsmall
  obtain ⟨_, hmass, _, hglobal⟩ := hnorm (X := X) B U b S hb o μ ν
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmallDensity hPmass
    (hm.trans hPMass) (hvars.trans hPMass) hX hnormdim
    (fun j => (hRP j).trans hexp) (fun j => (hσP j).trans hexp)
    (fun j => (hcount j).trans hPMass) (fun j => (hI j).trans hPMass)
    (fun j => (hn j).trans hPMass) (fun j => (hJ j).trans hPMass)
    (hAP.trans hexp) (hL.trans hexp) (fun j => (hCP j).trans hexp) (fun j => (hVP j).trans hexp)
    poly hpoly hmem stride hs hstride hW hWP hτ (by simpa only [one_div] using hτP)
    hξ hξ1 hξP N (fun t => hnormCut.trans (hsize t)) hrank (hnormCut.trans hRank) cells hcells
  have hnormal := hglobal bases hbases
  change |Z - 1| ≤ Real.exp (-Pmass) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
    0 < Z ∧ Z⁻¹ ≤ 2 at hnormal
  refine ⟨hmass, hnormal, ?_⟩
  let a := allocatedCoefficientAccuracy m p (Etarget + 1)
  have hE1 : 0 ≤ Etarget + 1 := by linarith
  have ha := allocatedCoefficientAccuracy_bounds m hp hE1
  have hainvErr : a⁻¹ ≤ Real.exp Perr := ha.2.2.le.trans (Real.exp_le_exp.mpr hAccuracy)
  have hainvMass : 1 / a ≤ Real.exp Pmass := by
    simpa only [one_div] using hainvErr.trans (Real.exp_le_exp.mpr hErrMass)
  have hlog : 0 ≤ allocatedCoefficientAccuracyLog m p (Etarget + 1) := by
    exact neg_nonpos.mp (Real.exp_le_one_iff.mp ha.2.1)
  have hsampling := hdata (X := X) (Perr := Perr) (Pmass := Pmass) (δf := a) (ε := a)
    (Rrank := Rrank) (W := W) (τ := τ) (ξ₀ := ξ₀) (ρ := ρ) (C₀ := C₀)
    (δ := δ) (mesh := mesh) (Z := Z)
    hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP hPerr hQ
    ha.1 hainvErr ha.1 hainvMass hX hXdim poly hpoly hmem N stride hs
    hW hτ hξ hξ1 hρ hτP hstride
  have hspatialData := hsampling (fun t => hcompCut.trans (hsize t)) hrank
    (hcompCut.trans hRank) hspatial hρ8 hρshift hbudget hC₀ hLC hWC hmeshSize
    hδ hρmove hmesh hnormal.2.2.1
  obtain ⟨hN, modulus, hmodulus, hrest⟩ := hspatialData base cells hmass bW
    hPc hPcErr hlog hT ha.1 ha.2.1 hMP hRupper hRi hσi hcountc ha.2.2.le hstridec hlarge
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hrest⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ := hrest
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod, s, hsA, hi,
    hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  intro test htest
  have htail := allocatedCoefficientErrorAccuracy_bound B U b hb bW rows hdim
    (fun _ => Subtype.val_injective) X selection C hp hE1 hvarsp hIp hnp hJp hXp hCp
    hM hMp hmod hD (by exact_mod_cast S.positive) hW hWScale
  have hnormalized := coefficientError_normalized_exp_bound htail hnormal.2.1.1
  have htailZ := (div_le_iff₀ hnormal.2.2.1).mp hnormalized
  exact allocatedRefinedTupleScalarEstimate_mono B U b hR hσ S x rows X hM selection hx
    modulus s hsA stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh
    base cells hmass (physicalCubeEuclideanSample U d poly hmem) test cap Z
    hnormal.2.2.1.le (hcompare test htest) (htailZ.trans_eq (mul_comm _ _))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedTestUniformSpatialComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedTestUniformSpatiallyNormalizedTupleComparison (m dim : ℕ) :
    allocatedTestUniformSpatiallyNormalizedTupleStatement m dim true := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedTestUniformActualNormalizedTupleComparison m dim
  unfold allocatedTestUniformSpatiallyNormalizedTupleStatement
  refine ⟨A, Amass, hA, hAmass, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hactual B U b S x hP hG hL hM selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, ?_⟩
  intro hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ p Etarget hp hEtarget
    hvarsp hIp hnp hJp hXp hCp hMp hmsp ξ₀ hξ D hD Perr Pmass hPerr hAccuracy hQ
    hnormdim poly hpoly hmem N stride hs Rrank W τ hW hτ l δ mesh
    hWScale hWP hξP hτP hstride hsize hrank hRank hspatialSize
    hbudget base cells hcells bases hbases
    Kcov _ bW Pc T hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge
    widths baseDensity Z
  let C₀ := 1 + (S.value : ℝ) + W
  let ρ := normalizedTupleResolution X (PrincipalTupleIndex B (layerSamplerDegree I n))
    selection M p Etarget C₀ W cap (allocatedPhysicalEntryBudget B U b S (fun _ => 0))
  have hGp : (Fintype.card G : ℝ) ≤ p :=
    (Nat.cast_le.mpr (Fintype.card_le_of_embedding
      (Function.Embedding.inl : G ↪ LayerSamplerVariables G I n B))).trans hvarsp
  have hmsp' : ((m + 1 : ℕ) : ℝ) ≤ p := by push_cast at hmsp ⊢; linarith
  have hdimsp : ((dim + 1 : ℕ) : ℝ) ≤ p := by
    have h : ((dim + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : dim + 1 ≤ m + 2)
    exact h.trans hmsp
  have hentry : 0 ≤ allocatedPhysicalEntryBudget B U b S (fun _ => 0) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (allocatedPhysicalEntryBudget_one_le B U b S (fun _ => 0))
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  obtain ⟨_, _, _, hPerrBudget⟩ :=
    allocatedScalarSamplingBudget_bounds m dim A hP (hP.trans hPerr)
  have hPPmass : P ≤ Pmass := hPerr.trans (hPerrBudget.trans hQ)
  obtain ⟨hl, hMassl, hC₀, hLC, hWC, hC₀l, hcapl, hentryl, hWl, hprofilel⟩ :=
    allocatedSpatialLateInputBounds B U b S C V hP hPPmass hm hvars hR hσ hRP hσP
      hcount hI hn hJ hAP hL hCP hVP hW hWP
  have hspatial (t : X) : 8 * (1 + W) * (stride t : ℝ) * ρ ≤ (ξ₀ * τ) * (N t : ℝ) := by
    exact normalizedTupleSpatialSize X (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      hp hEtarget hl hM hmsp' hdimsp hGp hXp hMp (by linarith) hW hcap hentry
      hC₀l hWl hcapl hentryl hprofilel (Nat.cast_nonneg _)
      ((hstride t).trans (Real.exp_le_exp.mpr hMassl)) hτ
      (by simpa only [one_div] using hτP.trans (Real.exp_le_exp.mpr hMassl)) (hspatialSize t)
  obtain ⟨_, hξ1, _, hchoices⟩ := normalizedTupleSpatialChoices
    (N := PrincipalTupleIndex B (layerSamplerDegree I n)) (X := X) (m := m)
    selection hM hp hEtarget hmsp' hdimsp hGp hXp hMp
  obtain ⟨hδ, _, hmesh, hρ, hmeshSize, hρ8, hρshift, hρmove, hboundary, hsite⟩ :=
    hchoices (C₀ := C₀) (W := W) (L := (S.value : ℝ)) (Cg := cap)
      (Centry := allocatedPhysicalEntryBudget B U b S (fun _ => 0))
      (by linarith) hW (by exact_mod_cast S.positive) hcap hentry hD hWScale
  have hρshift' : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ := by
    simpa only [mul_assoc] using hρshift
  have hEplus : 0 ≤ Etarget + 2 := by linarith
  have heq : (Etarget + 2) + 1 = Etarget + 3 := by ring
  have hAccuracy' : allocatedCoefficientAccuracyLog m p ((Etarget + 2) + 1) ≤ Perr := by
    simpa only [heq] using hAccuracy
  have hlarge' := hlarge
  rw [← heq] at hlarge'
  obtain ⟨hmass, hnormal, hN, modulus, hmodulus, hrest⟩ :=
    hdata hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP hp hEplus
      hvarsp hIp hnp hJp hXp hCp hMp hD hPerr hAccuracy' hQ hnormdim
      poly hpoly hmem N stride hs hW hτ hξ hξ1 hρ hWScale hWP hξP hτP hstride
      hsize hrank hRank hspatial hρ8 hρshift' hbudget hC₀ hLC hWC hmeshSize
      hδ.le hρmove hmesh base cells hcells bases hbases bW
      hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge'
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hrest⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ := hrest
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hmass, hnormal, hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod,
    s, hsA, hi, hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  intro test htest
  exact allocatedRefinedTupleDifference_exp_bound B U b hR hσ S x rows X hM selection hx
    modulus s hsA stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh
    base cells hmass (physicalCubeEuclideanSample U d poly hmem) test cap Z
    hnormal.2.1.1 (hcompare test htest) hboundary (hsite modulus hmod)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedTestUniformBudgetedComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedTestUniformBudgetedTupleComparison (m dim : ℕ) :
    allocatedTestUniformBudgetedTupleStatement m dim true := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedTestUniformSpatiallyNormalizedTupleComparison m dim
  obtain ⟨bside, hbside, hside⟩ := exists_allocatedTupleSideThreshold_bound m
  let K := max Amass bside
  obtain ⟨a, ha, hcut⟩ := exists_allocatedUnifiedSamplingThreshold_bound m dim A K
  unfold allocatedTestUniformBudgetedTupleStatement
  refine ⟨A, a, hA, ha, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hactual B U b S x hP hG hL hM selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, ?_⟩
  intro hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ p Etarget hp hEtarget
    hvarsp hIp hnp hJp hXp hCp hMp hmsp ξ₀ hξ D hD Perr Pmass
    poly hpoly hmem N stride hs Rrank W τ hW hτ δ mesh
    hWScale hτP hstride hsize hrank hRank hbudget base cells hcells bases hbases
    Kcov _ bW Pc T hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge
    widths baseDensity Z
  obtain ⟨_, hPerr, hAccuracy, hQ0, hQ, hwidth, hPplus, hpQ, hEQ, hnorm⟩ :=
    allocatedUnifiedSamplingBudget_bounds m dim A hP hp hEtarget
  have hPPmass : P ≤ Pmass := by linarith
  have hnormdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Pmass := by
    calc
      _ = ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 1) * Fintype.card X := by
        simp only [Fintype.card_prod, Fintype.card_option, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ (p + 1) * p := mul_le_mul (add_le_add hvarsp le_rfl) hXp (Nat.cast_nonneg _) (by positivity)
      _ = p * (p + 1) := mul_comm _ _
      _ ≤ _ := hnorm
  have hWP : W ≤ Real.exp Pmass := by
    calc
      _ ≤ D * S.value := hWScale
      _ ≤ Real.exp p * Real.exp P := mul_le_mul hD hL (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (P + p) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr hPplus
  have hGp : (Fintype.card G : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans hvarsp
  have hNp : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedPrincipalIndex_card_le_variables (G := G) B)).trans hvarsp
  have hmsp' : ((m + 1 : ℕ) : ℝ) ≤ p := by push_cast at hmsp ⊢; linarith
  have hdimsp : ((dim + 1 : ℕ) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (by omega : dim + 1 ≤ m + 2)).trans hmsp
  have hqcard : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ p := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using hdimsp
  have hchoice := normalizedTupleSpatialChoices (N := PrincipalTupleIndex B (layerSamplerDegree I n))
    (X := X) (m := m) selection hM hp hEtarget hmsp' hdimsp hGp hXp hMp
  have hlog := (normalizedTuple_log_envelopes X (PrincipalTupleIndex B (layerSamplerDegree I n))
    selection hp hEtarget (le_refl (0 : ℝ)) hqcard hGp hNp hXp).1
  have hξP : ξ₀⁻¹ ≤ Real.exp Pmass :=
    hchoice.2.2.1.trans (Real.exp_le_exp.mpr (hlog.trans hwidth))
  have hcut' := hcut hP hp hEtarget
  have hmassCut : (Pmass + Amass) ^ Amass ≤ (P + p + Etarget + a) ^ a :=
    (shifted_power_self_mono hQ0 (by omega) (le_max_left Amass bside)).trans hcut'
  have hsideCut := hside B X selection hP hQ0 hp hEtarget hPPmass hpQ hEQ hvarsp hXp hqcard
  have hsideCut' : normalizedTupleSideLog X (PrincipalTupleIndex B (layerSamplerDegree I n))
      selection p Etarget (allocatedSpatialLateLog (G := G) B P Pmass) ≤
        (P + p + Etarget + a) ^ a :=
    hsideCut.trans ((shifted_power_self_mono hQ0 (by omega) (le_max_right Amass bside)).trans hcut')
  exact hdata hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP hp hEtarget
    hvarsp hIp hnp hJp hXp hCp hMp hmsp hD hPerr hAccuracy hQ hnormdim
    poly hpoly hmem N stride hs hW hτ hWScale hWP hξP hτP hstride
    (fun t => (Real.exp_le_exp.mpr hmassCut).trans (hsize t)) hrank
    ((Real.exp_le_exp.mpr hmassCut).trans hRank)
    (fun t => (Real.exp_le_exp.mpr hsideCut').trans (hsize t)) hbudget base cells hcells bases hbases
    bW hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedTestUniformCoarseJointComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def allocatedTestUniformJointStatement (m dim : ℕ) : Prop :=
    ∃ A a : ℕ, 2 ≤ A ∧ 2 ≤ a ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ v, Fintype (B v)] [∀ v, DecidableEq (B v)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {p Etarget T : ℝ} (_hp : 0 ≤ p) (_hE : 0 ≤ Etarget) (_hT : 0 ≤ T)
    (_hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (_hn : ∀ j, (n j : ℝ) ≤ p)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (_hRup : ∀ j, R j ≤ Real.exp p) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p)
    (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p) (_hmsp : ((m + 2 : ℕ) : ℝ) ≤ p),
    let P := allocatedChosenScaleBudget m p (Etarget + 1) T
    let Pc := allocatedComparisonDimension m p
    let L₀ := allocatedNormalizedInitialScale m p Pc (Etarget + 1) T
    ∃ S : LayerSamplerScale (G := G) B U b R σ,
      S = allocatedPrimitiveNormalizedScale B U b hR hσ p (Etarget + 1) T ∧
      (S.value : ℝ) ≤ Real.exp ((p + Etarget + T + a) ^ a) ∧
    ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
      {M : ℕ} (hM : 0 < M) (_hMp : (M : ℝ) ≤ Real.exp p)
      (selection : Fin dim ↪ G) (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
      (_hdim : dim ≤ m + 1),
    ∃ (d : ℕ) (hd : 0 < d), let : NeZero d := ⟨hd.ne'⟩
    (d : ℝ) ≤ Real.exp ((p + Etarget + T + a) ^ a) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let O := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
    let rows := fun j => (Subtype.val : O j → Finset (Fin dim))
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin dim) (j.val + 1) => ν j))
    ∃ g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
        EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin dim) (j.val + 1)) → ℝ,
      (∀ y, Continuous (g y)) ∧ (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) ξ) ∧ (∀ y, (∫ z, g y z ∂ξ) = 1) ∧
      (∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y)
          (fun j => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))) =
            realDensityMeasure ξ (g y)) ∧
        ((∀ y, physicalDensityProjection.{_, _, uX, 0} U
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) d density (g y)) ∧
          allocatedProjectedFourierData B U b S C V d g A P) ∧
      ∀ (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp p) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp p)
        {X : Type uX} [Fintype X] [DecidableEq X] (_hXp : (Fintype.card X : ℝ) ≤ p),
        let ξ₀ := normalizedTupleNarrowWidth X (PrincipalTupleIndex B (layerSamplerDegree I n))
          selection M p (Etarget + 1)
        let hξ := normalizedTupleNarrowWidth_pos X (PrincipalTupleIndex B (layerSamplerDegree I n))
          selection M p (Etarget + 1)
        let W : ℝ := Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ)
        let hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        let Pmass := allocatedUnifiedSamplingBudget m dim A P p (Etarget + 1)
        ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
        (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
        (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
        (c : ∀ j, U j)
        (_hc : coefficientConstantCenter U center =
          -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
            (constantCoefficientArray U (fun s => c s.1))))
        (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
        {Rrank τ : ℝ} (hτ : 0 < τ),
        let δ := normalizedTupleRadius X selection M p (Etarget + 1) W
        let mesh := δ / 4
        ∀ (_hτp : 1 / τ ≤ Real.exp p) (_hstrideT : ∀ t, (stride t : ℝ) ≤ Real.exp T)
        (_hsize : ∀ t, Real.exp ((p + Etarget + T + a) ^ a) ≤ (N t : ℝ))
        (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (poly j))
        (_hRank : Real.exp ((p + Etarget + T + a) ^ a) ≤ Rrank)
        (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
        (_hcells : cells.Nonempty) (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty)
        {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
        (bW : ∀ j, Basis (Kcov j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))),
        let centeredPoly := fun j => subtractConstant (c j).val (poly j)
        let centeredMem := fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)
        let widths := narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ₀ N
        let baseDensity := jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ poly hmem center
        let Z := selectedJointDensityMass bases stride cells widths baseDensity
        ∃ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z)
          (hN : ∀ t, 0 < N t) (hZ : 0 < Z),
        let hwidths := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
        let whole := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
        let law := whole.prod (selectedJointFiniteLaw bases _hbases stride cells widths hwidths
          hmass baseDensity (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ poly hmem center) hZ)
        (|Z - 1| ≤ Real.exp (-Pmass) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ Z⁻¹ ≤ 2) ∧
        ∃ reference : (X → ℤ) → ((X → (Unit ⊕ Fin dim) → ℤ) → ℂ) → ℂ,
        (∀ base, allocatedRefinedReferenceFunctional (τ := τ) (ξ := ξ₀) B U b hR hσ S x rows X
          hM selection hx stride hb o bW d N hW mesh base cells
          (physicalCubeEuclideanSample U d centeredPoly centeredMem) Z Pc T (reference base)) ∧
        ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ s v, ‖test s v‖ ≤ 1),
        (∀ base, ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ
          base cells hmass (physicalCubeSiteTest test) Z centeredPoly centeredMem -
            reference base (physicalCubeSiteTest test)‖ ≤ Real.exp (-Etarget)) ∧
        ‖law.complexMean (fun z => physicalCubeSiteTest test (physicalCubeRootDifferences
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z.1)
          (allocatedPhysicalCubeDirections B U b S x z.1) z.2.1.val z.2.2.val)) -
            (𝔼 base ∈ bases, reference base (physicalCubeSiteTest test))‖ ≤ Real.exp (-Etarget)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedTestUniformChosenScaleTupleComparison (m dim : ℕ) :
    allocatedTestUniformChosenScaleTupleStatement m dim true := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedTestUniformBudgetedTupleComparison m dim
  obtain ⟨a, ha, hcut⟩ := exists_allocatedChosenThreshold_bound m A Amass
  unfold allocatedTestUniformChosenScaleTupleStatement
  refine ⟨A, a, hA, ha, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ hR hσ p Etarget T hp hE hT
    hvars hI hn hJ hRup hRi hσi hmsp P Pc
  let S := allocatedPrimitiveNormalizedScale (G := G) B U b hR hσ p Etarget T
  obtain ⟨hP, hpP, _, hTP, hPcP, hLogP⟩ := allocatedChosenScaleBudget_bounds m hp hE hT
  have hL : (S.value : ℝ) ≤ Real.exp P :=
    (allocatedPrimitiveNormalizedScale_upper B U b hR hσ hp hE hT hvars hn hRi hσi).trans
      (Real.exp_le_exp.mpr hLogP)
  obtain ⟨hPS, hDS, hNS⟩ := hcut hp hE hT
  refine ⟨S, rfl, hL.trans (Real.exp_le_exp.mpr hPS), ?_⟩
  intro x M hM hMp selection hx hdim
  have hGP : (Fintype.card G : ℝ) ≤ P :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans (hvars.trans hpP)
  obtain ⟨d, hd, hdb, hconstruct⟩ := hactual B U b S x hP hGP hL hM selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb.trans (Real.exp_le_exp.mpr hDS), ?_⟩
  intro _ _ _ _ _ hb o C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, ?_⟩
  intro hCp hVp X _ _ hXp ξ₀ hξ W hW Pmass poly hpoly hmem N stride hs Rrank τ hτ
    δ mesh hτp hstrideT hsize hrank hRank base cells hcells bases hbases Kcov _ bW
    widths baseDensity Z
  obtain ⟨hPc, hpPc, hcountc⟩ := allocatedNormalizedCoefficientInput B hp hvars
  obtain ⟨_, _, _, _, hcountDim, _, _, _, hprofile⟩ := allocatedComparisonDimension_bounds m hp
  have hcount (j : Fin m) :
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P :=
    (boundedCoefficientExponent_card_le_geometricSiteBudget m 0
      (Nat.succ_le_of_lt j.isLt) hp hvars).trans (hcountDim.trans hPcP)
  have hmP : (m : ℝ) ≤ P := by
    have hmp : (m : ℝ) ≤ p := by push_cast at hmsp; linarith
    exact hmp.trans hpP
  have hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P :=
    (probabilityProfileLipschitz_le_comparisonProfileBound.trans (hprofile.trans hPcP)).trans
      (by linarith [Real.add_one_le_exp P])
  obtain ⟨_, hPerr, _, _, _, _, hPplus, hpMass, _, _⟩ :=
    allocatedUnifiedSamplingBudget_bounds m dim A hP hp hE
  have hPMass : P ≤ Pmass := by linarith
  have hDMass : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p :=
    hvars.trans (by linarith [Real.add_one_le_exp p])
  have hWScale : W ≤ (Fintype.card (LayerSamplerVariables G I n B) : ℝ) * S.value := le_rfl
  have hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W := by
    dsimp only [W, allocatedPhysicalRootBudget]
    simp
  have hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B (Fin dim) O Pc
      (allocatedCoefficientAccuracyLog m p (Etarget + 3))
      ((m + 1 : ℕ) * Pc + Fintype.card X * T)) ≤ S.value :=
    allocatedPrimitiveNormalizedScale_ready B U b hR hσ rows
      (by simpa only [Fintype.card_fin] using hdim) (fun _ => Subtype.val_injective) X
      hp hE hT hvars hI hn hXp
  exact hdata hmP (hvars.trans hpP)
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hpP))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hpP)) hcount
    (fun j => (hI j).trans hpP) (fun j => (hn j).trans hpP) (fun j => (hJ j).trans hpP)
    hAP (fun j => (hCp j).trans (Real.exp_le_exp.mpr hpP))
    (fun j => (hVp j).trans (Real.exp_le_exp.mpr hpP)) hp hE hvars hI hn hJ hXp hCp hMp hmsp
    hDMass poly hpoly hmem N stride hs hW hτ hWScale
    (hτp.trans (Real.exp_le_exp.mpr hpMass))
    (fun t => (hstrideT t).trans (Real.exp_le_exp.mpr (hTP.trans hPMass)))
    (fun t => (Real.exp_le_exp.mpr hNS).trans (hsize t)) hrank
    ((Real.exp_le_exp.mpr hNS).trans hRank) hbudget base cells hcells bases hbases bW
    hPc (hPcP.trans hPerr) hT (hMp.trans (Real.exp_le_exp.mpr hpPc))
    (fun j => (hRup j).trans (Real.exp_le_exp.mpr hpPc))
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hpPc))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hpPc)) hcountc hstrideT hlarge

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedTestUniformOriginalChosenTupleComparison (m dim : ℕ) :
    allocatedTestUniformOriginalChosenTupleStatement m dim := by
  obtain ⟨A, Atuple, hA, hAtuple, hcomparison⟩ := allocatedTestUniformChosenScaleTupleComparison m dim
  obtain ⟨Aproj, _, hprojection⟩ := exists_allocated_uniform_mixture_projection m dim
  obtain ⟨a₀, ha₀, hcut⟩ := exists_allocatedOriginalThreshold_bound m dim A Aproj Atuple (by omega)
  let a := a₀ + 2
  unfold allocatedTestUniformOriginalChosenTupleStatement
  refine ⟨A, a, hA, by dsimp [a]; omega, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ hR hσ p Etarget T hp hE hT
    hvars hI hn hJ hRup hRi hσi hmsp P Pc
  let Ew := Etarget + 1
  have hEw : 0 ≤ Ew := by dsimp [Ew]; linarith
  have hworkBound : (p + Ew + T + a₀) ^ a₀ ≤ (p + Etarget + T + a) ^ a := by
    have hbase : p + Ew + T + a₀ ≤ p + Etarget + T + a := by
      dsimp [Ew, a]
      push_cast
      linarith
    have hone : 1 ≤ p + Etarget + T + a := by
      dsimp [a]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) a₀]
    exact (pow_le_pow_left₀ (by positivity) hbase a₀).trans
      (pow_le_pow_right₀ hone (by dsimp [a]; omega))
  obtain ⟨hprojCut, htupleCut⟩ := hcut hp hEw hT
  have hprojFinal := hprojCut.trans hworkBound
  have htupleFinal := htupleCut.trans hworkBound
  obtain ⟨hP, hpP, _, hTP, hPcP, hLogP⟩ := allocatedChosenScaleBudget_bounds m hp hEw hT
  obtain ⟨S, hS, hSbound, hkernel⟩ := hcomparison B U b hR hσ hp hEw hT
    hvars hI hn hJ hRup hRi hσi hmsp
  have hL : (S.value : ℝ) ≤ Real.exp P := by
    rw [hS]
    exact (allocatedPrimitiveNormalizedScale_upper B U b hR hσ hp hEw hT hvars hn hRi hσi).trans
      (Real.exp_le_exp.mpr hLogP)
  refine ⟨S, hS, hSbound.trans (Real.exp_le_exp.mpr htupleFinal), ?_⟩
  intro x M hM hMp selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hkernel x hM hMp selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb.trans (Real.exp_le_exp.mpr htupleFinal), ?_⟩
  intro _ _ _ _ _ hb o C Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hgproj, hdata⟩ :=
    hconstruct hb o C Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hgproj, ?_⟩
  intro hCp hVp X _ _ hXp ξ₀ hξ W hW Pmass poly hpoly hmem N stride hs Rrank τ hτ
    δ mesh hτp hstrideT hsize hrank hRank base cells hcells bases hbases Kcov _ bW
    widths baseDensity Z
  obtain ⟨hmass, hnormal, hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod,
    s, hsA, hi, hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ :=
    hdata hCp hVp hXp poly hpoly hmem N stride hs hτ hτp hstrideT
      (fun t => (Real.exp_le_exp.mpr htupleFinal).trans (hsize t)) hrank
      ((Real.exp_le_exp.mpr htupleFinal).trans hRank) base cells hcells bases hbases
      bW
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hmass, hnormal, hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod,
    s, hsA, hi, hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  intro test htest
  have hcompare := hcompare (physicalCubeSiteTest test)
    (fun v => physicalCubeSiteTest_norm_le test htest v)
  let Pmix := allocatedOriginalProjectionBudget m dim A p Ew T
  obtain ⟨hPmix, hQmix, hPmixP, hEmix⟩ := allocatedOriginalProjectionBudget_bounds m dim A hp hEw hT
  obtain ⟨_, _, _, hQ, _, hwidth, hPplus, hpQ, _, hnorm⟩ :=
    allocatedUnifiedSamplingBudget_bounds m dim A hP hp hEw
  have hpMix : p ≤ Pmix := hpP.trans hPmixP
  have hTMix : T ≤ Pmix := hTP.trans hPmixP
  have hexp := Real.exp_le_exp.mpr hpMix
  have hmMix : (m : ℝ) ≤ Pmix := by
    have hmp : (m : ℝ) ≤ p := by push_cast at hmsp; linarith
    exact hmp.trans hpMix
  obtain ⟨_, _, _, _, hcountDim, _, _, _, hprofile⟩ := allocatedComparisonDimension_bounds m hp
  have hcount (j : Fin m) :
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Pmix :=
    (boundedCoefficientExponent_card_le_geometricSiteBudget m 0
      (Nat.succ_le_of_lt j.isLt) hp hvars).trans (hcountDim.trans (hPcP.trans hPmixP))
  have hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pmix :=
    (probabilityProfileLipschitz_le_comparisonProfileBound.trans
      (hprofile.trans (hPcP.trans hPmixP))).trans (by linarith [Real.add_one_le_exp Pmix])
  have hnormdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Pmix := by
    calc
      _ = ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 1) * Fintype.card X := by
        simp only [Fintype.card_prod, Fintype.card_option, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ (p + 1) * p := mul_le_mul (add_le_add hvars le_rfl) hXp (Nat.cast_nonneg _) (by positivity)
      _ = p * (p + 1) := mul_comm _ _
      _ ≤ Pmix := hnorm.trans hQmix
  have hD : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p :=
    hvars.trans (by linarith [Real.add_one_le_exp p])
  have hWP : W ≤ Real.exp Pmix := by
    calc
      _ ≤ Real.exp p * Real.exp P := mul_le_mul hD hL (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (P + p) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr (hPplus.trans hQmix)
  have hroot : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W := by
    dsimp only [W, allocatedPhysicalRootBudget]
    simp
  have hGp : (Fintype.card G : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans hvars
  have hNp : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedPrincipalIndex_card_le_variables (G := G) B)).trans hvars
  have hmsp' : ((m + 1 : ℕ) : ℝ) ≤ p := by push_cast at hmsp ⊢; linarith
  have hdimsp : ((dim + 1 : ℕ) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (by omega : dim + 1 ≤ m + 2)).trans hmsp
  have hqcard : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ p := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using hdimsp
  have hchoice := normalizedTupleSpatialChoices (N := PrincipalTupleIndex B (layerSamplerDegree I n))
    (X := X) (m := m) selection hM hp hEw hmsp' hdimsp hGp hXp hMp
  have hlog := (normalizedTuple_log_envelopes X (PrincipalTupleIndex B (layerSamplerDegree I n))
    selection hp hEw (le_refl (0 : ℝ)) hqcard hGp hNp hXp).1
  have hξP : ξ₀⁻¹ ≤ Real.exp Pmix :=
    hchoice.2.2.1.trans (Real.exp_le_exp.mpr (hlog.trans (hwidth.trans hQmix)))
  have hsmall₀ := allocatedPhysicalChartRadius_density_small (G := G) B (Fin dim) Cinv R
    hCinv (fun j => (hR j).le) hsmall
  let η := Real.exp (-(Etarget + 4))
  have hη : 0 < η := Real.exp_pos _
  have hηP : η⁻¹ ≤ Real.exp Pmix := by
    dsimp only [η]
    rw [Real.exp_neg, inv_inv]
    apply Real.exp_le_exp.mpr
    dsimp only [Ew] at hEmix
    linarith
  have hfirst := hprojection B U b S (fun _ => 0) x hb o hR hσ C Vcap hC hV hσ1
    Cinv hCinv hchart hsmall₀ hPmix (hvars.trans hpMix) hW hroot hWP
    (hL.trans (Real.exp_le_exp.mpr hPmixP)) hmMix
    (fun j => (hRi j).trans hexp) (fun j => (hσi j).trans hexp) hcount
    (fun j => (hI j).trans hpMix) (fun j => (hn j).trans hpMix) (fun j => (hJ j).trans hpMix)
    hAP (fun j => (hCp j).trans hexp) (fun j => (hVp j).trans hexp) hx.2 (hXp.trans hpMix) hnormdim
    poly hpoly hmem base stride hs (fun t => (hstrideT t).trans (Real.exp_le_exp.mpr hTMix))
    hτ (by simpa only [one_div] using hτp.trans hexp) hξ hchoice.2.1 hξP hη hηP
    N (fun t => (Real.exp_le_exp.mpr hprojFinal).trans (hsize t)) hrank
    ((Real.exp_le_exp.mpr hprojFinal).trans hRank) test htest cells hcells d g hgproj.1 hη hηP
    hnormal.2.2.1 (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass
  have hsource :
      ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ base cells hmass
          (physicalCubeSiteTest test) Z poly hmem -
        allocatedProjectedTupleSource B U b S x X stride g N hN hW hτ hξ base cells hmass
          (physicalCubeEuclideanSample U d poly hmem) (physicalCubeSiteTest test) Z‖ ≤
        (2 * Real.exp (-(Etarget + 4)) + Real.exp (-(Etarget + 4))) / Z := by
    simpa only [allocatedOriginalTupleSource, allocatedProjectedTupleSource, physicalCubePositiveTest] using hfirst
  exact allocatedOriginalTupleDifference_exp_bound B U b hR hσ S x rows X hM selection hx modulus s hsA
    stride reference residue hb o bW d g N hN hW hτ hξ mesh base cells hmass
    (physicalCubeEuclideanSample U d poly hmem) (physicalCubeSiteTest test) Z poly hmem
    hnormal.2.1.1 hsource hcompare

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedTestUniformCenteredChosenTupleComparison (m dim : ℕ) :
    allocatedTestUniformCenteredChosenTupleStatement m dim := by
  obtain ⟨A, a, hA, ha, hcomparison⟩ := allocatedTestUniformOriginalChosenTupleComparison m dim
  unfold allocatedTestUniformCenteredChosenTupleStatement
  refine ⟨A, a, hA, ha, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ hR hσ p Etarget T hp hE hT
    hvars hI hn hJ hRup hRi hσi hmsp P Pc L₀
  obtain ⟨S, hS, hSbound, hkernel⟩ := hcomparison B U b hR hσ hp hE hT
    hvars hI hn hJ hRup hRi hσi hmsp
  have hselected : S = selectedLayerSamplerScale B U b R σ hR hσ L₀ := hS
  refine ⟨S, hS, hSbound, ?_⟩
  intro x M hM hMp selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hkernel x hM hMp selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o C Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hgproj, hdata⟩ :=
    hconstruct hb o C Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hgproj, ?_⟩
  intro hCp hVp X _ _ hXp ξ₀ hξ W hW Pmass poly hpoly hmem center c hc N stride hs Rrank τ hτ
    δ mesh hτp hstrideT hsize hrank hRank base cells hcells bases hbases Kcov _ bW
    centeredPoly centeredMem widths baseDensity Z
  have hpoly' (j : Fin m) : DegreeLE (1 : X → ℕ) (j.val + 1) (centeredPoly j) :=
    (hpoly j).subtractConstant (c j).val
  have hrank' (j : Fin m) :
      HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (centeredPoly j) :=
    (hasLayerSamplingRank_subtractConstant_iff (Nat.zero_lt_succ _) _ _ (U j)
      (c j).val (poly j)).mpr (hrank j)
  have hdensity : (fun (a : X → ℤ) z => density (affineSampleCoefficientTorus U
      (fun j => translate (fun t => (a t : ℝ)) (centeredPoly j))
      (fun j => coefficients_translate_mem (U j) (fun t => (a t : ℝ))
        (centeredPoly j) (centeredMem j)) (fun k t => (z (k, t) : ℝ)))) = baseDensity := by
    funext a z
    exact allocatedJointDensity_subtractConstant B U b hb o R σ hR hσ L₀ S hselected
      poly hmem center c hc a z
  have hnormalizer := congrArg (selectedJointDensityMass bases stride cells widths) hdensity
  obtain ⟨hmass, hnormal, hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod,
    s, hsA, hi, hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ :=
    hdata hCp hVp hXp centeredPoly hpoly' centeredMem N stride hs hτ hτp hstrideT
      hsize hrank' hRank base cells hcells bases hbases bW
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  rw [hnormalizer] at hnormal hcompare
  exact ⟨hmass, hnormal, hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod,
    s, hsA, hi, hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedTestUniformJointComparison (m dim : ℕ) :
    allocatedTestUniformJointStatement m dim := by
  obtain ⟨A, a, hA, ha, hcomparison⟩ := allocatedTestUniformCenteredChosenTupleComparison m dim
  unfold allocatedTestUniformJointStatement
  refine ⟨A, a, hA, ha, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ hR hσ p Etarget T hp hE hT
    hvars hI hn hJ hRup hRi hσi hmsp P Pc L₀
  obtain ⟨S, hS, hSbound, hkernel⟩ := hcomparison B U b hR hσ hp hE hT
    hvars hI hn hJ hRup hRi hσi hmsp
  have hselected : S = selectedLayerSamplerScale B U b R σ hR hσ L₀ := hS
  refine ⟨S, hS, hSbound, ?_⟩
  intro x M hM hMp selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hkernel x hM hMp selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o C Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hgproj, hdata⟩ :=
    hconstruct hb o C Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hgproj, ?_⟩
  intro hCp hVp X _ _ hXp ξ₀ hξ W hW Pmass poly hpoly hmem center c hc N stride hs Rrank τ hτ
    δ mesh hτp hstrideT hsize hrank hRank cells hcells bases hbases Kcov _ bW
    centeredPoly centeredMem widths baseDensity Z
  have hbase (base : X → ℤ) := hdata hCp hVp hXp poly hpoly hmem center c hc N stride hs hτ
    hτp hstrideT hsize hrank hRank base cells hcells bases hbases bW
  obtain ⟨hmass, hnormal, hN, hrest⟩ := hbase (fun _ => 0)
  have hZ : 0 < Z := hnormal.2.2.1
  let source := fun base test => allocatedOriginalTupleSource B U b hR hσ S x X stride hb o
    N hN hW hτ hξ base cells hmass test Z centeredPoly centeredMem
  let represents := fun base functional => allocatedRefinedReferenceFunctional (τ := τ) (ξ := ξ₀)
    B U b hR hσ S x rows X hM selection hx stride hb o bW d N hW mesh base cells
    (physicalCubeEuclideanSample U d centeredPoly centeredMem) Z Pc T functional
  have hperBase (base : X → ℤ) :
      ∃ functional : ((X → (Unit ⊕ Fin dim) → ℤ) → ℂ) → ℂ,
        represents base functional ∧
        ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ), (∀ s v, ‖test s v‖ ≤ 1) →
          ‖source base (physicalCubeSiteTest test) - functional (physicalCubeSiteTest test)‖ ≤
            Real.exp (-Etarget) := by
    obtain ⟨hmass', _, hN', modulus, hmodulus, hmod, hspatialPeriod, hperiod,
      s, hsA, hi, hRefined, hdiv, hbound, hlengths, tupleRef, residue, href, hr, hcompare⟩ := hbase base
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
    let functional := fun test => allocatedRefinedTupleReference (τ := τ) (ξ := ξ₀)
      B U b hR hσ S x rows X hM selection hx modulus s hsA stride tupleRef residue hb o bW d N hW
      mesh base cells (physicalCubeEuclideanSample U d centeredPoly centeredMem) test Z
    refine ⟨functional, ?_, ?_⟩
    · exact ⟨modulus, hmodulus, hmod, hspatialPeriod, hperiod, s, hsA, hi,
        hRefined, hdiv, hbound, hlengths, tupleRef, residue, href, hr, fun _ => rfl⟩
    · intro test htest
      exact hcompare test htest
  choose reference hrep herror using hperBase
  refine ⟨hmass, hN, hZ, ⟨hnormal.1, hnormal.2.1, hnormal.2.2.2⟩, reference, hrep, ?_⟩
  intro test htest
  refine ⟨fun base => herror base test htest, ?_⟩
  exact allocatedCenteredJointSource_comparison B U b hR hσ S L₀ hselected x X hb o
    poly hmem center c hc N hN hW hτ hξ stride cells bases hbases hmass hZ
    (physicalCubeSiteTest test) (fun base => reference base (physicalCubeSiteTest test))
    (fun base _ => herror base test htest)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedTestUniformCoarseJointComparison (m dim : ℕ) :
    allocatedTestUniformCoarseJointStatement m dim := by
  obtain ⟨A, afine, hA, hafine, hcomparison⟩ := allocatedTestUniformJointComparison m dim
  obtain ⟨acoarse, hacoarse, hcoarsen⟩ := exists_allocated_chosen_functional_coarsening m dim A
  let afinal := max (afine+1) (acoarse+2)
  have hafinal : 2 ≤ afinal := by dsimp [afinal]; omega
  unfold allocatedTestUniformCoarseJointStatement
  refine ⟨A, afinal, hA, hafinal, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ hR hσ p Etarget T hp hE hT
    hvars hI hn hJ hRup hRi hσi hmsp P Pc L₀
  have hE1 : 0 ≤ Etarget+1 := by linarith
  have hE2 : 0 ≤ Etarget+2 := by linarith
  have hshift1 : afine+1 ≤ afinal := le_max_left _ _
  have hshift2 : acoarse+2 ≤ afinal := le_max_right _ _
  have hshift1R : (afine : ℝ)+1 ≤ afinal := by exact_mod_cast hshift1
  have hshift2R : (acoarse : ℝ)+2 ≤ afinal := by exact_mod_cast hshift2
  have hbase1 : (1 : ℝ) ≤ p+Etarget+T+afinal := by
    have h : (2 : ℝ) ≤ afinal := by exact_mod_cast hafinal
    linarith
  have hcutFine : (p+(Etarget+1)+T+afine)^afine ≤ (p+Etarget+T+afinal)^afinal := by
    calc
      _ ≤ (p+Etarget+T+afinal)^afine := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ hbase1 (by omega)
  have hcutCoarse : (p+(Etarget+2)+T+acoarse)^acoarse ≤ (p+Etarget+T+afinal)^afinal := by
    calc
      _ ≤ (p+Etarget+T+afinal)^acoarse := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ hbase1 (by omega)
  have hraw := hcomparison B U b hR hσ hp hE1 hT hvars hI hn hJ hRup hRi hσi hmsp
  have heq : Etarget+1+1 = Etarget+2 := by ring
  simp only [heq] at hraw
  obtain ⟨S, hS, hSbound, hkernel⟩ := hraw
  have hselected : S = selectedLayerSamplerScale B U b R σ hR hσ L₀ := hS
  refine ⟨S, hS, hSbound.trans (Real.exp_le_exp.mpr hcutFine), ?_⟩
  intro x M hM hMp selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hkernel x hM hMp selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb.trans (Real.exp_le_exp.mpr hcutFine), ?_⟩
  intro _ _ _ _ _ hb o C Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hgproj, hdata⟩ :=
    hconstruct hb o C Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hgproj, ?_⟩
  intro hCp hVp X _ _ hXp ξ₀ hξ W hW Pmass poly hpoly hmem center c hc N stride hs Rrank τ hτ
    mesh hτp hstrideT hsize hrank hRank cells hcells bases hbases Kcov _ bW
    centeredPoly centeredMem widths baseDensity Z
  obtain ⟨hmass, hN, hZ, hnormal, reference, hrep, herror⟩ :=
    hdata hCp hVp hXp poly hpoly hmem center c hc N stride hs hτ hτp hstrideT
      (fun t => (Real.exp_le_exp.mpr hcutFine).trans (hsize t)) hrank
      ((Real.exp_le_exp.mpr hcutFine).trans hRank) cells hcells bases hbases bW
  have hpoly' (j : Fin m) : DegreeLE (1 : X → ℕ) (j.val+1) (centeredPoly j) :=
    (hpoly j).subtractConstant (c j).val
  have hrank' (j : Fin m) :
      HasLayerSamplingRank (j.val+1) (fun t => (N t : ℝ)) Rrank (U j) (centeredPoly j) :=
    (hasLayerSamplingRank_subtractConstant_iff (Nat.zero_lt_succ _) _ _ (U j)
      (c j).val (poly j)).mpr (hrank j)
  have hmB : ((m+1 : ℕ) : ℝ) ≤ p := by push_cast at hmsp ⊢; linarith
  have hdimB : ((dim+1 : ℕ) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (by omega : dim+1 ≤ m+2)).trans hmsp
  let _ : CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U) :=
    coefficientTorus_compact_of_lattice U
  have hcoarse (base : X → ℤ) := hcoarsen B U b hR hσ S x hb o bW d C Vcap hp hE2 hT hS
    hC hV ν stride hs hM selection hx (by simpa only [Fintype.card_fin] using hdim)
    hmB hdimB hvars hI hn hJ hXp hMp hCp hVp hRup hRi hσi N hN hW hτ base cells hmass
    centeredPoly hpoly' centeredMem hτp hstrideT
    (fun t => (Real.exp_le_exp.mpr hcutCoarse).trans (hsize t)) hrank'
    ((Real.exp_le_exp.mpr hcutCoarse).trans hRank) Cinv hCinv hchart hsmall μ g hgc
    (fun y z => (hgb y z).1) hglaw hgi hgm hgproj.2 hσ1 hZ hnormal.2.2 rfl (reference base) (hrep base)
  choose coarse hsite hclose using hcoarse
  have hsmallError : Real.exp (-(Etarget+1)) + normalizedSpatialShare (Etarget+2)/2 ≤
      Real.exp (-Etarget) := by
    have hs : normalizedSpatialShare (Etarget+2)/2 ≤ Real.exp (-(Etarget+1)) := by
      change Real.exp (-((Etarget+2)+2))/2 ≤ _
      exact (half_le_self (Real.exp_nonneg _)).trans (Real.exp_le_exp.mpr (by linarith))
    calc
      _ ≤ 2 * Real.exp (-(Etarget+1)) := by linarith
      _ ≤ Real.exp 1 * Real.exp (-(Etarget+1)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hmass, hN, hZ, hnormal, coarse, hsite, ?_⟩
  intro test htest
  have hbase (base : X → ℤ) :
      ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ
        base cells hmass (physicalCubeSiteTest test) Z centeredPoly centeredMem - coarse base test‖ ≤
        Real.exp (-Etarget) :=
    ((norm_sub_le_norm_sub_add_norm_sub _ (reference base (physicalCubeSiteTest test)) _).trans
      (add_le_add ((herror test htest).1 base) (hclose base test htest))).trans hsmallError
  refine ⟨hbase, ?_⟩
  exact allocatedCenteredJointSource_comparison B U b hR hσ S L₀ hselected x X hb o
    poly hmem center c hc N hN hW hτ hξ stride cells bases hbases hmass hZ
    (physicalCubeSiteTest test) (fun base => coarse base test) (fun base _ => hbase base)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedAveragedCoarseKernelComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem character_root_power_cancel_le {a C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    {n k : ℕ} (hn : 0 < n) (hk : n * (n + 2) ≤ k) :
    a ^ n * (C / a ^ (1 / (n : ℝ))) ^ k ≤ C ^ k / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < a ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hr1 : 1 ≤ a ^ (1 / (n : ℝ)) :=
    Real.one_le_rpow ha (by positivity)
  have hi1 : 1 / a ^ (1 / (n : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ hr0).mpr
    simpa using hr1
  have hpow := pow_le_pow_of_le_one (le_of_lt (one_div_pos.mpr hr0)) hi1 hk
  calc
    _ = C ^ k * (a ^ n * (1 / a ^ (1 / (n : ℝ))) ^ k) := by
      rw [div_eq_mul_one_div, mul_pow]
      ring
    _ ≤ C ^ k * (a ^ n * (1 / a ^ (1 / (n : ℝ))) ^ (n * (n + 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (pow_nonneg ha0.le _))
        (pow_nonneg hC _)
    _ = C ^ k / a ^ 2 := by
      rw [character_root_power_cancel a 1 ha0 n hn]
      simp only [one_pow]
      ring

theorem finite_character_reciprocal_tail_of_le (B R n k : ℕ)
    (hB : 0 < B) (hn : 0 < n) (hk : n * (n + 2) ≤ k)
    (C : ℝ) (hC : 0 ≤ C) :
    (∑ a : Fin R, if B < a.val + 1 then
      ((a.val + 1 : ℕ) : ℝ) ^ n *
        (C / ((a.val + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ k else 0) ≤
      C ^ k / (B : ℝ) := by
  calc
    _ ≤ C ^ k * ∑ a : Fin R,
        if B < a.val + 1 then 1 / ((a.val + 1 : ℕ) : ℝ) ^ 2 else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      split_ifs with h
      · simpa only [one_div, div_eq_mul_inv, one_mul] using
          character_root_power_cancel_le (a := ((a.val + 1 : ℕ) : ℝ))
            (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le a.val)) hC hn hk
      · simp
    _ ≤ C ^ k / (B : ℝ) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (finite_positiveOrder_reciprocal_tail B R hB)
        (pow_nonneg hC _)

theorem largeCokernel_reciprocal_probability_le_of_card_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (column : ∀ j, Ω j → I → ℤ)
    (B R : ℕ) (hB : 0 < B) (C : ℝ) (hC : 0 ≤ C)
    (hJ : Fintype.card I * (Fintype.card I + 2) ≤ Fintype.card J)
    (hsingle : ∀ (a : ℕ), B < a → a ≤ R → ∀ χ : AddChar (I → ℤ) ℂ,
      orderOf χ = a → ∀ j, (p j).eventProbability (fun x => χ (column j x) = 1) ≤
        C / (a : ℝ) ^ (1 / (Fintype.card I : ℝ))) :
    (FiniteProbabilityWeights.pi p).eventProbability (largeCokernelEvent column B R) ≤
      C ^ Fintype.card J / (B : ℝ) := by
  have h := largeCokernel_probability_le p column B R
    (fun a => C / (a : ℝ) ^ (1 / (Fintype.card I : ℝ)))
    (fun a => div_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg a) _)) hsingle
  exact h.trans (finite_character_reciprocal_tail_of_le B R (Fintype.card I) (Fintype.card J)
    hB Fintype.card_pos hJ C hC)

theorem boxCokernel_probability_le_of_card_le {I J K : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    (e : I → K) (he : Function.Injective e) (lo hi : J → ℤ) (hlen : ∀ j, lo j < hi j)
    (p : ∀ j, FiniteProbabilityWeights (K → Finset.Ico (lo j) (hi j)))
    (B R : ℕ) (hB : 0 < B) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hJ : Fintype.card I * (Fintype.card I + 2) ≤ Fintype.card J)
    (hw : ∀ j x, (p j).weight x ≤
      C * (Fintype.card (K → Finset.Ico (lo j) (hi j)) : ℝ)⁻¹)
    (hscale : ∀ j, (R : ℝ) ^ (1 / (Fintype.card I : ℝ)) ≤
      D * ((hi j - lo j : ℤ) : ℝ)) :
    (FiniteProbabilityWeights.pi p).eventProbability
        (largeCokernelEvent (fun _j x i => (x (e i) : ℤ)) B R) ≤
      (C * (1 + D)) ^ Fintype.card J / (B : ℝ) := by
  apply largeCokernel_reciprocal_probability_le_of_card_le p _ B R hB (C * (1 + D))
    (mul_nonneg hC (by positivity)) hJ
  intro a haB haR χ hχ j
  have ha : 0 < a := by omega
  have hχpos : 0 < orderOf χ := by omega
  have h := integerBox_character_probability_le e he (lo j) (hi j) (hlen j)
    (p j) C hC (hw j) χ hχpos
  rw [hχ] at h
  apply h.trans
  apply reciprocal_interval_error_absorb _ _ C D
    (Real.rpow_pos_of_pos (by exact_mod_cast ha) _) (by exact_mod_cast sub_pos.mpr (hlen j)) hC
  exact (Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast haR) (by positivity)).trans
    (hscale j)

theorem scalarCube_largeCokernel_probability_le_of_card_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (L B : ℕ) (hL : 0 < L) (hsize : Fintype.card I + 1 ≤ L) (hB : 0 < B)
    (hJ : Fintype.card I * (Fintype.card I + 2) ≤ Fintype.card J) :
    (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
        (scalarCubeLargeCokernelEvent B) ≤
      (integerScalarCubeDensityCap I * (1 + ((Fintype.card I).factorial : ℝ))) ^
        Fintype.card J / (B : ℝ) := by
  let R := (Fintype.card I).factorial * L ^ Fintype.card I
  have hbound := boxCokernel_probability_le_of_card_le
    (I := I) (J := J) (K := Option I) Option.some (Option.some_injective I)
    (fun _ => -(L : ℤ)) (fun _ => (L : ℤ)) (fun _ => by omega)
    (fun _ => integerScalarCubeWeights I L hL) B R hB
    (integerScalarCubeDensityCap I) ((Fintype.card I).factorial : ℝ)
    (integerScalarCubeDensityCap_pos I).le (Nat.cast_nonneg _) hJ
    (fun _ x => integerScalarCubeWeights_weight_le I L hL hsize x) (fun _ => ?_)
  · apply (FiniteProbabilityWeights.eventProbability_mono _ _ _ ?_).trans hbound
    intro x hx
    apply nonzeroMinor_largeCokernelEvent _ x B L _ hx.1 hx.2
    intro i j
    have h := Finset.mem_Ico.mp (x j (some i)).property
    have ha : |(x j (some i) : ℤ)| ≤ (L : ℤ) := abs_le.mpr ⟨h.1, h.2.le⟩
    have hn : (((x j (some i) : ℤ).natAbs : ℕ) : ℤ) ≤ (L : ℤ) := by
      simpa only [Int.natCast_natAbs] using ha
    exact_mod_cast hn
  · have h := nat_monomial_root_le (Fintype.card I) (Fintype.card I).factorial L
      Fintype.card_pos (Nat.factorial_pos _)
    apply h.trans
    push_cast
    nlinarith [show (0 : ℝ) ≤ (Fintype.card I).factorial from Nat.cast_nonneg _]

theorem scalarKernel_explicit_probability_le_of_card_le (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hJ : Fintype.card I * (Fintype.card I + 2) ≤ Fintype.card J) (s : I ↪ J)
    {M D L : ℕ} {η : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) (hL : 0 < L)
    (hlarge : scalarKernelCutoff I J M D η ≤ L) :
    (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
      (fun x => ¬ GoodScalarKernelTuple s (1 / (scalarKernelCutoff I J M D η : ℝ))
        (scalarKernelCutoff I J M D η) x) ≤ scalarKernelAdjustedAccuracy I J M D η := by
  let B := scalarKernelCutoff I J M D η
  let κ := scalarKernelThreshold I J M D η
  let ε := scalarKernelAdjustedAccuracy I J M D η
  obtain ⟨hB, hsize, _, hinv, hmesh, htail⟩ := scalarKernelCutoff_bounds I J hM hD hη
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hκ : 0 < κ := scalarKernelThreshold_pos I J hM hD hη
  have hε : 0 < ε := scalarKernelAdjustedAccuracy_pos I J hM hD hη
  have hsizeL : Fintype.card I + 1 ≤ L := hsize.trans hlarge
  have hsmall : 1 / (B : ℝ) ≤ κ := by
    apply (div_le_iff₀ hB').mpr
    have h := (div_le_iff₀ hκ).mp hinv
    nlinarith
  have hmeshL : coordinateDeterminantVariation I (Fin (Fintype.card (J × Option I))) / L ≤ κ := by
    apply (div_le_iff₀ hL').mpr
    have hBL : (scalarKernelCutoff I J M D η : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlarge
    have h := (div_le_iff₀ hκ).mp (hmesh.trans hBL)
    nlinarith
  have htailB : scalarKernelTailConstant I J / B ≤ ε / 2 := by
    apply (div_le_iff₀ hB').mpr
    have h := (div_le_iff₀ hε).mp htail
    nlinarith
  have hJpos : 0 < Fintype.card J := by
    exact lt_of_lt_of_le (Nat.mul_pos Fintype.card_pos (by omega)) hJ
  have hN : 0 < Fintype.card (J × Option I) := by
    rw [Fintype.card_prod, Fintype.card_option]
    exact Nat.mul_pos hJpos (by omega)
  have hreal := discrete_minor_threshold_probability (Fintype.equivFin (J × Option I)) hN
    s s.injective L hL hsizeL ε hε hmeshL
  have hminor : (FiniteProbabilityWeights.pi (fun _ : J => integerScalarCubeWeights I L hL)).eventProbability
      (fun x => |normalizedScalarCubeMinor s x| ≤ 1 / (B : ℝ)) ≤ ε / 2 := by
    apply (FiniteProbabilityWeights.eventProbability_mono _ _ _ ?_).trans hreal
    intro x hx
    exact hx.trans hsmall
  have hcoker := scalarCube_largeCokernel_probability_le_of_card_le (I := I) (J := J) L B hL hsizeL hB hJ
  apply (scalarKernel_bad_event_le _ s (1 / (B : ℝ)) B (one_div_pos.mpr hB')).trans
  exact (add_le_add hminor (hcoker.trans htailB)).trans_eq (by ring)

theorem affineKernel_explicit_probability_le_of_card_le (I J : Type*)
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    (hJ : Fintype.card I * (Fintype.card I + 2) ≤ Fintype.card J) (s : I ↪ J)
    {M D L : ℕ} {η : ℝ} (hM : 0 < M) (hD : 0 < D) (hη : 0 < η) (hL : 0 < L)
    (hlarge : scalarKernelCutoff I J M D η ≤ L) (K : J → ℕ)
    (hKL : ∀ j, K j ≤ L) (hDK : ∀ j, L ≤ D * K j) (c : J → ℤ)
    (m : J → Option I → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M) :
    (FiniteProbabilityWeights.pi (fun j =>
      affineScalarCubeWindowWeights I L (K j) M D (c j) hL (hKL j) (hDK j)
        (m j) (r j) (hm j) (hmM j) (scalarKernelCutoff_window_size I J hM hD hη hlarge (hDK j)))).eventProbability
      (fun x => ¬ GoodScalarKernelTuple s (1 / (scalarKernelCutoff I J M D η : ℝ))
        (scalarKernelCutoff I J M D η) x) ≤ η := by
  let C := scalarKernelConditioningConstant I J M D
  have hC : 0 < C := scalarKernelConditioningConstant_pos I J hM hD
  have h := scalarCubeWindow_pi_eventProbability_le I J L M D K hL hKL hDK m
    (fun j => shiftScalarCubeResidues (c j) (m j) (r j)) hm hmM
    (fun j => scalarKernelCutoff_window_size I J hM hD hη hlarge (hDK j))
    (fun x => ¬ GoodScalarKernelTuple s (1 / (scalarKernelCutoff I J M D η : ℝ))
      (scalarKernelCutoff I J M D η) x)
  apply h.trans
  calc
    _ ≤ C * scalarKernelAdjustedAccuracy I J M D η := mul_le_mul_of_nonneg_left
      (scalarKernel_explicit_probability_le_of_card_le I J hJ s hM hD hη hL hlarge) hC.le
    _ = η := by
      change C * (η / C) = η
      field_simp

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem allocatedTupleEnvelope_ge_input (m : ℕ) {D p e : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) :
    p ≤ allocatedTupleEnvelope m D p e := by
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  let R := (D + 1) ^ 2 + 4 * D + 3
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hrest : 0 ≤ R + D + D +
      (D * ((m * 2 ^ (m + 1) : ℕ) * p + allocatedDensityEnvelope m D p) +
        R + D + allocatedDensityEnvelope m D p + 1) + (e + 2) + 1 := by positivity
  have hmp : p ≤ ((m : ℝ) + 1) * p := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m) hp]
  dsimp only [allocatedTupleEnvelope]
  dsimp only [R] at hrest
  linarith

theorem allocatedPhysicalIdealLengthEnvelope_ge_input (m : ℕ) {D p e w E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    p ≤ allocatedPhysicalIdealLengthEnvelope m D p e w E := by
  have hd := allocatedDensityEnvelope_nonneg m hD hp
  have hi := kernelInverseEnvelope_nonneg hD hp
  have ht := allocatedTestEnvelope_nonneg m hD hp (show 0 ≤ E + 3 by positivity)
  have hf : 0 ≤ allocatedFrontEnvelope m D p
      (allocatedAccuracyEnvelope m D p (allocatedTestEnvelope m D p (E + 3))) := by
    dsimp only [allocatedFrontEnvelope, allocatedKernelEnvelope, allocatedAccuracyEnvelope]
    positivity
  have hmf : 0 ≤ (m : ℝ) * allocatedFrontEnvelope m D p
      (allocatedAccuracyEnvelope m D p (allocatedTestEnvelope m D p (E + 3))) :=
    mul_nonneg (Nat.cast_nonneg _) hf
  have htuple := allocatedTupleEnvelope_ge_input m hD hp ht
  have hg := allocatedIdealGridEnvelope_nonneg m hD hp he
  have hmesh : 0 ≤ E + D * w + allocatedIdealMeshEnvelope m D p e + 3 := by
    unfold allocatedIdealMeshEnvelope
    positivity
  dsimp only [allocatedPhysicalIdealLengthEnvelope, allocatedTestLengthEnvelope, allocatedJointLengthEnvelope]
  linarith

theorem scalarKernelCutoff_le_allocatedPrimitive
    (α G : Type*) [Fintype α] [Nonempty α] [Fintype G]
    {q E T : ℝ} (hq : 0 ≤ q) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hα : (Fintype.card α : ℝ) ≤ q) (hG : (Fintype.card G : ℝ) ≤ q)
    {M D : ℕ} (hM : 0 < M) (hD : 0 < D)
    (hMT : (M : ℝ) ≤ Real.exp T) (hDq : (D : ℝ) ≤ Real.exp q) :
    (scalarKernelCutoff α G M D (Real.exp (-(E + 1))) : ℝ) ≤
      Real.exp (allocatedKernelPrimitiveBudget q E T) := by
  have hinput : 0 ≤ q + E + T + 1 := by positivity
  have hMi := hMT.trans (Real.exp_le_exp.mpr (show T ≤ q + E + T + 1 by linarith))
  have hDi := hDq.trans (Real.exp_le_exp.mpr (show q ≤ q + E + T + 1 by linarith))
  have hη : (Real.exp (-(E + 1)))⁻¹ ≤ Real.exp (q + E + T + 1) := by
    rw [Real.exp_neg, inv_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  exact (scalarKernelCutoff_le_exp α G hM hD (Real.exp_pos _) hinput hMi hDi hη).trans
    (Real.exp_le_exp.mpr (scalarKernelLogarithmicBudget_le_allocatedPrimitive α G hq hE hT hα hG))

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem allocatedIdealScale_ge_exp {D p e w E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    Real.exp p ≤ ((allocatedIdealScale (G := G) B U basis hR hσ D p e w E).value : ℝ) :=
  (Real.exp_le_exp.mpr (allocatedPhysicalIdealLengthEnvelope_ge_input m hD hp he hw hE)).trans
    (allocatedIdealScale_lower B U basis hR hσ D p e w E)

theorem allocatedIdealScale_kernel_cutoff {dim : ℕ} [Nonempty (Fin dim)]
    {q Ebad T D p e w E : ℝ}
    (hq : 0 ≤ q) (hEbad : 0 ≤ Ebad) (hT : 0 ≤ T)
    (hD : 0 ≤ D) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hdim : (dim : ℝ) ≤ q) (hG : (Fintype.card G : ℝ) ≤ q)
    (hbudget : allocatedKernelPrimitiveBudget q Ebad T ≤ p)
    {M Dwin : ℕ} (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMT : (M : ℝ) ≤ Real.exp T) (hDq : (Dwin : ℝ) ≤ Real.exp q) :
    let cutoff := scalarKernelCutoff (Fin dim) G M Dwin (Real.exp (-(Ebad + 1)))
    0 < cutoff ∧ (cutoff : ℝ) ≤ Real.exp (allocatedKernelPrimitiveBudget q Ebad T) ∧
      cutoff ≤ (allocatedIdealScale (G := G) B U basis hR hσ D p e w E).value := by
  have hp := (allocatedKernelPrimitiveBudget_bounds hq hEbad hT).1.trans hbudget
  have hcut := scalarKernelCutoff_le_allocatedPrimitive (Fin dim) G hq hEbad hT
    (by simpa only [Fintype.card_fin] using hdim) hG hM hDwin hMT hDq
  refine ⟨(scalarKernelCutoff_bounds (Fin dim) G hM hDwin (Real.exp_pos _)).1, hcut, ?_⟩
  exact_mod_cast hcut.trans ((Real.exp_le_exp.mpr hbudget).trans
    (allocatedIdealScale_ge_exp B U basis hR hσ hD hp he hw hE))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem allocatedReferenceScale_affine_kernel_control
    {dim : ℕ} [Nonempty (Fin dim)] {q E T D p e : ℝ}
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hT : 0 ≤ T) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hdim : (dim : ℝ) ≤ q) (hGp : (Fintype.card G : ℝ) ≤ q)
    (hG : dim * (dim + 2) ≤ Fintype.card G) (selection : Fin dim ↪ G)
    (hbudget : allocatedKernelPrimitiveBudget q E T ≤ p)
    {M Dwin : ℕ} (hM : 0 < M) (hDwin : 0 < Dwin)
    (hMT : (M : ℝ) ≤ Real.exp T) (hDq : (Dwin : ℝ) ≤ Real.exp q) :
    let Psp := allocatedKernelPrimitiveBudget q E T
    let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
    let error := allocatedReferenceIdealError m D Psp (E + 1)
    let S := allocatedIdealScale (G := G) B U basis hR hσ D p e w error
    let η := Real.exp (-(E + 1))
    let cutoff := scalarKernelCutoff (Fin dim) G M Dwin η
    let Good := fun x : G → IntegerScalarCubeBox (Fin dim) S.value =>
      GoodScalarKernelTuple selection (1 / (cutoff : ℝ)) cutoff x
    0 < cutoff ∧ (cutoff : ℝ) ≤ Real.exp Psp ∧
    ∃ hlarge : cutoff ≤ S.value,
    ∀ (K : G → ℕ) (hKL : ∀ g, K g ≤ S.value) (hDK : ∀ g, S.value ≤ Dwin * K g)
      (shift : G → ℤ) (moduli : G → Option (Fin dim) → ℕ)
      (residues : ∀ g i, ZMod (moduli g i))
      (hmoduli : ∀ g i, 0 < moduli g i) (hmoduliM : ∀ g i, moduli g i ≤ M),
    let law := FiniteProbabilityWeights.pi (fun g =>
      affineScalarCubeWindowWeights (Fin dim) S.value (K g) M Dwin (shift g)
        S.positive (hKL g) (hDK g) (moduli g) (residues g) (hmoduli g) (hmoduliM g)
        (scalarKernelCutoff_window_size (Fin dim) G hM hDwin (Real.exp_pos _) hlarge (hDK g)))
    law.eventProbability (fun x => ¬Good x) ≤ η ∧
      (∃ x, law.weight x ≠ 0 ∧ Good x) ∧
      ∀ (f : (G → IntegerScalarCubeBox (Fin dim) S.value) → ℂ) (g : ∀ x, Good x → ℂ),
        (∀ x, ‖f x‖ ≤ 1) → (∀ x (hx : Good x), ‖f x - g x hx‖ ≤ η) →
        ‖law.complexMean f - law.complexMean (fun x => if hx : Good x then g x hx else 0)‖ ≤
          Real.exp (-E) := by
  intro Psp w error S η cutoff Good
  have hPsp : 0 ≤ Psp := (allocatedKernelPrimitiveBudget_bounds hq hE hT).1
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  have herror : 0 ≤ error := allocatedReferenceIdealError_nonneg m hD hPsp (by linarith)
  obtain ⟨hcutoff, hcutoffP, hlarge⟩ := allocatedIdealScale_kernel_cutoff B U basis hR hσ
    hq hE hT hD he hw herror hdim hGp hbudget hM hDwin hMT hDq
  refine ⟨hcutoff, hcutoffP, hlarge, ?_⟩
  intro K hKL hDK shift moduli residues hmoduli hmoduliM law
  have hbad : law.eventProbability (fun x => ¬Good x) ≤ η :=
    affineKernel_explicit_probability_le_of_card_le (Fin dim) G
      (by simpa only [Fintype.card_fin] using hG) selection hM hDwin (Real.exp_pos _) S.positive
      hlarge K hKL hDK shift moduli residues hmoduli hmoduliM
  have hη : η < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨hbad, law.exists_supported_good_of_bad_lt_one Good (hbad.trans_lt hη), ?_⟩
  intro f g hf hgood
  exact law.complexMean_goodPart_exp_error Good f g hbad hf hgood

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem allocatedNormalizedInitialLog_ge_input (m : ℕ) {p Pc E T : ℝ}
    (hp : 0 ≤ p) (hPc : 0 ≤ Pc) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    p ≤ allocatedNormalizedInitialLog m p Pc E (T + 1) := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have he := allocatedCoefficientAccuracyLog_nonneg m hp (show 0 ≤ E + 3 by positivity)
  have hJ := allocatedJointLengthEnvelope_nonneg m hD hPc he
  dsimp only [allocatedCoefficientAccuracyLog] at hJ
  have hprod := mul_nonneg hp hT
  dsimp only [allocatedNormalizedInitialLog]
  nlinarith

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem allocatedPrimitiveNormalizedScale_ge_exp {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    Real.exp p ≤ ((allocatedPrimitiveNormalizedScale (G := G) B U b hR hσ p E (T + 1)).value : ℝ) :=
  (Real.exp_le_exp.mpr (allocatedNormalizedInitialLog_ge_input m hp
    (allocatedComparisonDimension_bounds m hp).1 hE hT)).trans
      (allocatedNormalizedScale_lower B U b hR hσ p (allocatedComparisonDimension m p) E (T + 1))

noncomputable def allocatedKernelScale (p E T : ℝ) : LayerSamplerScale (G := G) B U b R σ :=
  allocatedPrimitiveNormalizedScale B U b hR hσ (allocatedKernelPrimitiveBudget p E T) (E + 1) (T + 1)

theorem allocatedKernelScale_cutoff {dim : ℕ} [Nonempty (Fin dim)] {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hdim : (dim : ℝ) ≤ p) (hG : (Fintype.card G : ℝ) ≤ p)
    {M D : ℕ} (hM : 0 < M) (hD : 0 < D)
    (hMT : (M : ℝ) ≤ Real.exp T) (hDp : (D : ℝ) ≤ Real.exp p) :
    (scalarKernelCutoff (Fin dim) G M D (Real.exp (-(E + 1))) : ℝ) ≤
        Real.exp (allocatedKernelPrimitiveBudget p E T) ∧
      scalarKernelCutoff (Fin dim) G M D (Real.exp (-(E + 1))) ≤
        (allocatedKernelScale (G := G) B U b hR hσ p E T).value := by
  have hinput : 0 ≤ p + E + T + 1 := by positivity
  have hMinput := hMT.trans (Real.exp_le_exp.mpr (show T ≤ p + E + T + 1 by linarith))
  have hDinput := hDp.trans (Real.exp_le_exp.mpr (show p ≤ p + E + T + 1 by linarith))
  have hηinput : (Real.exp (-(E + 1)))⁻¹ ≤ Real.exp (p + E + T + 1) := by
    rw [Real.exp_neg, inv_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlog := scalarKernelLogarithmicBudget_le_allocatedPrimitive (Fin dim) G hp hE hT
    (by simpa only [Fintype.card_fin] using hdim) hG
  have hcut := (scalarKernelCutoff_le_exp (Fin dim) G hM hD (Real.exp_pos _) hinput
    hMinput hDinput hηinput).trans (Real.exp_le_exp.mpr hlog)
  refine ⟨hcut, ?_⟩
  exact_mod_cast hcut.trans (allocatedPrimitiveNormalizedScale_ge_exp B U b hR hσ
    (allocatedKernelPrimitiveBudget_bounds hp hE hT).1 (show 0 ≤ E + 1 by positivity) hT)

theorem allocatedKernelScale_affine_bad_probability [DecidableEq G]
    {dim : ℕ} [Nonempty (Fin dim)] {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hdim : (dim : ℝ) ≤ p) (hGp : (Fintype.card G : ℝ) ≤ p)
    (hG : dim * (dim + 2) ≤ Fintype.card G) (selection : Fin dim ↪ G)
    {M D : ℕ} (hM : 0 < M) (hD : 0 < D)
    (hMT : (M : ℝ) ≤ Real.exp T) (hDp : (D : ℝ) ≤ Real.exp p) :
    let S := allocatedKernelScale (G := G) B U b hR hσ p E T
    let η := Real.exp (-(E + 1))
    let cutoff := scalarKernelCutoff (Fin dim) G M D η
    let hlarge := (allocatedKernelScale_cutoff B U b hR hσ hp hE hT hdim hGp hM hD hMT hDp).2
    ∀ (K : G → ℕ) (hKL : ∀ g, K g ≤ S.value) (hDK : ∀ g, S.value ≤ D * K g)
      (c : G → ℤ) (moduli : G → Option (Fin dim) → ℕ)
      (residues : ∀ g i, ZMod (moduli g i))
      (hmoduli : ∀ g i, 0 < moduli g i) (hmoduliM : ∀ g i, moduli g i ≤ M),
    (FiniteProbabilityWeights.pi (fun g =>
      affineScalarCubeWindowWeights (Fin dim) S.value (K g) M D (c g) S.positive (hKL g) (hDK g)
        (moduli g) (residues g) (hmoduli g) (hmoduliM g)
        (scalarKernelCutoff_window_size (Fin dim) G hM hD (Real.exp_pos _) hlarge (hDK g)))).eventProbability
      (fun x => ¬ GoodScalarKernelTuple selection (1 / (cutoff : ℝ)) cutoff x) ≤ η := by
  intro S η cutoff hlarge K hKL hDK c moduli residues hmoduli hmoduliM
  exact affineKernel_explicit_probability_le_of_card_le (Fin dim) G
    (by simpa only [Fintype.card_fin] using hG) selection hM hD (Real.exp_pos _) S.positive
    hlarge K hKL hDK c moduli residues hmoduli hmoduliM

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

noncomputable def allocatedCoarseKernelScale (p E T : ℝ) : LayerSamplerScale (G := G) B U b R σ :=
  allocatedPrimitiveNormalizedScale B U b hR hσ (allocatedKernelPrimitiveBudget p E T) (E+2) (T+1)

theorem allocatedCoarseKernelScale_cutoff {dim : ℕ} [Nonempty (Fin dim)] {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hdim : (dim : ℝ) ≤ p) (hG : (Fintype.card G : ℝ) ≤ p)
    {M D : ℕ} (hM : 0 < M) (hD : 0 < D)
    (hMT : (M : ℝ) ≤ Real.exp T) (hDp : (D : ℝ) ≤ Real.exp p) :
    (scalarKernelCutoff (Fin dim) G M D (Real.exp (-(E+1))) : ℝ) ≤
        Real.exp (allocatedKernelPrimitiveBudget p E T) ∧
      scalarKernelCutoff (Fin dim) G M D (Real.exp (-(E+1))) ≤
        (allocatedCoarseKernelScale (G := G) B U b hR hσ p E T).value := by
  have hcut := (allocatedKernelScale_cutoff B U b hR hσ hp hE hT hdim hG hM hD hMT hDp).1
  refine ⟨hcut, ?_⟩
  exact_mod_cast hcut.trans (allocatedPrimitiveNormalizedScale_ge_exp B U b hR hσ
    (allocatedKernelPrimitiveBudget_bounds hp hE hT).1 (show 0 ≤ E+2 by positivity) hT)

theorem allocatedCoarseKernelScale_affine_bad_probability [DecidableEq G]
    {dim : ℕ} [Nonempty (Fin dim)] {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hdim : (dim : ℝ) ≤ p) (hGp : (Fintype.card G : ℝ) ≤ p)
    (hG : dim * (dim + 2) ≤ Fintype.card G) (selection : Fin dim ↪ G)
    {M D : ℕ} (hM : 0 < M) (hD : 0 < D)
    (hMT : (M : ℝ) ≤ Real.exp T) (hDp : (D : ℝ) ≤ Real.exp p) :
    let S := allocatedCoarseKernelScale (G := G) B U b hR hσ p E T
    let η := Real.exp (-(E+1))
    let cutoff := scalarKernelCutoff (Fin dim) G M D η
    let hlarge := (allocatedCoarseKernelScale_cutoff B U b hR hσ hp hE hT hdim hGp hM hD hMT hDp).2
    ∀ (K : G → ℕ) (hKL : ∀ g, K g ≤ S.value) (hDK : ∀ g, S.value ≤ D*K g)
      (c : G → ℤ) (moduli : G → Option (Fin dim) → ℕ)
      (residues : ∀ g i, ZMod (moduli g i))
      (hmoduli : ∀ g i, 0 < moduli g i) (hmoduliM : ∀ g i, moduli g i ≤ M),
    (FiniteProbabilityWeights.pi (fun g =>
      affineScalarCubeWindowWeights (Fin dim) S.value (K g) M D (c g) S.positive (hKL g) (hDK g)
        (moduli g) (residues g) (hmoduli g) (hmoduliM g)
        (scalarKernelCutoff_window_size (Fin dim) G hM hD (Real.exp_pos _) hlarge (hDK g)))).eventProbability
      (fun x => ¬GoodScalarKernelTuple selection (1/(cutoff : ℝ)) cutoff x) ≤ η := by
  intro S η cutoff hlarge K hKL hDK c moduli residues hmoduli hmoduliM
  exact affineKernel_explicit_probability_le_of_card_le (Fin dim) G
    (by simpa only [Fintype.card_fin] using hG) selection hM hD (Real.exp_pos _) S.positive
    hlarge K hKL hDK c moduli residues hmoduli hmoduliM

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable {dim : ℕ} (X : Type*) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
local notation "baseDensity" => allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "Z" => selectedJointDensityMass bases stride cells widths baseDensity
local notation "Kernel" => (G → IntegerScalarCubeBox (Fin dim) S.value)

variable (μ : FiniteProbabilityWeights (G → IntegerScalarCubeBox (Fin dim) S.value))
variable (selection : Fin dim ↪ G) (M : ℕ)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (htest : ∀ v, ‖test v‖ ≤ 1)

local notation "Good" => GoodScalarKernelTuple (L := S.value) selection (1 / (M : ℝ)) M
local notation "source" => (fun (x : Kernel) (base : X → ℤ) =>
  allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hτ hξ base cells hmass test Z poly hmem)

include hbases htotal htest

theorem allocatedOriginal_kernel_average :
    let f : Kernel → (X → ℤ) → ℂ := source
    ∀ (reference : ∀ x : Kernel, Good x → (X → ℤ) → ℂ)
      {ε : ℝ}, 0 ≤ ε →
      (∀ x (hx : Good x) base, base ∈ bases → ‖f x base - reference x hx base‖ ≤ ε) →
    ‖μ.complexMean (fun x => 𝔼 base ∈ bases, f x base) -
      μ.goodPartBaseMean bases Good reference‖ ≤
      ε + μ.eventProbability (fun x => ¬Good x) := by
  intro f reference ε hε hcomparison
  apply μ.complexMean_goodPart_base_comparison bases hbases Good f reference hε _ hcomparison
  intro x
  exact allocatedOriginalSource_base_average_bound B U b hb o hR hσ S X poly hmem N hN
    hW hτ hξ stride cells hmass bases hbases htotal x test htest

theorem allocatedOriginal_kernel_average_of_bad_bound :
    let f : Kernel → (X → ℤ) → ℂ := source
    ∀ (reference : ∀ x : Kernel, Good x → (X → ℤ) → ℂ)
      {ε η : ℝ}, 0 ≤ ε →
      (∀ x (hx : Good x) base, base ∈ bases → ‖f x base - reference x hx base‖ ≤ ε) →
      μ.eventProbability (fun x => ¬Good x) ≤ η →
    ‖μ.complexMean (fun x => 𝔼 base ∈ bases, f x base) -
      μ.goodPartBaseMean bases Good reference‖ ≤ ε + η := by
  intro f reference ε η hε hcomparison hbad
  exact (allocatedOriginal_kernel_average B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells
    hmass bases hbases htotal μ selection M test htest reference hε hcomparison).trans
    (add_le_add le_rfl hbad)

theorem allocatedOriginal_affine_kernel_average [Nonempty (Fin dim)]
    (hG : dim * (dim + 2) ≤ Fintype.card G)
    (modulusBound lengthFactor : ℕ) (hmodulusBound : 0 < modulusBound) (hlengthFactor : 0 < lengthFactor)
    {η : ℝ} (hη : 0 < η)
    (hlarge : scalarKernelCutoff (Fin dim) G modulusBound lengthFactor η ≤ S.value)
    (K : G → ℕ) (hKL : ∀ g, K g ≤ S.value) (hDK : ∀ g, S.value ≤ lengthFactor * K g)
    (c : G → ℤ) (moduli : G → Option (Fin dim) → ℕ)
    (residues : ∀ g i, ZMod (moduli g i))
    (hmoduli : ∀ g i, 0 < moduli g i) (hmoduliBound : ∀ g i, moduli g i ≤ modulusBound) :
    let cutoff := scalarKernelCutoff (Fin dim) G modulusBound lengthFactor η
    let law := FiniteProbabilityWeights.pi (fun g =>
      affineScalarCubeWindowWeights (Fin dim) S.value (K g) modulusBound lengthFactor (c g)
        S.positive (hKL g) (hDK g) (moduli g) (residues g) (hmoduli g) (hmoduliBound g)
        (scalarKernelCutoff_window_size (Fin dim) G hmodulusBound hlengthFactor hη hlarge (hDK g)))
    ∀ (reference : ∀ x : Kernel, GoodScalarKernelTuple selection (1 / (cutoff : ℝ)) cutoff x → (X → ℤ) → ℂ)
      {ε : ℝ}, 0 ≤ ε →
      (∀ x (hx : GoodScalarKernelTuple selection (1 / (cutoff : ℝ)) cutoff x) base,
        base ∈ bases → ‖source x base - reference x hx base‖ ≤ ε) →
    ‖law.complexMean (fun x => 𝔼 base ∈ bases, source x base) -
      law.goodPartBaseMean bases (GoodScalarKernelTuple selection (1 / (cutoff : ℝ)) cutoff)
        reference‖ ≤ ε + η := by
  intro cutoff law reference ε hε hcomparison
  have hbad := affineKernel_explicit_probability_le_of_card_le (Fin dim) G
    (by simpa only [Fintype.card_fin] using hG) selection hmodulusBound hlengthFactor hη S.positive
    hlarge K hKL hDK c moduli residues hmoduli hmoduliBound
  exact allocatedOriginal_kernel_average_of_bad_bound B U b hb o hR hσ S X poly hmem N hN hW hτ hξ
    stride cells hmass bases hbases htotal law selection cutoff test htest reference hε hcomparison hbad

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def allocatedAveragedCoarseKernelStatement (m dim : ℕ) : Prop :=
    ∃ A a : ℕ, 2 ≤ A ∧ 2 ≤ a ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    [Nonempty (Fin dim)]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ v, Fintype (B v)] [∀ v, DecidableEq (B v)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {p Etarget T : ℝ} (_hp : 0 ≤ p) (_hE : 0 ≤ Etarget) (_hT : 0 ≤ T)
    (_hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (_hn : ∀ j, (n j : ℝ) ≤ p)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (_hRup : ∀ j, R j ≤ Real.exp p) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p)
    (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p) (_hmsp : ((m + 2 : ℕ) : ℝ) ≤ p),
    let E := Etarget + 1
    let Q := allocatedKernelPrimitiveBudget p E T
    let S := allocatedCoarseKernelScale (G := G) B U b hR hσ p E T
    let P := allocatedChosenScaleBudget m Q (E + 2) (T + 1)
    let Pc := allocatedComparisonDimension m Q
    let L₀ := allocatedNormalizedInitialScale m Q Pc (E + 2) (T + 1)
    (S.value : ℝ) ≤ Real.exp ((p + Etarget + T + a)^a) ∧
    ∀ (M D : ℕ) (hM : 0 < M) (hD : 0 < D)
      (_hMT : (M : ℝ) ≤ Real.exp T) (_hDp : (D : ℝ) ≤ Real.exp p)
      (selection : Fin dim ↪ G) (_hdim : dim ≤ m + 1)
      (_hG : dim * (dim + 2) ≤ Fintype.card G),
    let η := Real.exp (-(E + 1))
    let cutoff := scalarKernelCutoff (Fin dim) G M D η
    let hcutoff := (scalarKernelCutoff_bounds (Fin dim) G hM hD (Real.exp_pos (-(E + 1)))).1
    let Good := GoodScalarKernelTuple (L := S.value) selection (1 / (cutoff : ℝ)) cutoff
    let GoodKernel := {x : G → IntegerScalarCubeBox (Fin dim) S.value // Good x}
    ∃ hlarge : cutoff ≤ S.value,
    (cutoff : ℝ) ≤ Real.exp Q ∧
    ∃ (degree : GoodKernel → ℕ) (hdegree : ∀ x, 0 < degree x),
    (∀ x, (degree x : ℝ) ≤ Real.exp ((p + Etarget + T + a)^a)) ∧
    ∀ (K : G → ℕ) (hKL : ∀ g, K g ≤ S.value) (hDK : ∀ g, S.value ≤ D * K g)
      (shift : G → ℤ) (moduli : G → Option (Fin dim) → ℕ)
      (residues : ∀ g i, ZMod (moduli g i))
      (hmoduli : ∀ g i, 0 < moduli g i) (hmoduliM : ∀ g i, moduli g i ≤ M),
    let kernelLaw := FiniteProbabilityWeights.pi (fun g =>
      affineScalarCubeWindowWeights (Fin dim) S.value (K g) M D (shift g) S.positive
        (hKL g) (hDK g) (moduli g) (residues g) (hmoduli g) (hmoduliM g)
        (scalarKernelCutoff_window_size (Fin dim) G hM hD (Real.exp_pos _) hlarge (hDK g)))
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp p) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp p)
    {X : Type uX} [Fintype X] [DecidableEq X] (_hXp : (Fintype.card X : ℝ) ≤ p),
    let O := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
    let rows := fun j => (Subtype.val : O j → Finset (Fin dim))
    let ξ₀ := normalizedTupleNarrowWidth X (PrincipalTupleIndex B (layerSamplerDegree I n))
      selection cutoff Q (E + 2)
    let hξ := normalizedTupleNarrowWidth_pos X (PrincipalTupleIndex B (layerSamplerDegree I n))
      selection cutoff Q (E + 2)
    let W : ℝ := Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ)
    let hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    let Pmass := allocatedUnifiedSamplingBudget m dim A P Q (E + 2)
    ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
      (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) (c : ∀ j, U j)
      (_hc : coefficientConstantCenter U center =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U) (constantCoefficientArray U (fun s => c s.1))))
      (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t) {Rrank τ : ℝ} (hτ : 0 < τ),
    let mesh := normalizedTupleRadius X selection cutoff Q (E + 2)
      (Fintype.card (LayerSamplerVariables G I n B)) / 4
    ∀ (_hτp : 1 / τ ≤ Real.exp p) (_hstrideT : ∀ t, (stride t : ℝ) ≤ Real.exp T)
      (_hsize : ∀ t, Real.exp ((p + Etarget + T + a)^a) ≤ (N t : ℝ))
      (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (poly j))
      (_hRank : Real.exp ((p + Etarget + T + a)^a) ≤ Rrank)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (_hcells : cells.Nonempty) (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty)
      {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
      (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))),
    let centeredPoly := fun j => subtractConstant (c j).val (poly j)
    let centeredMem := fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ₀ N
    let baseDensity := jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ poly hmem center
    let Z := selectedJointDensityMass bases stride cells widths baseDensity
    ∃ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z)
      (hN : ∀ t, 0 < N t) (hZ : 0 < Z),
    let hwidths := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let whole := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let law := whole.prod (selectedJointFiniteLaw bases _hbases stride cells widths hwidths
      hmass baseDensity (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ poly hmem center) hZ)
    (|Z - 1| ≤ Real.exp (-Pmass) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ Z⁻¹ ≤ 2) ∧
    ∃ reference : GoodKernel → (X → ℤ) → (Finset (Fin dim) → (X → ℝ) → ℂ) → ℂ,
    (∀ x : GoodKernel, let : NeZero (degree x) := ⟨(hdegree x).ne'⟩
      ∀ base, allocatedRefinedSiteFunctional (τ := τ) (ξ := ξ₀) B U b hR hσ S x.val rows X
        hcutoff selection x.property stride hb o bW (degree x) N hW mesh base cells
        (physicalCubeEuclideanSample U (degree x) centeredPoly centeredMem) Z Pc (T + 1) (Real.exp (coefficientErrorVolumeLog Q + 4)) (reference x base)) ∧
    ∀ (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ s v, ‖test s v‖ ≤ 1),
    ‖kernelLaw.complexMean (fun x => law.complexMean (fun z =>
        physicalCubeSiteTest test (physicalCubeRootDifferences
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z.1)
          (allocatedPhysicalCubeDirections B U b S x z.1) z.2.1.val z.2.2.val))) -
      kernelLaw.goodPartBaseMean bases Good
        (fun x hx base => reference ⟨x, hx⟩ base test)‖ ≤ Real.exp (-Etarget)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedAveragedCoarseKernelComparison (m dim : ℕ) :
    allocatedAveragedCoarseKernelStatement m dim := by
  obtain ⟨A, C, hA, _, hcomparison⟩ := allocatedTestUniformCoarseJointComparison m dim
  obtain ⟨a₀, ha₀, hthreshold⟩ := exists_allocatedKernelThreshold_bound C
  let a := a₀ + 2
  unfold allocatedAveragedCoarseKernelStatement
  refine ⟨A, a, hA, by dsimp [a]; omega, ?_⟩
  intro G _ _ _ I _ _ n B _ _ J _ U b R σ hR hσ p Etarget T hp hEtarget hT
    hvars hI hn hJ hRup hRi hσi hmsp E Q S P Pc L₀
  have hE : 0 ≤ E := by dsimp [E]; linarith
  obtain ⟨hQ, hpQ, _, _, _⟩ := allocatedKernelPrimitiveBudget_bounds hp hE hT
  have hexp := Real.exp_le_exp.mpr hpQ
  have hwork : (p + E + T + a₀)^a₀ ≤ (p + Etarget + T + a)^a := by
    have hbase : p + E + T + a₀ ≤ p + Etarget + T + a := by
      dsimp [E, a]
      push_cast
      linarith
    have hone : 1 ≤ p + Etarget + T + a := by
      dsimp [a]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) a₀]
    exact (pow_le_pow_left₀ (by positivity) hbase a₀).trans
      (pow_le_pow_right₀ hone (by dsimp [a]; omega))
  have hcut : (Q + E + (T + 1) + C)^C ≤ (p + Etarget + T + a)^a := by
    have hstep : Q + E + (T + 1) + C ≤ Q + (E + 1) + (T + 1) + C := by linarith
    exact (pow_le_pow_left₀ (by positivity) hstep C).trans
      ((hthreshold hp hE hT).trans hwork)
  obtain ⟨S', hS', hSbound, hkernel⟩ := hcomparison B U b hR hσ hQ hE
    (show 0 ≤ T + 1 by positivity) (hvars.trans hpQ)
    (fun j => (hI j).trans hpQ) (fun j => (hn j).trans hpQ) (fun j => (hJ j).trans hpQ)
    (fun j => (hRup j).trans hexp) (fun j => (hRi j).trans hexp)
    (fun j => (hσi j).trans hexp) (hmsp.trans hpQ)
  have hS : S' = S := hS'
  subst S'
  refine ⟨hSbound.trans (Real.exp_le_exp.mpr hcut), ?_⟩
  intro M D hM hD hMT hDp selection hdim hG η cutoff hcutoff Good GoodKernel
  have hdimP : (dim : ℝ) ≤ p :=
    (Nat.cast_le.mpr (by omega : dim ≤ m + 2)).trans hmsp
  have hGp : (Fintype.card G : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans hvars
  obtain ⟨hcutoffQ, hlarge⟩ := allocatedCoarseKernelScale_cutoff B U b hR hσ
    hp hE hT hdimP hGp hM hD hMT hDp
  refine ⟨hlarge, hcutoffQ, ?_⟩
  have hforKernel (x : GoodKernel) := hkernel x.val hcutoff hcutoffQ selection x.property hdim
  choose degree hdegree hdegreeBound hconstruct using hforKernel
  refine ⟨degree, hdegree, fun x => (hdegreeBound x).trans (Real.exp_le_exp.mpr hcut), ?_⟩
  intro K hKL hDK shift moduli residues hmoduli hmoduliM kernelLaw
  have hbad : kernelLaw.eventProbability (fun x => ¬Good x) ≤ η :=
    allocatedCoarseKernelScale_affine_bad_probability B U b hR hσ hp hE hT hdimP hGp hG
      selection hM hD hMT hDp K hKL hDK shift moduli residues hmoduli hmoduliM
  have hηlt : η < 1 := by
    change Real.exp (-(E + 1)) < 1
    calc
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hexists : ∃ x : G → IntegerScalarCubeBox (Fin dim) S.value, Good x := by
    by_contra! hnone
    have hone : kernelLaw.eventProbability (fun x => ¬Good x) = 1 := by
      simp only [FiniteProbabilityWeights.eventProbability, hnone, not_false_eq_true,
        ite_true, FiniteProbabilityWeights.mean_const]
    linarith
  obtain ⟨x₀, hx₀⟩ := hexists
  let x0 : GoodKernel := ⟨x₀, hx₀⟩
  intro _ _ _ _ _ hb o Cchart Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _ hCp hVp
  let : ∀ x : GoodKernel, NeZero (degree x) := fun x => ⟨(hdegree x).ne'⟩
  have hg (x : GoodKernel) := hconstruct x hb o Cchart Vcap hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  choose g hgc hgb hgi hgm hglaw hgproj hdata using hg
  intro X _ _ hXp O rows ξ₀ hξ W hW Pmass poly hpoly hmem center c hc N stride hs Rrank τ hτ
    mesh hτp hstrideT hsize hrank hRank cells hcells bases hbases Kcov _ bW
    centeredPoly centeredMem widths baseDensity Z
  have hresults (x : GoodKernel) := hdata x
    (fun j => (hCp j).trans hexp) (fun j => (hVp j).trans hexp) (hXp.trans hpQ)
    poly hpoly hmem center c hc N stride hs hτ (hτp.trans hexp)
    (fun t => (hstrideT t).trans (Real.exp_le_exp.mpr (by linarith : T ≤ T + 1)))
    (fun t => (Real.exp_le_exp.mpr hcut).trans (hsize t)) hrank
    ((Real.exp_le_exp.mpr hcut).trans hRank) cells hcells bases hbases bW
  choose hmass hN hZ hnormal reference hrep herror using hresults
  let law := (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).prod
    (selectedJointFiniteLaw bases hbases stride cells widths
      (narrowTrimmedSpatialWidths_pos hW hτ hξ N (hN x0)) (hmass x0) baseDensity
      (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ poly hmem center) (hZ x0))
  refine ⟨hmass x0, hN x0, hZ x0, hnormal x0, reference, hrep, ?_⟩
  intro test htest
  have hunit (x : G → IntegerScalarCubeBox (Fin dim) S.value) :
      ‖law.complexMean (fun z => physicalCubeSiteTest test (physicalCubeRootDifferences
        (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z.1)
        (allocatedPhysicalCubeDirections B U b S x z.1) z.2.1.val z.2.2.val))‖ ≤ 1 := by
    apply (law.norm_complexMean_le_mean_norm _).trans
    exact (law.mean_mono (fun _ => physicalCubeSiteTest_norm_le test htest _)).trans_eq (law.mean_const 1)
  have havg := kernelLaw.complexMean_goodPart_comparison Good
    (fun x => law.complexMean (fun z => physicalCubeSiteTest test (physicalCubeRootDifferences
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z.1)
      (allocatedPhysicalCubeDirections B U b S x z.1) z.2.1.val z.2.2.val)))
    (fun x hx => 𝔼 base ∈ bases, reference ⟨x, hx⟩ base test)
    (Real.exp_pos (-E)).le hunit (fun x hx => (herror ⟨x, hx⟩ test htest).2)
  have hηsmall : η ≤ Real.exp (-E) := Real.exp_le_exp.mpr (by linarith : -(E + 1) ≤ -E)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum : Real.exp (-E) + η ≤ Real.exp (-Etarget) := by
    calc
      _ ≤ 2 * Real.exp (-E) := by linarith
      _ ≤ Real.exp 1 * Real.exp (-E) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = Real.exp (-Etarget) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [E]
        ring
  exact havg.trans ((add_le_add le_rfl hbad).trans hsum)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedRowsProjectedSource
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {L H step : ℕ} (c : ℤ) (hL : 0 < L) (hH : 0 < H) (hstep : 0 < step)
variable (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))

include hstep in
theorem containedProgressionCubeMap_injOn :
    Set.InjOn (containedProgressionCubeMap α L H step c hL hsubset) (integerScalarCubeSet α H) := by
  intro x hx y hy hxy
  have hx' := (mem_integerScalarCubeSet H x).mp hx
  have hy' := (mem_integerScalarCubeSet H y).mp hy
  funext i
  apply Subtype.ext
  have hi := congrArg (fun z : IntegerScalarCubeBox α L => (z i : ℤ)) hxy
  rw [containedProgressionCubeMap_value α L H step c hL hsubset x hx',
    containedProgressionCubeMap_value α L H step c hL hsubset y hy'] at hi
  have hs : (step : ℤ) ≠ 0 := by exact_mod_cast hstep.ne'
  exact mul_left_cancel₀ hs (add_left_cancel hi)

theorem integerScalarCubeWeights_mean_finset (L : ℕ) (hL : 0 < L)
    (f : IntegerScalarCubeBox α L → ℝ) :
    (integerScalarCubeWeights α L hL).mean f = 𝔼 x ∈ integerScalarCubeSet α L, f x := by
  let : Nonempty (IntegerScalarCubeBox α L) := ⟨integerScalarCubeBoxZero α L hL⟩
  have h := FiniteProbabilityWeights.uniform_condition_mean (integerScalarCubeSet α L)
    (integerScalarCubeReference_mass_pos α L hL) f
  simpa only [integerScalarCubeWeights, integerScalarCubeReference,
    Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Finset.sum_coe_sort, Finset.card_univ, Fintype.card_coe] using h

include hstep in
theorem containedScalarProgression_mean_le_card_ratio
    (f : IntegerScalarCubeBox α L → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ((integerScalarCubeWeights α H hH).fiberLaw
      (containedProgressionCubeMap α L H step c hL hsubset)).mean f ≤
      ((integerScalarCubeSet α L).card : ℝ) / (integerScalarCubeSet α H).card *
        (integerScalarCubeWeights α L hL).mean f := by
  rw [FiniteProbabilityWeights.fiberLaw_mean,
    integerScalarCubeWeights_mean_finset, integerScalarCubeWeights_mean_finset]
  apply expect_injective_le_card_ratio _ _ (integerScalarCubeSet_nonempty α H hH)
    _ (containedProgressionCubeMap_injOn c hL hstep hsubset)
  · intro x _
    exact (mem_integerScalarCubeSet L _).mpr (containedProgressionCubeMap_cube α L H step c hL hsubset x)
  · intro y _
    exact hf y

include hstep in
theorem containedScalarProgression_weight_le_card_ratio (y : IntegerScalarCubeBox α L) :
    ((integerScalarCubeWeights α H hH).fiberLaw
      (containedProgressionCubeMap α L H step c hL hsubset)).weight y ≤
      ((integerScalarCubeSet α L).card : ℝ) / (integerScalarCubeSet α H).card *
        (integerScalarCubeWeights α L hL).weight y := by
  have h := containedScalarProgression_mean_le_card_ratio c hL hH hstep hsubset
    (fun z => if z = y then 1 else 0) (fun z => by split <;> norm_num)
  simpa only [FiniteProbabilityWeights.mean, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h

theorem integerScalarCubeSet_card_ratio_le {L H D : ℕ}
    (hH : 0 < H) (hsize : Fintype.card α + 1 ≤ H) (hLH : L ≤ D * H) :
    ((integerScalarCubeSet α L).card : ℝ) / (integerScalarCubeSet α H).card ≤
      scalarCubeResidueDensityCap α D := by
  let n := Fintype.card α + 1
  let h := H / n
  have hn : 0 < n := Nat.succ_pos _
  have hh : 0 < h := Nat.div_pos hsize hn
  have hlow := integerScalarCubeSet_card_lower α H h hh (Nat.mul_div_le H n)
  have hfloor : (H : ℝ) ≤ 2 * (n : ℝ) * h := by
    exact_mod_cast nat_div_half_lower hn hsize
  have hLH' : (L : ℝ) ≤ D * (H : ℝ) := by exact_mod_cast hLH
  have hscale : 2 * (L : ℝ) ≤ (4 * (n : ℝ) * D) * h := by
    nlinarith only [hLH', mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg D)]
  have hpow := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg L)) hscale n
  rw [mul_pow (4 * (n : ℝ) * D) (h : ℝ)] at hpow
  have hupper : ((integerScalarCubeSet α L).card : ℝ) ≤ (2 * (L : ℝ)) ^ n := by
    have h := Finset.card_le_univ (integerScalarCubeSet α L)
    rw [integerScalarCubeBox_card] at h
    exact_mod_cast h
  have hcard : 0 < ((integerScalarCubeSet α H).card : ℝ) := by
    exact_mod_cast (integerScalarCubeSet_nonempty α H hH).card_pos
  apply (div_le_iff₀ hcard).mpr
  apply (hupper.trans hpow).trans
  change (4 * (n : ℝ) * D) ^ n * (h : ℝ) ^ n ≤ _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlow)
    (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (Nat.cast_nonneg D)) n)

theorem containedProgressionCubeLaw_eventProbability_le
    {K : Type*} [Fintype K] [DecidableEq K]
    (L H step : K → ℕ) (c : K → ℤ) (hL : ∀ k, 0 < L k) (hH : ∀ k, 0 < H k)
    (hstep : ∀ k, 0 < step k)
    (hsubset : ∀ k, integerProgressionSupport (c k) (step k : ℤ) (H k) ⊆
      Finset.Ico (0 : ℤ) (L k : ℤ))
    (E : (∀ k, IntegerScalarCubeBox α (L k)) → Prop) :
    (containedProgressionCubeLaw (α := α) L H step c hL hH hsubset).eventProbability E ≤
      (∏ k, ((integerScalarCubeSet α (L k)).card : ℝ) / (integerScalarCubeSet α (H k)).card) *
        (FiniteProbabilityWeights.pi (fun k => integerScalarCubeWeights α (L k) (hL k))).eventProbability E := by
  let p := fun k => integerScalarCubeWeights α (H k) (hH k)
  let F := fun k => containedProgressionCubeMap α (L k) (H k) (step k) (c k) (hL k) (hsubset k)
  let q := fun k => (p k).fiberLaw (F k)
  have ht := FiniteProbabilityWeights.complexMean_pi_transport_fintype p q F (fun _ y => y)
    (fun k φ => ((p k).fiberLaw_complexMean (F k) φ).symm)
    (fun y => ((if E y then 1 else 0 : ℝ) : ℂ))
  have he := congrArg Complex.re ht
  simp only [FiniteProbabilityWeights.complexMean_re, Complex.ofReal_re] at he
  have hlaw : (containedProgressionCubeLaw (α := α) L H step c hL hH hsubset).eventProbability E =
      (FiniteProbabilityWeights.pi q).eventProbability E := by
    unfold FiniteProbabilityWeights.eventProbability containedProgressionCubeLaw
    rw [FiniteProbabilityWeights.fiberLaw_mean]
    exact he
  rw [hlaw]
  exact FiniteProbabilityWeights.pi_eventProbability_le q
    (fun k => integerScalarCubeWeights α (L k) (hL k)) _
    (fun k y => containedScalarProgression_weight_le_card_ratio
      (c k) (hL k) (hH k) (hstep k) (hsubset k) y) E

theorem containedProgressionKernel_explicit_probability_le
    {K : Type*} [Fintype K] [DecidableEq K] [Nonempty α]
    (hK : Fintype.card α * (Fintype.card α + 2) ≤ Fintype.card K) (selection : α ↪ K)
    {L D : ℕ} {η : ℝ} (hL : 0 < L) (hD : 0 < D) (hη : 0 < η)
    (hlarge : scalarKernelCutoff α K 1 D η ≤ L)
    (H step : K → ℕ) (c : K → ℤ) (hH : ∀ k, 0 < H k) (hstep : ∀ k, 0 < step k)
    (hLH : ∀ k, L ≤ D * H k)
    (hsubset : ∀ k, integerProgressionSupport (c k) (step k : ℤ) (H k) ⊆
      Finset.Ico (0 : ℤ) (L : ℤ)) :
    (containedProgressionCubeLaw (α := α) (fun _ => L) H step c (fun _ => hL) hH hsubset).eventProbability
      (fun x => ¬GoodScalarKernelTuple selection (1 / (scalarKernelCutoff α K 1 D η : ℝ))
        (scalarKernelCutoff α K 1 D η) x) ≤ η := by
  let C := scalarKernelConditioningConstant α K 1 D
  have hC : 0 < C := scalarKernelConditioningConstant_pos α K (by norm_num) hD
  have hsize (k) : Fintype.card α + 1 ≤ H k := by
    simpa only [Nat.mul_one] using scalarKernelCutoff_window_size α K
      (show 0 < 1 by norm_num) hD hη hlarge (hLH k)
  have hcap : (∏ k, ((integerScalarCubeSet α L).card : ℝ) / (integerScalarCubeSet α (H k)).card) ≤ C := by
    calc
      _ ≤ ∏ _k : K, scalarCubeResidueDensityCap α D := Finset.prod_le_prod₀
        (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun k _ => integerScalarCubeSet_card_ratio_le (hH k) (hsize k) (hLH k))
      _ = C := by simp only [C, scalarKernelConditioningConstant, Nat.one_mul,
          Finset.prod_const, Finset.card_univ]
  have h := containedProgressionCubeLaw_eventProbability_le (fun _ => L) H step c
    (fun _ => hL) hH hstep hsubset
    (fun x => ¬GoodScalarKernelTuple selection (1 / (scalarKernelCutoff α K 1 D η : ℝ))
      (scalarKernelCutoff α K 1 D η) x)
  apply h.trans
  calc
    _ ≤ C * (FiniteProbabilityWeights.pi (fun _ : K => integerScalarCubeWeights α L hL)).eventProbability
        (fun x => ¬GoodScalarKernelTuple selection (1 / (scalarKernelCutoff α K 1 D η : ℝ))
          (scalarKernelCutoff α K 1 D η) x) := mul_le_mul_of_nonneg_right hcap
            (FiniteProbabilityWeights.eventProbability_nonneg _ _)
    _ ≤ C * scalarKernelAdjustedAccuracy α K 1 D η := mul_le_mul_of_nonneg_left
      (scalarKernel_explicit_probability_le_of_card_le α K hK selection (by norm_num) hD hη hL hlarge) hC.le
    _ = η := by
      change C * (η / C) = η
      exact mul_div_cancel₀ η hC.ne'

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel
open VectorPolynomial
open scoped Classical

variable {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
local notation "Row" => (fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (Fin.val j + 1)})

theorem physicalRowsStandardEquiv_symm_sample {X : Type*}
    (d : ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : X → (Unit ⊕ Fin q) → ℤ) :
    (physicalRowsStandardEquiv U).symm (physicalCubeEuclideanSample U d p hm v) =
      physicalCubeRowSample U d (fun j => (Subtype.val : Row j → Finset (Fin q))) p hm v := by
  rw [← physicalRowsToStandard_sample U d p hp hm]
  rfl

theorem physicalCubePositiveTest_rows {X : Type*}
    (d : ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (g : EuclideanJetLayers U Row → ℝ)
    (test : Finset (Fin q) → (X → ℝ) → ℂ) (v : X → (Unit ⊕ Fin q) → ℤ) :
    physicalCubePositiveTest U d p hm (fun z => g ((physicalRowsStandardEquiv U).symm z)) test v =
      physicalCubeSiteTest test v *
        (g (physicalCubeRowSample U d (fun j => (Subtype.val : Row j → Finset (Fin q))) p hm v) : ℂ) := by
  simp only [physicalCubePositiveTest, physicalRowsStandardEquiv_symm_sample U d p hp hm]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (X : Type*) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
local notation "hwidths" => narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
local notation "baseDensity" => allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem
local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "hSides" => (Sum.rec (fun _ : G => S.positive) (allocatedPrincipalSides_pos B U b S))

variable (H : LayerSamplerVariables G I n B → ℕ) (hH : ∀ k, 0 < H k)
variable (c : LayerSamplerVariables G I n B → ℤ) (step : ℕ)
variable (hsubset : ∀ k : LayerSamplerVariables G I n B,
  integerProgressionSupport (c k) (step : ℤ) (H k) ⊆
  Finset.Ico (0 : ℤ)
    ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) k : ℕ) : ℤ))

local notation "kernelLaw" => containedProgressionCubeLaw (α := Fin dim)
  (fun _ : G => S.value) (fun g => H (Sum.inl g)) (fun _ => step) (fun g => c (Sum.inl g))
  (fun _ => S.positive) (fun g => hH (Sum.inl g)) (fun g => hsubset (Sum.inl g))
local notation "principalLaw" => containedProgressionCubeLaw (α := Fin dim)
  (allocatedPrincipalSides B U b S) (fun j => H (Sum.inr j)) (fun _ => step) (fun j => c (Sum.inr j))
  (allocatedPrincipalSides_pos B U b S) (fun j => hH (Sum.inr j)) (fun j => hsubset (Sum.inr j))

noncomputable def allocatedSlicedTupleValue
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
    (f : (X → ℤ) → ℂ) : ℂ :=
  (𝔼 base ∈ bases, ∑' z,
    ((selectedResidueSmoothPMF stride cells widths hwidths hmass z).toReal : ℂ) *
      (physicalCubeSiteTest (integerSelfSiteTest dim f)
        (physicalCubeRootDifferences
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) base z) *
        (baseDensity base z : ℂ))) /
    (selectedJointDensityMass bases stride cells widths baseDensity : ℂ)

omit [DecidableEq G] [∀ index, DecidableEq (I index)] [∀ axis, DecidableEq (B axis)]
    [∀ index, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J index)) (euclideanSubspace (U index)))] in
private theorem allocatedSlicedTupleValue_coordinates
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
    (f : (X → ℤ) → ℂ) :
    allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases x y f =
    (𝔼 base ∈ bases, ∑' z,
      ((selectedResidueSmoothPMF stride cells widths hwidths hmass z).toReal : ℂ) *
        (physicalCubeSiteTest (integerSelfSiteTest dim f)
          (physicalCubeRootDifferences
            (fun k => ((Sum.rec x y k : IntegerScalarCubeBox (Fin dim) (sides k)) none : ℤ))
            (fun j k => ((Sum.rec x y k : IntegerScalarCubeBox (Fin dim) (sides k)) (some j) : ℤ)) base z) *
          (baseDensity base z : ℂ))) /
      (selectedJointDensityMass bases stride cells widths baseDensity : ℂ) := by
  have hroot : allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y =
      (fun k => ((Sum.rec x y k : IntegerScalarCubeBox (Fin dim) (sides k)) none : ℤ)) := by
    funext k
    cases k <;> exact zero_add _
  have hdirs : allocatedPhysicalCubeDirections B U b S x y =
      (fun j k => ((Sum.rec x y k : IntegerScalarCubeBox (Fin dim) (sides k)) (some j) : ℤ)) := by
    funext j k
    cases k <;> rfl
  unfold allocatedSlicedTupleValue
  rw [hroot, hdirs]

omit [∀ index, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J index)) (euclideanSubspace (U index)))] in
theorem allocatedSlicedCubeSource_disintegrate (f : (X → ℤ) → ℂ) :
    allocatedSlicedCubeSource (dim := dim) B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases H hH c step f =
    (kernelLaw).complexMean (fun x => (principalLaw).complexMean (fun y =>
      allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
        N hN hW hτ hξ stride cells hmass bases x y f)) := by
  let value := fun t : LayerSamplerVariables G I n B → Option (Fin dim) → ℤ =>
    (𝔼 base ∈ bases, ∑' z,
      ((selectedResidueSmoothPMF stride cells widths hwidths hmass z).toReal : ℂ) *
        (physicalCubeSiteTest (integerSelfSiteTest dim f)
          (physicalCubeRootDifferences (fun k => t k none) (fun j k => t k (some j)) base z) *
          (baseDensity base z : ℂ))) /
      (selectedJointDensityMass bases stride cells widths baseDensity : ℂ)
  have ht := containedProgressionCubeLaw_complexMean (α := Fin dim)
    sides H (fun _ => step) c hSides hH hsubset value
  have hsource : allocatedSlicedCubeSource (dim := dim) B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases H hH c step f =
      (containedProgressionCubeLaw (α := Fin dim) sides H (fun _ => step) c hSides hH hsubset).complexMean
        (fun y => value (fun k i => (y k i : ℤ))) := by
    refine Eq.trans ?_ ht.symm
    unfold allocatedSlicedCubeSource
    apply congrArg (FiniteProbabilityWeights.pi
      (fun k => integerScalarCubeWeights (Fin dim) (H k) (hH k))).complexMean
    funext y
    dsimp only [value]
    have hroot : (fun k => (if (none : Option (Fin dim)) = none then c k else 0) +
        (step : ℤ) * (y k none : ℤ)) = commonStridePoint c step (fun k => (y k none : ℤ)) := rfl
    have hdir : (fun j k => (if some j = (none : Option (Fin dim)) then c k else 0) +
        (step : ℤ) * (y k (some j) : ℤ)) = (fun j k => (step : ℤ) * (y k (some j) : ℤ)) := by
      funext j k
      exact zero_add _
    rw [hroot, hdir]
  refine hsource.trans ((containedProgressionCubeLaw_sum sides H (fun _ => step) c hSides hH
    hsubset (fun y => value (fun k i => (y k i : ℤ)))).trans ?_)
  apply congrArg (kernelLaw).complexMean
  funext x
  apply congrArg (principalLaw).complexMean
  funext y
  exact (allocatedSlicedTupleValue_coordinates B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases x y f).symm

include hbases htotal in
omit [DecidableEq G] [∀ index, DecidableEq (I index)] [∀ axis, DecidableEq (B axis)] in
theorem allocatedSlicedTupleValue_pathLaw
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
    (f : (X → ℤ) → ℂ) :
    allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases x y f =
    (allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases hbases htotal).complexMean (fun z =>
      physicalCubeSiteTest (integerSelfSiteTest dim f)
        (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) z.1.val z.2.val)) := by
  exact (selectedJointFiniteLaw_weighted_expectation bases hbases stride cells widths hwidths hmass
    baseDensity (allocatedJointBaseDensity_nonneg B U b hb o hR hσ S X poly hmem) htotal _).symm

include hbases htotal in
omit [DecidableEq G] [∀ index, DecidableEq (I index)] [∀ axis, DecidableEq (B axis)] in
theorem allocatedSlicedTupleValue_norm_le
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
    (f : (X → ℤ) → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1) :
    ‖allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases x y f‖ ≤ 1 := by
  rw [allocatedSlicedTupleValue_pathLaw B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases hbases htotal]
  let law := allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases hbases htotal
  apply (law.norm_complexMean_le_mean_norm _).trans
  exact (law.mean_mono (fun _ => physicalCubeSiteTest_norm_le _
    (integerSelfSiteTest_norm_le dim f hf) _)).trans_eq (law.mean_const 1)

include hbases htotal in

theorem allocatedSlicedCubeSource_good_residue_selection
    (f : (X → ℤ) → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    (Good : (G → IntegerScalarCubeBox (Fin dim) S.value) → Prop)
    {δ η : ℝ} (hδ : 0 < δ)
    (hbad : (kernelLaw).eventProbability (fun x => ¬Good x) ≤ η)
    (hlarge : δ + η ≤ (allocatedSlicedCubeSource (dim := dim) B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases H hH c step f).re)
    (q : (G → IntegerScalarCubeBox (Fin dim) S.value) → ℕ) [∀ x, NeZero (q x)] :
    ∃ (x : G → IntegerScalarCubeBox (Fin dim) S.value),
      0 < (kernelLaw).weight x ∧ Good x ∧
    ∃ (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (q x))
      (hr : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
        (fun j => H (Sum.inr j)) (fun j => hH (Sum.inr j))).mass
          (Finset.univ.filter (fun y => principalResidueLabel (q x) y = r))),
      δ ≤ ((containedSupportedProgressionLaw B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (fun j => H (Sum.inr j)) (fun _ => step)
        (fun j => c (Sum.inr j)) (allocatedPrincipalSides_pos B U b S)
        (fun j => hH (Sum.inr j)) (fun j => hsubset (Sum.inr j)) (q x) r hr).complexMean
        (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
          N hN hW hτ hξ stride cells hmass bases x y f)).re := by
  let value := fun x y => allocatedSlicedTupleValue (dim := dim) B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases x y f
  have hbound (x) : ‖(principalLaw).complexMean (value x)‖ ≤ 1 := by
    apply ((principalLaw).norm_complexMean_le_mean_norm _).trans
    exact ((principalLaw).mean_mono (fun y => allocatedSlicedTupleValue_norm_le B U b hb o hR hσ S
      X poly hmem N hN hW hτ hξ stride cells hmass bases hbases htotal x y f hf)).trans_eq
        ((principalLaw).mean_const 1)
  rw [allocatedSlicedCubeSource_disintegrate B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases H hH c step hsubset] at hlarge
  obtain ⟨x, hx, hg, hv⟩ := (kernelLaw).exists_good_ge_complexMean_re_sub_bad Good
    (fun x => (principalLaw).complexMean (value x)) hbound hδ hbad hlarge
  let raw := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
    (fun j => H (Sum.inr j)) (fun j => hH (Sum.inr j))
  let transport := containedProgressionTupleMap (α := Fin dim) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (fun j => H (Sum.inr j)) (fun _ => step)
    (fun j => c (Sum.inr j)) (allocatedPrincipalSides_pos B U b S) (fun j => hsubset (Sum.inr j))
  have hraw : raw.complexMean (fun y => value x (transport y)) =
      (principalLaw).complexMean (value x) :=
    (raw.fiberLaw_complexMean transport (value x)).symm
  obtain ⟨r, hr, hc⟩ := raw.exists_positive_fiber_ge_complexMean_re
    (principalResidueLabel (q x)) (fun y => value x (transport y))
  refine ⟨x, hx, hg, r, hr, ?_⟩
  have hcond := (raw.condition (Finset.univ.filter (fun y => principalResidueLabel (q x) y = r)) hr).fiberLaw_complexMean
    transport (value x)
  exact ((hv.trans_eq (congrArg Complex.re hraw.symm)).trans hc).trans_eq
    (congrArg Complex.re hcond.symm)

include hbases htotal in

theorem allocatedSlicedCubeSource_good_kernel_residue
    [Nonempty (Fin dim)]
    (selection : Fin dim ↪ G) (hG : dim * (dim + 2) ≤ Fintype.card G)
    {D : ℕ} (hD : 0 < D) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hkernel : scalarKernelCutoff (Fin dim) G 1 D η ≤ S.value)
    (hstep : 0 < step) (hLH : ∀ g, S.value ≤ D * H (Sum.inl g))
    (f : (X → ℤ) → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    (hlarge : δ + η ≤ (allocatedSlicedCubeSource (dim := dim) B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases H hH c step f).re)
    (q : (G → IntegerScalarCubeBox (Fin dim) S.value) → ℕ) [∀ x, NeZero (q x)] :
    let Mk := scalarKernelCutoff (Fin dim) G 1 D η
    ∃ (x : G → IntegerScalarCubeBox (Fin dim) S.value),
      0 < (kernelLaw).weight x ∧ GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x ∧
    ∃ (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (q x))
      (hr : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
        (fun j => H (Sum.inr j)) (fun j => hH (Sum.inr j))).mass
          (Finset.univ.filter (fun y => principalResidueLabel (q x) y = r))),
      δ ≤ ((containedSupportedProgressionLaw B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (fun j => H (Sum.inr j)) (fun _ => step)
        (fun j => c (Sum.inr j)) (allocatedPrincipalSides_pos B U b S)
        (fun j => hH (Sum.inr j)) (fun j => hsubset (Sum.inr j)) (q x) r hr).complexMean
        (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
          N hN hW hτ hξ stride cells hmass bases x y f)).re := by
  intro Mk
  have hbad := containedProgressionKernel_explicit_probability_le
    (by simpa only [Fintype.card_fin] using hG) selection S.positive hD hη hkernel
    (fun g => H (Sum.inl g)) (fun _ => step) (fun g => c (Sum.inl g))
    (fun g => hH (Sum.inl g)) (fun _ => hstep) hLH (fun g => hsubset (Sum.inl g))
  exact allocatedSlicedCubeSource_good_residue_selection B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases hbases htotal H hH c step hsubset f hf
    (GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk) hδ hbad hlarge q

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (X : Type*) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
local notation "hwidths" => narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
local notation "baseDensity" => allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem
local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "Z" => selectedJointDensityMass bases stride cells widths baseDensity

include hbases in
omit [DecidableEq G] [∀ index, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J index)) (euclideanSubspace (U index)))] in
theorem allocatedSlicedTupleValue_select_base
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (law : FiniteProbabilityWeights (PrincipalIntegerTuples B (layerSamplerDegree I n)
      (Fin dim) (allocatedPrincipalSides B U b S)))
    (f : (X → ℤ) → ℂ) {κ : ℝ}
    (hsource : κ ≤ (law.complexMean (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases x y f)).re) :
    ∃ base ∈ bases,
      κ ≤ (law.complexMean (fun y => ∑' z,
        ((selectedResidueSmoothPMF stride cells widths hwidths hmass z).toReal : ℂ) *
          (physicalCubeSiteTest (integerSelfSiteTest dim f)
            (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
              (allocatedPhysicalCubeDirections B U b S x y) base z) * (baseDensity base z : ℂ))) /
        (Z : ℂ)).re := by
  let value := fun base => law.complexMean (fun y => ∑' z,
    ((selectedResidueSmoothPMF stride cells widths hwidths hmass z).toReal : ℂ) *
      (physicalCubeSiteTest (integerSelfSiteTest dim f)
        (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) base z) * (baseDensity base z : ℂ))) / (Z : ℂ)
  have hmean : law.complexMean (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases x y f) = 𝔼 base ∈ bases, value base := by
    simp only [allocatedSlicedTupleValue, FiniteProbabilityWeights.complexMean_div,
      FiniteProbabilityWeights.complexMean_finset_expect, Finset.expect_div, value]
  rw [hmean, ← FiniteProbabilityWeights.uniformFinset_complexMean bases hbases value] at hsource
  obtain ⟨base, _, hbase⟩ := (FiniteProbabilityWeights.uniformFinset bases hbases).exists_positive_weight_ge_complexMean_re
    (fun base => value base.val)
  exact ⟨base.val, base.property, hsource.trans hbase⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

universe uX

theorem exists_allocated_sliced_projected_source (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    [DecidableEq (LayerSamplerVariables G I n B)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (x : G → IntegerScalarCubeBox (Fin q) S.value)
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P W : ℝ} (_hP : 0 ≤ P) (_hm : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hW : 0 ≤ W) (_hbudget : allocatedPhysicalRootBudget B U basis S (fun _ => 0) ≤ W)
    (_hWP : W ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M)
    {X : Type uX} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {τ ξ : ℝ} (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (hN : ∀ i, 0 < N i) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (signal : (X → ℤ) → ℂ) (_hsignal : ∀ v, ‖signal v‖ ≤ 1)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty)
    (D : ℕ)
    (f : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S) →
      EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ),
    let density := allocatedCoefficientDensity B U basis hb o hR hσ S
    ∀ (_hproject : ∀ y, physicalDensityProjection.{_, _, uX, 0} U
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) D density (f y)),
    let widths := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (hwidths : ∀ z, 0 < widths z) (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
    ∀ law : FiniteProbabilityWeights (PrincipalIntegerTuples B (layerSamplerDegree I n)
      (Fin q) (allocatedPrincipalSides B U basis S)),
    let Z := selectedJointDensityMass bases stride T widths (allocatedJointBaseDensity B U basis hb o hR hσ S X p hm)
    ∀ (_hZ : 0 < Z) (_hZi : Z⁻¹ ≤ Real.exp P) {κ : ℝ},
    κ ≤ (law.complexMean (fun y => allocatedSlicedTupleValue B U basis hb o hR hσ S X p hm
      N hN _hW _hτ _hξ stride T hmass bases x y signal)).re →
    ∃ base ∈ bases,
      let projected := fun y => ∑' z,
        ((selectedResidueSmoothPMF stride T widths hwidths hmass z).toReal : ℂ) *
          physicalCubePositiveTest U D p hm (f y) (integerSelfSiteTest q signal) (physicalCubeRootDifferences
            (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U basis S x y) base z)
      κ - Real.exp (-P) ≤ (law.complexMean projected / (Z : ℂ)).re := by
  obtain ⟨A, hA, hprojection⟩ := exists_allocated_original_density_projection_law m q
  refine ⟨A, hA, ?_⟩
  intro G _ _ I _ _ n B _ _ _ J _ U _ basis R σ S x hb o hR hσ C V hC hV
    hσ1 Cinv hCinv hchart hsmall P W hP hmSize hK hW hroot hWP hL hRP hσP hcount hI hn hJ
    hAP hCP hVP M hperiod X _ _ hX hdim p hp hm stride hs hsP τ ξ hτ hτP hξ hξ1 hξP
    N hN hsize rank hrank hRank signal hsignal T hT bases hbases D f density hproject widths hwidths hmass
    law Z hZ hZi κ hsource
  obtain ⟨base, hbase, hpositive⟩ := allocatedSlicedTupleValue_select_base B U basis hb o hR hσ S X p hm
    N hN hW hτ hξ stride T hmass bases hbases x law signal hsource
  have he := hprojection B U basis S (fun _ => 0) x hb o hR hσ C V hC hV hσ1
    Cinv hCinv hchart hsmall hP hmSize hK hW hroot hWP hL hRP hσP hcount hI hn hJ hAP hCP hVP
    hperiod hX hdim p hp hm base stride hs hsP hτ hτP hξ hξ1 hξP N hsize hrank hRank
    (integerSelfSiteTest q signal) (integerSelfSiteTest_norm_le q signal hsignal) T hT D f hproject
    hZ hZi hwidths hmass law
  refine ⟨base, hbase, ?_⟩
  dsimp only at he ⊢
  have hdiff := (Complex.re_le_norm _).trans he
  rw [Complex.sub_re] at hdiff
  change κ ≤ _ at hpositive
  dsimp only [allocatedJointBaseDensity] at hpositive
  linarith only [hpositive, hdiff]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

universe uX

theorem exists_allocated_sliced_rows_projected_source (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    [DecidableEq (LayerSamplerVariables G I n B)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (x : G → IntegerScalarCubeBox (Fin q) S.value)
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P W : ℝ} (_hP : 0 ≤ P) (_hm : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hW : 0 ≤ W) (_hbudget : allocatedPhysicalRootBudget B U basis S (fun _ => 0) ≤ W)
    (_hWP : W ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M)
    {X : Type uX} [Fintype X] [DecidableEq X]
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {τ ξ : ℝ} (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (hN : ∀ i, 0 < N i) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (signal : (X → ℤ) → ℂ) (_hsignal : ∀ v, ‖signal v‖ ≤ 1)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty)
    (D : ℕ)
    (f : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S) →
      EuclideanJetLayers U (fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)}) → ℝ),
    let density := allocatedCoefficientDensity B U basis hb o hR hσ S
    ∀ (_hproject : ∀ y, physicalDensityProjection.{_, _, uX, 0} U
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) D density (fun z => f y ((physicalRowsStandardEquiv U).symm z))),
    let widths := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (hwidths : ∀ z, 0 < widths z) (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
    ∀ law : FiniteProbabilityWeights (PrincipalIntegerTuples B (layerSamplerDegree I n)
      (Fin q) (allocatedPrincipalSides B U basis S)),
    let Z := selectedJointDensityMass bases stride T widths (allocatedJointBaseDensity B U basis hb o hR hσ S X p hm)
    ∀ (_hZ : 0 < Z) (_hZi : Z⁻¹ ≤ Real.exp P) {κ : ℝ},
    κ ≤ (law.complexMean (fun y => allocatedSlicedTupleValue B U basis hb o hR hσ S X p hm
      N hN _hW _hτ _hξ stride T hmass bases x y signal)).re →
    ∃ base ∈ bases,
      let projected := fun y => ∑' z,
        ((selectedResidueSmoothPMF stride T widths hwidths hmass z).toReal : ℂ) *
          (physicalCubeSiteTest (integerSelfSiteTest q signal) (physicalCubeRootDifferences
            (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U basis S x y) base z) *
          (f y (physicalCubeRowSample U D (fun j =>
            (Subtype.val : {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (j.val + 1)} → Finset (Fin q))) p hm
            (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
              (allocatedPhysicalCubeDirections B U basis S x y) base z)) : ℂ))
      κ - Real.exp (-P) ≤ (law.complexMean projected / (Z : ℂ)).re := by
  obtain ⟨A, hA, hprojection⟩ := exists_allocated_sliced_projected_source.{uX} m q
  refine ⟨A, hA, ?_⟩
  intro G _ _ I _ _ n B _ _ _ J _ U _ basis R σ S x hb o hR hσ C V hC hV
    hσ1 Cinv hCinv hchart hsmall P W hP hmSize hK hW hroot hWP hL hRP hσP hcount hI hn hJ
    hAP hCP hVP M hperiod X _ _ hX hdim p hp hm stride hs hsP τ ξ hτ hτP hξ hξ1 hξP
    N hN hsize rank hrank hRank signal hsignal T hT bases hbases D f density hproject widths hwidths hmass
    law Z hZ hZi κ hsource
  obtain ⟨base, hbase, he⟩ := hprojection B U basis S x hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall
    hP hmSize hK hW hroot hWP hL hRP hσP hcount hI hn hJ hAP hCP hVP hperiod hX hdim p hp hm
    stride hs hsP hτ hτP hξ hξ1 hξP N hN hsize hrank hRank signal hsignal T hT bases hbases D
    (fun y z => f y ((physicalRowsStandardEquiv U).symm z)) hproject hwidths hmass law hZ hZi hsource
  refine ⟨base, hbase, ?_⟩
  simpa only [physicalCubePositiveTest_rows U D p hp hm] using he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedSlicedDenseKernelSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (X : Type*) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
local notation "hwidths" => narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
local notation "baseDensity" => allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem
local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "hSides" => (Sum.rec (fun _ : G => S.positive) (allocatedPrincipalSides_pos B U b S))

variable (H : LayerSamplerVariables G I n B → ℕ) (hH : ∀ k, 0 < H k)
variable (c : LayerSamplerVariables G I n B → ℤ) (step : ℕ)
variable (hsubset : ∀ k : LayerSamplerVariables G I n B,
  integerProgressionSupport (c k) (step : ℤ) (H k) ⊆
  Finset.Ico (0 : ℤ)
    ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) k : ℕ) : ℤ))

local notation "kernelLaw" => containedProgressionCubeLaw (α := Fin dim)
  (fun _ : G => S.value) (fun g => H (Sum.inl g)) (fun _ => step) (fun g => c (Sum.inl g))
  (fun _ => S.positive) (fun g => hH (Sum.inl g)) (fun g => hsubset (Sum.inl g))
local notation "principalLaw" => containedProgressionCubeLaw (α := Fin dim)
  (allocatedPrincipalSides B U b S) (fun j => H (Sum.inr j)) (fun _ => step) (fun j => c (Sum.inr j))
  (allocatedPrincipalSides_pos B U b S) (fun j => hH (Sum.inr j)) (fun j => hsubset (Sum.inr j))

include hbases htotal in
theorem allocatedSlicedCubeSource_good_kernel_dense_residue
    [Nonempty (Fin dim)]
    (selection : Fin dim ↪ G) (hG : dim * (dim + 2) ≤ Fintype.card G)
    {F gain : ℝ} (hgain : 0 < gain)
    (hkernel : scalarKernelCutoff (Fin dim) G 1 ⌈Real.exp F⌉₊ (gain / 2) ≤ S.value)
    (hstep : 0 < step) (hcounts : ∀ g, Real.exp (-F) * S.value ≤ (H (Sum.inl g) : ℝ))
    (f : (X → ℤ) → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    (hlarge : gain ≤ (allocatedSlicedCubeSource (dim := dim) B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases H hH c step f).re)
    (q : (G → IntegerScalarCubeBox (Fin dim) S.value) → ℕ) [∀ x, NeZero (q x)] :
    let Mk := scalarKernelCutoff (Fin dim) G 1 ⌈Real.exp F⌉₊ (gain / 2)
    ∃ (x : G → IntegerScalarCubeBox (Fin dim) S.value),
      0 < (kernelLaw).weight x ∧ GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x ∧
    ∃ (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (q x))
      (hr : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
        (fun j => H (Sum.inr j)) (fun j => hH (Sum.inr j))).mass
          (Finset.univ.filter (fun y => principalResidueLabel (q x) y = r))),
      gain / 2 ≤ ((containedSupportedProgressionLaw B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (fun j => H (Sum.inr j)) (fun _ => step)
        (fun j => c (Sum.inr j)) (allocatedPrincipalSides_pos B U b S)
        (fun j => hH (Sum.inr j)) (fun j => hsubset (Sum.inr j)) (q x) r hr).complexMean
        (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
          N hN hW hτ hξ stride cells hmass bases x y f)).re := by
  intro Mk
  have hD : 0 < ⌈Real.exp F⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos F)
  have hLH (g : G) : S.value ≤ ⌈Real.exp F⌉₊ * H (Sum.inl g) := by
    have h := mul_le_mul_of_nonneg_left (hcounts g) (Real.exp_nonneg F)
    have hl : (S.value : ℝ) ≤ Real.exp F * H (Sum.inl g) := by
      simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] using h
    exact_mod_cast hl.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  exact allocatedSlicedCubeSource_good_kernel_residue B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases hbases htotal H hH c step hsubset
    selection hG hD (half_pos hgain) (half_pos hgain) hkernel hstep hLH f hf
    (by simpa only [add_halves] using hlarge) q

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedDetectedCanonicalPeriod
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical BigOperators

variable {α G X : Type*} [Fintype α] [DecidableEq α] [Fintype G] [Fintype X]
variable {L M : ℕ} (selection : α ↪ G) (stride : X → ℕ) (height : ℕ)

noncomputable def canonicalSlicedModulus (x : G → IntegerScalarCubeBox α L) : ℕ :=
  if hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x then
    residueRefinedPeriod (kernelPeriodCandidate (height + 1)
      (goodKernelUniformCandidate selection x hx height)) stride
  else 1

theorem canonicalSlicedModulus_good (x : G → IntegerScalarCubeBox α L)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x) :
    canonicalSlicedModulus (M := M) selection stride height x =
      residueRefinedPeriod (kernelPeriodCandidate (height + 1)
        (goodKernelUniformCandidate selection x hx height)) stride := by
  simp only [canonicalSlicedModulus, dite_eq_left hx]

theorem canonicalSlicedModulus_pos (hs : ∀ i, 0 < stride i)
    (x : G → IntegerScalarCubeBox α L) :
    0 < canonicalSlicedModulus (M := M) selection stride height x := by
  unfold canonicalSlicedModulus
  split_ifs with hx
  · exact residueRefinedPeriod_pos (kernelPeriodCandidate_pos _ _) stride hs
  · norm_num

theorem canonicalSlicedModulus_le_exp {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hM : (M : ℝ) ≤ Real.exp P) (hs : ∀ i, (stride i : ℝ) ≤ Real.exp Q)
    (x : G → IntegerScalarCubeBox α L) :
    (canonicalSlicedModulus (M := M) selection stride height x : ℝ) ≤
      Real.exp ((height + 1 : ℕ) * P + Fintype.card X * Q) := by
  unfold canonicalSlicedModulus
  split_ifs with hx
  · exact residueRefinedPeriod_exp_bound _ stride
      (kernelPeriodCandidate_le_exp hM (height + 1) _) hs
  · exact_mod_cast Real.one_le_exp (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hP) (mul_nonneg (Nat.cast_nonneg _) hQ))

theorem canonicalSlicedModulus_candidate_dvd
    (x : G → IntegerScalarCubeBox α L)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    (candidate : Fin M) (hc : candidate = goodKernelUniformCandidate selection x hx height) :
    kernelPeriodCandidate (height + 1) candidate ∣
      canonicalSlicedModulus (M := M) selection stride height x := by
  subst candidate
  rw [canonicalSlicedModulus_good selection stride height x hx]
  exact ⟨∏ i, stride i, rfl⟩

theorem canonicalSlicedModulus_stride_period_dvd
    (x : G → IntegerScalarCubeBox α L)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    (candidate : Fin M) (hc : candidate = goodKernelUniformCandidate selection x hx height) (i : X) :
    stride i * kernelPeriodCandidate (height + 1) candidate ∣
      canonicalSlicedModulus (M := M) selection stride height x := by
  subst candidate
  rw [canonicalSlicedModulus_good selection stride height x hx]
  exact stride_mul_dvd_residueRefinedPeriod _ stride i

end Erdos3

end

section

namespace Erdos3

variable {α G X : Type*} [Fintype α] [DecidableEq α] [Fintype G] [Fintype X]
variable {L M : ℕ} (selection : α ↪ G) (stride : X → ℕ) (height : ℕ)

theorem canonicalSlicedModulus_jet_period
    (x : G → IntegerScalarCubeBox α L)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    {O : Type*} [Fintype O] (degree : ℕ) (hdegree : degree ≤ height + 1)
    (rows : O → Finset α) (hinj : Function.Injective rows) (hrows : ∀ o, (rows o).card ≤ degree) :
    integerScalarLattice O (canonicalSlicedModulus (M := M) selection stride height x : ℤ) ≤
      (scalarKernelIntegerJet x degree rows).mulVecLin.range := by
  have hd := canonicalSlicedModulus_candidate_dvd selection stride height x hx
    (goodKernelUniformCandidate selection x hx height) rfl
  exact (integerScalarLattice_le_of_nat_dvd hd).trans
    ((goodKernelUniformCandidate_spec selection x hx height).2 O degree hdegree rows hinj hrows)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {s : ℕ} (X : Type) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "kernelLaw" => FiniteProbabilityWeights.pi
  (fun _ : G => integerScalarCubeWeights (Fin (s + 2)) S.value S.positive)

local notation "Path" => bases × rectangularWeightIndices 0 widths 1
local notation "pathLaw" => allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem
  N hN hW hτ hξ stride cells hmass bases hbases htotal

theorem allocatedOriginalPathLaw_niltest_good_sliced_source
    (P : Polynomial ℕ)
    {T : Type} [Fintype T] [Nonempty T]
    (e : T → LayerSamplerVariables G I n B → ℤ) (he : Function.Injective e)
    {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
    {L : ∀ z, Tests z → Type} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
    {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
    (D : ∀ z j, RationalFilteredNilmanifold (L z j) s (dims z j))
    (V : ∀ z j, (D z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ z, Tests z → Finset T)
    (c : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
    (step : ∀ z, Tests z → ℕ)
    (H : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ z j, 0 < step z j)
    (hslices : ∀ z j, (slices z j).image e = commonStrideBox (c z j) (step z j) (H z j))
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdense : ∀ z j, IsDenseCommonStrideBox sides p ((slices z j).image e))
    (hdimension : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q)
    (hcomplexity : ∀ z j, (V z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q))
    (hcap : ∀ z j, ((V z j).normBound : ℝ) ≤ 1)
    (f : (X → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 < α) (hαone : α ≤ 1)
    (hmesh : Fintype.card (LayerSamplerVariables G I n B) * Real.exp (-p) ≤ α / 8)
    (hthreshold : Real.exp (-q) ≤ α / 4)
    (hdetected : α ≤ sampledSliceSeminorm (pathLaw)
      (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices
      (fun z j t => star ((V z j).eval (commonStrideIndex (c z j) (step z j) (e t)))) f)
    (selection : Fin (s + 1) ↪ G) (hG : (s + 1) * (s + 3) ≤ Fintype.card G)
    (hkernel : scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (p + 1)⌉₊
      (((Real.exp (-((5 * p + 20) * Fintype.card (LayerSamplerVariables G I n B) + p + 2)) * (α / 2)) *
        Real.exp (-((q + sampledSupportedSlicedDetectionConstant s P) ^ sampledSupportedSlicedDetectionConstant s P)) ^
          (2 ^ (s + 1))) / 2) ≤ S.value)
    (modulus : (G → IntegerScalarCubeBox (Fin (s + 1)) S.value) → ℕ) [∀ x, NeZero (modulus x)] :
    let gain := (Real.exp (-((5 * p + 20) * Fintype.card (LayerSamplerVariables G I n B) + p + 2)) * (α / 2)) *
      Real.exp (-((q + sampledSupportedSlicedDetectionConstant s P) ^ sampledSupportedSlicedDetectionConstant s P)) ^
        (2 ^ (s + 1))
    let Mk := scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (p + 1)⌉₊ (gain / 2)
    ∃ (c₀ : LayerSamplerVariables G I n B → ℤ) (step₀ : ℕ)
      (H₀ : LayerSamplerVariables G I n B → ℕ) (_hstep₀ : 0 < step₀) (hH₀ : ∀ k, 0 < H₀ k),
      (∀ i, integerProgressionSupport (c₀ i) (step₀ : ℤ) (H₀ i) ⊆ Finset.Ico (0 : ℤ) (sides i : ℤ)) ∧
      (∀ i, Real.exp (-(p + 1)) * sides i ≤ (H₀ i : ℝ)) ∧
    ∃ (x : G → IntegerScalarCubeBox (Fin (s + 1)) S.value),
      GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x ∧
    ∃ (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin (s + 1)) → ZMod (modulus x))
      (hr : 0 < (principalTupleWeights (α := Fin (s + 1)) B (layerSamplerDegree I n)
        (fun j => H₀ (Sum.inr j)) (fun j => hH₀ (Sum.inr j))).mass
          (Finset.univ.filter (fun y => principalResidueLabel (modulus x) y = r))),
      ∃ hsubset : ∀ j, integerProgressionSupport (c₀ (Sum.inr j)) (step₀ : ℤ) (H₀ (Sum.inr j)) ⊆
        Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ),
      gain / 2 ≤ ((containedSupportedProgressionLaw B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (fun j => H₀ (Sum.inr j)) (fun _ => step₀)
        (fun j => c₀ (Sum.inr j)) (allocatedPrincipalSides_pos B U b S)
        (fun j => hH₀ (Sum.inr j)) hsubset (modulus x) r hr).complexMean
        (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
          N hN hW hτ hξ stride cells hmass bases x y f)).re := by
  intro gain Mk
  obtain ⟨c₀, step₀, H₀, hstep₀, hH₀, hsubset₀, hcounts₀, _, _, hpositive⟩ :=
    allocatedOriginalPathLaw_niltest_sliced_detection_with_sides B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases hbases htotal P e he D V slices c step H hstep hslices
      p q hp hq hdense hdimension hcomplexity hcap f hf α hα hαone hmesh hthreshold hdetected
  have hgain : 0 < gain := mul_pos (mul_pos (Real.exp_pos _) (half_pos hα)) (pow_pos (Real.exp_pos _) _)
  obtain ⟨x, _, hx, r, hr, hsource⟩ := allocatedSlicedCubeSource_good_kernel_dense_residue
    B U b hb o hR hσ S X poly hmem N hN hW hτ hξ stride cells hmass bases hbases htotal
    H₀ hH₀ c₀ step₀ hsubset₀ selection (by simpa only [Nat.add_assoc] using hG) hgain hkernel hstep₀
    (fun g => hcounts₀ (Sum.inl g)) f hf hpositive modulus
  exact ⟨c₀, step₀, H₀, hstep₀, hH₀, hsubset₀, hcounts₀, x, hx, r, hr,
    (fun j => hsubset₀ (Sum.inr j)), hsource⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {s : ℕ} (X : Type) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "kernelLaw" => FiniteProbabilityWeights.pi
  (fun _ : G => integerScalarCubeWeights (Fin (s + 2)) S.value S.positive)

local notation "Path" => bases × rectangularWeightIndices 0 widths 1
local notation "pathLaw" => allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem
  N hN hW hτ hξ stride cells hmass bases hbases htotal

theorem allocatedOriginalPathLaw_canonical_sliced_source
    (P : Polynomial ℕ)
    {T : Type} [Fintype T] [Nonempty T]
    (e : T → LayerSamplerVariables G I n B → ℤ) (he : Function.Injective e)
    {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
    {L : ∀ z, Tests z → Type} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
    {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
    (D : ∀ z j, RationalFilteredNilmanifold (L z j) s (dims z j))
    (V : ∀ z j, (D z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ z, Tests z → Finset T)
    (c : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
    (step : ∀ z, Tests z → ℕ)
    (H : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ z j, 0 < step z j)
    (hslices : ∀ z j, (slices z j).image e = commonStrideBox (c z j) (step z j) (H z j))
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdense : ∀ z j, IsDenseCommonStrideBox sides p ((slices z j).image e))
    (hdimension : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q)
    (hcomplexity : ∀ z j, (V z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q))
    (hcap : ∀ z j, ((V z j).normBound : ℝ) ≤ 1)
    (f : (X → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 < α) (hαone : α ≤ 1)
    (hmesh : Fintype.card (LayerSamplerVariables G I n B) * Real.exp (-p) ≤ α / 8)
    (hthreshold : Real.exp (-q) ≤ α / 4)
    (hdetected : α ≤ sampledSliceSeminorm (pathLaw)
      (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices
      (fun z j t => star ((V z j).eval (commonStrideIndex (c z j) (step z j) (e t)))) f)
    (selection : Fin (s + 1) ↪ G) (hG : (s + 1) * (s + 3) ≤ Fintype.card G)
    (hkernel : scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (p + 1)⌉₊
      (((Real.exp (-((5 * p + 20) * Fintype.card (LayerSamplerVariables G I n B) + p + 2)) * (α / 2)) *
        Real.exp (-((q + sampledSupportedSlicedDetectionConstant s P) ^ sampledSupportedSlicedDetectionConstant s P)) ^
          (2 ^ (s + 1))) / 2) ≤ S.value)
    (hstride : ∀ i, 0 < stride i) :
    let gain := (Real.exp (-((5 * p + 20) * Fintype.card (LayerSamplerVariables G I n B) + p + 2)) * (α / 2)) *
      Real.exp (-((q + sampledSupportedSlicedDetectionConstant s P) ^ sampledSupportedSlicedDetectionConstant s P)) ^
        (2 ^ (s + 1))
    let Mk := scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (p + 1)⌉₊ (gain / 2)
    let modulus := canonicalSlicedModulus (M := Mk) selection stride m
    ∃ (c₀ : LayerSamplerVariables G I n B → ℤ) (step₀ : ℕ)
      (H₀ : LayerSamplerVariables G I n B → ℕ) (_hstep₀ : 0 < step₀) (hH₀ : ∀ k, 0 < H₀ k),
      (∀ i, integerProgressionSupport (c₀ i) (step₀ : ℤ) (H₀ i) ⊆ Finset.Ico (0 : ℤ) (sides i : ℤ)) ∧
      (∀ i, Real.exp (-(p + 1)) * sides i ≤ (H₀ i : ℝ)) ∧
      (step₀ : ℝ) ≤ 4 * Real.exp (p + 1) ∧
    ∃ (x : G → IntegerScalarCubeBox (Fin (s + 1)) S.value),
      GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x ∧
    ∃ (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin (s + 1)) → ZMod (modulus x))
      (hr : 0 < (principalTupleWeights (α := Fin (s + 1)) B (layerSamplerDegree I n)
        (fun j => H₀ (Sum.inr j)) (fun j => hH₀ (Sum.inr j))).mass
          (Finset.univ.filter (fun y => principalResidueLabel (modulus x) y = r))),
      ∃ hsubset : ∀ j, integerProgressionSupport (c₀ (Sum.inr j)) (step₀ : ℤ) (H₀ (Sum.inr j)) ⊆
        Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ),
      let law := containedSupportedProgressionLaw B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (fun j => H₀ (Sum.inr j)) (fun _ => step₀)
        (fun j => c₀ (Sum.inr j)) (allocatedPrincipalSides_pos B U b S)
        (fun j => hH₀ (Sum.inr j)) hsubset (modulus x) r hr
      gain / 2 ≤ (law.complexMean (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
        N hN hW hτ hξ stride cells hmass bases x y f)).re ∧
      ∃ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin (s + 1)) (allocatedPrincipalSides B U b S),
        0 < law.weight y₀ ∧
        (∀ j, IntegerScalarCube (allocatedPrincipalSides B U b S j) (fun a => (y₀ j a : ℤ))) ∧
        (∀ axis : LayerSamplerAxis I n → Prop,
          0 < (containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
            (allocatedPrincipalSides B U b S) (fun j => H₀ (Sum.inr j)) (fun _ => step₀)
            (fun j => c₀ (Sum.inr j)) (allocatedPrincipalSides_pos B U b S)
            (fun j => hH₀ (Sum.inr j)) hsubset (modulus x) r hr axis).weight (principalAxisRestrict axis y₀)) ∧
        (∀ y, law.weight y ≠ 0 → principalResidueLabel (modulus x) y = principalResidueLabel (modulus x) y₀) := by
  intro gain Mk modulus
  let : ∀ x, NeZero (modulus x) := fun x =>
    ⟨(canonicalSlicedModulus_pos selection stride m hstride x).ne'⟩
  obtain ⟨c₀, step₀, H₀, hstep₀, hH₀, hsubset₀, hdense₀, x, hx, r, hr, hsubset, hsource⟩ :=
    allocatedOriginalPathLaw_niltest_good_sliced_source B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases hbases htotal P e he D V slices c step H hstep hslices
    p q hp hq hdense hdimension hcomplexity hcap f hf α hα hαone hmesh hthreshold hdetected
    selection hG hkernel modulus
  have hgain : 0 < gain := by
    dsimp only [gain]
    exact mul_pos (mul_pos (Real.exp_pos _) (half_pos hα)) (pow_pos (Real.exp_pos _) _)
  let g₀ : G := selection ⟨0, by omega⟩
  have hstrideBound := (scalarKernelCutoff_dense_slice_stride s G (half_pos hgain)
    (c₀ (Sum.inl g₀)) hkernel hstep₀ (hsubset₀ (Sum.inl g₀)) (hdense₀ (Sum.inl g₀))).2
  refine ⟨c₀, step₀, H₀, hstep₀, hH₀, hsubset₀, hdense₀, hstrideBound, x, hx, r, hr, hsubset, hsource, ?_⟩
  exact exists_containedSupportedProgressionReference B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (fun j => H₀ (Sum.inr j)) (fun _ => step₀)
    (fun j => c₀ (Sum.inr j)) (allocatedPrincipalSides_pos B U b S)
    (fun j => hH₀ (Sum.inr j)) hsubset (modulus x) r hr

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {s : ℕ} (X : Type) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "kernelLaw" => FiniteProbabilityWeights.pi
  (fun _ : G => integerScalarCubeWeights (Fin (s + 2)) S.value S.positive)

local notation "Path" => bases × rectangularWeightIndices 0 widths 1
local notation "pathLaw" => allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem
  N hN hW hτ hξ stride cells hmass bases hbases htotal

theorem allocatedOriginalPathLaw_canonical_period_source
    (P : Polynomial ℕ)
    {T : Type} [Fintype T] [Nonempty T]
    (e : T → LayerSamplerVariables G I n B → ℤ) (he : Function.Injective e)
    {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
    {L : ∀ z, Tests z → Type} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
    {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
    (D : ∀ z j, RationalFilteredNilmanifold (L z j) s (dims z j))
    (V : ∀ z j, (D z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ z, Tests z → Finset T)
    (c : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
    (step : ∀ z, Tests z → ℕ)
    (H : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ z j, 0 < step z j)
    (hslices : ∀ z j, (slices z j).image e = commonStrideBox (c z j) (step z j) (H z j))
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdense : ∀ z j, IsDenseCommonStrideBox sides p ((slices z j).image e))
    (hdimension : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q)
    (hcomplexity : ∀ z j, (V z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q))
    (hcap : ∀ z j, ((V z j).normBound : ℝ) ≤ 1)
    (f : (X → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 < α) (hαone : α ≤ 1)
    (hmesh : Fintype.card (LayerSamplerVariables G I n B) * Real.exp (-p) ≤ α / 8)
    (hthreshold : Real.exp (-q) ≤ α / 4)
    (hdetected : α ≤ sampledSliceSeminorm (pathLaw)
      (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices
      (fun z j t => star ((V z j).eval (commonStrideIndex (c z j) (step z j) (e t)))) f)
    (selection : Fin (s + 1) ↪ G) (hG : (s + 1) * (s + 3) ≤ Fintype.card G)
    (hkernel : scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (p + 1)⌉₊
      (((Real.exp (-((5 * p + 20) * Fintype.card (LayerSamplerVariables G I n B) + p + 2)) * (α / 2)) *
        Real.exp (-((q + sampledSupportedSlicedDetectionConstant s P) ^ sampledSupportedSlicedDetectionConstant s P)) ^
          (2 ^ (s + 1))) / 2) ≤ S.value)
    (hstride : ∀ i, 0 < stride i) :
    let gain := (Real.exp (-((5 * p + 20) * Fintype.card (LayerSamplerVariables G I n B) + p + 2)) * (α / 2)) *
      Real.exp (-((q + sampledSupportedSlicedDetectionConstant s P) ^ sampledSupportedSlicedDetectionConstant s P)) ^
        (2 ^ (s + 1))
    let Mk := scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (p + 1)⌉₊ (gain / 2)
    ∃ (c₀ : LayerSamplerVariables G I n B → ℤ) (step₀ : ℕ)
      (H₀ : LayerSamplerVariables G I n B → ℕ) (_hstep₀ : 0 < step₀) (hH₀ : ∀ k, 0 < H₀ k),
      (∀ i, integerProgressionSupport (c₀ i) (step₀ : ℤ) (H₀ i) ⊆ Finset.Ico (0 : ℤ) (sides i : ℤ)) ∧
      (∀ i, Real.exp (-(p + 1)) * sides i ≤ (H₀ i : ℝ)) ∧
      (step₀ : ℝ) ≤ 4 * Real.exp (p + 1) ∧
    ∃ (x : G → IntegerScalarCubeBox (Fin (s + 1)) S.value),
      ∃ hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x,
      let period := kernelPeriodCandidate (m + 1) (goodKernelUniformCandidate selection x hx m)
      0 < Mk ∧ 0 < period ∧ period ≤ Mk ^ (m + 1) ∧
    ∃ (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin (s + 1)) → ZMod (residueRefinedPeriod period stride))
      (hr : 0 < (principalTupleWeights (α := Fin (s + 1)) B (layerSamplerDegree I n)
        (fun j => H₀ (Sum.inr j)) (fun j => hH₀ (Sum.inr j))).mass
          (Finset.univ.filter (fun y => principalResidueLabel (residueRefinedPeriod period stride) y = r))),
      ∃ hsubset : ∀ j, integerProgressionSupport (c₀ (Sum.inr j)) (step₀ : ℤ) (H₀ (Sum.inr j)) ⊆
        Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ),
      let law := containedSupportedProgressionLaw B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (fun j => H₀ (Sum.inr j)) (fun _ => step₀)
        (fun j => c₀ (Sum.inr j)) (allocatedPrincipalSides_pos B U b S)
        (fun j => hH₀ (Sum.inr j)) hsubset (residueRefinedPeriod period stride) r hr
      gain / 2 ≤ (law.complexMean (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hmem
        N hN hW hτ hξ stride cells hmass bases x y f)).re ∧
      ∃ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin (s + 1)) (allocatedPrincipalSides B U b S),
        0 < law.weight y₀ ∧
        (∀ j, IntegerScalarCube (allocatedPrincipalSides B U b S j) (fun a => (y₀ j a : ℤ))) ∧
        (∀ axis : LayerSamplerAxis I n → Prop,
          0 < (containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
            (allocatedPrincipalSides B U b S) (fun j => H₀ (Sum.inr j)) (fun _ => step₀)
            (fun j => c₀ (Sum.inr j)) (allocatedPrincipalSides_pos B U b S)
            (fun j => hH₀ (Sum.inr j)) hsubset (residueRefinedPeriod period stride) r hr axis).weight (principalAxisRestrict axis y₀)) ∧
        (∀ y, law.weight y ≠ 0 → principalResidueLabel (residueRefinedPeriod period stride) y = principalResidueLabel (residueRefinedPeriod period stride) y₀) := by
  intro gain Mk
  obtain ⟨c₀, step₀, H₀, hstep₀, hH₀, hsubset₀, hdense₀, hstrideBound, x, hx, htail⟩ :=
    allocatedOriginalPathLaw_canonical_sliced_source B U b hb o hR hσ S X poly hmem
      N hN hW hτ hξ stride cells hmass bases hbases htotal P e he D V slices c step H hstep hslices
      p q hp hq hdense hdimension hcomplexity hcap f hf α hα hαone hmesh hthreshold hdetected
      selection hG hkernel hstride
  have hMk : 0 < Mk := Nat.zero_lt_of_lt (goodKernelUniformCandidate selection x hx m).isLt
  refine ⟨c₀, step₀, H₀, hstep₀, hH₀, hsubset₀, hdense₀, hstrideBound, x, hx,
    hMk, kernelPeriodCandidate_pos _ _, kernelPeriodCandidate_le _ _, ?_⟩
  erw [canonicalSlicedModulus_good selection stride m x hx] at htail
  exact htail

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedSlicedGridGeometryBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (j : Fin m) (i : Fin (n j))

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom

theorem allocatedPrincipalSides_inactive
    (hsmall : height ≤ S.value ^ degree) (b : B ⟨j,Sum.inr i⟩) (v : Fin degree) :
    allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ = side := by
  rw [layerIntegerPrincipalSlots_card]
  change integerAxisSideLength degree height S.value
    (principalProfileSize (R j) (Fintype.card (B ⟨j,Sum.inr i⟩))) = _
  simp only [integerAxisSideLength, Nat.not_lt.mpr hsmall, ite_false]

noncomputable def allocatedSlicedGridHeightCutoff (T : ℕ) : ℕ :=
  T ^ (layerTailDegree m + 1) + denom * 2 ^ degree * T ^ degree + 2 * denom

theorem allocatedSlicedGrid_cases
    (H : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j,Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ ≤
      (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (Q T : ℕ) (hQT : (Q : ℝ) / δ ≤ T) :
    height ≤ allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i T ∨
      ((∀ b v, Q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩) ∧
        ((S.value ^ degree < height ∧ ∀ b v, δ * S.value ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) ∨
         (height ≤ S.value ^ degree ∧ 2 * denom ≤ height ∧
           ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)))) := by
  let K := allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i T
  by_cases hK : height ≤ K
  · exact Or.inl hK
  have hlarge : 2 * denom ≤ height := by
    have : 2 * denom ≤ K := by dsimp [K, allocatedSlicedGridHeightCutoff]; omega
    omega
  have hside_bound {L h : ℕ} (hd : δ * L ≤ (h : ℝ)) (hh : h < Q) : L ≤ T := by
    have hl : (L : ℝ) ≤ (Q : ℝ) / δ := by
      apply (le_div_iff₀ hδ).mpr
      have hh' : (h : ℝ) ≤ Q := Nat.cast_le.mpr hh.le
      simpa only [mul_comm] using hd.trans hh'
    exact_mod_cast hl.trans hQT
  have hsize : ∀ b v, Q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩ := by
    intro b v
    by_contra hh
    have hL := hside_bound (hdense b v) (Nat.lt_of_not_ge hh)
    apply hK
    by_cases ha : S.value ^ degree < height
    · rw [allocatedPrincipalSides_active B U basis S j i ha b v] at hL
      have hb := hgrid.trans (Nat.pow_le_pow_left hL (layerTailDegree m + 1))
      exact hb.trans (by dsimp [K, allocatedSlicedGridHeightCutoff]; omega)
    · rw [allocatedPrincipalSides_inactive B U basis S j i (Nat.le_of_not_gt ha) b v] at hL
      have hb := (inactiveSideLength_lower_power (Nat.zero_lt_succ j.val) (inactiveDenominator_pos _) hlarge).le
      have hc := hb.trans (Nat.mul_le_mul_left (denom * 2 ^ degree) (Nat.pow_le_pow_left hL degree))
      exact hc.trans (by dsimp [K, allocatedSlicedGridHeightCutoff]; omega)
  refine Or.inr ⟨hsize, ?_⟩
  by_cases ha : S.value ^ degree < height
  · refine Or.inl ⟨ha, ?_⟩
    intro b v
    simpa only [allocatedPrincipalSides_active B U basis S j i ha b v] using hdense b v
  · refine Or.inr ⟨Nat.le_of_not_gt ha, hlarge, ?_⟩
    intro b v
    simpa only [allocatedPrincipalSides_inactive B U basis S j i (Nat.le_of_not_gt ha) b v] using hdense b v

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem exists_denseSliceThreshold (c q : ℕ) {δ D v w : ℝ}
    (hδ : 0 < δ) (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hc : (c : ℝ) ≤ D) (hq : (q : ℝ) ≤ Real.exp v) (hδw : δ⁻¹ ≤ Real.exp w) :
    ∃ T : ℕ, (((c + 1) * q : ℕ) : ℝ) / δ ≤ T ∧
      (T : ℝ) ≤ Real.exp (D + v + w + 1) := by
  let T : ℕ := ⌈(((c + 1) * q : ℕ) : ℝ) / δ⌉₊
  have hcp : ((c + 1 : ℕ) : ℝ) ≤ Real.exp D := by
    push_cast
    linarith [Real.add_one_le_exp D]
  have hb : (((c + 1) * q : ℕ) : ℝ) / δ ≤ Real.exp (D + v + w) := by
    rw [Nat.cast_mul, div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul hcp hq (Nat.cast_nonneg _) (Real.exp_nonneg _))
      hδw (inv_nonneg.mpr hδ.le) (by positivity)).trans_eq (by rw [← Real.exp_add, ← Real.exp_add])
  exact ⟨T, Nat.le_ceil _, natCeil_le_exp_succ (by positivity) (by positivity) hb⟩

theorem principalProfileSize_exp_bounds (b : ℕ) {R D v : ℝ}
    (hR : 0 < R) (hb : (b : ℝ) ≤ D) (hRv : R ≤ Real.exp v) (hRi : R⁻¹ ≤ Real.exp v) :
    principalProfileSize R b ≤ Real.exp v ∧
      (principalProfileSize R b)⁻¹ ≤ Real.exp (D + v + 8) := by
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hden : (1 : ℝ) ≤ 8 * ((b : ℝ) + 1) := by linarith
  have hfirst : principalProfileSize R b ≤ R := div_le_self hR.le hden
  have hbexp : (b : ℝ) + 1 ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  refine ⟨hfirst.trans hRv, ?_⟩
  rw [principalProfileSize, inv_div, div_eq_mul_inv]
  have he := mul_le_mul (mul_le_mul h8 hbexp (by positivity) (Real.exp_nonneg _)) hRi
    (inv_nonneg.mpr hR.le) (by positivity)
  exact he.trans_eq (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)

namespace VectorPolynomial
variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (R : Fin m → ℝ) (j : Fin m) (i : Fin (n j))
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "denom" => inactiveDenominator gamma

omit [Fintype G] [∀ j, Fintype (I j)] in
theorem allocatedSlicedGridHeightCutoff_exp_bound [Fintype G] [∀ j, Fintype (I j)]
    (hR : 0 < R j) (T : ℕ) {v t : ℝ}
    (hv : 0 ≤ v) (ht : 0 ≤ t) (hγv : gamma⁻¹ ≤ Real.exp v) (hT : (T : ℝ) ≤ Real.exp t) :
    (allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i T : ℝ) ≤
      Real.exp ((layerTailDegree m + 1 : ℕ) * t + (j.val + 1 : ℕ) * (t + 1) + 2 * v + 5) := by
  have hden := inactiveDenominator_le_exp (principalProfileSize_pos hR _) hv hγv
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hTa := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg T) hT ht (layerTailDegree m + 1) le_rfl
  have hTi := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg T) hT ht (j.val + 1) le_rfl
  have hpow2 : (2 : ℝ) ^ (j.val + 1) ≤ Real.exp (j.val + 1 : ℕ) := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo (by norm_num) (j.val + 1) le_rfl
  have hmid : (denom : ℝ) * 2 ^ (j.val + 1) * (T : ℝ) ^ (j.val + 1) ≤
      Real.exp (v + 1 + (j.val + 1 : ℕ) * (t + 1)) := by
    have hb := mul_le_mul (mul_le_mul hden hpow2 (by positivity) (Real.exp_nonneg _))
      hTi (by positivity) (by positivity)
    simp only [← Real.exp_add] at hb
    exact hb.trans_eq (by congr 1; ring)
  have hlast : (2 : ℝ) * denom ≤ Real.exp (v + 2) := by
    have hb := mul_le_mul htwo hden (Nat.cast_nonneg _) (Real.exp_nonneg _)
    exact hb.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  have hsum := add_le_exp_add_one (by positivity) (by positivity) hTa hmid
  have hsum' := add_le_exp_add_one (by positivity) (by positivity) hsum hlast
  simp only [allocatedSlicedGridHeightCutoff, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact hsum'.trans_eq (by congr 1; push_cast; ring)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3
open scoped NNReal

theorem exists_slicedGridParameters (dim : ℕ) (A : ℝ≥0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {F Q δ : ℝ} {q step : ℕ},
      0 ≤ F → 0 ≤ Q → 0 < δ → δ⁻¹ ≤ Real.exp F → 0 < q →
      (q : ℝ) ≤ Real.exp Q → (step : ℝ) ≤ 4 * Real.exp F →
      ∃ T : ℕ, (((dim + 1) * q : ℕ) : ℝ) / δ ≤ T ∧
        (T : ℝ) ≤ Real.exp (dim + Q + F + 1) ∧
        let Pg := Real.exp (C + ((dim + 1 : ℕ) : ℝ) * Q + F + 4)
        1 ≤ Pg ∧ scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ Pg ∧
        scalarCubePrimitiveEnvelope (Fin dim) A 1 0 q ≤ Pg ∧ ((step * q : ℕ) : ℝ) ≤ Pg := by
  let fixed := scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 +
    scalarCubePrimitiveEnvelope (Fin dim) A 1 0 1 + 2
  obtain ⟨C₀, hC₀⟩ := exists_nat_ge fixed
  let C := max 2 C₀
  have hC : fixed ≤ (C : ℝ) := hC₀.trans (Nat.cast_le.mpr (le_max_right _ _))
  have hc0 := scalarCubePrimitiveEnvelope_nonneg Empty A 16 (128 * probabilityProfileLipschitz) 1
  have hs0 := scalarCubePrimitiveEnvelope_nonneg (Fin dim) A 1 0 1
  have hc : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ C := by
    dsimp only [fixed] at hC
    linarith
  have hs : scalarCubePrimitiveEnvelope (Fin dim) A 1 0 1 ≤ C := by
    dsimp only [fixed] at hC
    linarith
  refine ⟨C, le_max_left _ _, ?_⟩
  intro F Q δ q step hF hQ hδ hδF hq hqQ hstep
  obtain ⟨T, hT, hTb⟩ := exists_denseSliceThreshold dim q hδ (Nat.cast_nonneg dim)
    hQ hF le_rfl hqQ hδF
  refine ⟨T, hT, hTb, ?_⟩
  let logPg := (C : ℝ) + ((dim + 1 : ℕ) : ℝ) * Q + F + 4
  have hlog : 0 ≤ logPg := by dsimp only [logPg]; positivity
  have hCexp : (C : ℝ) ≤ Real.exp C := by linarith [Real.add_one_le_exp (C : ℝ)]
  have hCLog : (C : ℝ) ≤ logPg := by
    dsimp only [logPg]
    linarith [mul_nonneg (Nat.cast_nonneg (dim + 1) : (0 : ℝ) ≤ ((dim + 1 : ℕ) : ℝ)) hQ]
  refine ⟨Real.one_le_exp hlog, hc.trans (hCexp.trans (Real.exp_le_exp.mpr hCLog)), ?_, ?_⟩
  · have hpow : (q : ℝ) ^ (dim + 1) ≤ Real.exp (((dim + 1 : ℕ) : ℝ) * Q) := by
      calc
        _ ≤ (Real.exp Q) ^ (dim + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hqQ _
        _ = _ := (Real.exp_nat_mul _ _).symm
    have hscalar := scalarCubePrimitiveEnvelope_le_scaled (Fin dim) A 1 0 hq
    simp only [Fintype.card_fin] at hscalar
    apply hscalar.trans
    calc
      _ ≤ Real.exp C * Real.exp (((dim + 1 : ℕ) : ℝ) * Q) :=
        mul_le_mul (hs.trans hCexp) hpow (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_nonneg _)
      _ = Real.exp (C + ((dim + 1 : ℕ) : ℝ) * Q) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    rw [Nat.cast_mul]
    calc
      _ ≤ (Real.exp 4 * Real.exp F) * Real.exp Q :=
        mul_le_mul (hstep.trans (mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)))
          hqQ (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp (4 + F + Q) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        push_cast
        nlinarith only [hQ, mul_nonneg (Nat.cast_nonneg dim : (0 : ℝ) ≤ dim) hQ,
          Nat.cast_nonneg (α := ℝ) C])

theorem exists_uniform_slicedGridParameters (dim : ℕ) (A : ℝ≥0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {F Q : ℝ}, 0 ≤ F → 0 ≤ Q →
      ∃ T : ℕ, (T : ℝ) ≤ Real.exp (dim + Q + F + 1) ∧
      ∀ {δ : ℝ} {q step : ℕ}, 0 < δ → δ⁻¹ ≤ Real.exp F → 0 < q →
        (q : ℝ) ≤ Real.exp Q → (step : ℝ) ≤ 4 * Real.exp F →
        (((dim + 1) * q : ℕ) : ℝ) / δ ≤ T ∧
        let Pg := Real.exp (C + ((dim + 1 : ℕ) : ℝ) * Q + F + 4)
        1 ≤ Pg ∧ scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ Pg ∧
        scalarCubePrimitiveEnvelope (Fin dim) A 1 0 q ≤ Pg ∧ ((step * q : ℕ) : ℝ) ≤ Pg := by
  obtain ⟨C, hC, hparameters⟩ := exists_slicedGridParameters dim A
  refine ⟨C, hC, ?_⟩
  intro F Q hF hQ
  let T : ℕ := ⌈Real.exp (dim + Q + F)⌉₊
  refine ⟨T, natCeil_le_exp_succ (Real.exp_nonneg _) (by positivity) le_rfl, ?_⟩
  intro δ q step hδ hδF hq hqQ hstep
  obtain ⟨_, _, _, hprimitive⟩ := hparameters hF hQ hδ hδF hq hqQ hstep
  refine ⟨?_, hprimitive⟩
  have hdim : ((dim + 1 : ℕ) : ℝ) ≤ Real.exp dim := by
    simpa only [Nat.cast_add, Nat.cast_one] using Real.add_one_le_exp (dim : ℝ)
  have hbound : (((dim + 1) * q : ℕ) : ℝ) / δ ≤ Real.exp (dim + Q + F) := by
    rw [Nat.cast_mul, div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul hdim hqQ (Nat.cast_nonneg _) (Real.exp_nonneg _))
      hδF (inv_nonneg.mpr hδ.le) (by positivity)).trans_eq
      (by rw [← Real.exp_add, ← Real.exp_add])
  exact hbound.trans (Nat.le_ceil _)

end Erdos3

end

section

namespace Erdos3
open scoped NNReal

theorem exists_canonicalSlicedGridParameters (m dim nX : ℕ) (A : ℝ≥0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {Pk Qstride F : ℝ}, 0 ≤ Pk → 0 ≤ Qstride → 0 ≤ F →
      let Q := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      ∃ T : ℕ, (T : ℝ) ≤ Real.exp (dim + Q + F + 1) ∧
      ∀ {G : Type*} [Fintype G] {M length : ℕ} (selection : Fin dim ↪ G)
        (stride : Fin nX → ℕ),
        (M : ℝ) ≤ Real.exp Pk → (∀ i, 0 < stride i) →
        (∀ i, (stride i : ℝ) ≤ Real.exp Qstride) →
        ∀ (x : G → IntegerScalarCubeBox (Fin dim) length) {δ : ℝ} {step : ℕ},
        0 < δ → δ⁻¹ ≤ Real.exp F → (step : ℝ) ≤ 4 * Real.exp F →
        let q := canonicalSlicedModulus (M := M) selection stride m x
        let Pg := Real.exp (C + ((dim + 1 : ℕ) : ℝ) * Q + F + 4)
        (((dim + 1) * q : ℕ) : ℝ) / δ ≤ T ∧ 1 ≤ Pg ∧
        scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ Pg ∧
        scalarCubePrimitiveEnvelope (Fin dim) A 1 0 q ≤ Pg ∧ ((step * q : ℕ) : ℝ) ≤ Pg := by
  obtain ⟨C, hC, hparameters⟩ := exists_uniform_slicedGridParameters dim A
  refine ⟨C, hC, ?_⟩
  intro Pk Qstride F hPk hQstride hF Q
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨T, hT, hparams⟩ := hparameters hF hQ
  refine ⟨T, hT, ?_⟩
  intro G _ M length selection stride hM hstride hstrideBound x δ step hδ hδF hstep q Pg
  have hq : 0 < q := canonicalSlicedModulus_pos selection stride m hstride x
  have hqQ : (q : ℝ) ≤ Real.exp Q := by
    simpa only [Q, Fintype.card_fin] using
      canonicalSlicedModulus_le_exp selection stride m hPk hQstride hM hstrideBound x
  exact hparams hδ hδF hq hqQ hstep

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_detectedCanonicalGridParameters (m dim nX : ℕ) (A : ℝ≥0) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {Pk Qstride p : ℝ},
      0 ≤ Pk → 0 ≤ Qstride → 0 ≤ p →
      let Q := ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride
      let tg := (dim : ℝ) + Q + (p + 1) + 1
      let pg := (C : ℝ) + ((dim + 1 : ℕ) : ℝ) * Q + (p + 1) + 4
      let δ := Real.exp (-(p + 1))
      0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp (p + 1) ∧ 0 ≤ tg ∧ 0 ≤ pg ∧
      ∃ T : ℕ, (T : ℝ) ≤ Real.exp tg ∧
      ∀ {M period : ℕ} (stride : Fin nX → ℕ),
        (M : ℝ) ≤ Real.exp Pk → 0 < period → period ≤ M ^ (m + 1) →
        (∀ i, 0 < stride i) → (∀ i, (stride i : ℝ) ≤ Real.exp Qstride) →
        let q := residueRefinedPeriod period stride
        (((dim + 1) * q : ℕ) : ℝ) / δ ≤ T ∧
        1 ≤ Real.exp pg ∧
        scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ Real.exp pg ∧
        scalarCubePrimitiveEnvelope (Fin dim) A 1 0 q ≤ Real.exp pg ∧
        ∀ {Y : Type*} (step : Y → ℕ),
          (∀ y, (step y : ℝ) ≤ 4 * Real.exp (p + 1)) →
          ∀ y, ((step y * q : ℕ) : ℝ) ≤ Real.exp pg := by
  obtain ⟨C, hC, hparameters⟩ := exists_uniform_slicedGridParameters dim A
  refine ⟨C, hC, ?_⟩
  intro Pk Qstride p hPk hQstride hp Q tg pg δ
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hF : 0 ≤ p + 1 := by positivity
  have hδ : 0 < δ := Real.exp_pos _
  have hδF : δ⁻¹ ≤ Real.exp (p + 1) := by
    simp only [δ, Real.exp_neg, inv_inv, le_refl]
  obtain ⟨T, hT, hgrid⟩ := hparameters hF hQ
  refine ⟨hδ, Real.exp_le_one_iff.mpr (by linarith), hδF,
    by dsimp only [tg]; positivity, by dsimp only [pg]; positivity, T, hT, ?_⟩
  intro M period stride hM hperiod hperiodBound hstride hstrideBound q
  have hperiodLog : (period : ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * Pk) := by
    calc
      _ ≤ ((M ^ (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hperiodBound
      _ = (M : ℝ) ^ (m + 1) := Nat.cast_pow _ _
      _ ≤ (Real.exp Pk) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul _ _).symm
  have hq : 0 < q := residueRefinedPeriod_pos hperiod stride hstride
  have hqQ : (q : ℝ) ≤ Real.exp Q := by
    simpa only [Fintype.card_fin] using residueRefinedPeriod_exp_bound period stride hperiodLog hstrideBound
  have hstepZero : ((0 : ℕ) : ℝ) ≤ 4 * Real.exp (p + 1) := by
    simpa only [Nat.cast_zero] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_nonneg (p + 1))
  obtain ⟨hQT, hPg, hcP, hsP, _⟩ := hgrid (step := 0) hδ hδF hq hqQ hstepZero
  refine ⟨hQT, hPg, hcP, hsP, ?_⟩
  intro Y step hstep y
  exact (hgrid hδ hδF hq hqQ (hstep y)).2.2.2.2

theorem detectedSlice_support_density {Y : Type*} (c : Y → ℤ)
    (step H L : Y → ℕ) {p : ℝ} (hstep : ∀ y, 0 < step y)
    (hdense : ∀ y, Real.exp (-(p + 1)) * L y ≤ (H y : ℝ)) :
    ∀ y, Real.exp (-(p + 1)) * L y ≤
      ((integerProgressionSupport (c y) (step y : ℤ) (H y)).card : ℝ) := by
  intro y
  simpa only [card_integerProgressionSupport _ _ _ (hstep y)] using hdense y

end Erdos3

end

section

namespace Erdos3

theorem blockTorusFactor_exp_bound (q h b : ℕ) {A D v : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hA : 0 ≤ A)
    (hq : (q : ℝ) ≤ D) (hh : (h : ℝ) ≤ D) (hb : (b : ℝ) ≤ D)
    (hAv : A ≤ Real.exp v) :
    (blockTorusFactor q h b A : ℝ) ≤ Real.exp (D ^ 2 + 2 * D + v + 4) := by
  have hbexp : (b : ℝ) ≤ Real.exp D := hb.trans (by linarith [Real.add_one_le_exp D])
  have hqexp : ((q + 1 : ℕ) : ℝ) ≤ Real.exp D := by
    push_cast
    linarith [Real.add_one_le_exp D]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpowtwo : (2 : ℝ) ^ h ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo (by norm_num) h hh
  have hpowq := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg (q + 1)) hqexp hD h hh
  have hblock : blockJetScaleBound q h b A ≤ Real.exp (D ^ 2 + 2 * D + v) := by
    unfold blockJetScaleBound
    calc
      _ ≤ Real.exp D * Real.exp D * Real.exp (D * D) * Real.exp v := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact (blockTorusFactor_upper q h b hA).trans
    (two_mul_add_three_exp_bound (by positivity) hblock)

theorem div_density_pow_exp_bound {X δ t w : ℝ} (n : ℕ)
    (_hX : 0 ≤ X) (hδ : 0 < δ) (hXt : X ≤ Real.exp t) (hδw : δ⁻¹ ≤ Real.exp w) :
    X / δ ^ n ≤ Real.exp (t + n * w) := by
  rw [div_eq_mul_inv, ← inv_pow]
  have hp : (δ⁻¹) ^ n ≤ Real.exp (n * w) := by
    calc
      _ ≤ (Real.exp w) ^ n := pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hδw n
      _ = _ := by rw [← Real.exp_nat_mul]
  exact (mul_le_mul hXt hp (by positivity) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm

theorem slicedGrid_fourier_geometry_exp_bounds {Ta Ti γ C δ t v c w : ℝ}
    (hTa : 0 ≤ Ta) (hTi : 0 ≤ Ti) (hγ : 0 < γ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hTat : Ta ≤ Real.exp t) (hTit : Ti ≤ Real.exp t)
    (hγv : γ⁻¹ ≤ Real.exp v) (hCc : C ≤ Real.exp c) (hδw : δ⁻¹ ≤ Real.exp w)
    (degree d ta ti : ℕ) :
    (Ta / (2 * γ)) / δ ^ degree ≤ Real.exp (t + v + degree * w) ∧
    (Ti * C) / δ ^ degree ≤ Real.exp (t + c + degree * w) ∧
    Ta ^ d / δ ^ ta ≤ Real.exp (d * t + ta * w) ∧
    (Ti * C) ^ d / δ ^ ti ≤ Real.exp (d * (t + c) + ti * w) := by
  have hactive : Ta / (2 * γ) ≤ Real.exp (t + v) := by
    calc
      _ ≤ Ta / γ := div_le_div_of_nonneg_left hTa hγ (by linarith)
      _ = Ta * γ⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp t * Real.exp v := mul_le_mul hTat hγv (inv_nonneg.mpr hγ.le) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hinactive : Ti * C ≤ Real.exp (t + c) :=
    (mul_le_mul hTit hCc hC (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm
  refine ⟨div_density_pow_exp_bound degree (by positivity) hδ hactive hδw,
    div_density_pow_exp_bound degree (by positivity) hδ hinactive hδw, ?_, ?_⟩
  · apply div_density_pow_exp_bound ta (by positivity) hδ _ hδw
    calc
      _ ≤ (Real.exp t) ^ d := pow_le_pow_left₀ hTa hTat d
      _ = _ := by rw [← Real.exp_nat_mul]
  · apply div_density_pow_exp_bound ti (by positivity) hδ _ hδw
    calc
      _ ≤ (Real.exp (t + c)) ^ d := pow_le_pow_left₀ (mul_nonneg hTi hC) hinactive d
      _ = _ := by rw [← Real.exp_nat_mul]

theorem slicedGrid_support_exp_bound (q h d : ℕ) {C R D v : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hq : (q : ℝ) ≤ D) (hh : (h : ℝ) ≤ D) (hd : (d : ℝ) ≤ D)
    (hCv : C ≤ Real.exp v) (hRv : R ≤ Real.exp v) :
    (d : ℝ) * (C * (2 ^ q * ((q : ℝ) + 1) ^ h) * R) + 1 / 4 ≤
      Real.exp (D ^ 2 + 2 * D + 2 * v + 1) := by
  have hdexp : (d : ℝ) ≤ Real.exp D := hd.trans (by linarith [Real.add_one_le_exp D])
  have hqexp : (q : ℝ) + 1 ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp2 : (2 : ℝ) ^ q ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo (by norm_num) q hq
  have hpq := pow_le_exp_mul_of_le_exp (by positivity : 0 ≤ (q : ℝ) + 1) hqexp hD h hh
  have hbound : (d : ℝ) * (C * (2 ^ q * ((q : ℝ) + 1) ^ h) * R) ≤
      Real.exp (D ^ 2 + 2 * D + 2 * v) := by
    calc
      _ ≤ Real.exp D * (Real.exp v * (Real.exp D * Real.exp (D * D)) * Real.exp v) := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hsum := add_le_exp_add_one (by positivity : 0 ≤ D ^ 2 + 2 * D + 2 * v)
    (by norm_num : (0 : ℝ) ≤ 0) hbound (by norm_num : (1 / 4 : ℝ) ≤ Real.exp 0)
  simpa only [add_zero] using hsum

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

def slicedGridGeometryLog {A : Type*} [Semiring A] (D v w t : A) : A :=
  (D + 1) * (D ^ 2 + 2 * D + v + 8 + (D + v + 8 + D + 1) + D * w) +
    (2 * D * t + D + 2 * (D + v + 8) + 5) + (D ^ 2 + 2 * D + 2 * v + 1)

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (R : Fin m → ℝ) (j : Fin m) (i : Fin (n j)) (q d T : ℕ)
local notation "degree" => j.val + 1
local notation "b" => Fintype.card (B (Sigma.mk j (Sum.inr i)))
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "cost" => (inactiveDenominator gamma : ℝ) * 2 ^ degree
local notation "torusA" => blockTorusFactor q degree b (4 * gamma)
local notation "torusI" => blockTorusFactor q degree b 1

theorem allocatedSlicedGrid_geometry_bounds {δ D v w t : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hδ : 0 < δ) (hR : 0 < R j)
    (hq : (q : ℝ) ≤ D) (hdegree : ((degree : ℕ) : ℝ) ≤ D) (hd : (d : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D) (hb : (b : ℝ) ≤ D)
    (hRv : R j ≤ Real.exp v) (hRi : (R j)⁻¹ ≤ Real.exp v)
    (hδw : δ⁻¹ ≤ Real.exp w) (hT : (T : ℝ) ≤ Real.exp t)
    (hcoeff : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) ≤ Real.exp v) :
    let p := slicedGridGeometryLog D v w t
    ((torusA : ℝ) / (2 * gamma)) / δ ^ degree ≤ Real.exp p ∧
    (torusI : ℝ) * cost / δ ^ degree ≤ Real.exp p ∧
    (torusA : ℝ) ^ d / δ ^ ((layerTailDegree m + 1) * d) ≤ Real.exp p ∧
    ((torusI : ℝ) * cost) ^ d / δ ^ (degree * d) ≤ Real.exp p ∧
    (allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i T : ℝ) ≤ Real.exp p ∧
    (d : ℝ) * ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) *
      ((2 : ℝ) ^ q * ((q : ℝ) + 1) ^ degree) * R j) + 1 / 4 ≤ Real.exp p := by
  intro p
  let g := D + v + 8
  let tau := D ^ 2 + 2 * D + v + 8
  let c := g + D + 1
  let Z := tau + c + D * w
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have htau : 0 ≤ tau := by dsimp [tau]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hγ : 0 < gamma := principalProfileSize_pos hR _
  have hslots : ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ D := by
    simpa only [layerIntegerPrincipalSlots_card] using hb
  obtain ⟨hγupper, hγinv⟩ := principalProfileSize_exp_bounds _ hR hslots hRv hRi
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hA : 4 * gamma ≤ Real.exp (v + 4) := by
    exact (mul_le_mul h4 hγupper hγ.le (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add, add_comm])
  have hTa : (torusA : ℝ) ≤ Real.exp tau := by
    have h := blockTorusFactor_exp_bound q degree b hD (by positivity) (by positivity) hq hdegree hb hA
    convert h using 1
    dsimp [tau]
    ring_nf
  have hTi : (torusI : ℝ) ≤ Real.exp tau := by
    have h := blockTorusFactor_exp_bound q degree b hD (by positivity : 0 ≤ v + 4)
      (by norm_num : (0 : ℝ) ≤ 1) hq hdegree hb (Real.one_le_exp_iff.mpr (by positivity))
    convert h using 1
    dsimp [tau]
    ring_nf
  have hden := inactiveDenominator_le_exp hγ hg hγinv
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp2 : (2 : ℝ) ^ degree ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo (by norm_num) degree hdegree
  have hcost : cost ≤ Real.exp c := by
    exact (mul_le_mul hden hp2 (by positivity) (Real.exp_nonneg _)).trans_eq (by
      rw [← Real.exp_add]; dsimp [c]; congr 1; ring)
  obtain ⟨hVa, hVi, hWa, hWi⟩ := slicedGrid_fourier_geometry_exp_bounds
    (Nat.cast_nonneg torusA) (Nat.cast_nonneg torusI) hγ (by positivity) hδ hTa hTi hγinv hcost hδw
    degree d ((layerTailDegree m + 1) * d) (degree * d)
  have hbase0 : 0 ≤ (D + 1) * Z := by positivity
  have hcut0 : 0 ≤ 2 * D * t + D + 2 * g + 5 := by positivity
  have hsup0 : 0 ≤ D ^ 2 + 2 * D + 2 * v + 1 := by positivity
  have hbase : (D + 1) * Z ≤ p := by
    change (D + 1) * Z ≤ (D + 1) * Z + (2 * D * t + D + 2 * g + 5) + (D ^ 2 + 2 * D + 2 * v + 1)
    linarith only [hcut0, hsup0]
  have hsingle : Z ≤ p := (by nlinarith only [mul_nonneg hD hZ] : Z ≤ (D + 1) * Z).trans hbase
  have hprod : D * Z ≤ p := (by nlinarith only [hZ] : D * Z ≤ (D + 1) * Z).trans hbase
  have hcut : 2 * D * t + D + 2 * g + 5 ≤ p := by
    change _ ≤ (D + 1) * Z + (2 * D * t + D + 2 * g + 5) + (D ^ 2 + 2 * D + 2 * v + 1)
    linarith only [hbase0, hsup0]
  have hsup : D ^ 2 + 2 * D + 2 * v + 1 ≤ p := by
    change _ ≤ (D + 1) * Z + (2 * D * t + D + 2 * g + 5) + (D ^ 2 + 2 * D + 2 * v + 1)
    linarith only [hbase0, hcut0]
  refine ⟨hVa.trans (Real.exp_le_exp.mpr ?_), hVi.trans (Real.exp_le_exp.mpr ?_),
    hWa.trans (Real.exp_le_exp.mpr ?_), hWi.trans (Real.exp_le_exp.mpr ?_), ?_, ?_⟩
  · apply le_trans _ hsingle
    change tau + g + _ ≤ tau + (g + D + 1) + D * w
    linarith only [hD, mul_le_mul_of_nonneg_right hdegree hw]
  · apply le_trans _ hsingle
    dsimp [Z]
    linarith only [mul_le_mul_of_nonneg_right hdegree hw]
  · apply le_trans _ hprod
    simp only [Nat.cast_mul]
    calc
      _ ≤ D * tau + (D * D) * w := by gcongr
      _ ≤ D * Z := by dsimp [Z]; nlinarith only [mul_nonneg hD hc]
  · apply le_trans _ hprod
    simp only [Nat.cast_mul]
    calc
      _ ≤ D * (tau + c) + (D * D) * w := by gcongr
      _ = D * Z := by dsimp [Z]; ring
  · apply (allocatedSlicedGridHeightCutoff_exp_bound B R j i hR T hg ht hγinv hT).trans
    apply Real.exp_le_exp.mpr
    apply le_trans _ hcut
    calc
      _ ≤ D * t + D * (t + 1) + 2 * g + 5 := by gcongr
      _ = _ := by ring
  · exact (slicedGrid_support_exp_bound q degree d hD hv (by positivity) hR.le hq hdegree hd hcoeff hRv).trans
      (Real.exp_le_exp.mpr hsup)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedSlicedNaturalCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "coeff" => (fun _ : B (Sigma.mk j (Sum.inr i)) =>
  allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

local notation "radius" => blockJetScaleBound (Fintype.card α) (Fin.val j + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "height" => basisAxisScale (basis j) i
local notation "torus" => blockTorusFactor (Fintype.card α) (Fin.val j + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hq hactive hsize in
theorem allocatedSupportedSlicedPhysicalGridPMF_norm_le
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * S.value ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {C : ℝ} {M : ℕ} [NeZero M] (hC : 0 ≤ C)
    (hMK : (M : ℝ) ≤ C * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hKM : height ≤ M) (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    let V := (C / (2 * gamma)) / δ ^ (j.val + 1)
    let t := (layerTailDegree m + 1) * rows.card
    let W := C ^ rows.card / δ ^ t
    ‖(((height : ℝ) ^ rows.card *
      (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x z).toReal : ℝ) : ℂ)‖ ≤
      positiveModerateSpectrumCardBudget j.val rows.card t P V W 1 + 1 := by
  intro V t W
  have hcap := allocatedSupportedSlicedGridDensity_absolute_cap B U basis hR S q hq r H step c hH
    j i hactive hsize hgrid hδ hlength hstep A hA P hcP hsP hstride hC hMK rows hrows hB
  have hcap0 : 0 ≤ positiveModerateSpectrumCardBudget j.val rows.card t P V W 1 + 1 :=
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  have hscale : ((height : ℝ) / M) ^ rows.card ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))).mpr
      (Nat.cast_le.mpr hKM))
  have hpoint (shift : rows → ℤ) :
      ‖(((height : ℝ) ^ rows.card *
        (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows shift z).toReal : ℝ) : ℂ)‖ ≤
        positiveModerateSpectrumCardBudget j.val rows.card t P V W 1 + 1 := by
    have hp := integerPointDensity_norm_le_fourier_sum (weightedModerateIntegerProductSource coeff sources)
      (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift) height M z
    rw [allocatedSupportedSlicedResidueJetPMF_source B U basis hR hσ S q hq r H step c hH hsubset hcell
      j i hactive hsize rows shift] at hp
    have heq (k : rows → Fin M) := weightedAffineModerateIntegerJetSum_coefficient
      coeff sources lower strides M rows (fun _ => 0) shift k
    simp_rw [heq, norm_mul, rectangularGridCharacter_norm, one_mul] at hp
    simp only [Fintype.card_coe, Int.cast_zero] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_left hcap (by positivity)).trans
      (mul_le_of_le_one_left hcap0 hscale))
  unfold allocatedSupportedSlicedPhysicalGridPMF
  rw [allocatedSupportedSlicedResidueJetPMF_constant_mixture B U basis hR hσ S q r H step c hH hsubset hcell
    j i hgrid rows x]
  exact pmf_bind_point_norm_le _ _ _ _ z (fun zeta => hpoint (fun t => booleanCoefficient (fun _ : Finset α => zeta) t))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))

local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hq hsize in
theorem allocatedSupportedSlicedInactivePhysicalGridPMF_norm_le
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j,Sum.inr i⟩)
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {C : ℝ} {M : ℕ} [NeZero M] (hC : 0 ≤ C) (hMK : (M : ℝ) ≤ C * height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hKM : height ≤ M) (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    let V := C * cost / δ ^ degree
    let t := degree * rows.card
    let W := (C * cost) ^ rows.card / δ ^ t
    ‖(((height : ℝ) ^ rows.card *
      (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x z).toReal : ℝ) : ℂ)‖ ≤
      uniformSpectrumAbsoluteCap j.val rows.card t P V W := by
  intro V t W
  obtain ⟨_,hcap,_⟩ := allocatedSupportedSlicedInactiveGridDensity_approximation B U basis hR hσ S q hq r H step c
    hH hsubset hcell j i hsize hsmall hlarge hδ hlength hstep A hA P hP hsP hstride hC hMK rows hrows hB
    zero_lt_one le_rfl
  have hcap0 : 0 ≤ uniformSpectrumAbsoluteCap j.val rows.card t P V W :=
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  have hscale : ((height : ℝ) / M) ^ rows.card ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))).mpr
      (Nat.cast_le.mpr hKM))
  have hpoint (shift : rows → ℤ) :
      ‖(((height : ℝ) ^ rows.card *
        (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows shift z).toReal : ℝ) : ℂ)‖ ≤
        uniformSpectrumAbsoluteCap j.val rows.card t P V W := by
    have hp := integerPointDensity_norm_le_fourier_sum (weightedCubeIntegerSource sources)
      (affineWeightedCubeIntegerSum sources lower strides rows shift) height M z
    rw [allocatedSupportedSlicedInactiveResidueJetPMF_source B U basis hR hσ S q hq r H step c hH hsubset hcell
      j i hsmall hlarge hsize rows shift] at hp
    have heq (k : rows → Fin M) := affineWeightedCubeIntegerSum_coefficient
      sources lower strides M rows shift k
    simp_rw [heq, norm_mul, rectangularGridCharacter_norm, one_mul] at hp
    simp only [Fintype.card_coe] at hp
    exact hp.trans ((mul_le_mul_of_nonneg_left hcap (by positivity)).trans
      (mul_le_of_le_one_left hcap0 hscale))
  unfold allocatedSupportedSlicedPhysicalGridPMF
  rw [allocatedSupportedSlicedResidueJetPMF_constant_mixture B U basis hR hσ S q r H step c hH hsubset hcell
    j i hgrid rows x]
  exact pmf_bind_point_norm_le _ _ _ _ z (fun zeta => hpoint (fun t => booleanCoefficient (fun _ : Finset α => zeta) t))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "denom" => inactiveDenominator gamma
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "torusA" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "torusI" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

noncomputable def allocatedSlicedGridPointCap (δ P : ℝ) (T d : ℕ) : ℝ :=
  max 1 (max ((allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i T : ℝ) ^ d)
    (max
      (positiveModerateSpectrumCardBudget j.val d ((layerTailDegree m + 1) * d) P
        (((torusA : ℝ) / (2 * gamma)) / δ ^ degree) ((torusA : ℝ) ^ d / δ ^ ((layerTailDegree m + 1) * d)) 1 + 1)
      (uniformSpectrumAbsoluteCap j.val d (degree * d) P
        ((torusI : ℝ) * cost / δ ^ degree) (((torusI : ℝ) * cost) ^ d / δ ^ (degree * d)))))

include hq in
theorem allocatedSupportedSlicedPhysicalGridPMF_uniform_norm_le
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j,Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ ≤
      (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (T : ℕ) (hQT : (((Fintype.card α + 1) * q : ℕ) : ℝ) / δ ≤ T)
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hBa : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    ‖(((height : ℝ) ^ rows.card *
      (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x z).toReal : ℝ) : ℂ)‖ ≤
      allocatedSlicedGridPointCap (G := G) (α := α) B (R := R) j i δ P T rows.card := by
  rcases allocatedSlicedGrid_cases B U basis S j i H hgrid hδ hdense
      ((Fintype.card α + 1) * q) T hQT with hsmall | ⟨hsize, hcases⟩
  · have hprob : (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x z).toReal ≤ 1 :=
      (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hb := (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _) hprob).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hsmall) rows.card)
    exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rcases hcases with ⟨ha, hlength⟩ | ⟨hi, hl, hlength⟩
    · let M := torusA * height
      have hM : 0 < M := Nat.mul_pos (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
      let : NeZero M := ⟨hM.ne'⟩
      have hMK : (M : ℝ) ≤ (torusA : ℝ) * height := by simp only [M, Nat.cast_mul, le_refl]
      have hp := allocatedSupportedSlicedPhysicalGridPMF_norm_le B U basis hR hσ S q hq r H step c hH hsubset hcell
        j i ha hsize hgrid hδ hlength hstep A hA P hcP hsP hstride (Nat.cast_nonneg torusA) hMK rows hrows hBa
        (Nat.le_mul_of_pos_left _ (blockTorusFactor_pos _ _ _ _)) x z
      exact hp.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · let M := torusI * height
      have hM : 0 < M := Nat.mul_pos (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
      let : NeZero M := ⟨hM.ne'⟩
      have hMK : (M : ℝ) ≤ (torusI : ℝ) * height := by simp only [M, Nat.cast_mul, le_refl]
      have hp := allocatedSupportedSlicedInactivePhysicalGridPMF_norm_le B U basis hR hσ S q hq r H step c hH hsubset hcell
        j i hsize hgrid hi hl hδ hlength hstep A hA P hP hsP hstride (Nat.cast_nonneg torusI) hMK rows hrows hBi
        (Nat.le_mul_of_pos_left _ (blockTorusFactor_pos _ _ _ _)) x z
      exact hp.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "denom" => inactiveDenominator gamma
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "torusA" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "torusI" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

include hq in
theorem allocatedSupportedSlicedPhysicalGridPMF_natural_norm_le
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j,Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ ≤
      (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (T : ℕ) (hQT : (((Fintype.card α + 1) * q : ℕ) : ℝ) / δ ≤ T)
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hBa : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    ‖(((allocatedPrincipalGridScale (G := G) B U basis (R := R) j i : ℝ) ^ rows.card *
      (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x z).toReal : ℝ) : ℂ)‖ ≤
      (gamma + 1) ^ rows.card * allocatedSlicedGridPointCap (G := G) (α := α) B (R := R) j i δ P T rows.card := by
  have h := allocatedSupportedSlicedPhysicalGridPMF_uniform_norm_le
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i hgrid hδ hdense T hQT hstep
    A hA P hP hcP hsP hstride rows hrows hBa hBi x z
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h ⊢
  exact ceilGridScale_mass_bound height rows.card (basisAxisScale_pos (basis j) i)
    (principalProfileSize_pos (hR j) _) ENNReal.toReal_nonneg
    (le_trans zero_le_one (le_max_left _ _)) h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveSlicedFixedAxisCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (lower : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (lower t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "degree" => j.val + 1
local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree
local notation "radius" => (Fintype.card Slots : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) *
    R j
local notation "scale" => basisAxisScale (b j) i
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

theorem forecastInactive_sliced_fixed_mem_physical_support
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value)
    (c : ℤ) (hc : constantLaw c ≠ 0) (z : rows → ℤ)
    (hz : allocatedSupportedSlicedResidueJetPMF B U b hR hσ S q r H step lower hH hsubset hcell j i rows
      (fun t => booleanCoefficient (fun _ : Finset α => c) t) z ≠ 0) :
    allocatedSupportedSlicedPhysicalGridPMF B U b hR hσ S q r H step lower hH hsubset hcell j i rows x z ≠ 0 := by
  unfold allocatedSupportedSlicedPhysicalGridPMF
  rw [allocatedSupportedSlicedResidueJetPMF_constant_mixture B U b hR hσ S q r H step lower hH hsubset hcell j i hgrid rows x]
  apply (PMF.mem_support_iff _ _).mp
  apply (PMF.mem_support_bind_iff _ _ z).mpr
  exact ⟨c, (PMF.mem_support_iff _ _).mpr hc, (PMF.mem_support_iff _ _).mpr hz⟩

theorem forecastInactive_sliced_fixed_scaled_support
    (hσ1 : σ j ≤ 1) (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (c : ℤ) (hc : constantLaw c ≠ 0) (z : rows → ℤ)
    (hz : allocatedSupportedSlicedResidueJetPMF B U b hR hσ S q r H step lower hH hsubset hcell j i rows
      (fun t => booleanCoefficient (fun _ : Finset α => c) t) z ≠ 0)
    (t : rows) : |(z t : ℝ) / scale| ≤ radius := by
  let x₀ : G → IntegerScalarCubeBox α S.value := fun _ _ =>
    ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast S.positive⟩⟩
  exact allocatedSupportedSlicedPhysicalGridPMF_scaled_support B U b hR hσ S q r H step lower hH hsubset hcell j i hσ1 rows x₀ z
    (forecastInactive_sliced_fixed_mem_physical_support B U b hR hσ S q r H step lower hH hsubset hcell j i
      hgrid rows x₀ c hc z hz) t

theorem exists_forecastInactive_sliced_fixed_bounded_site_expansion
    (hσ1 : σ j ≤ 1) (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (c : ℤ) (hc : constantLaw c ≠ 0)
    (rows : Finset (Finset α)) {Kmax : ℕ} (hKmax : scale ≤ Kmax)
    {ε P : ℝ} (hε : 0 < ε) (hP : 0 ≤ P)
    (hHP : rows.card * radius + 1 / 4 ≤ Real.exp P)
    (hcap : (Kmax : ℝ) ^ rows.card ≤ Real.exp P)
    (hLip : ((rows.card * (2 * (Kmax : ℝ≥0) ^ 2) * (Kmax : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp (Fintype.card (Finset α) * (4 * P + 8))) 1
        (Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P))
        (⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ + 4) (rows.card * radius + 1 / 4) ∧
      ∀ y : Finset α → ℤ, (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedSlicedResidueJetPMF B U b hR hσ S q r H step lower hH hsubset hcell j i rows
            (fun t => booleanCoefficient (fun _ : Finset α => c) t)
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ ε := by
  let p := allocatedSupportedSlicedResidueJetPMF B U b hR hσ S q r H step lower hH hsubset hcell j i rows
    (fun t => booleanCoefficient (fun _ : Finset α => c) t)
  have hrad : 0 ≤ radius := by
    have := (hR j).le
    positivity
  have hk : (0 : ℝ) < scale :=
    Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)
  have hs : ∀ y : Finset α → ℤ, (∀ t ∉ rows, booleanCoefficient y t = 0) →
      p (fun t => booleanCoefficient y t) ≠ 0 → ∀ u, |(y u : ℝ) / scale| ≤ rows.card * radius := by
    intro y hy hm u
    apply integer_boolean_sites_bound y rows hy hrad hk _ u
    intro t ht
    have hb := forecastInactive_sliced_fixed_scaled_support B U b hR hσ S q r H step lower hH hsubset hcell j i hσ1 hgrid
      rows c hc (fun t => booleanCoefficient y t) hm ⟨t, ht⟩
    rw [abs_div, abs_of_pos hk] at hb
    exact (div_le_iff₀ hk).mp hb
  exact exists_bounded_grid_site_expansion rows p
    (basisAxisScale_pos (b j) i) hKmax (mul_nonneg (Nat.cast_nonneg _) hrad)
    hs hε hP hHP hcap hLip hεP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uα

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))

local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hq hsize in
theorem exists_forecastInactive_sliced_fixed_site_expansion
    (c0 : ℤ) (hc0 : (constantLaw) c0 ≠ 0)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ1 : σ j ≤ 1) :
    let V := (torus : ℝ) * cost / δ ^ degree
    let t := degree * rows.card
    let W := ((torus : ℝ) * cost) ^ rows.card / δ ^ t
    let ζ := uniformBlockRetainedBias j.val rows.card t P V W ε
    let freq := Real.toNNReal (uniformScaledRetainedFrequencyBound j.val rows.card P V ζ)
    let cap := uniformSpectrumAbsoluteCap j.val rows.card t P V W
    let R0 := (rows.card : ℝ) *
      ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) * R j)
    ∀ {η Q : ℝ}, 0 < η → 0 ≤ Q → R0 + 1 / 4 ≤ Real.exp Q →
      (η / (cap + 1))⁻¹ ≤ Real.exp Q →
      ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
        (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q →
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        ((uniformSpectrumSizeConstant j.val rows.card t P V W /
          ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * t)) *
          Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
        (uniformScaledRetainedDenominatorBound j.val rows.card t P V W ζ)
        (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (R0 + 1 / 4) ∧
      ∀ (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows
            (fun t => booleanCoefficient (fun _ : Finset α => c0) t)
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ ε + η := by
  intro V t W ζ freq cap R0 η Q hη hQ hRQ hηQ hLQ
  let F := uniformBlockSpectrumCover rows M j.val P V (δ * side) ζ
  have hMK : (M : ℝ) ≤ (torus : ℝ) * height := by simp only [hM, Nat.cast_mul, le_refl]
  have hscale : ((height : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
  have hside : 0 < side := inactiveSideLength_pos (Nat.zero_lt_succ _) (inactiveDenominator_pos _)
  have hbase : (height : ℝ) ≤ cost * (side : ℝ) ^ degree := by
    exact_mod_cast (inactiveSideLength_lower_power (Nat.zero_lt_succ _) (inactiveDenominator_pos _) hlarge).le
  have hbound : (M : ℝ) ≤ ((torus : ℝ) * cost) * (side : ℝ) ^ degree :=
    hMK.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg torus))
  have hL : 0 ≤ δ * side := mul_nonneg hδ.le (Nat.cast_nonneg _)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hcard : (M : ℝ) ^ rows.card ≤ W * (δ * side) ^ t := by
    apply dense_slice_grid_cardinality rows.card t hδ
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg M) hbound rows.card
  have hKM : height ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left _ (blockTorusFactor_pos _ _ _ _)
  obtain ⟨D, a, ω, hD, hmodes⟩ := uniformBlockSpectrumCover_modes (J := rows)
    (basisAxisScale_pos (basis j) i) hKM j.val t hL hW
    (by simpa only [Fintype.card_coe] using hcard) (U := P) (V := V) (ζ := ζ)
  let : ∀ k, NeZero (D k) := fun k => ⟨(hD k).ne'⟩
  obtain ⟨hF, hcap, hpoint⟩ := allocatedSupportedSlicedInactivePointApproximation_error
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i hsize hsmall hlarge
    hδ hlength hstep A hA P hP hsP hstride hM rows hrows hB hε hε1
  have hRj : 0 ≤ R j := (hR j).le
  have hR0 : 0 ≤ R0 := by dsimp [R0]; positivity
  obtain ⟨N, hN, hcount, β, f, hβ, hf, hLf, he⟩ := exists_affineCube_plateau_site_approximation
    sources lower strides (PMF.pure c0) (basisAxisScale_pos (basis j) i) radius rows F D a ω
    (fun k hk => (hmodes k hk).2.2)
    (fun zeta t => booleanCoefficient (fun _ : Finset α => zeta) t) hscale
    hcap freq
    (fun k hk t => (by simpa only [Fintype.card_coe] using (hmodes k hk).2.1 t :
      |ω k t| ≤ uniformScaledRetainedFrequencyBound j.val rows.card P V ζ).trans (Real.le_coe_toNNReal _))
    (R := R0 + 1 / 4) (by positivity) hη hQ hRQ hηQ hLQ
  let g (k : PlateauSiteIndex α F N) (u : Finset α) (v : ZMod (D k.1)) (z : ℝ) : ℂ :=
    scalarSupportPlateau R0 z * f k u v z
  let e : ScalarSiteExpansion.{uα,uα} (Finset α) :=
    { Term := PlateauSiteIndex α F N
      period := fun k => D k.1
      coefficient := β
      factor := g }
  refine ⟨e, ⟨?_, (fun k => hD k.1), ?_, hβ, ?_, ?_, ?_⟩, ?_⟩
  · exact hcount.trans (mul_le_mul_of_nonneg_right hF (Real.exp_nonneg _))
  · intro k
    simpa only [Fintype.card_coe] using (hmodes k.1 k.1.property).1
  · intro k u v z
    change ‖scalarSupportPlateau R0 z * f k u v z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (scalarSupportPlateau_norm _ _) (hf k u v z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro k u v
    exact scalarSupportPlateau_mul_lipschitz R0 (f k u v) (hLf k u v) (hf k u v)
  · intro k u v z hz
    change scalarSupportPlateau R0 z * f k u v z = 0
    rw [scalarSupportPlateau_zero hz, zero_mul]
  · intro y hy
    let target : ℂ := (((height : ℝ) ^ rows.card *
      (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows
        (fun t => booleanCoefficient (fun _ : Finset α => c0) t)
        (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ)
    let x₀ : G → IntegerScalarCubeBox α S.value := fun _ _ =>
      ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast S.positive⟩⟩
    have hkeep : target ≠ 0 → ∀ u, scalarSupportPlateau R0 ((y u : ℝ) / height) = 1 := by
      intro htarget u
      have hmass : allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows
          (fun t => booleanCoefficient (fun _ : Finset α => c0) t)
          (fun t => booleanCoefficient y t) ≠ 0 := by
        intro hz
        apply htarget
        simp only [target, hz, ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero]
      have hmixed : allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x₀
          (fun t => booleanCoefficient y t) ≠ 0 := by
        unfold allocatedSupportedSlicedPhysicalGridPMF
        rw [allocatedSupportedSlicedResidueJetPMF_constant_mixture B U basis hR hσ S q r H step c hH hsubset hcell
          j i hgrid rows x₀]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨c0, hc0, hmass⟩
      apply scalarSupportPlateau_one hR0
      apply integer_boolean_sites_bound y rows hy (by positivity) (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
      intro t ht
      have hb := allocatedSupportedSlicedPhysicalGridPMF_scaled_support B U basis hR hσ S q r H step c hH hsubset hcell
        j i hσ1 rows x₀ (fun t => booleanCoefficient y t) hmixed ⟨t, ht⟩
      have hk : (0 : ℝ) < height := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
      rw [abs_div, abs_of_pos hk] at hb
      exact (div_le_iff₀ hk).mp hb
    apply finite_site_cutoff_error target β
      (fun k u => f k u (y u : ZMod (D k.1)) ((y u : ℝ) / height))
      (fun u => scalarSupportPlateau R0 ((y u : ℝ) / height))
      (show 0 ≤ ε + η by positivity) (fun u => scalarSupportPlateau_norm _ _) hkeep
    intro hcut
    have hsite := he y (fun u => (scalarSupportPlateau_support _ _ (hcut u)).le)
    have hp := hpoint (fun t => booleanCoefficient (fun _ : Finset α => c0) t)
      (fun t => booleanCoefficient y t)
    simp only [PMF.toMeasure_pure, MeasureTheory.integral_dirac] at hsite
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp hsite)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

variable (hsize : ∀ b v, q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "radius" => blockJetScaleBound (Fintype.card Empty) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "torus" => blockTorusFactor (Fintype.card Empty) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hq hsize in
theorem exists_forecastInactive_sliced_fixed_zero_axis_site
    (c0 : ℤ) (hc0 : (constantLaw) c0 ≠ 0)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope Empty A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ}
    (hB : uniformSpectrumBlockCount j.val 1 degree ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ1 : σ j ≤ 1) :
    let V := (torus : ℝ) * cost / δ ^ degree
    let ζ := uniformBlockRetainedBias j.val 1 degree P V V ε
    let freq := Real.toNNReal (uniformScaledRetainedFrequencyBound j.val 1 P V ζ)
    let cap := uniformSpectrumAbsoluteCap j.val 1 degree P V V
    let R0 := (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) * R j
    ∀ {Q : ℝ}, 0 ≤ Q → R0 + 1 / 4 ≤ Real.exp Q →
      (ε / (cap + 1))⁻¹ ≤ Real.exp Q →
      (CircleFourier.characterLipConstant * freq + 4 : ℝ≥0) ≤ Real.exp Q →
    ∃ e : ScalarSiteExpansion.{0,0} (Finset Empty),
      e.Bounds
        ((uniformSpectrumSizeConstant j.val 1 degree P V V /
          ε ^ max (majorArcSpectrumExponent j.val 1) (majorArcLengthExponent j.val * degree)) *
          Real.exp (4 * Q + 8))
        (uniformScaledRetainedDenominatorBound j.val 1 degree P V V ζ)
        (cap * Real.exp (4 * Q + 8 + Q))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (R0 + 1 / 4) ∧
      ∀ (z : ℤ),
        ‖(((height : ℝ) *
          (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i Finset.univ
            (fun _ => c0) (fun _ => z)).toReal : ℝ) : ℂ) - e.integerEval height (fun _ => z)‖ ≤ 2 * ε := by
  intro V ζ freq cap R0 Q hQ hRQ hεQ hLQ
  let M := torus * height
  have hM : 0 < M := Nat.mul_pos (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
  let _ : NeZero M := ⟨hM.ne'⟩
  have hsize' : ∀ b v, (Fintype.card Empty + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩ := by
    simpa using hsize
  have hrows (t : Finset Empty) (_ : t ∈ (Finset.univ : Finset (Finset Empty))) : t.card ≤ degree := by
    have ht : t = ∅ := Subsingleton.elim _ _
    simp only [ht, Finset.card_empty]
    omega
  have hB' : uniformSpectrumBlockCount j.val (Finset.univ : Finset (Finset Empty)).card
      (degree * (Finset.univ : Finset (Finset Empty)).card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩) := by
    simpa using hB
  have hh := exists_forecastInactive_sliced_fixed_site_expansion
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i hsize' c0 hc0 hgrid hsmall hlarge
    hδ hlength hstep A hA P hP hsP hstride (M := M) rfl Finset.univ hrows hB' hε hε1 hσ1 (η := ε) (Q := Q)
  simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_empty, pow_zero,
    pow_one, Nat.cast_one, mul_one, one_mul, Nat.cast_zero, zero_add, one_pow] at hh
  obtain ⟨e, he, herr⟩ := hh hε hQ hRQ hεQ hLQ
  refine ⟨e, he, ?_⟩
  intro z
  have hconst (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => z) t = z := by
    simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
  have hcconst (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => c0) t = c0 := by
    simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
  have hz := herr (fun _ => z) (by intro t ht; exact (ht (Finset.mem_univ t)).elim)
  simpa only [hconst, hcconst, two_mul] using hz

include hq hsize in

theorem forecastInactive_sliced_fixed_zero_axis_norm_le
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope Empty A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (hB : uniformSpectrumBlockCount j.val 1 degree ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (c0 z : ℤ) :
    let V := (torus : ℝ) * cost / δ ^ degree
    ‖(((height : ℝ) *
      (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i Finset.univ
        (fun _ => c0) (fun _ => z)).toReal : ℝ) : ℂ)‖ ≤
      uniformSpectrumAbsoluteCap j.val 1 degree P V V := by
  intro V
  have hsize' : ∀ b v, (Fintype.card Empty + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩ := by
    simpa using hsize
  have hrows (t : Finset Empty) (_ : t ∈ (Finset.univ : Finset (Finset Empty))) : t.card ≤ degree := by
    have ht : t = ∅ := Subsingleton.elim _ _
    simp only [ht, Finset.card_empty]
    omega
  have hB' : uniformSpectrumBlockCount j.val (Finset.univ : Finset (Finset Empty)).card
      (degree * (Finset.univ : Finset (Finset Empty)).card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩) := by
    simpa using hB
  have hc := allocatedSupportedSlicedInactiveResidueJetPMF_norm_le
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i hsize' hsmall hlarge
    hδ hlength hstep A hA P hP hsP hstride Finset.univ hrows hB' (fun _ => c0) (fun _ => z)
  simpa only [Finset.card_univ, Fintype.card_finset, Fintype.card_empty, pow_zero,
    pow_one, mul_one, V] using hc

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (lower : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (lower t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => j.val + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "torus" => blockTorusFactor (Fintype.card α) degree
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)
local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree
local notation "radius" => (Fintype.card Slots : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) * R j

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in

theorem allocatedInactiveGrid_height_le_of_small_original_side
    (hsmall : height ≤ S.value ^ degree) (Hchild : ℕ)
    (b0 : B ⟨j, Sum.inr i⟩) (v0 : Fin degree)
    (hshort : allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b0,v0⟩ < Hchild) :
    height ≤ denom * 2 ^ degree * Hchild ^ degree + 2 * denom := by
  by_cases hlarge : 2 * denom ≤ height
  · have hside : inactiveSideLength degree height denom ≤ Hchild := by
      rw [allocatedPrincipalSides_inactive B U basis S j i hsmall b0 v0] at hshort
      exact hshort.le
    have hb := (inactiveSideLength_lower_power (Nat.zero_lt_succ j.val)
      (inactiveDenominator_pos _) hlarge).le
    exact (hb.trans (Nat.mul_le_mul_left (denom * 2 ^ degree)
      (Nat.pow_le_pow_left hside degree))).trans (Nat.le_add_right _ _)
  · omega

variable (δ P ε : ℝ) (rows : Finset (Finset α))

local notation "V" => (torus : ℝ) * cost / δ ^ degree
local notation "t" => degree * rows.card
local notation "W" => ((torus : ℝ) * cost) ^ rows.card / δ ^ t
local notation "bias" => uniformBlockRetainedBias j.val rows.card t P V W ε
local notation "freq" => Real.toNNReal (uniformScaledRetainedFrequencyBound j.val rows.card P V bias)
local notation "cap" => uniformSpectrumAbsoluteCap j.val rows.card t P V W
local notation "sizeBound" => uniformSpectrumSizeConstant j.val rows.card t P V W /
  ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * t)
local notation "periodBound" => uniformScaledRetainedDenominatorBound j.val rows.card t P V W bias
local notation "cutoff" => allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i
  (Nat.ceil (((((Fintype.card α + 1) * q) : ℕ) : ℝ) / δ))

include hq in
theorem exists_forecastInactive_sliced_fixed_site_all_cases
    (hδ : 0 < δ)
    (hdense : ∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ ≤
      (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (hsmall : height ≤ S.value ^ degree)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (c0 : ℤ) (hc0 : constantLaw c0 ≠ 0)
    (hσ1 : σ j ≤ 1) (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrows : ∀ u ∈ rows, u.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card t ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {η Q : ℝ} (hη : 0 < η) (hQ : 0 ≤ Q)
    (hRQ : rows.card * radius + 1 / 4 ≤ Real.exp Q)
    (hηQ : (η / (cap + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q)
    (hshortCap : (cutoff : ℝ) ^ rows.card ≤ Real.exp Q)
    (hshortLip : ((rows.card * (2 * (cutoff : ℝ≥0) ^ 2) * (cutoff : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q)
    (hshortError : η⁻¹ ≤ Real.exp Q) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        (max (sizeBound * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
          (Real.exp (Fintype.card (Finset α) * (4 * Q + 8))))
        (max periodBound 1)
        (max (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
          (Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q)))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (rows.card * radius + 1 / 4) ∧
      ∀ y : Finset α → ℤ, (∀ u ∉ rows, booleanCoefficient y u = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step lower hH hsubset hcell j i rows
            (fun u => booleanCoefficient (fun _ : Finset α => c0) u)
            (fun u => booleanCoefficient y u)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ ε + η := by
  rcases allocatedSlicedGrid_cases B U basis S j i H hgrid hδ hdense
      ((Fintype.card α + 1) * q) _ (Nat.le_ceil _) with hbounded | ⟨hsize, hcases⟩
  · obtain ⟨e, he, herr⟩ := exists_forecastInactive_sliced_fixed_bounded_site_expansion
      B U basis hR hσ S q r H step lower hH hsubset hcell j i hσ1 hgrid c0 hc0 rows
      hbounded hη hQ hRQ hshortCap hshortLip hshortError
    refine ⟨e, he.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) le_rfl le_rfl, ?_⟩
    intro y hy
    exact (herr y hy).trans (le_add_of_nonneg_left hε.le)
  · rcases hcases with ⟨hactive, _⟩ | ⟨_, hlarge, hlength⟩
    · exact False.elim ((Nat.not_lt.mpr hsmall) hactive)
    · let M := torus * height
      let _ : NeZero M := ⟨(Nat.mul_pos (blockTorusFactor_pos _ _ _ _)
        (basisAxisScale_pos (basis j) i)).ne'⟩
      obtain ⟨e, he, herr⟩ := exists_forecastInactive_sliced_fixed_site_expansion
        B U basis hR hσ S q hq r H step lower hH hsubset hcell j i hsize c0 hc0
        hgrid hsmall hlarge hδ hlength hstep A hA P hP hsP hstride (M := M) rfl
        rows hrows hB hε hε1 hσ1 hη hQ hRQ hηQ hLQ
      exact ⟨e, he.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) le_rfl le_rfl, herr⟩

variable (Hchild : ℕ)
local notation "fixedCutoff" => (denom * 2 ^ degree * Hchild ^ degree + 2 * denom : ℕ)
local notation "combinedCutoff" => (max cutoff fixedCutoff : ℕ)

include hq in

theorem exists_forecastInactive_sliced_fixed_site_small_or_dense
    (hδ : 0 < δ)
    (hreg : (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ ≤
        (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)))
    (hsmall : height ≤ S.value ^ degree)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (c0 : ℤ) (hc0 : constantLaw c0 ≠ 0)
    (hσ1 : σ j ≤ 1) (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrows : ∀ u ∈ rows, u.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card t ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {η Q : ℝ} (hη : 0 < η) (hQ : 0 ≤ Q)
    (hRQ : rows.card * radius + 1 / 4 ≤ Real.exp Q)
    (hηQ : (η / (cap + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q)
    (hshortCap : (combinedCutoff : ℝ) ^ rows.card ≤ Real.exp Q)
    (hshortLip : ((rows.card * (2 * (combinedCutoff : ℝ≥0) ^ 2) * (combinedCutoff : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q)
    (hshortError : η⁻¹ ≤ Real.exp Q) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        (max (sizeBound * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
          (Real.exp (Fintype.card (Finset α) * (4 * Q + 8))))
        (max periodBound 1)
        (max (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
          (Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q)))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (rows.card * radius + 1 / 4) ∧
      ∀ y : Finset α → ℤ, (∀ u ∉ rows, booleanCoefficient y u = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step lower hH hsubset hcell j i rows
            (fun u => booleanCoefficient (fun _ : Finset α => c0) u)
            (fun u => booleanCoefficient y u)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ ε + η := by
  rcases hreg with ⟨b0, v0, hshort⟩ | ⟨hdense, hstep⟩
  · have hk : height ≤ combinedCutoff :=
      (allocatedInactiveGrid_height_le_of_small_original_side B U basis S j i
        hsmall Hchild b0 v0 hshort).trans (le_max_right _ _)
    obtain ⟨e, he, herr⟩ := exists_forecastInactive_sliced_fixed_bounded_site_expansion
      B U basis hR hσ S q r H step lower hH hsubset hcell j i hσ1 hgrid c0 hc0 rows
      hk hη hQ hRQ hshortCap hshortLip hshortError
    refine ⟨e, he.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) le_rfl le_rfl, ?_⟩
    intro y hy
    exact (herr y hy).trans (le_add_of_nonneg_left hε.le)
  · have hcapSmall : (cutoff : ℝ) ^ rows.card ≤ Real.exp Q := by
      apply le_trans _ hshortCap
      gcongr
      exact_mod_cast (le_max_left cutoff fixedCutoff)
    have hLipSmall : ((rows.card * (2 * (cutoff : ℝ≥0) ^ 2) *
        (cutoff : ℝ≥0) ^ rows.card) * (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q := by
      apply le_trans _ hshortLip
      gcongr <;> exact_mod_cast (le_max_left cutoff fixedCutoff)
    exact exists_forecastInactive_sliced_fixed_site_all_cases B U basis hR hσ S q hq r
      H step lower hH hsubset hcell j i δ P ε rows hδ hdense hstep hsmall hgrid c0 hc0
      hσ1 A hA hP hsP hstride hε hε1 hrows hB hη hQ hRQ hηQ hLQ
      hcapSmall hLipSmall hshortError

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "radius" => blockJetScaleBound (Fintype.card Empty) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "torus" => blockTorusFactor (Fintype.card Empty) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hq in
theorem forecastInactive_sliced_fixed_zero_axis_norm_le_small_or_dense
    (δ P : ℝ) (Hchild : ℕ)
    (hδ : 0 < δ)
    (hreg : (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ ≤
        (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)))
    (hsmall : height ≤ S.value ^ degree)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (hB : uniformSpectrumBlockCount j.val 1 degree ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (c0 z : ℤ) :
    let V := (torus : ℝ) * cost / δ ^ degree
    let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i (Nat.ceil ((q : ℝ) / δ)))
      (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
    ‖(((height : ℝ) *
      (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i Finset.univ
        (fun _ => c0) (fun _ => z)).toReal : ℝ) : ℂ)‖ ≤
      max (cutoff : ℝ) (uniformSpectrumAbsoluteCap j.val 1 degree P V V) := by
  intro V cutoff
  have htrivial :
      ‖(((height : ℝ) *
        (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i Finset.univ
          (fun _ => c0) (fun _ => z)).toReal : ℝ) : ℂ)‖ ≤ height := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((ENNReal.toReal_mono ENNReal.one_ne_top
      (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one)
  rcases hreg with ⟨b0, v0, hshort⟩ | ⟨hdense, hstep⟩
  · have hk : height ≤ cutoff :=
      (allocatedInactiveGrid_height_le_of_small_original_side B U basis S j i
        hsmall Hchild b0 v0 hshort).trans (le_max_right _ _)
    exact (htrivial.trans (Nat.cast_le.mpr hk)).trans (le_max_left _ _)
  · rcases allocatedSlicedGrid_cases B U basis S j i H hgrid hδ hdense
        q (Nat.ceil ((q : ℝ) / δ)) (Nat.le_ceil _) with hbounded | ⟨hsize, hcases⟩
    · have hk : height ≤ cutoff := hbounded.trans (le_max_left _ _)
      exact (htrivial.trans (Nat.cast_le.mpr hk)).trans (le_max_left _ _)
    · rcases hcases with ⟨hactive, _⟩ | ⟨_, hlarge, hlength⟩
      · exact False.elim ((Nat.not_lt.mpr hsmall) hactive)
      · exact (forecastInactive_sliced_fixed_zero_axis_norm_le
          B U basis hR hσ S q hq r H step c hH hsubset hcell j i hsize hsmall hlarge
          hδ hlength hstep A hA P hP hsP hstride hB c0 z).trans (le_max_right _ _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedModularCanonicalDetectorResourceBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

structure PreparedModularCanonicalDetectorResourceConstants where
  m : ℕ
  Cperiod : ℕ
  Cgrid : ℕ
  Acover : ℕ
  Asample : ℕ
  Cpref : ℕ
  Apert : ℕ
  AmassWindow : ℕ
  Aproj : ℕ
  Aside : ℕ
  Cnative : ℕ
  Anorm : ℕ
  Amarginal : ℕ

structure PreparedModularCanonicalDetectorResources (α : Type*) where
  Q : α
  v : α
  w : α
  Dg : α
  Pproj : α
  coverLog : α
  Pmass : α
  Vlog : α
  Nlog : α
  Pbox : α
  Banalytic : α
  baseAmbient : α
  tq : α
  pq : α
  gridlog : α
  Fpref : α
  sumlog : α
  idealQ : α
  ambient : α
  Psample : α
  Pside : α
  Pnative : α
  nativeBudget : α
  E : α
  full : α
  required : α

namespace PreparedModularCanonicalDetectorResources

def toList {α : Type*} (r : PreparedModularCanonicalDetectorResources α) : List α :=
  [r.Q, r.v, r.w, r.Dg, r.Pproj, r.coverLog, r.Pmass, r.Vlog, r.Nlog, r.Pbox, r.Banalytic, r.baseAmbient, r.tq, r.pq, r.gridlog, r.Fpref, r.sumlog, r.idealQ, r.ambient, r.Psample, r.Pside, r.Pnative, r.nativeBudget, r.E, r.full, r.required]

def total {α : Type*} [AddMonoid α] (r : PreparedModularCanonicalDetectorResources α) : α :=
  r.toList.sum

def map {α β : Type*} (f : α → β) (r : PreparedModularCanonicalDetectorResources α) :
    PreparedModularCanonicalDetectorResources β :=
  { Q := f r.Q,
    v := f r.v,
    w := f r.w,
    Dg := f r.Dg,
    Pproj := f r.Pproj,
    coverLog := f r.coverLog,
    Pmass := f r.Pmass,
    Vlog := f r.Vlog,
    Nlog := f r.Nlog,
    Pbox := f r.Pbox,
    Banalytic := f r.Banalytic,
    baseAmbient := f r.baseAmbient,
    tq := f r.tq,
    pq := f r.pq,
    gridlog := f r.gridlog,
    Fpref := f r.Fpref,
    sumlog := f r.sumlog,
    idealQ := f r.idealQ,
    ambient := f r.ambient,
    Psample := f r.Psample,
    Pside := f r.Pside,
    Pnative := f r.Pnative,
    nativeBudget := f r.nativeBudget,
    E := f r.E,
    full := f r.full,
    required := f r.required }

structure Bounds (r : PreparedModularCanonicalDetectorResources ℝ) (budget : ℝ) : Prop where
  Q : r.Q ∈ Set.Icc 0 budget
  v : r.v ∈ Set.Icc 0 budget
  w : r.w ∈ Set.Icc 0 budget
  Dg : r.Dg ∈ Set.Icc 0 budget
  Pproj : r.Pproj ∈ Set.Icc 0 budget
  coverLog : r.coverLog ∈ Set.Icc 0 budget
  Pmass : r.Pmass ∈ Set.Icc 0 budget
  Vlog : r.Vlog ∈ Set.Icc 0 budget
  Nlog : r.Nlog ∈ Set.Icc 0 budget
  Pbox : r.Pbox ∈ Set.Icc 0 budget
  Banalytic : r.Banalytic ∈ Set.Icc 0 budget
  baseAmbient : r.baseAmbient ∈ Set.Icc 0 budget
  tq : r.tq ∈ Set.Icc 0 budget
  pq : r.pq ∈ Set.Icc 0 budget
  gridlog : r.gridlog ∈ Set.Icc 0 budget
  Fpref : r.Fpref ∈ Set.Icc 0 budget
  sumlog : r.sumlog ∈ Set.Icc 0 budget
  idealQ : r.idealQ ∈ Set.Icc 0 budget
  ambient : r.ambient ∈ Set.Icc 0 budget
  Psample : r.Psample ∈ Set.Icc 0 budget
  Pside : r.Pside ∈ Set.Icc 0 budget
  Pnative : r.Pnative ∈ Set.Icc 0 budget
  nativeBudget : r.nativeBudget ∈ Set.Icc 0 budget
  E : r.E ∈ Set.Icc 0 budget
  full : r.full ∈ Set.Icc 0 budget
  required : r.required ∈ Set.Icc 0 budget

private theorem bounds_of_list {r : PreparedModularCanonicalDetectorResources ℝ} {budget : ℝ}
    (h : ∀ x ∈ r.toList, x ∈ Set.Icc 0 budget) : r.Bounds budget := by
  constructor <;> apply h <;> simp only [toList, List.mem_cons] <;> tauto

private theorem total_map {α β : Type*} [Semiring α] [Semiring β]
    (f : α →+* β) (r : PreparedModularCanonicalDetectorResources α) :
    (r.map f).total = f r.total := by
  simp [total, toList, map]

end PreparedModularCanonicalDetectorResources

noncomputable def preparedModularCanonicalDetectorResources {α : Type*} [Semiring α]
    (K : PreparedModularCanonicalDetectorResourceConstants) (P : α) :
    PreparedModularCanonicalDetectorResources α :=
  let Q : α := (P + K.Cperiod) ^ K.Cperiod
  let v : α := P + 8
  let w : α := P + 1
  let Dg : α := 2 * P + K.m * P + (layerTailDegree K.m + 1 : ℕ) + K.m + comparisonProfileBound + 8
  let Pproj : α := 4 * (P + 8) ^ 2
  let coverLog : α := (Pproj + 3 + K.Acover) ^ K.Acover
  let Pmass : α := (Pproj + K.Asample) ^ K.Asample
  let Vlog : α := P ^ 2 * ((layerTailDegree K.m + 1 : ℕ) * P + 1)
  let Nlog : α := (2 * K.m : ℕ) * (2 * P + 16) * (1 + 4 * (2 * P + 8))
  let Pbox : α := 2 * P + 8
  let Banalytic : α := Dg + 4 * P + 32
  let baseAmbient : α := Pproj + coverLog + Vlog + Nlog + Q + (layerTailDegree K.m + 1 : ℕ) * P + 3 * P + comparisonProfileBound + 32
  let tq : α := 1 + Q + (P + 1) + 1
  let pq : α := K.Cgrid + 2 * Q + (P + 1) + 4
  let gridlog : α := slicedGridGeometryLog Dg v w tq + pq
  let Fpref : α := (P + K.Cpref) ^ K.Cpref
  let sumlog : α := Pbox + P + Vlog + Nlog + Q + P
  let idealQ : α := 1 + P * sumlog + (P + comparisonProfileBound + (P + 1) * sumlog) + sumlog + 1
  let ambient : α := affineAmbientPrimitiveBudget baseAmbient idealQ
  let Psample : α := Pmass + ambient + Pproj + 2 * P + K.m * (K.m + 2 : ℕ) + 8
  let Pside : α := Psample + Pproj + Pmass + 2 * P
  let Pnative : α := Dg + gridlog + v + Fpref + 6 * P + Banalytic
  let nativeBudget : α := ((Pnative + K.Cnative) ^ K.Cnative + K.Anorm) ^ K.Anorm
  let E : α := 3 * P + nativeBudget + 30
  let full : α := 4 * (P + 8) ^ 2
  let required : α := (Psample + K.Apert) ^ K.Apert + (Pmass + K.AmassWindow) ^ K.AmassWindow + (Pproj + K.Aproj) ^ K.Aproj + (Pside + K.Aside) ^ K.Aside + (full + E + K.Amarginal) ^ K.Amarginal
  { Q, v, w, Dg, Pproj, coverLog, Pmass, Vlog, Nlog, Pbox, Banalytic, baseAmbient, tq, pq, gridlog, Fpref, sumlog, idealQ, ambient, Psample, Pside, Pnative, nativeBudget, E, full, required }

private theorem preparedModularCanonicalDetectorResources_map
    {α β : Type*} [Semiring α] [Semiring β] (f : α →+* β)
    (K : PreparedModularCanonicalDetectorResourceConstants) (P : α) :
    (preparedModularCanonicalDetectorResources K P).map f =
      preparedModularCanonicalDetectorResources K (f P) := by
  simp [preparedModularCanonicalDetectorResources,
    PreparedModularCanonicalDetectorResources.map, slicedGridGeometryLog,
    affineAmbientPrimitiveBudget, affineAmbientMassLog, map_ofNat]

theorem exists_preparedModularCanonicalDetector_resource_budget
    (K : PreparedModularCanonicalDetectorResourceConstants) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ P : ℝ, 0 ≤ P →
      let resources := preparedModularCanonicalDetectorResources K P
      resources.Bounds ((P + C) ^ C) ∧ resources.total ≤ (P + C) ^ C := by
  let polynomials := preparedModularCanonicalDetectorResources K (Polynomial.X : Polynomial ℕ)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget polynomials.total
  refine ⟨C, hC, ?_⟩
  intro P hP resources
  let ev : Polynomial ℕ →+* ℝ := Polynomial.eval₂RingHom (Nat.castRingHom ℝ) P
  have hmap : polynomials.map ev = resources := by
    simpa only [polynomials, resources, ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      using preparedModularCanonicalDetectorResources_map ev K Polynomial.X
  have htotal : resources.total ≤ (P + C) ^ C := by
    rw [← hmap, PreparedModularCanonicalDetectorResources.total_map]
    exact hbound P hP
  have hnonneg : ∀ x ∈ resources.toList, 0 ≤ x := by
    rw [← hmap]
    change ∀ x ∈ polynomials.toList.map ev, 0 ≤ x
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact natPolynomial_eval_nonneg q hP
  refine ⟨PreparedModularCanonicalDetectorResources.bounds_of_list ?_, htotal⟩
  intro x hx
  exact ⟨hnonneg x hx, (List.single_le_sum hnonneg x hx).trans htotal⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedIdealResidueData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

omit [DecidableEq G] in
theorem allocatedIdealScale_refined_window_size {dim : ℕ} {D p e w E P : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hP : 0 ≤ P) (hbudget : (m + 1 : ℕ) * P + P ^ 2 + (dim + 1 : ℕ) ≤ p)
    {M modulus : ℕ} (hmodulus : modulus ≤ M ^ (m + 1)) (hM : (M : ℝ) ≤ Real.exp P)
    {X : Type*} [Fintype X] (hX : (Fintype.card X : ℝ) ≤ P)
    (q : X → ℕ) (hq : ∀ x, (q x : ℝ) ≤ Real.exp P) :
    let S := allocatedIdealScale (G := G) B U b hR hσ D p e w E
    ∀ a, (Fintype.card (Fin dim) + 1) * residueRefinedPeriod modulus q ≤
      principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S) a := by
  intro S a
  have hmod : (modulus : ℝ) ≤ Real.exp ((m + 1 : ℕ) * P) := by
    calc
      _ ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hmodulus
      _ ≤ (Real.exp P) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul P (m + 1)).symm
  have hrefined := residueRefinedPeriod_exp_bound modulus q hmod hq
  have hdim : ((dim + 1 : ℕ) : ℝ) ≤ Real.exp (dim + 1 : ℕ) := by
    linarith [Real.add_one_le_exp ((dim + 1 : ℕ) : ℝ)]
  have hcost : ((dim + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) * P + Fintype.card X * P) ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_right hX hP]
  have hsize : ((dim + 1 : ℕ) : ℝ) * residueRefinedPeriod modulus q ≤ (S.value : ℝ) := by
    calc
      _ ≤ Real.exp (dim + 1 : ℕ) * Real.exp ((m + 1 : ℕ) * P + Fintype.card X * P) :=
        mul_le_mul hdim hrefined (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (((dim + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) * P + Fintype.card X * P)) :=
        (Real.exp_add _ _).symm
      _ ≤ Real.exp p := Real.exp_le_exp.mpr hcost
      _ ≤ _ := allocatedIdealScale_ge_exp B U b hR hσ hD hp he hw hE
  rw [allocatedPrincipalSides_long_restricted]
  simpa only [Fintype.card_fin] using (show (dim + 1) * residueRefinedPeriod modulus q ≤ S.value by
    exact_mod_cast hsize)

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S

omit [DecidableEq G] [∀ j, Fintype (O j)] in
theorem allocated_refined_residue_data {modulus refined : ℕ}
    (hRefined : 0 < refined) (hdiv : modulus ∣ refined)
    (hsize : ∀ a, (Fintype.card α + 1) * refined ≤
      principalAxisLength (fun a => ¬grid a) sides a) :
    ∃ (reference : PrincipalAxisTuples (α := α) grid sides →
        (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined) →
        PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
      (residue : PrincipalAxisTuples (α := α) grid sides →
        (PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined) →
        ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
      (∀ u r, principalResidueLabel refined (reference u r) = r) ∧
      (∀ u r v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 →
        ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus =
          residue u r j) := by
  choose representative hrepresentative using
    (fun r => exists_allocatedLongResidueReference (α := α) B U b S refined hRefined r hsize)
  let residue := fun (u : PrincipalAxisTuples (α := α) grid sides) r j => integerResidueMatrix
    (integerMappedJetMatrix (allocatedNonkernelExponent B j)
      (partitionedPrincipalInput grid (fun g a => (g, a)))
      (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
      (rows j) (principalResidueLift refined r)) modulus
  refine ⟨fun _ r => representative r, residue, fun _ r => hrepresentative r, ?_⟩
  intro u r v hv j
  apply integerResidueMatrix_reduce _ _ hdiv
  exact allocatedLongResidueWeights_matrix B U b S refined hRefined r hsize x u rows
    (principalResidueLift refined r) (principalResidueLift_spec refined r) j v hv

end Erdos3.VectorPolynomial

end

end OAI
end

