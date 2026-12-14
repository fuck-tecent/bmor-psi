import Conjectures.Erdos.ProgressionsPort.G0110
import Conjectures.Erdos.ProgressionsPort.G0193
import Conjectures.Erdos.ProgressionsPort.G0195

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateGeneratedFreezingSuccessor
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

noncomputable def frozenMarkedPhysicalExponent (s : ℕ) : ℕ :=
  max (Classical.choose (exists_frozenMarkedLeftOrbit_exp_bound.{0, 0, 0, 0, 0} s))
    (Classical.choose (exists_frozenMarkedRightOrbit_grid_bound.{0, 0, 0, 0, 0} s))

theorem frozenMarkedPhysicalExponent_ge_two (s : ℕ) :
    2 ≤ frozenMarkedPhysicalExponent s :=
  (Classical.choose_spec
    (exists_frozenMarkedLeftOrbit_exp_bound.{0, 0, 0, 0, 0} s)).1.trans
      (le_max_left _ _)

private theorem frozenMarkedPhysical_exp_mono {p : ℝ} (hp : 0 ≤ p)
    {a C : ℕ} (ha : 2 ≤ a) (haC : a ≤ C) :
    Real.exp ((p + a) ^ a) ≤ Real.exp ((p + C) ^ C) := by
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (p + C) ^ a := pow_le_pow_left₀ (by positivity : 0 ≤ p + (a : ℝ))
      (add_le_add le_rfl (Nat.cast_le.mpr haC)) a
    _ ≤ _ := pow_le_pow_right₀ (by
      have hC : (2 : ℝ) ≤ C := Nat.cast_le.mpr (ha.trans haC)
      linarith) haC

theorem frozenMarkedPhysical_left_bound
    {σ ι κ L M : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (w : σ → ℕ) (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j) (H HS : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hdmark : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hHS : (HS : ℝ) ≤ Real.exp p)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (hSheight : ∀ i j, RationalHeightLE (LinearMap.toMatrix c b S i j) HS)
    (marked : G.realification.PolynomialOrbit w) (center : F.realification.Group)
    (x : σ → ℤ)
    (hmarked : ∀ i, |(c.baseChange ℝ).repr
      (G.realification.polynomialOrbitEval w x marked).coord i| ≤ Real.exp p)
    (hcenter : ∀ i, |(b.baseChange ℝ).repr center.coord i| ≤ Real.exp p) (i : ι) :
    |(b.baseChange ℝ).repr
      (F.realification.polynomialOrbitEval w x
        (F.frozenMarkedLeftOrbit G w S hS marked center)).coord i| ≤
      Real.exp ((p + frozenMarkedPhysicalExponent s) ^ frozenMarkedPhysicalExponent s) := by
  have hleft := Classical.choose_spec
    (exists_frozenMarkedLeftOrbit_exp_bound.{0, 0, 0, 0, 0} s)
  exact (hleft.2 F G b c w S hS H HS p hp hd hdmark hH hHS hb hSheight
    marked center x hmarked hcenter i).trans
      (frozenMarkedPhysical_exp_mono hp hleft.1 (le_max_left _ _))

theorem exists_frozenMarkedPhysical_right_grid
    {σ ι κ L M : Type} [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (b : Basis ι ℚ L) (c : Basis κ ℚ M) (w : σ → ℕ) (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j) (H : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hlp : ((matrixDenominator (LinearMap.toMatrix c b S) * q * r : ℕ) : ℝ) ≤
      Real.exp p) :
    ∃ m : ℕ, 0 < m ∧
      (m : ℝ) ≤ Real.exp ((p + frozenMarkedPhysicalExponent s) ^
        frozenMarkedPhysicalExponent s) ∧
      matrixDenominator (LinearMap.toMatrix c b S) * q * r ∣ m ∧
      ∀ marked : G.realification.PolynomialOrbit w,
        CoefficientGrid (c.baseChange ℝ) q marked.log →
        ∀ center : F.realification.Group,
          (b.baseChange ℝ).equivFun center.coord ∈ realDenominatorGrid r →
          ∀ x : σ → ℤ,
            (b.baseChange ℝ).equivFun
              (F.realification.polynomialOrbitEval w x
                (F.frozenMarkedRightOrbit G w S hS marked center)).coord ∈
              realDenominatorGrid m := by
  have hright := Classical.choose_spec
    (exists_frozenMarkedRightOrbit_grid_bound.{0, 0, 0, 0, 0} s)
  obtain ⟨m, hm, hmp, hdiv, hgrid⟩ := hright.2 F G b c w S hS H p hp hd hH hb q r hq hr hlp
  exact ⟨m, hm, hmp.trans
    (frozenMarkedPhysical_exp_mono hp hright.1 (le_max_right _ _)), hdiv, hgrid⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

theorem frozenMarkedPhysical_bounds
    {κ : Type} [Fintype κ] [DecidableEq κ] (cF : Basis κ ℚ M)
    (sectionMap : M →ₗ[ℚ] L)
    (hSection : ∀ j, ∀ y ∈ Fmark.layer j, sectionMap y ∈ D.filtration.layer j) :
    let C := frozenMarkedPhysicalExponent s
    ∀ (H HS : ℕ) (p : ℝ), 0 ≤ p →
        (Fintype.card (Fin d) : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
        (H : ℝ) ≤ Real.exp p → (HS : ℝ) ≤ Real.exp p →
        (∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H) →
        (∀ i j, RationalHeightLE (LinearMap.toMatrix cF D.basis sectionMap i j) HS) →
        ∀ q r : ℕ, 0 < q → 0 < r →
          ((matrixDenominator (LinearMap.toMatrix cF D.basis sectionMap) * q * r : ℕ) : ℝ) ≤
            Real.exp p →
          ∃ mFull : ℕ, 0 < mFull ∧ (mFull : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
            matrixDenominator (LinearMap.toMatrix cF D.basis sectionMap) * q * r ∣ mFull ∧
            ∀ leftMark rightMark : Fmark.realification.PolynomialOrbit
                (fullTaggedVariableWeight (X := X) J),
              (∀ x ∈ integerBox N, ∀ i, |(cF.baseChange ℝ).repr
                (Fmark.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
                  (P.physicalIntegerPoint x) leftMark).coord i| ≤ Real.exp p) →
              CoefficientGrid (cF.baseChange ℝ) q rightMark.log →
              ∀ leftCenter rightCenter : D.filtration.realification.Group,
                (∀ i, |(D.basis.baseChange ℝ).repr leftCenter.coord i| ≤ Real.exp p) →
                (D.basis.baseChange ℝ).equivFun rightCenter.coord ∈ realDenominatorGrid r →
                (∀ x ∈ integerBox N, ∀ i, |(D.basis.baseChange ℝ).repr
                  (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
                    (P.physicalIntegerPoint x)
                    (D.filtration.frozenMarkedLeftOrbit Fmark (fullTaggedVariableWeight J)
                      sectionMap hSection leftMark leftCenter)).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
                (∀ x ∈ integerBox N, (D.basis.baseChange ℝ).equivFun
                  (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
                    (P.physicalIntegerPoint x)
                    (D.filtration.frozenMarkedRightOrbit Fmark (fullTaggedVariableWeight J)
                      sectionMap hSection rightMark rightCenter)).coord ∈ realDenominatorGrid mFull) := by
  intro C H HS p hp hdim hdimF hH hHS hlie hsection q r hq hr hqr
  obtain ⟨mFull, hm, hmp, hdiv, hgrid⟩ :=
    exists_frozenMarkedPhysical_right_grid D.filtration Fmark D.basis cF
      (fullTaggedVariableWeight (X := X) J) sectionMap hSection
      H p hp hdim hH hlie q r hq hr hqr
  refine ⟨mFull, hm, hmp, hdiv, ?_⟩
  intro leftMark rightMark hleftMark hrightMark leftCenter rightCenter hleftCenter hrightCenter
  constructor
  · intro x hx i
    exact frozenMarkedPhysical_left_bound D.filtration Fmark D.basis cF
      (fullTaggedVariableWeight J) sectionMap hSection H HS p
      hp hdim hdimF hH hHS hlie hsection leftMark leftCenter
      (P.physicalIntegerPoint x) (hleftMark x hx) hleftCenter i
  · intro x _
    exact hgrid rightMark hrightMark rightCenter hrightCenter (P.physicalIntegerPoint x)

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.RationalFilteredNilmanifold

noncomputable def allocatedRightDictionaryExponent (s : ℕ) : ℕ :=
  Classical.choose (exists_native_grid_right_dictionary.{0} s)

noncomputable def allocatedCoveredLowerExponent (s k : ℕ) : ℕ :=
  Classical.choose (exists_allocated_marked_covered_lower_diagram.{0, 0} s k)

theorem allocatedCoveredLowerExponent_ge_two (s k : ℕ) :
    2 ≤ allocatedCoveredLowerExponent s k :=
  (Classical.choose_spec (exists_allocated_marked_covered_lower_diagram.{0, 0} s k)).1

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M : Type} {nMarkedBasis : ℕ} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {inputDenominator k e : ℕ} {pGeo : ℝ}
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis (Fin nMarkedBasis) ℚ M)
    (ν : Fin nMarkedBasis → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    {slow : ℝ} {denominator : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily
      Fmark φ hφ P₀ keep hkeep W factors slow denominator)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include htests hσ1 H hH hchart hsmall hp

set_option maxHeartbeats 950000 in
theorem conclusion_of_generatedCovered_nativeReset_degreeRule
    {Bweight Bobs Lip densityCost p budgetLog massLog : ℝ}
    (C : ℕ) (hp0 : 0 ≤ p) (hC : 2 ≤ C)
    (dictionary : RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary
      (X := X → ℤ) D Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt denominator
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (finiteFreezingInitialPrecision p) (Real.exp budgetLog))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart) ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left))
    (hgrid : Fmark.filtration.PolynomialRationalGrid c
      (fullTaggedVariableWeight (X := X) J) denominator factors.right)
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * (Real.exp budgetLog) * max 1 (Real.exp budgetLog)) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hweightCap : Bweight ≤ Real.exp p) (hobsCap : Bobs ≤ Real.exp p)
    (hlipCap : Lip ≤ Real.exp p) (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ (p + C) ^ C) (hdensityInput : densityCost ≤ (p + C) ^ C)
    (hbudgetLog0 : 0 ≤ budgetLog) (hbudgetLog : budgetLog ≤ (p + C) ^ C)
    (hcount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ (p + C) ^ C)
    (hmassLog : massLog ≤ (p + C) ^ C) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (hsection : Function.RightInverse sectionMap φ)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (ℓ : ℝ≥0) (hpGeo : 1 ≤ pGeo) (hDGeo : D.GeometryComplexityLE pGeo)
    (hpGeoInput : p ≤ pGeo)
    (hpGeoRec : pGeo ≤ finiteFreezingRecursiveParameter C p)
    (hcoveredRec : ((pGeo + RationalFilteredNilmanifold.allocatedCoveredLowerExponent s k) ^ RationalFilteredNilmanifold.allocatedCoveredLowerExponent s k) ≤ finiteFreezingRecursiveParameter C p)
    (hℓ : (ℓ : ℝ) ≤ Real.exp pGeo)
    (pRight : ℝ) (hpRight : 0 ≤ pRight) (hDRight : D.GeometryComplexityLE pRight)
    (hinputDenominator : 0 < inputDenominator)
    (hinputDenominatorBound : (inputDenominator : ℝ) ≤ Real.exp pRight)
    (hRightBudget : (pRight + RationalFilteredNilmanifold.allocatedRightDictionaryExponent (s + 1)) ^
      RationalFilteredNilmanifold.allocatedRightDictionaryExponent (s + 1) ≤ pGeo)
    (hOriginalLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hFGeo : Fmark.GeometryComplexityLE pGeo)
    {Generator : Type} [Fintype Generator]
    (generators : Generator → D.filtration.AssociatedGraded)
    (hspan : span ℚ (Set.range generators) = W.toSubmodule)
    (hgeneratorCount : (Fintype.card Generator : ℝ) ≤ pGeo)
    (hmarkedBasis : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ pGeo)
    (hmarkHeight : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ pGeo)
    (hgeneratorHeight : ∀ i j,
      rationalLogHeight ((D.filtration.associatedGradedBasis D.basis dw hdb).repr (generators i) j) ≤ pGeo)
    (htopKernel : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0)
    (hOriginalNet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pGeo + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (hfullLeft : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∀ x ∈ integerBox N, ∀ i,
      |(D.basis.baseChange ℝ).repr
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x)
          (D.filtration.frozenMarkedLeftOrbit Fmark.filtration (fullTaggedVariableWeight J)
            sectionMap hSectionFilt reset.leftMark (dictionary.left ij.1))).coord i| ≤
        Real.exp ((pGeo + 2) ^ k))
    (hfullRight : ∀ ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount,
      ∀ x ∈ integerBox N,
      (D.basis.baseChange ℝ).equivFun
        (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight (X := X) J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x)
          (D.filtration.frozenMarkedRightOrbit Fmark.filtration (fullTaggedVariableWeight J)
            sectionMap hSectionFilt reset.rightMark (dictionary.right ij.2))).coord ∈
        realDenominatorGrid inputDenominator)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s k e + 2)
      (finiteFreezingRecursiveParameter C p) outputCost) :
    Nonempty (P₀.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  classical
  obtain ⟨rightDictionary⟩ := (Classical.choose_spec
    (RationalFilteredNilmanifold.exists_native_grid_right_dictionary.{0} (s + 1))).2
    D pRight hpRight hDRight inputDenominator hinputDenominator hinputDenominatorBound
  have hdenominator : (rightDictionary.denominator : ℝ) ≤ Real.exp pGeo :=
    rightDictionary.denominator_bound.trans (Real.exp_le_exp.mpr hRightBudget)
  have hRightCount : (rightDictionary.count : ℝ) ≤ Real.exp (finiteFreezingRecursiveParameter C p) :=
    rightDictionary.count_bound.trans (Real.exp_le_exp.mpr (hRightBudget.trans hpGeoRec))
  have hsourceBasis (i j : Fin d) : rationalLogHeight (D.basis.repr (D.basis i) j) ≤ pGeo := by
    rw [Basis.repr_self]
    simp only [Finsupp.single_apply]
    split_ifs <;> simpa [rationalLogHeight] using (zero_le_one.trans hpGeo)
  obtain ⟨covered⟩ := (Classical.choose_spec
    (RationalFilteredNilmanifold.exists_allocated_marked_covered_lower_diagram.{0, 0} s k)).2
    D Fmark D.basis dw hdb c ν hF φ hφ hsurj W generators hspan hW hpGeo hDGeo hFGeo
    hgeneratorCount hsourceBasis hmarkedBasis hmarkHeight hgeneratorHeight htopKernel
    rightDictionary.denominator rightDictionary.denominator_pos hdenominator
  exact P₀.conclusion_of_covered_nativeReset_degreeRule Fmark φ hφ keep hkeep W
    rightDictionary covered sectionMap hSectionFilt c ν hF factors reset
    tests htests hσ1 H hH hchart hsmall hp C hp0 hC dictionary hslowMark hgrid hdensity hfloor
    hBweight hBobs hLip hweight hnorm hlip hweightCap hobsCap hlipCap hscoreInput
    hcostInput hdensityInput hbudgetLog0 hbudgetLog hcount hmassLog hmassInput
    hsection dw hdb hW hsurj hξ1 ℓ (zero_le_one.trans hpGeo) hDGeo
    hpGeoInput hpGeoRec hcoveredRec hℓ hRightCount hOriginalLip hpositive hOriginalNet
    hfullLeft hfullRight outputCost lowerIH

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M : Type} {nMarkedBasis : ℕ} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {e : ℕ} {pGeo : ℝ}
    (sectionMap : M →ₗ[ℚ] L)
    (hSectionFilt : ∀ j, ∀ y ∈ Fmark.filtration.layer j, sectionMap y ∈ D.filtration.layer j)
    (c : Basis (Fin nMarkedBasis) ℚ M)
    (ν : Fin nMarkedBasis → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    {slow : ℝ} {denominator : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily
      Fmark φ hφ P₀ keep hkeep W factors slow denominator)
    (tests : (X → ℤ) → D.Niltest (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1))
    (htests : ∀ x, (tests x).observable = observable x)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include htests hσ1 H hH hchart hsmall hp

set_option maxHeartbeats 950000 in
theorem conclusion_of_generatedPhysical_nativeReset_degreeRule
    {Bweight Bobs Lip densityCost p budgetLog massLog : ℝ}
    (C : ℕ) (hp0 : 0 ≤ p) (hC : 2 ≤ C)
    (dictionary : RationalFilteredNilmanifold.ExternalMarkedAffineSliceFreezing.Dictionary
      (X := X → ℤ) D Fmark.filtration c φ hφ
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) sectionMap hSectionFilt denominator
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (finiteFreezingInitialPrecision p) (Real.exp budgetLog))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart) ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left))
    (hgrid : Fmark.filtration.PolynomialRationalGrid c
      (fullTaggedVariableWeight (X := X) J) denominator factors.right)
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * (Real.exp budgetLog) * max 1 (Real.exp budgetLog)) ≤ (A.sides i.val : ℝ))
    (hBweight : 0 ≤ Bweight) (hBobs : 0 ≤ Bobs) (hLip : 0 ≤ Lip)
    (hweight : ∀ x, ‖weight x‖ ≤ Bweight)
    (hnorm : ∀ x, ((tests x).normBound : ℝ) ≤ Bobs)
    (hlip : ∀ x, ((tests x).lipBound : ℝ) ≤ Lip)
    (hweightCap : Bweight ≤ Real.exp p) (hobsCap : Bobs ≤ Real.exp p)
    (hlipCap : Lip ≤ Real.exp p) (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ (p + C) ^ C) (hdensityInput : densityCost ≤ (p + C) ^ C)
    (hbudgetLog0 : 0 ≤ budgetLog) (hbudgetLog : budgetLog ≤ (p + C) ^ C)
    (hcount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ (p + C) ^ C)
    (hmassLog : massLog ≤ (p + C) ^ C) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (hsection : Function.RightInverse sectionMap φ)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (ℓ : ℝ≥0) (hpGeo : 1 ≤ pGeo) (hDGeo : D.GeometryComplexityLE pGeo)
    (hpGeoInput : p ≤ pGeo)
    (hpGeoRec : pGeo ≤ finiteFreezingRecursiveParameter C p)
    (hcoveredRec : ((pGeo + RationalFilteredNilmanifold.allocatedCoveredLowerExponent s 1) ^ RationalFilteredNilmanifold.allocatedCoveredLowerExponent s 1) ≤ finiteFreezingRecursiveParameter C p)
    (hℓ : (ℓ : ℝ) ≤ Real.exp pGeo)
    (Hbr Hsection : ℕ) (pOuter : ℝ) (hpOuter : 0 ≤ pOuter)
    (hDOuter : D.GeometryComplexityLE pOuter)
    (hmarkedDimension : (nMarkedBasis : ℝ) ≤ pOuter)
    (hHbr : (Hbr : ℝ) ≤ Real.exp pOuter)
    (hHsection : (Hsection : ℝ) ≤ Real.exp pOuter)
    (hbracket : ∀ i j z, RationalHeightLE (lieStructureConstants D.basis i j z) Hbr)
    (hsectionHeight : ∀ i j, RationalHeightLE (LinearMap.toMatrix c D.basis sectionMap i j) Hsection)
    (hdenominatorPos : 0 < denominator)
    (hsectionDenominators :
      ((matrixDenominator (LinearMap.toMatrix c D.basis sectionMap) * denominator *
        dictionary.denominator : ℕ) : ℝ) ≤ Real.exp pOuter)
    (hkernelCenters : budgetLog ≤ pOuter)
    (hmarkedPhysicalLeft : ∀ x ∈ integerBox N, ∀ i,
      |(c.baseChange ℝ).repr
        (Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x) reset.leftMark).coord i| ≤ Real.exp pOuter)
    (hPhysicalBudget : ((pOuter + frozenMarkedPhysicalExponent (s + 1)) ^ frozenMarkedPhysicalExponent (s + 1)) ≤ pGeo)
    (hRightBudget : (((pOuter + frozenMarkedPhysicalExponent (s + 1)) ^ frozenMarkedPhysicalExponent (s + 1)) + RationalFilteredNilmanifold.allocatedRightDictionaryExponent (s + 1)) ^
      RationalFilteredNilmanifold.allocatedRightDictionaryExponent (s + 1) ≤ pGeo)
    (hOriginalLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hFGeo : Fmark.GeometryComplexityLE pGeo)
    {Generator : Type} [Fintype Generator]
    (generators : Generator → D.filtration.AssociatedGraded)
    (hspan : span ℚ (Set.range generators) = W.toSubmodule)
    (hgeneratorCount : (Fintype.card Generator : ℝ) ≤ pGeo)
    (hmarkedBasis : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ pGeo)
    (hmarkHeight : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ pGeo)
    (hgeneratorHeight : ∀ i j,
      rationalLogHeight ((D.filtration.associatedGradedBasis D.basis dw hdb).repr (generators i) j) ≤ pGeo)
    (htopKernel : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0)
    (hOriginalNet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pGeo + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      (finiteFreezingRecursiveParameter C p) outputCost) :
    Nonempty (P₀.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  classical
  let pRight := (pOuter + frozenMarkedPhysicalExponent (s + 1)) ^
    frozenMarkedPhysicalExponent (s + 1)
  have hpRight : 0 ≤ pRight := by dsimp [pRight]; positivity
  have hpOuterRight : pOuter ≤ pRight := by
    have hC := frozenMarkedPhysicalExponent_ge_two (s + 1)
    apply (le_power_budget hpOuter (by omega : 1 ≤ frozenMarkedPhysicalExponent (s + 1))).trans
    simpa only [pRight, add_comm, Nat.cast_ofNat] using
      pow_le_pow_left₀ (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hC) pOuter)
        (frozenMarkedPhysicalExponent (s + 1))
  obtain ⟨mFull, hmFull, hmFullBound, _, hvalue⟩ :=
    (P₀.withKeep keep hkeep).frozenMarkedPhysical_bounds c sectionMap hSectionFilt
      Hbr Hsection pOuter hpOuter (by simpa only [Fintype.card_fin] using hDOuter.1)
      (by simpa only [Fintype.card_fin] using hmarkedDimension)
      hHbr hHsection hbracket hsectionHeight denominator dictionary.denominator
      hdenominatorPos dictionary.denominator_pos hsectionDenominators
  have hrightCoeff : CoefficientGrid (c.baseChange ℝ) denominator reset.rightMark.log :=
    (Fmark.filtration.polynomialRationalGrid_iff_formal c (fullTaggedVariableWeight J)
      denominator factors.right).mp hgrid
  have hfull (ij : (Fin d → Fin (dictionary.grid + 1)) × Fin dictionary.rightCount) :=
    hvalue reset.leftMark reset.rightMark hmarkedPhysicalLeft hrightCoeff
      (dictionary.left ij.1) (dictionary.right ij.2)
      (fun i => ((dictionary.left_bounds ij.1).2 i).trans (Real.exp_le_exp.mpr hkernelCenters))
      (dictionary.right_bounds ij.2).2.2
  apply P₀.conclusion_of_generatedCovered_nativeReset_degreeRule Fmark φ hφ keep hkeep W
    sectionMap hSectionFilt c ν hF factors reset tests htests hσ1 H hH hchart hsmall hp
    C hp0 hC dictionary hslowMark hgrid hdensity hfloor hBweight hBobs hLip hweight hnorm hlip
    hweightCap hobsCap hlipCap hscoreInput hcostInput hdensityInput hbudgetLog0 hbudgetLog
    hcount hmassLog hmassInput hsection dw hdb hW hsurj hξ1 ℓ hpGeo hDGeo
    hpGeoInput hpGeoRec hcoveredRec hℓ pRight hpRight (hDOuter.mono D hpOuterRight)
    hmFull hmFullBound hRightBudget hOriginalLip hpositive hFGeo generators hspan
    hgeneratorCount hmarkedBasis hmarkHeight hgeneratorHeight htopKernel hOriginalNet
    (fun ij x hx i => ((hfull ij).1 x hx i).trans (Real.exp_le_exp.mpr (by
      simpa only [pow_one] using hPhysicalBudget.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)))))
    (fun ij => (hfull ij).2) outputCost lowerIH

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module Submodule NilpotentLieFiltration
open scoped TensorProduct

noncomputable def allocatedGeneratedRightDictionary
    {L : Type} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {degree d : ℕ} (D : RationalFilteredNilmanifold L degree d)
    (p : ℝ) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (q : ℕ) (hq : 0 < q) (hqp : (q : ℝ) ≤ Real.exp p) :
    D.NativeGridRightDictionary q
      (Real.exp ((p + allocatedRightDictionaryExponent degree) ^
        allocatedRightDictionaryExponent degree)) :=
  Classical.choice ((Classical.choose_spec (exists_native_grid_right_dictionary.{0} degree)).2
    D p hp hD q hq hqp)

noncomputable def allocatedGeneratedCoveredLowerDiagram
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d f nMarkedBasis : ℕ}
    (D : RationalFilteredNilmanifold L (s + 1) d)
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (k : ℕ)
    (c : Basis (Fin nMarkedBasis) ℚ M) (ν : Fin nMarkedBasis → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw
      W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    {pGeo : ℝ} (hpGeo : 1 ≤ pGeo) (hDGeo : D.GeometryComplexityLE pGeo)
    (hFGeo : Fmark.GeometryComplexityLE pGeo)
    {Generator : Type} [Fintype Generator]
    (generators : Generator → D.filtration.AssociatedGraded)
    (hspan : span ℚ (Set.range generators) = W.toSubmodule)
    (hgeneratorCount : (Fintype.card Generator : ℝ) ≤ pGeo)
    (hmarkedBasis : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ pGeo)
    (hmarkHeight : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ pGeo)
    (hgeneratorHeight : ∀ i j,
      rationalLogHeight ((D.filtration.associatedGradedBasis D.basis dw hdb).repr
        (generators i) j) ≤ pGeo)
    (htopKernel : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) →
      φ x = 0 → x = 0)
    (q : ℕ) (hq : 0 < q) (hqp : (q : ℝ) ≤ Real.exp pGeo) :
    AllocatedMarkedCoveredLowerDiagram D Fmark φ hφ W k q pGeo
      ((pGeo + allocatedCoveredLowerExponent s k) ^ allocatedCoveredLowerExponent s k) :=
  Classical.choice (by
    have hsourceBasis (i j : Fin d) : rationalLogHeight (D.basis.repr (D.basis i) j) ≤ pGeo := by
      rw [Basis.repr_self]
      simp only [Finsupp.single_apply]
      split_ifs <;> simpa [rationalLogHeight] using (zero_le_one.trans hpGeo)
    exact (Classical.choose_spec (exists_allocated_marked_covered_lower_diagram.{0, 0} s k)).2
      D Fmark D.basis dw hdb c ν hF φ hφ hsurj W generators hspan hW hpGeo hDGeo hFGeo
      hgeneratorCount hsourceBasis hmarkedBasis hmarkHeight hgeneratorHeight htopKernel q hq hqp)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M : Type} {nMarkedBasis : ℕ} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {e : ℕ} {pGeo : ℝ}
    (c : Basis (Fin nMarkedBasis) ℚ M)
    (ν : Fin nMarkedBasis → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    {slow : ℝ} {denominator : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily
      Fmark φ hφ P₀ keep hkeep W factors slow denominator)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hσ1 H hH hchart hsmall hp

set_option maxHeartbeats 950000 in
theorem conclusion_of_generatedFreezing_nativeReset_degreeRule
    {densityCost p massLog : ℝ}
    (a C : ℕ) (hp0 : 0 ≤ p) (hC : 2 ≤ C)
    (hDNative : D.GeometryComplexityLE p)
    (hRetainedCount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ p)
    (hMarkedDimension : (nMarkedBasis : ℝ) ≤ p)
    (hSectionMapHeight : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p)
    (hdenominatorPos : 0 < denominator)
    (hdenominatorBound : (denominator : ℝ) ≤ Real.exp p)
    (hSlowBound : slow ≤ Real.exp ((p + 2) ^ a))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart) ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left))
    (hgrid : Fmark.filtration.PolynomialRationalGrid c
      (fullTaggedVariableWeight (X := X) J) denominator factors.right)
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * (Real.exp ((p + RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a) ^ RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a)) * max 1 (Real.exp ((p + RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a) ^ RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a))) ≤ (A.sides i.val : ℝ))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ (p + C) ^ C) (hdensityInput : densityCost ≤ (p + C) ^ C)
    (hbudgetLog : ((p + RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a) ^ RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a) ≤ (p + C) ^ C)
    (hmassLog : massLog ≤ (p + C) ^ C) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (ℓ : ℝ≥0) (hpGeo : 1 ≤ pGeo)
    (hpGeoInput : p ≤ pGeo)
    (hpGeoRec : pGeo ≤ finiteFreezingRecursiveParameter C p)
    (hcoveredRec : ((pGeo + RationalFilteredNilmanifold.allocatedCoveredLowerExponent s 1) ^ RationalFilteredNilmanifold.allocatedCoveredLowerExponent s 1) ≤ finiteFreezingRecursiveParameter C p)
    (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hmarkedPhysicalLeft : ∀ x ∈ integerBox N, ∀ i,
      |(c.baseChange ℝ).repr
        (Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x) reset.leftMark).coord i| ≤ Real.exp (RationalFilteredNilmanifold.nativeMarkedFreezingPhysicalParameter p (RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a)))
    (hPhysicalBudget : (((RationalFilteredNilmanifold.nativeMarkedFreezingPhysicalParameter p (RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a)) + frozenMarkedPhysicalExponent (s + 1)) ^ frozenMarkedPhysicalExponent (s + 1)) ≤ pGeo)
    (hRightBudget : ((((RationalFilteredNilmanifold.nativeMarkedFreezingPhysicalParameter p (RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a)) + frozenMarkedPhysicalExponent (s + 1)) ^ frozenMarkedPhysicalExponent (s + 1)) + RationalFilteredNilmanifold.allocatedRightDictionaryExponent (s + 1)) ^
      RationalFilteredNilmanifold.allocatedRightDictionaryExponent (s + 1) ≤ pGeo)
    (hOriginalLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hFGeo : Fmark.GeometryComplexityLE pGeo)
    {Generator : Type} [Fintype Generator]
    (generators : Generator → D.filtration.AssociatedGraded)
    (hspan : span ℚ (Set.range generators) = W.toSubmodule)
    (hgeneratorCount : (Fintype.card Generator : ℝ) ≤ pGeo)
    (hmarkedBasis : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ pGeo)
    (hmarkHeight : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ pGeo)
    (hgeneratorHeight : ∀ i j,
      rationalLogHeight ((D.filtration.associatedGradedBasis D.basis dw hdb).repr (generators i) j) ≤ pGeo)
    (htopKernel : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0)
    (hOriginalNet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pGeo + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      (finiteFreezingRecursiveParameter C p) outputCost) :
    Nonempty (P₀.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  classical
  let Cfree := RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a
  let budgetLog := (p + Cfree) ^ Cfree
  let pOuter := RationalFilteredNilmanifold.nativeMarkedFreezingPhysicalParameter p Cfree
  have hOuter := RationalFilteredNilmanifold.nativeMarkedFreezingPhysicalParameter_bounds hp0 Cfree
  have hpOuter : 0 ≤ pOuter := hp0.trans hOuter.1
  have hpC : p ≤ (p + C) ^ C := by
    have htwoC : (2 : ℝ) ≤ C := by exact_mod_cast hC
    exact (le_power_budget hp0 (by omega : 1 ≤ C)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) C)
  obtain ⟨data⟩ := D.exists_nativeMarkedFreezingPhysicalData
    (X := X → ℤ) Fmark.filtration c φ hφ
    (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) denominator
    (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow p
    a dw hdb ν hF hsurj (fun _ => by norm_num) hp0 hDNative hRetainedCount
    (by simpa only [Fintype.card_fin] using hMarkedDimension) hSectionMapHeight
    hdenominatorPos hdenominatorBound (fun i => by exact_mod_cast A.sides_pos i.val) hSlowBound
  have hcap (x : X → ℤ) (y : D.Space) : ‖observable x y‖ ≤ 1 := by
    simpa only [positiveClip_eq_self _ (hpositive x y)] using
      norm_positiveClip_le_one (observable x y)
  let tests : (X → ℤ) → D.Niltest
      (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1) :=
    fun x => D.externalNetNiltest (observable x) ℓ (hcap x) (hOriginalLip x) 1
  have hbracket : ∀ i j z, RationalHeightLE (lieStructureConstants D.basis i j z) ⌈Real.exp p⌉₊ :=
    fun i j z => rationalHeightLE_ceil_exp (hDNative.2.2.1 i j z)
  have hHbr : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp pOuter :=
    (ceil_exp_le_exp_add_one hp0).trans (Real.exp_le_exp.mpr hOuter.2.2.2)
  exact P₀.conclusion_of_generatedPhysical_nativeReset_degreeRule Fmark φ hφ keep hkeep W
    data.sectionMap data.section_filtered c ν hF factors reset
    tests (fun _ => rfl) hσ1 H hH hchart hsmall hp C hp0 hC
    data.dictionary hslowMark hgrid hdensity hfloor
    (Real.exp_nonneg p) (by norm_num : (0 : ℝ) ≤ 1) (NNReal.coe_nonneg ℓ)
    hweight (fun _ => le_rfl) (fun _ => le_rfl)
    le_rfl (Real.one_le_exp_iff.mpr hp0) hℓ hscoreInput
    hcostInput hdensityInput (pow_nonneg (by positivity) Cfree) hbudgetLog
    (hRetainedCount.trans hpC) hmassLog hmassInput
    data.section_rightInverse dw hdb hW hsurj hξ1 ℓ hpGeo (hDNative.mono D hpGeoInput)
    hpGeoInput hpGeoRec hcoveredRec (hℓ.trans (Real.exp_le_exp.mpr hpGeoInput))
    ⌈Real.exp p⌉₊ (rationalKernelHeight (Fintype.card (Fin nMarkedBasis)) ⌈Real.exp p⌉₊)
    pOuter hpOuter (hDNative.mono D hOuter.1) (hMarkedDimension.trans hOuter.1)
    hHbr data.section_height_bound hbracket data.section_height hdenominatorPos
    data.denominator_bound hOuter.2.1 hmarkedPhysicalLeft hPhysicalBudget hRightBudget
    hOriginalLip hpositive hFGeo generators hspan hgeneratorCount hmarkedBasis hmarkHeight
    hgeneratorHeight htopKernel hOriginalNet outputCost lowerIH

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedNestedDegreeInduction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

local instance degreeSourceProfileSiteNonempty : Nonempty A.Site := A.site_nonempty

structure FrontSourceProfile (degree : ℕ) (p : ℝ) (e : ℕ) where
  u : ℝ
  pModel : ℝ
  sliceBudget : ℝ
  testBudget : ℝ
  nativeBudget : ℝ
  projectionPrecision : ℝ
  marginalCap : ℝ
  narrow : ξ ≤ 1
  u_nonneg : 0 ≤ u
  model_nonneg : 0 ≤ pModel
  input_model : 2 * p + 3 ≤ pModel
  native_nonneg : 0 ≤ nativeBudget
  slice_nonneg : 0 ≤ sliceBudget
  test_nontrivial : 2 ≤ testBudget
  slice_log : sliceBudget * Fintype.card (LayerSamplerVariables G I n B) ≤ pModel
  marginal_one : 1 ≤ marginalCap
  marginal_bound : marginalCap ≤ Real.exp pModel
  projection_precision : u + 2 * pModel + max (max nativeBudget 3)
    (2 * u + 4 * pModel + 20) + 32 ≤ projectionPrecision
  detection : A.NativeDetection degree sliceBudget testBudget nativeBudget
    (Real.exp (-(2 * u + 4 * pModel + 8)))
  physical_excess :
    (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox narrow (fun x => (A.trimMargin_proper x).le)))
      marginalCap ≤ 6 * positiveProjectionAccuracy projectionPrecision
  input_slice : p ≤ sliceBudget
  projection_test :
    AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) ≤ testBudget
  markov_precision :
    AllocatedExternalCandidateProblem.positiveKernelMarkovPrecisionParameter (2 * p) e ≤ u

noncomputable abbrev degreeSourceCountConstants (r : ℕ) : ℕ :=
  fullChartStageCountConstant (r + 1) 254

structure InnerSourceProfile (degree : ℕ) where
  x : ℝ
  scheduleExponent : ℕ
  Cprimitive : ℕ
  Csource : ℕ
  gainLog : ℝ
  stageLog : ℝ
  sourceNative : ℕ → ℝ
  pTest : ℕ → ℝ
  detectionLoss : ℕ → ℝ
  rankThreshold : ℝ
  x_nonneg : 0 ≤ x
  gain_range : gainLog ∈ Set.Icc 0 x
  stage_range : stageLog ∈ Set.Icc 0 x
  primitive_pos : 1 ≤ Cprimitive
  base_exponent : allocatedCandidateStageBaseExponent degree m Cprimitive ≤ scheduleExponent
  slice_exponent : allocatedCandidateStageSliceExponent degree m Cprimitive + 1 ≤ scheduleExponent
  phase_exponent : ∀ r < degree,
    allocatedCandidateCompositePhaseConstant degree m 1
      (allocatedCandidatePromotedMajorConstant Csource) r ≤ scheduleExponent
  source_nonneg : ∀ r < degree, 0 ≤ sourceNative r
  source_bound : ∀ r < degree, sourceNative r ≤
    (preparedFiniteForwardSourcePrecision scheduleExponent degreeSourceCountConstants
        r x gainLog stageLog +
      preparedFiniteForwardWork scheduleExponent degreeSourceCountConstants r x + Csource) ^ Csource
  test_floor : ∀ r < degree, OrdinaryPolynomialPhase.budget r ≤ pTest r
  loss_nonneg : ∀ r < degree, 0 ≤ detectionLoss r
  loss_bound : ∀ r < degree, detectionLoss r ≤ Real.exp (-gainLog) / 2
  detection : ∀ r < degree, A.NativeDetection r
    (allocatedCandidateStageSlice degree m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent degreeSourceCountConstants r x))
    (pTest r) (sourceNative r) (detectionLoss r)
  tags_input : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x
  layers_input : (m : ℝ) ≤ x
  variables_input : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x
  size_floor : ∀ i, Real.exp
    (preparedFiniteForwardCumulative scheduleExponent degreeSourceCountConstants degree x) ≤ (N i : ℝ)
  rank_floor : Real.exp
    (preparedFiniteForwardCumulative scheduleExponent degreeSourceCountConstants degree x) ≤ rankThreshold
  sampling_rank : ∀ j, HasLayerSamplingRank (j.val + 1)
    (fun i => (N i : ℝ)) rankThreshold (U j) (poly j)

structure DegreeSourceProfile (degree : ℕ) (p : ℝ) (e : ℕ) where
  front : A.FrontSourceProfile degree p e
  inner : A.InnerSourceProfile degree
  input_inner : p ≤ inner.x
  trim_le_one : τ ≤ 1
  width_le_one : ∀ j, σ j ≤ 1
  polynomial_degree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)
  chartConstant : Fin m → ℝ
  chartConstant_nonneg : ∀ j, 0 ≤ chartConstant j
  chart_bound : ∀ j v,
    ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ chartConstant j * ‖v‖
  chart_small : ∀ j, chartConstant j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

namespace AllocatedExternalCandidateProblem

theorem positiveKernelPreparationBinLog_mono_netExponent {p : ℝ}
    (hp : 0 ≤ p) {e f : ℕ} (hef : e ≤ f) :
    positiveKernelPreparationBinLog p e ≤ positiveKernelPreparationBinLog p f := by
  have hq := positiveKernelPreparationParameter_nonneg hp
  have hef' : (e : ℝ) ≤ f := Nat.cast_le.mpr hef
  have hf : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  unfold positiveKernelPreparationBinLog
  calc
    _ ≤ (2 * p + positiveKernelPreparationParameter p + 5 + f) ^ e :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hef']) e
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [hp, hq, hf]) hef

theorem positiveKernelMarkovPrecisionParameter_mono_netExponent {p : ℝ}
    (hp : 0 ≤ p) {e f : ℕ} (hef : e ≤ f) :
    positiveKernelMarkovPrecisionParameter p e ≤ positiveKernelMarkovPrecisionParameter p f := by
  have hbin := positiveKernelPreparationBinLog_mono_netExponent hp hef
  unfold positiveKernelMarkovPrecisionParameter
  linarith only [hbin]

end AllocatedExternalCandidateProblem

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSampler

def FrontSourceProfile.mono_netExponent {degree e f : ℕ} {p : ℝ}
    (source : A.FrontSourceProfile degree p f) (hp : 0 ≤ p) (hef : e ≤ f) :
    A.FrontSourceProfile degree p e :=
  { source with
    markov_precision :=
      (AllocatedExternalCandidateProblem.positiveKernelMarkovPrecisionParameter_mono_netExponent
        (by positivity : 0 ≤ 2 * p) hef).trans source.markov_precision }

def DegreeSourceProfile.mono_netExponent {degree e f : ℕ} {p : ℝ}
    (source : A.DegreeSourceProfile degree p f) (hp : 0 ≤ p) (hef : e ≤ f) :
    A.DegreeSourceProfile degree p e :=
  { source with front := source.front.mono_netExponent hp hef }

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

namespace AllocatedExternalCandidateProblem

theorem positiveKernelPreparationBinLog_mono_netExponent_calc {p : ℝ}
    (hp : 0 ≤ p) {e f : ℕ} (hef : e ≤ f) :
    positiveKernelPreparationBinLog p e ≤ positiveKernelPreparationBinLog p f := by
  have hq := positiveKernelPreparationParameter_nonneg hp
  have hef' : (e : ℝ) ≤ f := Nat.cast_le.mpr hef
  have hf : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  unfold positiveKernelPreparationBinLog
  calc
    _ ≤ (2 * p + positiveKernelPreparationParameter p + 5 + f) ^ e :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hef']) e
    _ ≤ _ := pow_le_pow_right₀ (by linarith only [hp, hq, hf]) hef

theorem positiveKernelMarkovPrecisionParameter_mono_netExponent_calc {p : ℝ}
    (hp : 0 ≤ p) {e f : ℕ} (hef : e ≤ f) :
    positiveKernelMarkovPrecisionParameter p e ≤ positiveKernelMarkovPrecisionParameter p f := by
  have hbin := positiveKernelPreparationBinLog_mono_netExponent_calc hp hef
  unfold positiveKernelMarkovPrecisionParameter
  linarith only [hbin]

end AllocatedExternalCandidateProblem

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSampler

def FrontSourceProfile.mono_netExponent_calc {degree e f : ℕ} {p : ℝ}
    (source : A.FrontSourceProfile degree p f) (hp : 0 ≤ p) (hef : e ≤ f) :
    A.FrontSourceProfile degree p e :=
  { source with
    markov_precision :=
      (AllocatedExternalCandidateProblem.positiveKernelMarkovPrecisionParameter_mono_netExponent_calc
        (by positivity : 0 ≤ 2 * p) hef).trans source.markov_precision }

def DegreeSourceProfile.mono_netExponent_calc {degree e f : ℕ} {p : ℝ}
    (source : A.DegreeSourceProfile degree p f) (hp : 0 ≤ p) (hef : e ≤ f) :
    A.DegreeSourceProfile degree p e :=
  { source with front := source.front.mono_netExponent_calc hp hef }

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

noncomputable def preparedCommonRadiusDegreeSourceProfile
    {degree e : ℕ} {p Bstruct Pchart : ℝ}
    (front : sampler.FrontSourceProfile degree p e)
    (inner : sampler.InnerSourceProfile degree) (hInput : p ≤ inner.x)
    (hτ : τ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (hallow : Pchart + 1 ≤ Bstruct) (hB : 0 ≤ Bstruct)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Bstruct)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ Bstruct)
    (hn : ∀ j, (n j : ℝ) ≤ Bstruct)
    (hRadius : ∀ j, R j = allocatedCommonProductRadius m Bstruct Bstruct) :
    sampler.DegreeSourceProfile degree p e := by
  let rows : Fin m → Finset (Finset (Fin 0)) := fun _ => {∅}
  letI : ∀ j, Nonempty (rows j) := fun _ => ⟨⟨∅, by simp [rows]⟩⟩
  have hsmall := (preparedUniformEarlyRadius_eighth (G := G) B rows hB hB
    (by simp) hvars hI hn C hC hCbound hallow).1
  refine {
    front := front
    inner := inner
    input_inner := hInput
    trim_le_one := hτ
    width_le_one := hσone
    polynomial_degree := hdegree
    chartConstant := C
    chartConstant_nonneg := hC
    chart_bound := hchart
    chart_small := ?_
  }
  intro j
  simpa only [hRadius j, mul_assoc] using hsmall j

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal
attribute [local irreducible] AllocatedExternalCandidateSampler.DegreeGlobalizationAt

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

theorem degreeGlobalizationAt_nested_suffix
    (weight : (X → ℤ) → ℂ) (total initial exponent innerDepth : ℕ)
    (constants : ℕ → ℕ) {x : ℝ} (hexponent : 2 ≤ exponent) (hx : 0 ≤ x)
    (step : ∀ j < total, ∀ q : ℝ,
      candidateNestedForwardSeed exponent constants innerDepth (2 * (j + 1)) x ≤ q →
      A.DegreeGlobalizationAt (E := E) weight (total - (j + 1))
        (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0}
          (total - (j + 1)) 1 (candidateNestedDegreeNetExponent total initial j) + 2)
        (candidateNestedForwardSeed exponent constants innerDepth (2 * (j + 1)) x) q →
      A.DegreeGlobalizationAt (E := E) weight (total - j)
        (candidateNestedDegreeNetExponent total initial j)
        (candidateNestedForwardSeed exponent constants innerDepth (2 * j) x) (3 * q + 2)) :
    ∀ j ≤ total,
      A.DegreeGlobalizationAt (E := E) weight (total - j)
        (candidateNestedDegreeNetExponent total initial j)
        (candidateNestedForwardSeed exponent constants innerDepth (2 * j) x)
        (candidateDegreeReturnBudget (total - j)
          (candidateNestedForwardSeed exponent constants innerDepth (2 * total) x)) := by
  let terminal := candidateNestedForwardSeed exponent constants innerDepth (2 * total) x
  have hterminal : 0 ≤ terminal :=
    candidateNestedForwardSeed_nonneg exponent constants innerDepth (2 * total) hx
  have all : ∀ d j, d + j = total →
      A.DegreeGlobalizationAt (E := E) weight d
        (candidateNestedDegreeNetExponent total initial j)
        (candidateNestedForwardSeed exponent constants innerDepth (2 * j) x)
        (candidateDegreeReturnBudget d terminal) := by
    intro d
    induction d with
    | zero =>
        intro j hj
        have hjeq : j = total := by omega
        subst j
        simpa only [candidateDegreeReturnBudget_zero] using
          A.degreeGlobalizationAt_zero (E := E) weight
            (candidateNestedDegreeNetExponent total initial total) terminal
    | succ d ih =>
        intro j hj
        have hjlt : j < total := by omega
        have hd : total - (j + 1) = d := by omega
        have hd' : total - j = d + 1 := by omega
        have lower := ih (j + 1) (by omega)
        have hnext : candidateNestedForwardSeed exponent constants innerDepth (2 * (j + 1)) x ≤
            candidateDegreeReturnBudget d terminal := by
          apply le_trans
            (candidateNestedForwardSeed_monotone exponent constants innerDepth hexponent hx
              (by omega : 2 * (j + 1) ≤ 2 * total))
          exact le_candidateDegreeReturnBudget d hterminal
        have current := step j hjlt (candidateDegreeReturnBudget d terminal) hnext
          (by simpa only [candidateNestedDegreeNetExponent_succ, hd] using lower)
        simpa only [hd', candidateDegreeReturnBudget_succ] using current
  intro j hj
  exact all (total - j) j (by omega)

theorem degreeGlobalizationAt_nested
    (weight : (X → ℤ) → ℂ) (total initial exponent innerDepth : ℕ)
    (constants : ℕ → ℕ) {x : ℝ} (hexponent : 2 ≤ exponent) (hx : 0 ≤ x)
    (step : ∀ j < total, ∀ q : ℝ,
      candidateNestedForwardSeed exponent constants innerDepth (2 * (j + 1)) x ≤ q →
      A.DegreeGlobalizationAt (E := E) weight (total - (j + 1))
        (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0}
          (total - (j + 1)) 1 (candidateNestedDegreeNetExponent total initial j) + 2)
        (candidateNestedForwardSeed exponent constants innerDepth (2 * (j + 1)) x) q →
      A.DegreeGlobalizationAt (E := E) weight (total - j)
        (candidateNestedDegreeNetExponent total initial j)
        (candidateNestedForwardSeed exponent constants innerDepth (2 * j) x) (3 * q + 2)) :
    A.DegreeGlobalizationAt (E := E) weight total initial x
      (candidateDegreeReturnBudget total
        (candidateNestedForwardSeed exponent constants innerDepth (2 * total) x)) := by
  simpa only [Nat.sub_zero, Nat.mul_zero, candidateNestedDegreeNetExponent_zero,
    candidateNestedForwardSeed_zero] using
    A.degreeGlobalizationAt_nested_suffix (E := E) weight total initial exponent innerDepth
      constants hexponent hx step 0 (Nat.zero_le total)

theorem degreeGlobalizationAt_nested_of_recursive_inputs
    (weight : (X → ℤ) → ℂ) (total initial exponent innerDepth : ℕ)
    (constants : ℕ → ℕ) {x : ℝ} (hexponent : 2 ≤ exponent) (hx : 0 ≤ x)
    (recursiveInput : ℕ → ℝ)
    (hrecursive : ∀ j < total, recursiveInput j ∈ Set.Icc 0
      (candidateNestedForwardSeed exponent constants innerDepth (2 * (j + 1)) x))
    (step : ∀ j < total, ∀ q : ℝ, recursiveInput j ≤ q →
      A.DegreeGlobalizationAt (E := E) weight (total - (j + 1))
        (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0}
          (total - (j + 1)) 1 (candidateNestedDegreeNetExponent total initial j) + 2)
        (recursiveInput j) q →
      A.DegreeGlobalizationAt (E := E) weight (total - j)
        (candidateNestedDegreeNetExponent total initial j)
        (candidateNestedForwardSeed exponent constants innerDepth (2 * j) x) (3 * q + 2)) :
    A.DegreeGlobalizationAt (E := E) weight total initial x
      (candidateDegreeReturnBudget total
        (candidateNestedForwardSeed exponent constants innerDepth (2 * total) x)) := by
  apply A.degreeGlobalizationAt_nested (E := E) weight total initial exponent innerDepth
    constants hexponent hx
  intro j hj q hq lower
  have hr := hrecursive j hj
  exact step j hj q (hr.2.trans hq) (DegreeGlobalizationAt.mono_input A lower hr.1 hr.2)

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedExternalCandidatePrimitivePhysicalBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open NilpotentLieFiltration RationalFilteredNilmanifold

noncomputable def candidateGeneratedPhysicalGeometryParameter (s A : ℕ) (p : ℝ) : ℝ :=
  candidateCoveredGeometryParameter A (frozenMarkedPhysicalExponent (s + 1))
    (allocatedRightDictionaryExponent (s + 1)) p

structure GeneratedPhysicalSuccessorScalarBounds (s A C : ℕ) (p pOuter : ℝ) : Prop where
  input_budget : (p + A) ^ A ≤ (p + C) ^ C
  geometry_one : 1 ≤ candidateGeneratedPhysicalGeometryParameter s A p
  input_geometry : p ≤ candidateGeneratedPhysicalGeometryParameter s A p
  outer_geometry : pOuter ≤ candidateGeneratedPhysicalGeometryParameter s A p
  outer_budget : pOuter ≤ (p + C) ^ C
  physical_geometry :
    (pOuter + frozenMarkedPhysicalExponent (s + 1)) ^ frozenMarkedPhysicalExponent (s + 1) ≤
      candidateGeneratedPhysicalGeometryParameter s A p
  right_geometry :
    ((pOuter + frozenMarkedPhysicalExponent (s + 1)) ^ frozenMarkedPhysicalExponent (s + 1) +
      allocatedRightDictionaryExponent (s + 1)) ^ allocatedRightDictionaryExponent (s + 1) ≤
      candidateGeneratedPhysicalGeometryParameter s A p
  geometry_budget : candidateGeneratedPhysicalGeometryParameter s A p ≤ (p + C) ^ C
  covered_budget :
    (candidateGeneratedPhysicalGeometryParameter s A p + allocatedCoveredLowerExponent s 1) ^
      allocatedCoveredLowerExponent s 1 ≤ (p + C) ^ C
  geometry_recursive :
    candidateGeneratedPhysicalGeometryParameter s A p ≤ finiteFreezingRecursiveParameter C p
  covered_recursive :
    (candidateGeneratedPhysicalGeometryParameter s A p + allocatedCoveredLowerExponent s 1) ^
      allocatedCoveredLowerExponent s 1 ≤ finiteFreezingRecursiveParameter C p

theorem exists_generatedPhysicalSuccessorScalarBounds (s A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∀ pOuter : ℝ,
      0 ≤ pOuter → pOuter ≤ (p + A) ^ A →
      GeneratedPhysicalSuccessorScalarBounds s A C p pOuter := by
  obtain ⟨C, hC, hbound⟩ := exists_candidateCoveredParameters_bound A
    (frozenMarkedPhysicalExponent (s + 1)) (allocatedRightDictionaryExponent (s + 1))
    (allocatedCoveredLowerExponent s 1)
  refine ⟨C, hC, ?_⟩
  intro p hp pOuter hpOuter hpOuterBound
  obtain ⟨houterBudget, hgeoBudget, hcoverBudget, hpGeo, hRightGeo, hDictGeo,
    hGeoRec, hCoverRec⟩ := hbound p hp
  have hgeometry := candidateCoveredGeometryParameter_bounds A
    (frozenMarkedPhysicalExponent (s + 1)) (allocatedRightDictionaryExponent (s + 1)) hp
  have hphysical :
      (pOuter + frozenMarkedPhysicalExponent (s + 1)) ^ frozenMarkedPhysicalExponent (s + 1) ≤
        candidateCoveredRightParameter A (frozenMarkedPhysicalExponent (s + 1)) p := by
    unfold candidateCoveredRightParameter candidateCoveredOuterParameter
    exact pow_le_pow_left₀
      (by positivity : 0 ≤ pOuter + (frozenMarkedPhysicalExponent (s + 1) : ℝ))
      (by linarith)
      (frozenMarkedPhysicalExponent (s + 1))
  have hright :
      ((pOuter + frozenMarkedPhysicalExponent (s + 1)) ^ frozenMarkedPhysicalExponent (s + 1) +
        allocatedRightDictionaryExponent (s + 1)) ^ allocatedRightDictionaryExponent (s + 1) ≤
        candidateCoveredDictionaryParameter A (frozenMarkedPhysicalExponent (s + 1))
          (allocatedRightDictionaryExponent (s + 1)) p := by
    unfold candidateCoveredDictionaryParameter
    exact pow_le_pow_left₀
      (by positivity : 0 ≤
        (pOuter + frozenMarkedPhysicalExponent (s + 1)) ^ frozenMarkedPhysicalExponent (s + 1) +
          (allocatedRightDictionaryExponent (s + 1) : ℝ))
      (by linarith)
      (allocatedRightDictionaryExponent (s + 1))
  exact {
    input_budget := houterBudget
    geometry_one := hgeometry.1
    input_geometry := hpGeo
    outer_geometry := hpOuterBound.trans hgeometry.2.2.1
    outer_budget := hpOuterBound.trans houterBudget
    physical_geometry := hphysical.trans hRightGeo
    right_geometry := hright.trans hDictGeo
    geometry_budget := hgeoBudget
    covered_budget := hcoverBudget
    geometry_recursive := hGeoRec
    covered_recursive := hCoverRec }

noncomputable def candidateGeneratedPhysicalBudgetExponent (s A : ℕ) : ℕ :=
  Classical.choose (exists_generatedPhysicalSuccessorScalarBounds s A)

theorem candidateGeneratedPhysicalBudgetExponent_ge_two (s A : ℕ) :
    2 ≤ candidateGeneratedPhysicalBudgetExponent s A :=
  (Classical.choose_spec (exists_generatedPhysicalSuccessorScalarBounds s A)).1

theorem candidateGeneratedPhysicalScalarBounds (s A : ℕ) {p pOuter : ℝ}
    (hp : 0 ≤ p) (hpOuter : 0 ≤ pOuter) (hpOuterBound : pOuter ≤ (p + A) ^ A) :
    GeneratedPhysicalSuccessorScalarBounds s A
      (candidateGeneratedPhysicalBudgetExponent s A) p pOuter :=
  (Classical.choose_spec (exists_generatedPhysicalSuccessorScalarBounds s A)).2
    p hp pOuter hpOuter hpOuterBound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.RationalFilteredNilmanifold

theorem exists_nativeMarkedFreezingPhysicalParameter_bound (Cfree : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p →
      nativeMarkedFreezingPhysicalParameter p Cfree ≤ (p + A) ^ A := by
  let poly : Polynomial ℕ :=
    (Polynomial.X + 3) ^ 36 + (Polynomial.X + Polynomial.C Cfree) ^ Cfree
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨A, hA, ?_⟩
  intro p hp
  simpa [poly, nativeMarkedFreezingPhysicalParameter, Polynomial.eval₂_pow] using hbound p hp

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.VectorPolynomial

open RationalFilteredNilmanifold

noncomputable def candidateFreezingOuterExponent (s a : ℕ) : ℕ :=
  Classical.choose (exists_nativeMarkedFreezingPhysicalParameter_bound
    (nativeMarkedFreezingExponent (s + 1) a))

theorem candidateFreezingOuterExponent_ge_two (s a : ℕ) :
    2 ≤ candidateFreezingOuterExponent s a :=
  (Classical.choose_spec (exists_nativeMarkedFreezingPhysicalParameter_bound
    (nativeMarkedFreezingExponent (s + 1) a))).1

noncomputable def candidatePrimitivePhysicalOuterParameter (s a : ℕ) (p : ℝ) : ℝ :=
  nativeMarkedFreezingPhysicalParameter p (nativeMarkedFreezingExponent (s + 1) a)

theorem candidatePrimitivePhysicalOuterParameter_bound (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    candidatePrimitivePhysicalOuterParameter s a p ≤
      (p + candidateFreezingOuterExponent s a) ^ candidateFreezingOuterExponent s a :=
  (Classical.choose_spec (exists_nativeMarkedFreezingPhysicalParameter_bound
    (nativeMarkedFreezingExponent (s + 1) a))).2 p hp

theorem candidatePrimitivePhysicalOuterParameter_nonneg (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ candidatePrimitivePhysicalOuterParameter s a p :=
  hp.trans (nativeMarkedFreezingPhysicalParameter_bounds hp
    (nativeMarkedFreezingExponent (s + 1) a)).1

noncomputable def candidatePrimitivePhysicalBudgetExponent (s a : ℕ) : ℕ :=
  candidateGeneratedPhysicalBudgetExponent s (candidateFreezingOuterExponent s a)

theorem candidatePrimitivePhysicalBudgetExponent_ge_two (s a : ℕ) :
    2 ≤ candidatePrimitivePhysicalBudgetExponent s a :=
  candidateGeneratedPhysicalBudgetExponent_ge_two s (candidateFreezingOuterExponent s a)

noncomputable def candidatePrimitivePhysicalGeometryParameter (s a : ℕ) (p : ℝ) : ℝ :=
  candidateGeneratedPhysicalGeometryParameter s (candidateFreezingOuterExponent s a) p

theorem candidatePrimitivePhysicalScalarBounds (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    GeneratedPhysicalSuccessorScalarBounds s (candidateFreezingOuterExponent s a)
      (candidatePrimitivePhysicalBudgetExponent s a) p
      (candidatePrimitivePhysicalOuterParameter s a p) :=
  candidateGeneratedPhysicalScalarBounds s (candidateFreezingOuterExponent s a) hp
    (candidatePrimitivePhysicalOuterParameter_nonneg s a hp)
    (candidatePrimitivePhysicalOuterParameter_bound s a hp)

theorem candidatePrimitivePhysical_freezing_budget (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (p + nativeMarkedFreezingExponent (s + 1) a) ^ nativeMarkedFreezingExponent (s + 1) a ≤
      (p + candidatePrimitivePhysicalBudgetExponent s a) ^
        candidatePrimitivePhysicalBudgetExponent s a :=
  (nativeMarkedFreezingPhysicalParameter_bounds hp
    (nativeMarkedFreezingExponent (s + 1) a)).2.1.trans
      (candidatePrimitivePhysicalScalarBounds s a hp).outer_budget

theorem candidatePrimitivePhysical_input_budget (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ (p + candidatePrimitivePhysicalBudgetExponent s a) ^
      candidatePrimitivePhysicalBudgetExponent s a :=
  (nativeMarkedFreezingPhysicalParameter_bounds hp
    (nativeMarkedFreezingExponent (s + 1) a)).1.trans
      (candidatePrimitivePhysicalScalarBounds s a hp).outer_budget

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedZeroLayerForwardFrontSourceProfile
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler

local instance preparedFrontSourceProfileSiteNonempty : Nonempty A.Site := A.site_nonempty

noncomputable def preparedFixedCenterFrontSourceProfile
    {degree e : ℕ} {p u pModel sliceBudget testBudget nativeBudget projectionPrecision
      E rawCap α : ℝ}
    (hξone : ξ ≤ 1)
    (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    (hu : 0 ≤ u) (hpModel : 0 ≤ pModel) (hInputModel : 2 * p + 3 ≤ pModel)
    (hNative : 0 ≤ nativeBudget)
    (hSliceNonneg : 0 ≤ sliceBudget) (hTestNontrivial : 2 ≤ testBudget)
    (hSliceLog : sliceBudget * Fintype.card (LayerSamplerVariables G I n B) ≤ pModel)
    (hRawCap : rawCap ≤ Real.exp pModel)
    (hPrecision : u + 2 * pModel + max (max nativeBudget 3)
      (2 * u + 4 * pModel + 20) + 32 ≤ projectionPrecision)
    (hProjection : projectionPrecision ≤ E)
    (hdirect : A.NativeDetection degree sliceBudget testBudget nativeBudget α)
    (hThreshold : α ≤ Real.exp (-(2 * u + 4 * pModel + 8)))
    (hexcess :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
        (A.law.siteLaw (A.physicalBox hξone hmargin)) rawCap ≤
          6 * positiveProjectionAccuracy E)
    (hInputSlice : p ≤ sliceBudget)
    (hProjectionTest :
      AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) ≤ testBudget)
    (hMarkovPrecision :
      AllocatedExternalCandidateProblem.positiveKernelMarkovPrecisionParameter (2 * p) e ≤ u) :
    A.FrontSourceProfile degree p e := by
  have hcap := marginalCap_max_one_exp_bound hpModel hRawCap
  have haccuracy : positiveProjectionAccuracy E ≤ positiveProjectionAccuracy projectionPrecision := by
    unfold positiveProjectionAccuracy
    apply Real.exp_le_exp.mpr
    linarith only [hProjection]
  have hexcess' :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
        (A.law.siteLaw (A.physicalBox hξone (fun x => (A.trimMargin_proper x).le)))
        (max 1 rawCap) ≤ 6 * positiveProjectionAccuracy projectionPrecision :=
    ((FiniteProbabilityWeights.excessMass_max_one_le
      (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty)
      (A.law.siteLaw (A.physicalBox hξone hmargin)) rawCap).trans hexcess).trans
      (mul_le_mul_of_nonneg_left haccuracy (by norm_num))
  exact {
    u := u
    pModel := pModel
    sliceBudget := sliceBudget
    testBudget := testBudget
    nativeBudget := nativeBudget
    projectionPrecision := projectionPrecision
    marginalCap := max 1 rawCap
    narrow := hξone
    u_nonneg := hu
    model_nonneg := hpModel
    input_model := hInputModel
    native_nonneg := hNative
    slice_nonneg := hSliceNonneg
    test_nontrivial := hTestNontrivial
    slice_log := hSliceLog
    marginal_one := hcap.1
    marginal_bound := hcap.2
    projection_precision := hPrecision
    detection := hdirect.mono_tests A le_rfl le_rfl hThreshold
    physical_excess := hexcess'
    input_slice := hInputSlice
    projection_test := hProjectionTest
    markov_precision := hMarkovPrecision }

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler
local instance forwardFrontSourceSiteNonempty : Nonempty sampler.Site := sampler.site_nonempty

variable (cutoff A Cslice : ℕ) (constants : ℕ → ℕ)
    {x p gainLog stageLog native E rawCap : ℝ} {degree e : ℕ}

local notation "work" => preparedFiniteForwardWork A constants 0 x
local notation "modelPrecision" => preparedFiniteForwardModelPrecision A constants 0 x gainLog stageLog
local notation "sourcePrecision" => preparedFiniteForwardSourcePrecision A constants 0 x gainLog stageLog
local notation "slice" => (x + Cslice) ^ Cslice
local notation "test" => Polynomial.eval₂ (Nat.castRingHom ℝ)
    (allocatedModelTestLog sourcePrecision work) (preparedFiniteForwardDetectorPolynomial cutoff)

noncomputable def preparedFiniteForwardFrontSourceProfile
    (hA : preparedFiniteForwardFrontProfileExponent e ≤ A)
    (hCslice : 1 ≤ Cslice) (hSliceExponent : Cslice + 1 ≤ A)
    (hx : 0 ≤ x) (hp : p ∈ Set.Icc 0 x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hξ : ξ ≤ 1) (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (hnative : 0 ≤ native) (hcap : rawCap ≤ Real.exp work)
    (hprojection : modelPrecision + 2 * work + max (max native 3)
      (2 * modelPrecision + 4 * work + 20) + 32 ≤ E)
    (hdetection : sampler.NativeDetection degree slice test native
      (Real.exp (-(2 * modelPrecision + 4 * work + 8))))
    (hexcess :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) sampler.integerBox_nonempty).excessMass
        (sampler.law.siteLaw (sampler.physicalBox hξ hmargin)) rawCap ≤
          6 * positiveProjectionAccuracy E) : sampler.FrontSourceProfile degree p e := by
  have hAtwo : 2 ≤ A := (preparedFiniteForwardFrontProfileExponent_two_le e).trans hA
  have hw : 0 ≤ work := preparedFiniteForwardWork_nonneg A constants 0 hx
  have hprecision := preparedFiniteForward_model_precision_bounds A constants 0 hx hg hs
  have hfront := preparedFiniteForwardFrontProfile_bounds e A constants hA hx hp hg hs
  have hslice := preparedFiniteForward_controlled_slice_bounds A Cslice constants 0
    (Fintype.card (LayerSamplerVariables G I n B)) hAtwo hSliceExponent hx hvariables
  have htest := (preparedFiniteForwardDetectorPolynomial_bounds cutoff hprecision.2.1 hw).1
  have hslice0 : 0 ≤ slice := by
    simpa only [preparedFiniteForwardParameter_zero] using hslice.1
  have hsliceLoss : slice * Fintype.card (LayerSamplerVariables G I n B) ≤ work := by
    simpa only [preparedFiniteForwardParameter_zero] using hslice.2.2
  have htwo : 2 ≤ test := by linarith only [hp.1, hfront.1, htest]
  exact sampler.preparedFixedCenterFrontSourceProfile
    hξ hmargin hprecision.1 hw hfront.1 hnative hslice0 htwo hsliceLoss
    hcap hprojection le_rfl hdetection le_rfl hexcess
    (preparedFiniteForwardFrontProfile_slice_bound Cslice hCslice hx hp.2)
    (hfront.2.1.trans htest) hfront.2.2

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

noncomputable def preparedFiniteForwardActualFrontLocalMaster
    (m : ℕ) (G : Type) [Fintype G] (count nX : ℕ) (Pdetect : Polynomial ℕ)
    (exponent Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (degree : ℕ)
    (x gainLog stageLog Bstruct pnum Pchart Qstride : ℝ) : ℝ :=
  let u := preparedFiniteForwardPairedSourcePrecision exponent Cdirect stageCountConstant 0
    false x gainLog stageLog
  let pModel := preparedFiniteForwardWork exponent stageCountConstant 0 x
  let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
  let D := allocatedComparisonDimension m pnum
  let pDetect := allocatedModelTestLog u pModel
  let gain := slicedDetectionGainLog degree (sampledSupportedSlicedDetectionConstant degree Pdetect) count
    pDetect pDetect (2 * u + 4 * pModel + 7)
  let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G (gain + pDetect + 4)
  let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
  let target := gain + 40 + coefficientErrorSpatialLog Pphysical
  let Eprofile := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
  let Prho := 2 * affineProfileInputEnvelope D
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ)
    Eprofile (pDetect + 2) + 2
  preparedFiniteScheduleLocalMaster Pchart D pRadius Qstride Pphysical u pModel Prho target gain

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateSampler
local instance actualForwardFrontSourceSiteNonempty : Nonempty sampler.Site := sampler.site_nonempty

variable (cutoff exponent Cslice Cdirect : ℕ) (constants : ℕ → ℕ)
    {x p gainLog stageLog Bstruct pnum Pchart Qstride Plate E rawCap : ℝ} {degree e : ℕ}

local notation "work" => preparedFiniteForwardWork exponent constants 0 x
local notation "modelPrecision" => preparedFiniteForwardModelPrecision exponent constants 0 x gainLog stageLog
local notation "sourcePrecision" => preparedFiniteForwardSourcePrecision exponent constants 0 x gainLog stageLog
local notation "slice" => (x + Cslice) ^ Cslice
local notation "test" => Polynomial.eval₂ (Nat.castRingHom ℝ)
    (allocatedModelTestLog sourcePrecision work) (preparedFiniteForwardDetectorPolynomial cutoff)
local notation "master" => preparedFiniteForwardActualFrontLocalMaster m G
    (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X)
    (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect constants degree
    x gainLog stageLog Bstruct pnum Pchart Qstride
local notation "native" => PreparedModularCanonicalDetectorResources.nativeBudget
    (preparedModularGeneralDetectorResources
      (preparedModularGeneralDetectorConstants m degree) (degree + 1) master Plate)
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

noncomputable def preparedFiniteForwardActualFrontSourceProfile
    (hExponent : preparedFiniteForwardFrontProfileExponent e ≤ exponent)
    (hCslice : 1 ≤ Cslice) (hSliceExponent : Cslice + 1 ≤ exponent)
    (hdegree : degree ≤ m)
    (hx : 0 ≤ x) (hp : p ∈ Set.Icc 0 x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hBstruct : Bstruct ∈ Set.Icc 0 x) (hpnum : pnum ∈ Set.Icc 0 x)
    (hPchart : Pchart ∈ Set.Icc 0 x) (hQstride : Qstride ∈ Set.Icc 0 x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hX : (Fintype.card X : ℝ) ≤ x) (hG : (Fintype.card G : ℝ) ≤ x)
    (hξ : ξ ≤ 1) (hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i)
    (hcap : rawCap ≤ Real.exp work)
    (hprojection : modelPrecision + 2 * work + max (max native 3)
      (2 * modelPrecision + 4 * work + 20) + 32 ≤ E)
    (hdetection : sampler.NativeDetection degree slice test native
      (Real.exp (-(2 * modelPrecision + 4 * work + 8))))
    (hexcess :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) sampler.integerBox_nonempty).excessMass
        (sampler.law.siteLaw (sampler.physicalBox hξ hmargin)) rawCap ≤
          6 * positiveProjectionAccuracy E) : sampler.FrontSourceProfile degree p e := by
  have hExponentTwo : 2 ≤ exponent :=
    (preparedFiniteForwardFrontProfileExponent_two_le e).trans hExponent
  have hresource := (Classical.choose_spec
      (exists_preparedFiniteForwardActualNativeBudget m (preparedFiniteForwardDetectorPolynomial cutoff))).2
    ⟨degree, Nat.lt_succ_of_le hdegree⟩ exponent Cdirect constants 0 false
    (G := G) hExponentTwo hx hg hs hBstruct hpnum hPchart hQstride
    hvariables hX hG Plate
  have hnative : 0 ≤ native := hresource.2.2.1.1
  exact sampler.preparedFiniteForwardFrontSourceProfile cutoff exponent Cslice constants
    hExponent hCslice hSliceExponent hx hp hg hs hvariables hξ hmargin
    hnative hcap hprojection hdetection hexcess

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin 0 → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin 0 → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler

variable (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local instance zeroLayerForwardFrontSiteNonempty : Nonempty A.Site := A.site_nonempty
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

variable (q cutoff exponent Cslice Cdirect : ℕ) (constants : ℕ → ℕ)
    {x p gainLog stageLog Bstruct pnum Pchart Qstride Plate : ℝ} {degree e : ℕ}
local notation "work" => preparedFiniteForwardWork exponent constants 0 x
local notation "modelPrecision" => preparedFiniteForwardModelPrecision exponent constants 0 x gainLog stageLog
local notation "sourcePrecision" => preparedFiniteForwardSourcePrecision exponent constants 0 x gainLog stageLog
local notation "test" => Polynomial.eval₂ (Nat.castRingHom ℝ)
    (allocatedModelTestLog sourcePrecision work) (preparedFiniteForwardDetectorPolynomial cutoff)
local notation "master" => preparedFiniteForwardActualFrontLocalMaster q G
    (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X)
    (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect constants degree
    x gainLog stageLog Bstruct pnum Pchart Qstride
local notation "native" => PreparedModularCanonicalDetectorResources.nativeBudget
    (preparedModularGeneralDetectorResources
      (preparedModularGeneralDetectorConstants q degree) (degree + 1) master Plate)

noncomputable def zeroLayerForwardFrontSourceProfile
    (hExponent : preparedFiniteForwardFrontProfileExponent e ≤ exponent)
    (hCslice : 1 ≤ Cslice) (hSliceExponent : Cslice + 1 ≤ exponent)
    (hdegree : degree ≤ q)
    (hx : 0 ≤ x) (hp : p ∈ Set.Icc 0 x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hBstruct : Bstruct ∈ Set.Icc 0 x) (hpnum : pnum ∈ Set.Icc 0 x)
    (hPchart : Pchart ∈ Set.Icc 0 x) (hQstride : Qstride ∈ Set.Icc 0 x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hX : (Fintype.card X : ℝ) ≤ x) (hG : (Fintype.card G : ℝ) ≤ x)
    (hξ : ξ ≤ 1)
    {surplus L : ℝ} (hsurplus : 0 < surplus) (hsurplus1 : surplus ≤ 1)
    (htrim : τ = unconditionedSpatialTrimFraction (Fintype.card X) surplus)
    (hN : ∀ i, unconditionedSpatialWidthCutoff
      (allocatedExternalCandidateRootBudget B U b S) τ L ≤ (N i : ℝ))
    (hdetection : A.NativeDetection degree ((x + Cslice) ^ Cslice) test native
      (Real.exp (-(2 * modelPrecision + 4 * work + 8)))) :
    A.FrontSourceProfile degree p e := by
  have hExponentTwo : 2 ≤ exponent :=
    (preparedFiniteForwardFrontProfileExponent_two_le e).trans hExponent
  have hresource := (Classical.choose_spec
      (exists_preparedFiniteForwardActualNativeBudget q (preparedFiniteForwardDetectorPolynomial cutoff))).2
    ⟨degree, Nat.lt_succ_of_le hdegree⟩ exponent Cdirect constants 0 false
    (G := G) hExponentTwo hx hg hs hBstruct hpnum hPchart hQstride
    hvariables hX hG Plate
  have hnative : 0 ≤ native := hresource.2.2.1.1
  have hfront := preparedFiniteForwardFrontProfile_bounds e exponent constants hExponent hx hp hg hs
  have hwork : 1 ≤ work := by linarith only [hfront.1, hp.1]
  have hcap : (2 : ℝ) ≤ Real.exp work :=
    (by linarith : (2 : ℝ) ≤ work + 1).trans (Real.add_one_le_exp work)
  let precision := modelPrecision + 2 * work + max (max native 3)
    (2 * modelPrecision + 4 * work + 20) + 32
  have hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i := fun i => (A.trimMargin_proper i).le
  have hexcess :
      (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
        (A.law.siteLaw (A.physicalBox hξ hmargin)) 2 ≤
          6 * positiveProjectionAccuracy precision := by
    rw [A.fixedCenter_excess_zero_layers_of_spatial_cutoff hξ hmargin
      hsurplus hsurplus1 htrim hN]
    exact mul_nonneg (by norm_num) (Real.exp_nonneg _)
  exact A.preparedFiniteForwardFrontSourceProfile cutoff exponent Cslice constants
    hExponent hCslice hSliceExponent hx hp hg hs hvariables hξ hmargin
    hnative hcap (le_refl precision) hdetection hexcess

noncomputable def zeroLayerDegreeSourceProfile
    {degree e : ℕ} {p : ℝ}
    (front : A.FrontSourceProfile degree p e)
    (inner : A.InnerSourceProfile degree)
    (hinput : p ≤ inner.x) (htrim : τ ≤ 1) :
    A.DegreeSourceProfile degree p e where
  front := front
  inner := inner
  input_inner := hinput
  trim_le_one := htrim
  width_le_one := fun j => Fin.elim0 j
  polynomial_degree := fun j => Fin.elim0 j
  chartConstant := fun j => Fin.elim0 j
  chartConstant_nonneg := fun j => Fin.elim0 j
  chart_bound := fun j => Fin.elim0 j
  chart_small := fun j => Fin.elim0 j

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateThresholdSuccessor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem finiteFreezing_floor_le_exp {densityCost budgetLog : ℝ}
    (hbudgetLog : 0 ≤ budgetLog) :
    Real.exp densityCost *
        max 2 (2 * Real.exp budgetLog * max 1 (Real.exp budgetLog)) ≤
      Real.exp (densityCost + 2 * budgetLog + 2) := by
  have he : 1 ≤ Real.exp budgetLog := Real.one_le_exp_iff.mpr hbudgetLog
  have he2 : 2 ≤ Real.exp (2 : ℝ) := by
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hpair : 2 ≤ 2 * Real.exp budgetLog * Real.exp budgetLog := by
    nlinarith [sq_nonneg (Real.exp budgetLog - 1)]
  rw [max_eq_right he, max_eq_right hpair]
  calc
    _ = 2 * Real.exp (densityCost + 2 * budgetLog) := by
      rw [show densityCost + 2 * budgetLog = densityCost + budgetLog + budgetLog by ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (2 : ℝ) * Real.exp (densityCost + 2 * budgetLog) :=
      mul_le_mul_of_nonneg_right he2 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem finiteFreezing_floor_le_recursive {p densityCost budgetLog : ℝ}
    (hp : 0 ≤ p) {C : ℕ}
    (hdensity : densityCost ≤ (p + C) ^ C)
    (hbudgetLog0 : 0 ≤ budgetLog) (hbudgetLog : budgetLog ≤ (p + C) ^ C) :
    Real.exp densityCost *
        max 2 (2 * Real.exp budgetLog * max 1 (Real.exp budgetLog)) ≤
      Real.exp (finiteFreezingRecursiveParameter C p) := by
  apply (finiteFreezing_floor_le_exp hbudgetLog0).trans
  apply Real.exp_le_exp.mpr
  have hq : 0 ≤ (p + C) ^ C := by positivity
  unfold finiteFreezingRecursiveParameter
  linarith

theorem finiteFreezing_floor_of_recursive_side {p densityCost budgetLog side : ℝ}
    (hp : 0 ≤ p) {C : ℕ}
    (hdensity : densityCost ≤ (p + C) ^ C)
    (hbudgetLog0 : 0 ≤ budgetLog) (hbudgetLog : budgetLog ≤ (p + C) ^ C)
    (hside : Real.exp (finiteFreezingRecursiveParameter C p) ≤ side) :
    Real.exp densityCost *
      max 2 (2 * Real.exp budgetLog * max 1 (Real.exp budgetLog)) ≤ side :=
  (finiteFreezing_floor_le_recursive hp hdensity hbudgetLog0 hbudgetLog).trans hside

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open NilpotentLieFiltration RationalFilteredNilmanifold

noncomputable def candidatePrimitiveFreezingCutoff (s a : ℕ) (p : ℝ) : ℝ :=
  p + 2 * (p + nativeMarkedFreezingExponent (s + 1) a) ^
    nativeMarkedFreezingExponent (s + 1) a + 2

theorem candidatePrimitiveFreezingCutoff_ge_input (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ candidatePrimitiveFreezingCutoff s a p := by
  unfold candidatePrimitiveFreezingCutoff
  have : 0 ≤ (p + nativeMarkedFreezingExponent (s + 1) a) ^
      nativeMarkedFreezingExponent (s + 1) a := by positivity
  linarith

theorem candidatePrimitiveFreezingCutoff_le_geometry (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    candidatePrimitiveFreezingCutoff s a p ≤
      candidatePrimitivePhysicalGeometryParameter s a p := by
  let Cfree := nativeMarkedFreezingExponent (s + 1) a
  let outerExponent := candidateFreezingOuterExponent s a
  let B := frozenMarkedPhysicalExponent (s + 1)
  let R := allocatedRightDictionaryExponent (s + 1)
  let outer := candidateCoveredOuterParameter outerExponent p
  let right := candidateCoveredRightParameter outerExponent B p
  let dict := candidateCoveredDictionaryParameter outerExponent B R p
  have houter : nativeMarkedFreezingPhysicalParameter p Cfree ≤ outer :=
    candidatePrimitivePhysicalOuterParameter_bound s a hp
  have houter0 : 0 ≤ outer := by dsimp [outer, candidateCoveredOuterParameter]; positivity
  have hdict0 : 0 ≤ dict := by
    dsimp [dict, candidateCoveredDictionaryParameter, candidateCoveredRightParameter,
      candidateCoveredOuterParameter]
    positivity
  have hB : 2 ≤ B := frozenMarkedPhysicalExponent_ge_two (s + 1)
  have hright : outer ≤ right := by
    apply (le_power_budget houter0 (by omega : 1 ≤ B)).trans
    dsimp [right, candidateCoveredRightParameter]
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (by exact_mod_cast hB : (2 : ℝ) ≤ B)) B
  have hlarge : 1 ≤ (p + 3) ^ 36 := one_le_pow₀ (by linarith)
  have hblog : (p + Cfree) ^ Cfree + 1 ≤ outer := by
    dsimp [nativeMarkedFreezingPhysicalParameter] at houter
    linarith
  change p + 2 * (p + Cfree) ^ Cfree + 2 ≤ p + outer + right + dict + 1
  linarith

theorem candidatePrimitiveFreezingCutoff_le_budget (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    candidatePrimitiveFreezingCutoff s a p ≤
      (p + candidatePrimitivePhysicalBudgetExponent s a) ^
        candidatePrimitivePhysicalBudgetExponent s a :=
  (candidatePrimitiveFreezingCutoff_le_geometry s a hp).trans
    (candidatePrimitivePhysicalScalarBounds s a hp).geometry_budget

set_option maxHeartbeats 950000 in
theorem candidatePrimitiveFreezingCutoff_floor (s a : ℕ) {p densityCost side : ℝ}
    (hp : 0 ≤ p) (hdensity : densityCost ≤ p)
    (hside : Real.exp (candidatePrimitiveFreezingCutoff s a p) ≤ side) :
    Real.exp densityCost * max 2
      (2 * Real.exp ((p + nativeMarkedFreezingExponent (s + 1) a) ^
          nativeMarkedFreezingExponent (s + 1) a) *
        max 1 (Real.exp ((p + nativeMarkedFreezingExponent (s + 1) a) ^
          nativeMarkedFreezingExponent (s + 1) a))) ≤ side := by
  apply (finiteFreezing_floor_le_exp (by positivity)).trans
  apply le_trans (Real.exp_le_exp.mpr ?_) hside
  unfold candidatePrimitiveFreezingCutoff
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M : Type} {nMarkedBasis : ℕ} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {e : ℕ}
    (c : Basis (Fin nMarkedBasis) ℚ M)
    (ν : Fin nMarkedBasis → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    {slow : ℝ} {denominator : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily
      Fmark φ hφ P₀ keep hkeep W factors slow denominator)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hσ1 H hH hchart hsmall hp

theorem conclusion_of_primitive_nativeReset_degreeRule
    {densityCost p massLog : ℝ}
    (a : ℕ) (hp0 : 0 ≤ p)
    (hDNative : D.GeometryComplexityLE p)
    (hRetainedCount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ p)
    (hMarkedDimension : (nMarkedBasis : ℝ) ≤ p)
    (hSectionMapHeight : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p)
    (hdenominatorPos : 0 < denominator)
    (hdenominatorBound : (denominator : ℝ) ≤ Real.exp p)
    (hSlowBound : slow ≤ Real.exp ((p + 2) ^ a))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart) ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left))
    (hgrid : Fmark.filtration.PolynomialRationalGrid c
      (fullTaggedVariableWeight (X := X) J) denominator factors.right)
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hside : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp (finiteFreezingRecursiveParameter
        (candidatePrimitivePhysicalBudgetExponent s a) p) ≤ (A.sides i.val : ℝ))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ p) (hdensityInput : densityCost ≤ p)
    (hmassLog : massLog ≤ p) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (ℓ : ℝ≥0)
    (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hmarkedPhysicalLeft : ∀ x ∈ integerBox N, ∀ i,
      |(c.baseChange ℝ).repr
        (Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x) reset.leftMark).coord i| ≤ Real.exp p)
    (hOriginalLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hFGeo : Fmark.GeometryComplexityLE p)
    {Generator : Type} [Fintype Generator]
    (generators : Generator → D.filtration.AssociatedGraded)
    (hspan : span ℚ (Set.range generators) = W.toSubmodule)
    (hgeneratorCount : (Fintype.card Generator : ℝ) ≤ p)
    (hmarkedBasis : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p)
    (hmarkHeight : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p)
    (hgeneratorHeight : ∀ i j,
      rationalLogHeight ((D.filtration.associatedGradedBasis D.basis dw hdb).repr (generators i) j) ≤ p)
    (htopKernel : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0)
    (hOriginalNet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      (finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s a) p) outputCost) :
    Nonempty (P₀.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  classical
  let C := candidatePrimitivePhysicalBudgetExponent s a
  let pGeo := candidatePrimitivePhysicalGeometryParameter s a p
  let Cfree := RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a
  have hC : 2 ≤ C := candidatePrimitivePhysicalBudgetExponent_ge_two s a
  have bounds := candidatePrimitivePhysicalScalarBounds s a hp0
  have hpBudget : p ≤ (p + C) ^ C := candidatePrimitivePhysical_input_budget s a hp0
  have hfreezeBudget : (p + Cfree) ^ Cfree ≤ (p + C) ^ C :=
    candidatePrimitivePhysical_freezing_budget s a hp0
  have hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * Real.exp ((p + Cfree) ^ Cfree) *
        max 1 (Real.exp ((p + Cfree) ^ Cfree))) ≤ (A.sides i.val : ℝ) := by
    intro i
    exact finiteFreezing_floor_of_recursive_side hp0 (hdensityInput.trans hpBudget)
      (by positivity) hfreezeBudget (hside i)
  have hpOuter := (RationalFilteredNilmanifold.nativeMarkedFreezingPhysicalParameter_bounds
    hp0 Cfree).1
  have hnet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pGeo + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (oc i).val y‖ ≤ η := by
    intro η hη hη1
    obtain ⟨count, hcount, centers, hcenters⟩ := hOriginalNet η hη hη1
    refine ⟨count, hcount.trans (Real.exp_le_exp.mpr ?_), centers, hcenters⟩
    have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr hη1)
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add (add_le_add (show p ≤ pGeo from bounds.input_geometry)
        (le_refl (Real.log (1 / η)))) (le_refl (e : ℝ))) e
  exact P₀.conclusion_of_generatedFreezing_nativeReset_degreeRule Fmark φ hφ keep hkeep W
    c ν hF factors reset hσ1 H hH hchart hsmall hp a C hp0 hC
    hDNative hRetainedCount hMarkedDimension hSectionMapHeight
    hdenominatorPos hdenominatorBound hSlowBound hslowMark hgrid hdensity hfloor
    hweight hscoreInput (hcostInput.trans hpBudget) (hdensityInput.trans hpBudget)
    hfreezeBudget (hmassLog.trans hpBudget) hmassInput dw hdb hW hsurj hξ1 ℓ
    bounds.geometry_one bounds.input_geometry bounds.geometry_recursive bounds.covered_recursive hℓ
    (fun x hx i => (hmarkedPhysicalLeft x hx i).trans (Real.exp_le_exp.mpr hpOuter))
    bounds.physical_geometry bounds.right_geometry hOriginalLip hpositive
    (hFGeo.mono Fmark bounds.input_geometry) generators hspan
    (hgeneratorCount.trans bounds.input_geometry)
    (fun i j => (hmarkedBasis i j).trans bounds.input_geometry)
    (fun i j => (hmarkHeight i j).trans bounds.input_geometry)
    (fun i j => (hgeneratorHeight i j).trans bounds.input_geometry)
    htopKernel hnet outputCost lowerIH

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open NilpotentLieFiltration RationalFilteredNilmanifold

theorem candidatePrimitiveFreezingCutoff_add_two_le_geometry (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    candidatePrimitiveFreezingCutoff s a p + 2 ≤
      candidatePrimitivePhysicalGeometryParameter s a p := by
  let Cfree := nativeMarkedFreezingExponent (s + 1) a
  let outerExponent := candidateFreezingOuterExponent s a
  let B := frozenMarkedPhysicalExponent (s + 1)
  let R := allocatedRightDictionaryExponent (s + 1)
  let outer := candidateCoveredOuterParameter outerExponent p
  let right := candidateCoveredRightParameter outerExponent B p
  let dict := candidateCoveredDictionaryParameter outerExponent B R p
  have houter : nativeMarkedFreezingPhysicalParameter p Cfree ≤ outer :=
    candidatePrimitivePhysicalOuterParameter_bound s a hp
  have houter0 : 0 ≤ outer := by dsimp [outer, candidateCoveredOuterParameter]; positivity
  have hdict0 : 0 ≤ dict := by
    dsimp [dict, candidateCoveredDictionaryParameter, candidateCoveredRightParameter,
      candidateCoveredOuterParameter]
    positivity
  have hB : 2 ≤ B := frozenMarkedPhysicalExponent_ge_two (s + 1)
  have hright : outer ≤ right := by
    apply (le_power_budget houter0 (by omega : 1 ≤ B)).trans
    dsimp [right, candidateCoveredRightParameter]
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (by exact_mod_cast hB : (2 : ℝ) ≤ B)) B
  have hlarge : 3 ≤ (p + 3) ^ 36 := by
    have hpow : p + 3 ≤ (p + 3) ^ 36 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ p + 3)
        (by norm_num : (1 : ℕ) ≤ 36)
    linarith
  have hblog : (p + Cfree) ^ Cfree + 3 ≤ outer := by
    dsimp [nativeMarkedFreezingPhysicalParameter] at houter
    linarith
  change p + 2 * (p + Cfree) ^ Cfree + 2 + 2 ≤ p + outer + right + dict + 1
  linarith

theorem candidatePrimitiveFreezingCutoff_add_two_le_budget (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    candidatePrimitiveFreezingCutoff s a p + 2 ≤
      (p + candidatePrimitivePhysicalBudgetExponent s a) ^
        candidatePrimitivePhysicalBudgetExponent s a :=
  (candidatePrimitiveFreezingCutoff_add_two_le_geometry s a hp).trans
    (candidatePrimitivePhysicalScalarBounds s a hp).geometry_budget

set_option maxHeartbeats 950000 in
theorem candidatePrimitiveFreezingCutoff_integer_cost (s a : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    candidateSideCutoffCost (Real.exp (candidatePrimitiveFreezingCutoff s a p)) ≤
      candidatePrimitiveFreezingCutoff s a p + 2 :=
  candidateSideCutoffCost_exp_bound
    (hp.trans (candidatePrimitiveFreezingCutoff_ge_input s a hp))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M : Type} {nMarkedBasis : ℕ} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {e : ℕ}
    (c : Basis (Fin nMarkedBasis) ℚ M)
    (ν : Fin nMarkedBasis → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    {slow : ℝ} {denominator : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily
      Fmark φ hφ P₀ keep hkeep W factors slow denominator)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hσ1 H hH hchart hsmall hp

theorem conclusion_of_threshold_nativeReset_degreeRule
    {densityCost p massLog : ℝ}
    (a : ℕ) (hp0 : 0 ≤ p)
    (hDNative : D.GeometryComplexityLE p)
    (hRetainedCount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ p)
    (hMarkedDimension : (nMarkedBasis : ℝ) ≤ p)
    (hSectionMapHeight : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p)
    (hdenominatorPos : 0 < denominator)
    (hdenominatorBound : (denominator : ℝ) ≤ Real.exp p)
    (hSlowBound : slow ≤ Real.exp ((p + 2) ^ a))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart) ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left))
    (hgrid : Fmark.filtration.PolynomialRationalGrid c
      (fullTaggedVariableWeight (X := X) J) denominator factors.right)
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hside : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp (candidatePrimitiveFreezingCutoff s a p) ≤ (A.sides i.val : ℝ))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ candidatePrimitiveFreezingCutoff s a p) (hdensityInput : densityCost ≤ p)
    (hmassLog : massLog ≤ p) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (ℓ : ℝ≥0)
    (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hmarkedPhysicalLeft : ∀ x ∈ integerBox N, ∀ i,
      |(c.baseChange ℝ).repr
        (Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x) reset.leftMark).coord i| ≤ Real.exp p)
    (hOriginalLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hFGeo : Fmark.GeometryComplexityLE p)
    {Generator : Type} [Fintype Generator]
    (generators : Generator → D.filtration.AssociatedGraded)
    (hspan : span ℚ (Set.range generators) = W.toSubmodule)
    (hgeneratorCount : (Fintype.card Generator : ℝ) ≤ p)
    (hmarkedBasis : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p)
    (hmarkHeight : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p)
    (hgeneratorHeight : ∀ i j,
      rationalLogHeight ((D.filtration.associatedGradedBasis D.basis dw hdb).repr (generators i) j) ≤ p)
    (htopKernel : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0)
    (hOriginalNet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      (finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s a) p) outputCost) :
    Nonempty (P₀.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  classical
  let C := candidatePrimitivePhysicalBudgetExponent s a
  let pGeo := candidatePrimitivePhysicalGeometryParameter s a p
  let Cfree := RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a
  have hC : 2 ≤ C := candidatePrimitivePhysicalBudgetExponent_ge_two s a
  have bounds := candidatePrimitivePhysicalScalarBounds s a hp0
  have hpBudget : p ≤ (p + C) ^ C := candidatePrimitivePhysical_input_budget s a hp0
  have hfreezeBudget : (p + Cfree) ^ Cfree ≤ (p + C) ^ C :=
    candidatePrimitivePhysical_freezing_budget s a hp0
  have hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * Real.exp ((p + Cfree) ^ Cfree) *
        max 1 (Real.exp ((p + Cfree) ^ Cfree))) ≤ (A.sides i.val : ℝ) := by
    intro i
    exact candidatePrimitiveFreezingCutoff_floor s a hp0 hdensityInput (hside i)
  have hpOuter := (RationalFilteredNilmanifold.nativeMarkedFreezingPhysicalParameter_bounds
    hp0 Cfree).1
  have hnet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pGeo + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (oc i).val y‖ ≤ η := by
    intro η hη hη1
    obtain ⟨count, hcount, centers, hcenters⟩ := hOriginalNet η hη hη1
    refine ⟨count, hcount.trans (Real.exp_le_exp.mpr ?_), centers, hcenters⟩
    have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr hη1)
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add (add_le_add (show p ≤ pGeo from bounds.input_geometry)
        (le_refl (Real.log (1 / η)))) (le_refl (e : ℝ))) e
  exact P₀.conclusion_of_generatedFreezing_nativeReset_degreeRule Fmark φ hφ keep hkeep W
    c ν hF factors reset hσ1 H hH hchart hsmall hp a C hp0 hC
    hDNative hRetainedCount hMarkedDimension hSectionMapHeight
    hdenominatorPos hdenominatorBound hSlowBound hslowMark hgrid hdensity hfloor
    hweight hscoreInput
    (hcostInput.trans (candidatePrimitiveFreezingCutoff_le_budget s a hp0))
    (hdensityInput.trans hpBudget)
    hfreezeBudget (hmassLog.trans hpBudget) hmassInput dw hdb hW hsurj hξ1 ℓ
    bounds.geometry_one bounds.input_geometry bounds.geometry_recursive bounds.covered_recursive hℓ
    (fun x hx i => (hmarkedPhysicalLeft x hx i).trans (Real.exp_le_exp.mpr hpOuter))
    bounds.physical_geometry bounds.right_geometry hOriginalLip hpositive
    (hFGeo.mono Fmark bounds.input_geometry) generators hspan
    (hgeneratorCount.trans bounds.input_geometry)
    (fun i j => (hmarkedBasis i j).trans bounds.input_geometry)
    (fun i j => (hmarkHeight i j).trans bounds.input_geometry)
    (fun i j => (hgeneratorHeight i j).trans bounds.input_geometry)
    htopKernel hnet outputCost lowerIH

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteNestedSourceArrays
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

noncomputable def preparedFiniteForwardInnerSourceExponent (Cdirect Cresource : ℕ) : ℕ :=
  Classical.choose (exists_preparedFiniteForwardPairedResource_budget Cdirect Cresource)

theorem preparedFiniteForwardInnerSourceExponent_pos (Cdirect Cresource : ℕ) :
    2 ≤ preparedFiniteForwardInnerSourceExponent Cdirect Cresource :=
  (Classical.choose_spec (exists_preparedFiniteForwardPairedResource_budget Cdirect Cresource)).1

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local notation "countConstants" => AllocatedExternalCandidateSampler.degreeSourceCountConstants
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

noncomputable def preparedFiniteForwardInnerSourceProfile
    (degree cutoff exponent Cprimitive Cslice Cdirect Cresource : ℕ)
    (x gainLog stageLog : ℝ) (Pmaster : ℕ → ℝ) (Plate rankThreshold : ℝ)
    (hx : 0 ≤ x) (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hprimitive : 1 ≤ Cprimitive) (hdegree : degree ≤ cutoff)
    (hExponent : allocatedCandidateForwardScheduleExponent degree m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect Cresource) 2 ≤ exponent)
    (hCslice : allocatedCandidateStageSliceExponent degree m Cprimitive ≤ Cslice)
    (hresource : ∀ r < degree,
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m r)
        (r + 1) (Pmaster r) Plate).nativeBudget ∈ Set.Icc 0
        ((preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true
            x gainLog stageLog + preparedFiniteForwardWork exponent countConstants r x + Cresource) ^ Cresource))
    (hNative : ∀ r < degree, sampler.NativeDetection r
      ((preparedFiniteForwardParameter exponent countConstants r x + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true x gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants r x)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m r)
        (r + 1) (Pmaster r) Plate).nativeBudget
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants r x gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants r x + 8))))
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hlayers : (m : ℝ) ≤ x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree x) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedFiniteForwardCumulative exponent countConstants degree x) ≤ rankThreshold)
    (hsampling : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) rankThreshold (U j) (poly j)) :
    sampler.InnerSourceProfile degree := by
  have hschedule := allocatedCandidateForwardScheduleExponent_bounds degree m Cprimitive
    (preparedFiniteForwardInnerSourceExponent Cdirect Cresource) 2
  refine {
    x := x
    scheduleExponent := exponent
    Cprimitive := Cprimitive
    Csource := preparedFiniteForwardInnerSourceExponent Cdirect Cresource
    gainLog := gainLog
    stageLog := stageLog
    sourceNative := fun r =>
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m r)
        (r + 1) (Pmaster r) Plate).nativeBudget
    pTest := fun r => (preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
      (allocatedModelTestLog
        (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true x gainLog stageLog)
        (preparedFiniteForwardWork exponent countConstants r x))
    detectionLoss := fun _ => Real.exp (-gainLog) / 2
    rankThreshold := rankThreshold
    x_nonneg := hx
    gain_range := hg
    stage_range := hs
    primitive_pos := hprimitive
    base_exponent := hschedule.2.1.trans hExponent
    slice_exponent := hschedule.2.2.1.trans hExponent
    phase_exponent := fun r hr => (hschedule.2.2.2 r hr).trans hExponent
    source_nonneg := fun r hr => (hresource r hr).1
    source_bound := ?_
    test_floor := ?_
    loss_nonneg := fun _ _ => div_nonneg (Real.exp_nonneg _) (by norm_num)
    loss_bound := fun _ _ => le_rfl
    detection := ?_
    tags_input := htags
    layers_input := hlayers
    variables_input := hvariables
    size_floor := hsize
    rank_floor := hrank
    sampling_rank := hsampling }
  · intro r hr
    exact (hresource r hr).2.trans
      ((Classical.choose_spec (exists_preparedFiniteForwardPairedResource_budget Cdirect Cresource)).2
        exponent countConstants r hx hg hs)
  · intro r hr
    exact (preparedFiniteForwardDetectorPolynomial_stage_bounds cutoff exponent Cdirect
      countConstants r true hx hg hs).2 r (hr.le.trans hdegree)
  · intro r hr
    have hb : 0 ≤ preparedFiniteForwardParameter exponent countConstants r x :=
      preparedFiniteForwardParameter_nonneg exponent countConstants r hx
    have hCtwo : 2 ≤ Cslice :=
      (allocatedCandidateStageSlice_bounds degree m Cprimitive hb).1.trans hCslice
    have hslice : allocatedCandidateStageSlice degree m Cprimitive
        (preparedFiniteForwardParameter exponent countConstants r x) ≤
        (preparedFiniteForwardParameter exponent countConstants r x + Cslice) ^ Cslice := by
      unfold allocatedCandidateStageSlice
      apply (pow_le_pow_left₀ (add_nonneg hb (Nat.cast_nonneg _))
        (add_le_add le_rfl (Nat.cast_le.mpr hCslice)) _).trans
      exact pow_le_pow_right₀ (by
        have hC : (2 : ℝ) ≤ Cslice := Nat.cast_le.mpr hCtwo
        linarith only [hb, hC]) hCslice
    exact AllocatedExternalCandidateSampler.NativeDetection.mono_tests sampler
      (hNative r hr) hslice le_rfl
      (preparedFiniteForwardInnerDetectionThreshold_bound exponent countConstants r hx hg hs)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local notation "countConstants" => AllocatedExternalCandidateSampler.degreeSourceCountConstants
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

noncomputable def preparedFiniteForwardResourceLayerInnerSourceProfile
    (q degree cutoff exponent Cprimitive Cslice Cdirect Cresource : ℕ)
    (x gainLog stageLog : ℝ) (Pmaster : ℕ → ℝ) (Plate rankThreshold : ℝ)
    (hx : 0 ≤ x) (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hprimitive : 1 ≤ Cprimitive) (hdegree : degree ≤ cutoff)
    (hExponent : allocatedCandidateForwardScheduleExponent degree m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect Cresource) 2 ≤ exponent)
    (hCslice : allocatedCandidateStageSliceExponent degree m Cprimitive ≤ Cslice)
    (hresource : ∀ r < degree,
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q r)
        (r + 1) (Pmaster r) Plate).nativeBudget ∈ Set.Icc 0
        ((preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true
            x gainLog stageLog + preparedFiniteForwardWork exponent countConstants r x + Cresource) ^ Cresource))
    (hNative : ∀ r < degree, sampler.NativeDetection r
      ((preparedFiniteForwardParameter exponent countConstants r x + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true x gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants r x)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q r)
        (r + 1) (Pmaster r) Plate).nativeBudget
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants r x gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants r x + 8))))
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hlayers : (m : ℝ) ≤ x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree x) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedFiniteForwardCumulative exponent countConstants degree x) ≤ rankThreshold)
    (hsampling : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) rankThreshold (U j) (poly j)) :
    sampler.InnerSourceProfile degree := by
  have hschedule := allocatedCandidateForwardScheduleExponent_bounds degree m Cprimitive
    (preparedFiniteForwardInnerSourceExponent Cdirect Cresource) 2
  refine {
    x := x
    scheduleExponent := exponent
    Cprimitive := Cprimitive
    Csource := preparedFiniteForwardInnerSourceExponent Cdirect Cresource
    gainLog := gainLog
    stageLog := stageLog
    sourceNative := fun r =>
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q r)
        (r + 1) (Pmaster r) Plate).nativeBudget
    pTest := fun r => (preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
      (allocatedModelTestLog
        (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true x gainLog stageLog)
        (preparedFiniteForwardWork exponent countConstants r x))
    detectionLoss := fun _ => Real.exp (-gainLog) / 2
    rankThreshold := rankThreshold
    x_nonneg := hx
    gain_range := hg
    stage_range := hs
    primitive_pos := hprimitive
    base_exponent := hschedule.2.1.trans hExponent
    slice_exponent := hschedule.2.2.1.trans hExponent
    phase_exponent := fun r hr => (hschedule.2.2.2 r hr).trans hExponent
    source_nonneg := fun r hr => (hresource r hr).1
    source_bound := ?_
    test_floor := ?_
    loss_nonneg := fun _ _ => div_nonneg (Real.exp_nonneg _) (by norm_num)
    loss_bound := fun _ _ => le_rfl
    detection := ?_
    tags_input := htags
    layers_input := hlayers
    variables_input := hvariables
    size_floor := hsize
    rank_floor := hrank
    sampling_rank := hsampling }
  · intro r hr
    exact (hresource r hr).2.trans
      ((Classical.choose_spec (exists_preparedFiniteForwardPairedResource_budget Cdirect Cresource)).2
        exponent countConstants r hx hg hs)
  · intro r hr
    exact (preparedFiniteForwardDetectorPolynomial_stage_bounds cutoff exponent Cdirect
      countConstants r true hx hg hs).2 r (hr.le.trans hdegree)
  · intro r hr
    have hb : 0 ≤ preparedFiniteForwardParameter exponent countConstants r x :=
      preparedFiniteForwardParameter_nonneg exponent countConstants r hx
    have hCtwo : 2 ≤ Cslice :=
      (allocatedCandidateStageSlice_bounds degree m Cprimitive hb).1.trans hCslice
    have hslice : allocatedCandidateStageSlice degree m Cprimitive
        (preparedFiniteForwardParameter exponent countConstants r x) ≤
        (preparedFiniteForwardParameter exponent countConstants r x + Cslice) ^ Cslice := by
      unfold allocatedCandidateStageSlice
      apply (pow_le_pow_left₀ (add_nonneg hb (Nat.cast_nonneg _))
        (add_le_add le_rfl (Nat.cast_le.mpr hCslice)) _).trans
      exact pow_le_pow_right₀ (by
        have hC : (2 : ℝ) ≤ Cslice := Nat.cast_le.mpr hCtwo
        linarith only [hb, hC]) hCslice
    exact AllocatedExternalCandidateSampler.NativeDetection.mono_tests sampler
      (hNative r hr) hslice le_rfl
      (preparedFiniteForwardInnerDetectionThreshold_bound exponent countConstants r hx hg hs)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

noncomputable def preparedFiniteForwardActualLocalMaster
    (m : ℕ) (G : Type) [Fintype G] (count nX : ℕ) (Pdetect : Polynomial ℕ)
    (exponent Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (r : ℕ)
    (x gainLog stageLog Bstruct pnum Pchart Qstride : ℝ) : ℝ :=
  let u := preparedFiniteForwardPairedSourcePrecision exponent Cdirect stageCountConstant r
    true x gainLog stageLog
  let pModel := preparedFiniteForwardWork exponent stageCountConstant r x
  let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
  let D := allocatedComparisonDimension m pnum
  let pDetect := allocatedModelTestLog u pModel
  let gain := slicedDetectionGainLog r (sampledSupportedSlicedDetectionConstant r Pdetect) count
    pDetect pDetect (2 * u + 4 * pModel + 7)
  let Pk := scalarKernelLogarithmicBudget (Fin (r + 1)) G (gain + pDetect + 4)
  let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
  let target := gain + 40 + coefficientErrorSpatialLog Pphysical
  let Eprofile := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
  let Prho := 2 * affineProfileInputEnvelope D
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ)
    Eprofile (pDetect + 2) + 2
  preparedFiniteScheduleLocalMaster Pchart D pRadius Qstride Pphysical u pModel Prho target gain

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local notation "countConstants" => AllocatedExternalCandidateSampler.degreeSourceCountConstants
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

noncomputable def preparedFiniteForwardActualInnerSourceProfile
    (degree cutoff exponent Cprimitive Cslice Cdirect : ℕ)
    (x gainLog stageLog Bstruct pnum Pchart Qstride Plate rankThreshold : ℝ)
    (hx : 0 ≤ x) (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hprimitive : 1 ≤ Cprimitive) (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ m)
    (hBstruct : Bstruct ∈ Set.Icc 0 x) (hpnum : pnum ∈ Set.Icc 0 x)
    (hPchart : Pchart ∈ Set.Icc 0 x) (hQstride : Qstride ∈ Set.Icc 0 x)
    (hG : (Fintype.card G : ℝ) ≤ x)
    (hExponent : allocatedCandidateForwardScheduleExponent degree m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent m
          (preparedFiniteForwardDetectorPolynomial cutoff))) 2 ≤ exponent)
    (hCslice : allocatedCandidateStageSliceExponent degree m Cprimitive ≤ Cslice)
    (hNative : ∀ r < degree, sampler.NativeDetection r
      ((preparedFiniteForwardParameter exponent countConstants r x + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true x gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants r x)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m r)
        (r + 1)
        (preparedFiniteForwardActualLocalMaster m G
          (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X)
          (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect countConstants r
          x gainLog stageLog Bstruct pnum Pchart Qstride) Plate).nativeBudget
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants r x gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants r x + 8))))
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hlayers : (m : ℝ) ≤ x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree x) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedFiniteForwardCumulative exponent countConstants degree x) ≤ rankThreshold)
    (hsampling : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) rankThreshold (U j) (poly j)) :
    sampler.InnerSourceProfile degree := by
  let Pdetect := preparedFiniteForwardDetectorPolynomial cutoff
  let Cresource := preparedFiniteForwardActualNativeBudgetExponent m Pdetect
  let Pmaster := fun r => preparedFiniteForwardActualLocalMaster m G
    (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X)
    Pdetect exponent Cdirect countConstants r x gainLog stageLog Bstruct pnum Pchart Qstride
  have hExponentTwo : 2 ≤ exponent :=
    (allocatedCandidateForwardScheduleExponent_bounds degree m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect Cresource) 2).1.trans hExponent
  have hX : (Fintype.card X : ℝ) ≤ x := by
    have hXtags : Fintype.card X ≤ Fintype.card (X ⊕ (Σ j, J j)) := by
      rw [Fintype.card_sum]
      exact Nat.le_add_right _ _
    exact (Nat.cast_le.mpr hXtags).trans htags
  have hresource (r : ℕ) (hr : r < degree) :
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m r)
        (r + 1) (Pmaster r) Plate).nativeBudget ∈ Set.Icc 0
        ((preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true
            x gainLog stageLog + preparedFiniteForwardWork exponent countConstants r x + Cresource) ^ Cresource) := by
    have hrm : r < m + 1 := Nat.lt_succ_of_le ((Nat.le_of_lt hr).trans (hdegree.trans hcutoff))
    have h := (Classical.choose_spec (exists_preparedFiniteForwardActualNativeBudget m Pdetect)).2
      ⟨r, hrm⟩ exponent Cdirect countConstants r true
      (G := G) hExponentTwo hx hg hs hBstruct hpnum hPchart hQstride
      hvariables hX hG Plate
    exact h.2.2.1
  exact preparedFiniteForwardInnerSourceProfile sampler degree cutoff exponent Cprimitive Cslice
    Cdirect Cresource x gainLog stageLog Pmaster Plate rankThreshold
    hx hg hs hprimitive hdegree hExponent hCslice hresource hNative htags hlayers
    hvariables hsize hrank hsampling

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (sampler : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

local notation "countConstants" => AllocatedExternalCandidateSampler.degreeSourceCountConstants
attribute [local irreducible] AllocatedExternalCandidateSampler.NativeDetection

noncomputable def preparedFiniteForwardActualResourceLayerInnerSourceProfile
    (q degree cutoff exponent Cprimitive Cslice Cdirect : ℕ)
    (x gainLog stageLog Bstruct pnum Pchart Qstride Plate rankThreshold : ℝ)
    (hx : 0 ≤ x) (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hprimitive : 1 ≤ Cprimitive) (hdegree : degree ≤ cutoff) (hcutoff : cutoff ≤ q)
    (hBstruct : Bstruct ∈ Set.Icc 0 x) (hpnum : pnum ∈ Set.Icc 0 x)
    (hPchart : Pchart ∈ Set.Icc 0 x) (hQstride : Qstride ∈ Set.Icc 0 x)
    (hG : (Fintype.card G : ℝ) ≤ x)
    (hExponent : allocatedCandidateForwardScheduleExponent degree m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent q
          (preparedFiniteForwardDetectorPolynomial cutoff))) 2 ≤ exponent)
    (hCslice : allocatedCandidateStageSliceExponent degree m Cprimitive ≤ Cslice)
    (hNative : ∀ r < degree, sampler.NativeDetection r
      ((preparedFiniteForwardParameter exponent countConstants r x + Cslice) ^ Cslice)
      ((preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog
          (preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true x gainLog stageLog)
          (preparedFiniteForwardWork exponent countConstants r x)))
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q r)
        (r + 1)
        (preparedFiniteForwardActualLocalMaster q G
          (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X)
          (preparedFiniteForwardDetectorPolynomial cutoff) exponent Cdirect countConstants r
          x gainLog stageLog Bstruct pnum Pchart Qstride) Plate).nativeBudget
      (Real.exp (-(2 * preparedFiniteForwardModelPrecision exponent countConstants r x gainLog stageLog +
        4 * preparedFiniteForwardWork exponent countConstants r x + 8))))
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hlayers : (m : ℝ) ≤ x)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x)
    (hsize : ∀ i, Real.exp (preparedFiniteForwardCumulative exponent countConstants degree x) ≤ (N i : ℝ))
    (hrank : Real.exp (preparedFiniteForwardCumulative exponent countConstants degree x) ≤ rankThreshold)
    (hsampling : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) rankThreshold (U j) (poly j)) :
    sampler.InnerSourceProfile degree := by
  let Pdetect := preparedFiniteForwardDetectorPolynomial cutoff
  let Cresource := preparedFiniteForwardActualNativeBudgetExponent q Pdetect
  let Pmaster := fun r => preparedFiniteForwardActualLocalMaster q G
    (Fintype.card (LayerSamplerVariables G I n B)) (Fintype.card X)
    Pdetect exponent Cdirect countConstants r x gainLog stageLog Bstruct pnum Pchart Qstride
  have hExponentTwo : 2 ≤ exponent :=
    (allocatedCandidateForwardScheduleExponent_bounds degree m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect Cresource) 2).1.trans hExponent
  have hX : (Fintype.card X : ℝ) ≤ x := by
    have hXtags : Fintype.card X ≤ Fintype.card (X ⊕ (Σ j, J j)) := by
      rw [Fintype.card_sum]
      exact Nat.le_add_right _ _
    exact (Nat.cast_le.mpr hXtags).trans htags
  have hresource (r : ℕ) (hr : r < degree) :
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants q r)
        (r + 1) (Pmaster r) Plate).nativeBudget ∈ Set.Icc 0
        ((preparedFiniteForwardPairedSourcePrecision exponent Cdirect countConstants r true
            x gainLog stageLog + preparedFiniteForwardWork exponent countConstants r x + Cresource) ^ Cresource) := by
    have hrq : r < q + 1 := Nat.lt_succ_of_le ((Nat.le_of_lt hr).trans (hdegree.trans hcutoff))
    have h := (Classical.choose_spec (exists_preparedFiniteForwardActualNativeBudget q Pdetect)).2
      ⟨r, hrq⟩ exponent Cdirect countConstants r true
      (G := G) hExponentTwo hx hg hs hBstruct hpnum hPchart hQstride
      hvariables hX hG Plate
    exact h.2.2.1
  exact preparedFiniteForwardResourceLayerInnerSourceProfile sampler q degree cutoff exponent Cprimitive Cslice
    Cdirect Cresource x gainLog stageLog Pmaster Plate rankThreshold
    hx hg hs hprimitive hdegree hExponent hCslice hresource hNative htags hlayers
    hvariables hsize hrank hsampling

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

noncomputable def preparedFiniteNestedSourceSliceExponent
    (m cutoff Cprimitive : ℕ) : ℕ :=
  1 + ∑ d : Fin (cutoff + 1), allocatedCandidateStageSliceExponent d.val m Cprimitive

noncomputable def preparedFiniteNestedSourceNativeExponent
    (m cutoff Cdirect : ℕ) : ℕ :=
  preparedFiniteForwardInnerSourceExponent Cdirect
    (preparedFiniteForwardActualNativeBudgetExponent m (preparedFiniteForwardDetectorPolynomial cutoff))

noncomputable def preparedFiniteNestedSourceExponent
    (m cutoff e Cprimitive Cdirect extra : ℕ) : ℕ :=
  2 + extra + preparedFiniteForwardFrontProfileExponent e +
    preparedCommonRadiusDensityCapNestedExponent m +
    preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive + 1 +
    ∑ d : Fin (cutoff + 1), allocatedCandidateForwardScheduleExponent d.val m Cprimitive
      (preparedFiniteNestedSourceNativeExponent m cutoff Cdirect) 2

theorem preparedFiniteNestedSourceSliceExponent_bounds (m cutoff Cprimitive : ℕ) :
    1 ≤ preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive ∧
    ∀ d ≤ cutoff, allocatedCandidateStageSliceExponent d m Cprimitive ≤
      preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive := by
  constructor
  · unfold preparedFiniteNestedSourceSliceExponent
    omega
  · intro d hd
    have hsum := Finset.single_le_sum
      (f := fun i : Fin (cutoff + 1) => allocatedCandidateStageSliceExponent i.val m Cprimitive)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨d, Nat.lt_succ_of_le hd⟩ : Fin (cutoff + 1)))
    unfold preparedFiniteNestedSourceSliceExponent
    exact hsum.trans (Nat.le_add_left _ _)

theorem preparedFiniteNestedSourceExponent_bounds
    (m cutoff e Cprimitive Cdirect extra A : ℕ)
    (hA : preparedFiniteNestedSourceExponent m cutoff e Cprimitive Cdirect extra ≤ A) :
    2 ≤ A ∧ extra ≤ A ∧ preparedFiniteForwardFrontProfileExponent e ≤ A ∧
    preparedCommonRadiusDensityCapNestedExponent m ≤ A ∧
    preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive + 1 ≤ A ∧
    ∀ d ≤ cutoff, allocatedCandidateForwardScheduleExponent d m Cprimitive
      (preparedFiniteNestedSourceNativeExponent m cutoff Cdirect) 2 ≤ A := by
  have hfields : 2 ≤ A ∧ extra ≤ A ∧ preparedFiniteForwardFrontProfileExponent e ≤ A ∧
      preparedCommonRadiusDensityCapNestedExponent m ≤ A ∧
      preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive + 1 ≤ A := by
    unfold preparedFiniteNestedSourceExponent at hA
    omega
  refine ⟨hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1,
    hfields.2.2.2.2, ?_⟩
  intro d hd
  have hsum := Finset.single_le_sum
    (f := fun i : Fin (cutoff + 1) => allocatedCandidateForwardScheduleExponent i.val m Cprimitive
      (preparedFiniteNestedSourceNativeExponent m cutoff Cdirect) 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨d, Nat.lt_succ_of_le hd⟩ : Fin (cutoff + 1)))
  change allocatedCandidateForwardScheduleExponent d m Cprimitive
    (preparedFiniteNestedSourceNativeExponent m cutoff Cdirect) 2 ≤ _ at hsum
  unfold preparedFiniteNestedSourceExponent at hA
  omega

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def preparedFiniteNestedResourceLayerSourceExponent
    (m q cutoff e Cprimitive Cdirect extra : ℕ) : ℕ :=
  2 + extra + preparedFiniteForwardFrontProfileExponent e +
    preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive + 1 +
    ∑ d : Fin (cutoff + 1), allocatedCandidateForwardScheduleExponent d.val m Cprimitive
      (preparedFiniteNestedSourceNativeExponent q cutoff Cdirect) 2

theorem preparedFiniteNestedResourceLayerSourceExponent_bounds
    (m q cutoff e Cprimitive Cdirect extra A : ℕ)
    (hA : preparedFiniteNestedResourceLayerSourceExponent
      m q cutoff e Cprimitive Cdirect extra ≤ A) :
    2 ≤ A ∧ extra ≤ A ∧ preparedFiniteForwardFrontProfileExponent e ≤ A ∧
    preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive + 1 ≤ A ∧
    ∀ d ≤ cutoff, allocatedCandidateForwardScheduleExponent d m Cprimitive
      (preparedFiniteForwardInnerSourceExponent Cdirect
        (preparedFiniteForwardActualNativeBudgetExponent q
          (preparedFiniteForwardDetectorPolynomial cutoff))) 2 ≤ A := by
  have hfields : 2 ≤ A ∧ extra ≤ A ∧ preparedFiniteForwardFrontProfileExponent e ≤ A ∧
      preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive + 1 ≤ A := by
    unfold preparedFiniteNestedResourceLayerSourceExponent at hA
    omega
  refine ⟨hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2, ?_⟩
  intro d hd
  have hsum := Finset.single_le_sum
    (f := fun i : Fin (cutoff + 1) => allocatedCandidateForwardScheduleExponent i.val m Cprimitive
      (preparedFiniteNestedSourceNativeExponent q cutoff Cdirect) 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨d, Nat.lt_succ_of_le hd⟩ : Fin (cutoff + 1)))
  change allocatedCandidateForwardScheduleExponent d m Cprimitive
    (preparedFiniteNestedSourceNativeExponent q cutoff Cdirect) 2 ≤ _ at hsum
  change allocatedCandidateForwardScheduleExponent d m Cprimitive
    (preparedFiniteNestedSourceNativeExponent q cutoff Cdirect) 2 ≤ A
  unfold preparedFiniteNestedResourceLayerSourceExponent at hA
  omega

theorem preparedFiniteNestedResourceLayerSourceSliceExponent_bounds
    (m cutoff Cprimitive : ℕ) :
    1 ≤ preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive ∧
    ∀ d ≤ cutoff, allocatedCandidateStageSliceExponent d m Cprimitive ≤
      preparedFiniteNestedSourceSliceExponent m cutoff Cprimitive :=
  preparedFiniteNestedSourceSliceExponent_bounds m cutoff Cprimitive

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

noncomputable def preparedFiniteNestedSourceMaster
    (m : ℕ) (G : Type) [Fintype G] (count nX : ℕ) (Pdetect : Polynomial ℕ)
    (A Cdirect : ℕ) (constants : ℕ → ℕ)
    (Bstruct pnum Qstride gainLog stageLog : ℝ)
    {outerDepth innerDepth cutoff : ℕ}
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) : ℝ :=
  let degree := preparedFiniteNestedForwardAllDegreeDegree k
  let u := preparedFiniteForwardPairedSourcePrecision A Cdirect constants
    (preparedFiniteNestedForwardAllDegreeStage k).val
    (preparedFiniteNestedForwardAllDegreeIsDirect k)
    (preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k) gainLog stageLog
  let pModel := preparedFiniteForwardWork A constants
    (preparedFiniteNestedForwardAllDegreeStage k).val
    (preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k)
  let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
  let D := allocatedComparisonDimension m pnum
  let pDetect := allocatedModelTestLog u pModel
  let gain := slicedDetectionGainLog degree
    (sampledSupportedSlicedDetectionConstant degree Pdetect) count
    pDetect pDetect (2 * u + 4 * pModel + 7)
  let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G (gain + pDetect + 4)
  let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
  let target := gain + 40 + coefficientErrorSpatialLog Pphysical
  let Eprofile := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
  let Prho := 2 * affineProfileInputEnvelope D
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ)
    Eprofile (pDetect + 2) + 2
  preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
    Pphysical u pModel Prho target gain

noncomputable def preparedFiniteNestedSourceNative
    (m : ℕ) (G : Type) [Fintype G] (count nX : ℕ) (Pdetect : Polynomial ℕ)
    (A Cdirect : ℕ) (constants : ℕ → ℕ)
    (Bstruct pnum Qstride gainLog stageLog Plate : ℝ)
    {outerDepth innerDepth cutoff : ℕ}
    (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) : ℝ :=
  (preparedModularGeneralDetectorResources
    (preparedModularGeneralDetectorConstants m
      (preparedFiniteNestedForwardAllDegreeDegree k))
    (preparedFiniteNestedForwardAllDegreeDegree k + 1)
    (preparedFiniteNestedSourceMaster m G count nX Pdetect A Cdirect constants
      Bstruct pnum Qstride gainLog stageLog k) Plate).nativeBudget

@[simp] theorem preparedFiniteNestedSourceMaster_front
    (m : ℕ) (G : Type) [Fintype G] (count nX : ℕ) (Pdetect : Polynomial ℕ)
    (A Cdirect : ℕ) (constants : ℕ → ℕ)
    (Bstruct pnum Qstride gainLog stageLog : ℝ)
    {outerDepth innerDepth cutoff : ℕ}
    (outer : Fin (outerDepth + 1)) (degree : Fin (cutoff + 1)) :
    preparedFiniteNestedSourceMaster m G count nX Pdetect A Cdirect constants
      Bstruct pnum Qstride gainLog stageLog
      (outer, (0 : Fin (innerDepth + 1)), degree, false) =
    preparedFiniteForwardActualFrontLocalMaster m G count nX Pdetect
      A Cdirect constants degree.val
      (candidateNestedForwardSeed A constants innerDepth outer.val Bstruct)
      gainLog stageLog Bstruct pnum Bstruct Qstride := rfl

@[simp] theorem preparedFiniteNestedSourceMaster_direct
    (m : ℕ) (G : Type) [Fintype G] (count nX : ℕ) (Pdetect : Polynomial ℕ)
    (A Cdirect : ℕ) (constants : ℕ → ℕ)
    (Bstruct pnum Qstride gainLog stageLog : ℝ)
    {outerDepth innerDepth cutoff : ℕ}
    (outer : Fin (outerDepth + 1)) (r : ℕ)
    (hrInner : r < innerDepth + 1) (hrDegree : r < cutoff + 1) :
    preparedFiniteNestedSourceMaster m G count nX Pdetect A Cdirect constants
      Bstruct pnum Qstride gainLog stageLog
      (outer, (⟨r, hrInner⟩ : Fin (innerDepth + 1)),
        (⟨r, hrDegree⟩ : Fin (cutoff + 1)), true) =
    preparedFiniteForwardActualLocalMaster m G count nX Pdetect
      A Cdirect constants r
      (candidateNestedForwardSeed A constants innerDepth outer.val Bstruct)
      gainLog stageLog Bstruct pnum Bstruct Qstride := rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffineCanonicalBackendBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def allocatedAffineResetHeightLog (p : ℝ) : ℝ := (p + 4) ^ 12

theorem allocatedAffineResetHeightLog_bounds {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ allocatedAffineResetHeightLog p ∧
      p ≤ allocatedAffineResetHeightLog p ∧
      (p + 4) ^ 11 ≤ allocatedAffineResetHeightLog p ∧
      (p + 3) ^ 7 ≤ allocatedAffineResetHeightLog p ∧
      (p + 2) ^ 4 ≤ allocatedAffineResetHeightLog p := by
  have hbase : 1 ≤ p + 4 := by linarith
  have hlinear : p + 4 ≤ (p + 4) ^ 12 := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (by norm_num : 1 ≤ 12)
  have h11 : (p + 4) ^ 11 ≤ (p + 4) ^ 12 :=
    pow_le_pow_right₀ hbase (by norm_num)
  have h7 : (p + 3) ^ 7 ≤ (p + 4) ^ 12 :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ p + 3)
      (by linarith : p + 3 ≤ p + 4) 7).trans
      (pow_le_pow_right₀ hbase (by norm_num))
  have h4 : (p + 2) ^ 4 ≤ (p + 4) ^ 12 :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ p + 2)
      (by linarith : p + 2 ≤ p + 4) 4).trans
      (pow_le_pow_right₀ hbase (by norm_num))
  dsimp only [allocatedAffineResetHeightLog]
  exact ⟨pow_nonneg (by linarith) _, (by linarith), h11, h7, h4⟩

theorem allocatedAffineResetHeightLog_exp_bounds {p : ℝ} (hp : 0 ≤ p) :
    1 ≤ Real.exp (allocatedAffineResetHeightLog p) ∧
      Real.exp p ≤ Real.exp (allocatedAffineResetHeightLog p) ∧
      Real.exp ((p + 4) ^ 11) ≤ Real.exp (allocatedAffineResetHeightLog p) ∧
      Real.exp ((p + 3) ^ 7) ≤ Real.exp (allocatedAffineResetHeightLog p) ∧
      Real.exp ((p + 2) ^ 4) ≤ Real.exp (allocatedAffineResetHeightLog p) := by
  obtain ⟨h0, hp', h11, h7, h4⟩ := allocatedAffineResetHeightLog_bounds hp
  exact ⟨Real.one_le_exp_iff.mpr h0, Real.exp_le_exp.mpr hp',
    Real.exp_le_exp.mpr h11, Real.exp_le_exp.mpr h7, Real.exp_le_exp.mpr h4⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open NilpotentLieFiltration

noncomputable def allocatedAffineResetRightLog (s : ℕ) (pFull : ℝ) : ℝ :=
  (pFull + allocatedEarlyAffineRightExponent (s + 1) 4) ^
    allocatedEarlyAffineRightExponent (s + 1) 4

noncomputable def allocatedAffineResetLeftLog (s : ℕ) (pFull : ℝ) : ℝ :=
  (pFull + allocatedEarlyAffineLeftExponent (s + 1) 4) ^
    allocatedEarlyAffineLeftExponent (s + 1) 4

noncomputable def allocatedAffineResetCompareLog (s : ℕ) (pNative : ℝ) : ℝ :=
  (pNative + allocatedAffineResetCompareExponent s) ^ allocatedAffineResetCompareExponent s

noncomputable def allocatedAffineResetMapBudget (s : ℕ) (p0 pFull : ℝ) : ℝ :=
  ordinaryImagePointwiseBudget (s + 1) (s + 1) p0 + allocatedAffineResetHeightLog p0 + 1 + p0 +
    allocatedAffineResetRightLog s pFull

noncomputable def allocatedAffineCanonicalNativeBudget (s : ℕ) (p0 pFull : ℝ) : ℝ :=
  allocatedAffineResetNativeBudget s pFull (allocatedAffineResetMapBudget s p0 pFull) p0

noncomputable def allocatedAffineCanonicalBudget (s : ℕ) (p0 pFull : ℝ) : ℝ :=
  p0 + pFull + allocatedAffineResetMapBudget s p0 pFull +
    allocatedAffineCanonicalNativeBudget s p0 pFull +
    allocatedAffineResetLogBudget s (allocatedAffineCanonicalNativeBudget s p0 pFull) +
    allocatedAffineResetCompareLog s (allocatedAffineCanonicalNativeBudget s p0 pFull) +
    allocatedAffineResetLeftLog s pFull + (s + 2 : ℕ)

structure AllocatedAffineResetMapBudgetBounds (s : ℕ) (p0 pFull : ℝ) : Prop where
  nonnegative : 0 ≤ allocatedAffineResetMapBudget s p0 pFull
  input : p0 ≤ allocatedAffineResetMapBudget s p0 pFull
  pointwise : ordinaryImagePointwiseBudget (s + 1) (s + 1) p0 ≤
    allocatedAffineResetMapBudget s p0 pFull
  height : allocatedAffineResetHeightLog p0 + 1 ≤ allocatedAffineResetMapBudget s p0 pFull
  denominatorLog : p0 + allocatedAffineResetRightLog s pFull ≤
    allocatedAffineResetMapBudget s p0 pFull

theorem allocatedAffineResetMapBudget_bounds (s : ℕ) {p0 pFull : ℝ}
    (hp0 : 0 ≤ p0) (hFull : 0 ≤ pFull) :
    AllocatedAffineResetMapBudgetBounds s p0 pFull := by
  have hsection : 0 ≤ ordinaryImagePointwiseBudget (s + 1) (s + 1) p0 :=
    hp0.trans (ordinaryImagePointwiseBudget_ge (s + 1) (s + 1) hp0)
  have hheight : 0 ≤ allocatedAffineResetHeightLog p0 := by
    unfold allocatedAffineResetHeightLog
    positivity
  have hright : 0 ≤ allocatedAffineResetRightLog s pFull := by
    unfold allocatedAffineResetRightLog
    positivity
  constructor <;> dsimp only [allocatedAffineResetMapBudget] <;> linarith

theorem allocatedAffineResetMapBudget_denominator (s : ℕ) {p0 pFull : ℝ}
    (hp0 : 0 ≤ p0) (hFull : 0 ≤ pFull) {l n : ℕ}
    (hl : (l : ℝ) ≤ Real.exp p0)
    (hn : (n : ℝ) ≤ Real.exp (allocatedAffineResetRightLog s pFull)) :
    ((l * n : ℕ) : ℝ) ≤ Real.exp (allocatedAffineResetMapBudget s p0 pFull) := by
  rw [Nat.cast_mul]
  calc
    (l : ℝ) * n ≤ Real.exp p0 * Real.exp (allocatedAffineResetRightLog s pFull) :=
      mul_le_mul hl hn (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (p0 + allocatedAffineResetRightLog s pFull) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (allocatedAffineResetMapBudget_bounds s hp0 hFull).denominatorLog

theorem allocatedAffineResetLogBudget_nonnegative (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ allocatedAffineResetLogBudget s p := by
  unfold allocatedAffineResetLogBudget markedNativeLiftInput fullMarkedNativeInput
    pointwiseFastSectionInput
  positivity

structure AllocatedAffineCanonicalBudgetBounds (s : ℕ) (p0 pFull : ℝ) : Prop where
  nonnegative : 0 ≤ allocatedAffineCanonicalBudget s p0 pFull
  map_nonnegative : 0 ≤ allocatedAffineResetMapBudget s p0 pFull
  native_nonnegative : 0 ≤ allocatedAffineCanonicalNativeBudget s p0 pFull
  input : p0 ≤ allocatedAffineCanonicalBudget s p0 pFull
  full : pFull ≤ allocatedAffineCanonicalBudget s p0 pFull
  map : allocatedAffineResetMapBudget s p0 pFull ≤ allocatedAffineCanonicalBudget s p0 pFull
  native : allocatedAffineCanonicalNativeBudget s p0 pFull ≤ allocatedAffineCanonicalBudget s p0 pFull
  native_input : p0 ≤ allocatedAffineCanonicalNativeBudget s p0 pFull
  native_full : pFull ≤ allocatedAffineCanonicalNativeBudget s p0 pFull
  native_map : allocatedAffineResetMapBudget s p0 pFull ≤ allocatedAffineCanonicalNativeBudget s p0 pFull
  reset : allocatedAffineResetLogBudget s (allocatedAffineCanonicalNativeBudget s p0 pFull) ≤
    allocatedAffineCanonicalBudget s p0 pFull
  compare : allocatedAffineResetCompareLog s (allocatedAffineCanonicalNativeBudget s p0 pFull) ≤
    allocatedAffineCanonicalBudget s p0 pFull
  physical : allocatedAffineResetLeftLog s pFull ≤ allocatedAffineCanonicalBudget s p0 pFull
  interpolation_log : p0 + (s + 2 : ℕ) ≤ allocatedAffineCanonicalBudget s p0 pFull

theorem allocatedAffineCanonicalBudget_bounds (s : ℕ) {p0 pFull : ℝ}
    (hp0 : 0 ≤ p0) (hFull : 0 ≤ pFull) :
    AllocatedAffineCanonicalBudgetBounds s p0 pFull := by
  have hm := allocatedAffineResetMapBudget_bounds s hp0 hFull
  obtain ⟨hn, hnf, hnm, hnq, hnl, hn4, hn3⟩ :=
    affineResetNativeBudget_bounds (allocatedEarlyAffineLeftExponent (s + 1) 4)
      hFull hm.nonnegative (q := p0)
  change 0 ≤ allocatedAffineCanonicalNativeBudget s p0 pFull at hn
  change pFull ≤ allocatedAffineCanonicalNativeBudget s p0 pFull at hnf
  change allocatedAffineResetMapBudget s p0 pFull ≤
    allocatedAffineCanonicalNativeBudget s p0 pFull at hnm
  change p0 ≤ allocatedAffineCanonicalNativeBudget s p0 pFull at hnq
  have hreset := allocatedAffineResetLogBudget_nonnegative s hn
  have hcompare : 0 ≤ allocatedAffineResetCompareLog s
      (allocatedAffineCanonicalNativeBudget s p0 pFull) := by
    unfold allocatedAffineResetCompareLog
    positivity
  have hleft : 0 ≤ allocatedAffineResetLeftLog s pFull := by
    unfold allocatedAffineResetLeftLog
    positivity
  have hs : (0 : ℝ) ≤ (s + 2 : ℕ) := Nat.cast_nonneg _
  constructor
  · dsimp only [allocatedAffineCanonicalBudget]; linarith [hm.nonnegative]
  · exact hm.nonnegative
  · exact hn
  · dsimp only [allocatedAffineCanonicalBudget]; linarith [hm.nonnegative]
  · dsimp only [allocatedAffineCanonicalBudget]; linarith [hm.nonnegative]
  · dsimp only [allocatedAffineCanonicalBudget]; linarith
  · dsimp only [allocatedAffineCanonicalBudget]; linarith [hm.nonnegative]
  · exact hnq
  · exact hnf
  · exact hnm
  · dsimp only [allocatedAffineCanonicalBudget]; linarith [hm.nonnegative]
  · dsimp only [allocatedAffineCanonicalBudget]; linarith [hm.nonnegative]
  · dsimp only [allocatedAffineCanonicalBudget]; linarith [hm.nonnegative]
  · dsimp only [allocatedAffineCanonicalBudget]; linarith [hm.nonnegative]

structure AllocatedAffineCanonicalExpBounds (s : ℕ) (p0 pFull : ℝ) : Prop where
  map_absorption : Real.exp ((allocatedAffineResetMapBudget s p0 pFull + 2) ^ 4) ≤
    Real.exp (allocatedAffineCanonicalNativeBudget s p0 pFull)
  physical_absorption : Real.exp (allocatedAffineResetLeftLog s pFull) ≤
    Real.exp ((allocatedAffineCanonicalNativeBudget s p0 pFull + 2) ^ (1 : ℕ))
  original_absorption : Real.exp p0 ≤
    Real.exp ((allocatedAffineCanonicalNativeBudget s p0 pFull + 2) ^ (1 : ℕ))
  mapped_absorption : Real.exp ((allocatedAffineResetMapBudget s p0 pFull + 2) ^ 3 + p0) ≤
    Real.exp ((allocatedAffineCanonicalNativeBudget s p0 pFull + 2) ^ (1 : ℕ))
  compare_cutoff : Real.exp
      (allocatedAffineResetCompareLog s (allocatedAffineCanonicalNativeBudget s p0 pFull)) ≤
    Real.exp (candidatePrimitiveFreezingCutoff s 1 (allocatedAffineCanonicalBudget s p0 pFull))
  cost_cutoff : ∀ cost : ℝ, cost ≤ p0 → Real.exp cost ≤
    Real.exp (candidatePrimitiveFreezingCutoff s 1 (allocatedAffineCanonicalBudget s p0 pFull))
  interpolation : ∀ cost : ℝ, cost ≤ p0 → Real.exp cost * (s + 2 : ℕ) ≤
    Real.exp (candidatePrimitiveFreezingCutoff s 1 (allocatedAffineCanonicalBudget s p0 pFull))

theorem allocatedAffineCanonicalBudget_exp_bounds (s : ℕ) {p0 pFull : ℝ}
    (hp0 : 0 ≤ p0) (hFull : 0 ≤ pFull) :
    AllocatedAffineCanonicalExpBounds s p0 pFull := by
  have hb := allocatedAffineCanonicalBudget_bounds s hp0 hFull
  obtain ⟨_, _, _, hm, hf, hq, hmq⟩ :=
    allocatedAffineResetNativeBudget_exp_bounds s hFull hb.map_nonnegative (q := p0)
  have hcut := candidatePrimitiveFreezingCutoff_ge_input s 1 hb.nonnegative
  refine ⟨hm, hf, hq, hmq, Real.exp_le_exp.mpr (hb.compare.trans hcut), ?_, ?_⟩
  · intro cost hcost
    exact Real.exp_le_exp.mpr ((hcost.trans hb.input).trans hcut)
  · intro cost hcost
    have hs : ((s + 2 : ℕ) : ℝ) ≤ Real.exp (s + 2 : ℕ) := by
      linarith [Real.add_one_le_exp ((s + 2 : ℕ) : ℝ)]
    calc
      Real.exp cost * (s + 2 : ℕ) ≤ Real.exp cost * Real.exp (s + 2 : ℕ) :=
        mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = Real.exp (cost + (s + 2 : ℕ)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr
        ((add_le_add hcost le_rfl).trans (hb.interpolation_log.trans hcut))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open NilpotentLieFiltration

theorem allocatedAffineCanonicalBudget_le_diagonal (s : ℕ) {p0 pFull B : ℝ}
    (hp0 : 0 ≤ p0) (hFull : 0 ≤ pFull) (hp0B : p0 ≤ B) (hFullB : pFull ≤ B) :
    allocatedAffineCanonicalBudget s p0 pFull ≤ allocatedAffineCanonicalBudget s B B := by
  have hB : 0 ≤ B := hp0.trans hp0B
  have hmap0 := (allocatedAffineResetMapBudget_bounds s hp0 hFull).nonnegative
  have hnative0 := (allocatedAffineCanonicalBudget_bounds s hp0 hFull).native_nonnegative
  have hpoint : ordinaryImagePointwiseBudget (s + 1) (s + 1) p0 ≤
      ordinaryImagePointwiseBudget (s + 1) (s + 1) B := by
    unfold ordinaryImagePointwiseBudget pointwiseFastSectionInput
    gcongr
  have hmap : allocatedAffineResetMapBudget s p0 pFull ≤
      allocatedAffineResetMapBudget s B B := by
    unfold allocatedAffineResetMapBudget allocatedAffineResetHeightLog allocatedAffineResetRightLog
    gcongr
  have hnative : allocatedAffineCanonicalNativeBudget s p0 pFull ≤
      allocatedAffineCanonicalNativeBudget s B B := by
    unfold allocatedAffineCanonicalNativeBudget allocatedAffineResetNativeBudget affineResetNativeBudget
    gcongr
  have hreset : allocatedAffineResetLogBudget s (allocatedAffineCanonicalNativeBudget s p0 pFull) ≤
      allocatedAffineResetLogBudget s (allocatedAffineCanonicalNativeBudget s B B) := by
    unfold allocatedAffineResetLogBudget markedNativeLiftInput fullMarkedNativeInput
      pointwiseFastSectionInput
    gcongr
  have hcompare : allocatedAffineResetCompareLog s (allocatedAffineCanonicalNativeBudget s p0 pFull) ≤
      allocatedAffineResetCompareLog s (allocatedAffineCanonicalNativeBudget s B B) := by
    unfold allocatedAffineResetCompareLog
    gcongr
  have hleft : allocatedAffineResetLeftLog s pFull ≤ allocatedAffineResetLeftLog s B := by
    unfold allocatedAffineResetLeftLog
    gcongr
  unfold allocatedAffineCanonicalBudget
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open NilpotentLieFiltration

private noncomputable def canonicalSectionPolynomial (s : ℕ) (P : Polynomial ℕ) : Polynomial ℕ :=
  2 * (P + Polynomial.C (s + 3)) ^ (s + 3) +
    ((P + Polynomial.C (s + 3)) ^ (s + 3)) ^ 2 + P

noncomputable def allocatedAffineCanonicalBudgetPolynomial (s : ℕ) : Polynomial ℕ :=
  let X := Polynomial.X
  let sectionPoly := canonicalSectionPolynomial (s + 1) X
  let right := (X + Polynomial.C (allocatedEarlyAffineRightExponent (s + 1) 4)) ^
    allocatedEarlyAffineRightExponent (s + 1) 4
  let left := (X + Polynomial.C (allocatedEarlyAffineLeftExponent (s + 1) 4)) ^
    allocatedEarlyAffineLeftExponent (s + 1) 4
  let map := sectionPoly + sectionPoly + (X + 2) ^ 5 + (X + 4) ^ 12 + 1 + X + right
  let native := X + map + X + left + (map + 2) ^ 4
  let nativeSection := canonicalSectionPolynomial (s + 1) native
  let full := (nativeSection + Polynomial.C (allocatedAffineResetFactorExponent s)) ^
      allocatedAffineResetFactorExponent s + (native + 2) ^ 1 + nativeSection
  let reset := ((full + 2) ^ 11 + full + Polynomial.C (allocatedAffineResetLiftExponent s)) ^
    allocatedAffineResetLiftExponent s
  X + X + map + native + reset +
    (native + Polynomial.C (allocatedAffineResetCompareExponent s)) ^
      allocatedAffineResetCompareExponent s + left + Polynomial.C (s + 2)

theorem allocatedAffineCanonicalBudgetPolynomial_eval (s : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (allocatedAffineCanonicalBudgetPolynomial s).eval₂ (Nat.castRingHom ℝ) B =
      allocatedAffineCanonicalBudget s B B := by
  simp only [allocatedAffineCanonicalBudgetPolynomial, canonicalSectionPolynomial,
    allocatedAffineCanonicalBudget, allocatedAffineResetMapBudget,
    allocatedAffineCanonicalNativeBudget, allocatedAffineResetNativeBudget,
    affineResetNativeBudget, allocatedAffineResetRightLog, allocatedAffineResetLeftLog,
    allocatedAffineResetCompareLog, allocatedAffineResetLogBudget,
    ordinaryImagePointwiseBudget, allocatedAffineResetHeightLog,
    markedNativeLiftInput, fullMarkedNativeInput, pointwiseFastSectionInput,
    max_eq_left hB, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_one, Nat.coe_castRingHom,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]

noncomputable def allocatedAffineCanonicalBackendPolynomial (s : ℕ) : Polynomial ℕ :=
  let P := allocatedAffineCanonicalBudgetPolynomial s
  P + 12 * (P + Polynomial.C (candidatePrimitivePhysicalBudgetExponent s 1)) ^
    candidatePrimitivePhysicalBudgetExponent s 1 + 32

theorem allocatedAffineCanonicalBackendPolynomial_eval (s : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    (allocatedAffineCanonicalBackendPolynomial s).eval₂ (Nat.castRingHom ℝ) B =
      allocatedAffineCanonicalBudget s B B +
        finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
          (allocatedAffineCanonicalBudget s B B) := by
  simp only [allocatedAffineCanonicalBackendPolynomial, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
    Polynomial.eval₂_ofNat, Nat.coe_castRingHom, allocatedAffineCanonicalBudgetPolynomial_eval s hB,
    finiteFreezingRecursiveParameter]
  ring

private theorem power_le_recursiveParameter (C : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (p + C) ^ C ≤ finiteFreezingRecursiveParameter C p := by
  have hpow : 0 ≤ (p + C) ^ C := pow_nonneg (by positivity) _
  unfold finiteFreezingRecursiveParameter
  linarith only [hpow]

theorem allocatedAffineCanonical_cutoffCost_le_recursive (s : ℕ) {p0 pFull : ℝ}
    (hp0 : 0 ≤ p0) (hFull : 0 ≤ pFull) :
    candidateSideCutoffCost
      (Real.exp (candidatePrimitiveFreezingCutoff s 1
        (allocatedAffineCanonicalBudget s p0 pFull))) ≤
      finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
        (allocatedAffineCanonicalBudget s p0 pFull) := by
  have hp := (allocatedAffineCanonicalBudget_bounds s hp0 hFull).nonnegative
  exact ((candidatePrimitiveFreezingCutoff_integer_cost s 1 hp).trans
    (candidatePrimitiveFreezingCutoff_add_two_le_budget s 1 hp)).trans
      (power_le_recursiveParameter _ hp)

structure AllocatedAffineCanonicalBackendBounds (s : ℕ) (p0 pFull upper : ℝ) : Prop where
  canonical : allocatedAffineCanonicalBudget s p0 pFull ≤ upper
  recursive : finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
    (allocatedAffineCanonicalBudget s p0 pFull) ≤ upper
  cutoff : candidatePrimitiveFreezingCutoff s 1
    (allocatedAffineCanonicalBudget s p0 pFull) ≤ upper
  cutoff_cost : candidateSideCutoffCost
    (Real.exp (candidatePrimitiveFreezingCutoff s 1
      (allocatedAffineCanonicalBudget s p0 pFull))) ≤ upper

theorem allocatedAffineCanonicalBackendPolynomial_bounds (s : ℕ) {p0 pFull B : ℝ}
    (hp0 : 0 ≤ p0) (hFull : 0 ≤ pFull) (hp0B : p0 ≤ B) (hFullB : pFull ≤ B) :
    AllocatedAffineCanonicalBackendBounds s p0 pFull
      ((allocatedAffineCanonicalBackendPolynomial s).eval₂ (Nat.castRingHom ℝ) B) := by
  have hB := hp0.trans hp0B
  have hp := (allocatedAffineCanonicalBudget_bounds s hp0 hFull).nonnegative
  have hd := (allocatedAffineCanonicalBudget_bounds s hB hB).nonnegative
  have hdiag := allocatedAffineCanonicalBudget_le_diagonal s hp0 hFull hp0B hFullB
  have hrec :
      finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
        (allocatedAffineCanonicalBudget s p0 pFull) ≤
      finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
        (allocatedAffineCanonicalBudget s B B) := by
    unfold finiteFreezingRecursiveParameter
    gcongr
  have hrec0 : 0 ≤
      finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
        (allocatedAffineCanonicalBudget s B B) := by
    unfold finiteFreezingRecursiveParameter
    positivity
  have hrecUpper :
      finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
        (allocatedAffineCanonicalBudget s p0 pFull) ≤
      (allocatedAffineCanonicalBackendPolynomial s).eval₂ (Nat.castRingHom ℝ) B := by
    rw [allocatedAffineCanonicalBackendPolynomial_eval s hB]
    linarith only [hrec, hd]
  constructor
  · rw [allocatedAffineCanonicalBackendPolynomial_eval s hB]
    linarith only [hdiag, hrec0]
  · exact hrecUpper
  · exact ((candidatePrimitiveFreezingCutoff_le_budget s 1 hp).trans
      (power_le_recursiveParameter _ hp)).trans hrecUpper
  · exact (allocatedAffineCanonical_cutoffCost_le_recursive s hp0 hFull).trans hrecUpper

theorem exists_allocatedAffineCanonicalBackend_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (B p0 pFull : ℝ),
      0 ≤ p0 → 0 ≤ pFull → p0 ≤ B → pFull ≤ B →
      AllocatedAffineCanonicalBackendBounds s p0 pFull ((B + C) ^ C) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_natPolynomial_eval_budget (allocatedAffineCanonicalBackendPolynomial s)
  refine ⟨C, hC, ?_⟩
  intro B p0 pFull hp0 hFull hp0B hFullB
  have hb := allocatedAffineCanonicalBackendPolynomial_bounds s hp0 hFull hp0B hFullB
  have hpoly := hbound B (hp0.trans hp0B)
  exact ⟨hb.canonical.trans hpoly, hb.recursive.trans hpoly,
    hb.cutoff.trans hpoly, hb.cutoff_cost.trans hpoly⟩

noncomputable def allocatedAffineCanonicalBackendExponent (s : ℕ) : ℕ :=
  (exists_allocatedAffineCanonicalBackend_budget s).choose

theorem allocatedAffineCanonicalBackendExponent_ge_two (s : ℕ) :
    2 ≤ allocatedAffineCanonicalBackendExponent s :=
  (exists_allocatedAffineCanonicalBackend_budget s).choose_spec.1

theorem allocatedAffineCanonicalBackend_bounds (s : ℕ) {B p0 pFull : ℝ}
    (hp0 : 0 ≤ p0) (hFull : 0 ≤ pFull) (hp0B : p0 ≤ B) (hFullB : pFull ≤ B) :
    AllocatedAffineCanonicalBackendBounds s p0 pFull
      ((B + allocatedAffineCanonicalBackendExponent s) ^
        allocatedAffineCanonicalBackendExponent s) :=
  (exists_allocatedAffineCanonicalBackend_budget s).choose_spec.2 B p0 pFull
    hp0 hFull hp0B hFullB

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateRoundedThresholdSuccessor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem

variable {L M : Type} {nMarkedBasis : ℕ} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d f nD nF : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P₀ : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P₀.productive, (P₀.chart z).keep = keep)

variable (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {e : ℕ}
    (c : Basis (Fin nMarkedBasis) ℚ M)
    (ν : Fin nMarkedBasis → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {g : (Fmark.filtration.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group}
    {EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
    (factors : GlobalMarkedNativeFactors Fmark.filtration c ν hF (fullTaggedVariableWeight J)
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)) g EF RF)
    {slow : ℝ} {denominator : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily
      Fmark φ hφ P₀ keep hkeep W factors slow denominator)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))

include hσ1 H hH hchart hsmall hp

set_option maxHeartbeats 950000 in
theorem conclusion_of_roundedThreshold_nativeReset_degreeRule
    {densityCost p massLog : ℝ}
    (a : ℕ) (hp0 : 0 ≤ p)
    (hDNative : D.GeometryComplexityLE p)
    (hRetainedCount : (Fintype.card { i : LayerSamplerVariables G I n B // keep i } : ℝ) ≤ p)
    (hMarkedDimension : (nMarkedBasis : ℝ) ≤ p)
    (hSectionMapHeight : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p)
    (hdenominatorPos : 0 < denominator)
    (hdenominatorBound : (denominator : ℝ) ≤ Real.exp p)
    (hSlowBound : slow ≤ Real.exp ((p + 2) ^ a))
    (hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c (fun _ : { i : LayerSamplerVariables G I n B // keep i } => 1)
      (fun i : { i : LayerSamplerVariables G I n B // keep i } => (A.sides i.val : ℝ)) slow (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) (integerSampledRealChart ((P₀.withKeep keep hkeep).chart z).integerChart) ((P₀.withKeep keep hkeep).chart z).integerChart_support factors.left))
    (hgrid : Fmark.filtration.PolynomialRationalGrid c
      (fullTaggedVariableWeight (X := X) J) denominator factors.right)
    (hdensity : ∀ z : (P₀.withKeep keep hkeep).productive,
      IsDenseCommonStrideBox
        (fun i : ((P₀.withKeep keep hkeep).chart z).Variables => A.sides i.val)
        densityCost ((P₀.withKeep keep hkeep).chart z).slice.integerPoints)
    (hside : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp (candidatePrimitiveFreezingCutoff s a p) ≤ (A.sides i.val : ℝ))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ candidatePrimitiveFreezingCutoff s a p + 2) (hdensityInput : densityCost ≤ p)
    (hmassLog : massLog ≤ p) (hmassInput : Real.exp (-massLog) ≤ massThreshold)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (ℓ : ℝ≥0)
    (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hmarkedPhysicalLeft : ∀ x ∈ integerBox N, ∀ i,
      |(c.baseChange ℝ).repr
        (Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          ((P₀.withKeep keep hkeep).physicalIntegerPoint x) reset.leftMark).coord i| ≤ Real.exp p)
    (hOriginalLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hFGeo : Fmark.GeometryComplexityLE p)
    {Generator : Type} [Fintype Generator]
    (generators : Generator → D.filtration.AssociatedGraded)
    (hspan : span ℚ (Set.range generators) = W.toSubmodule)
    (hgeneratorCount : (Fintype.card Generator : ℝ) ≤ p)
    (hmarkedBasis : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p)
    (hmarkHeight : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p)
    (hgeneratorHeight : ∀ i j,
      rationalLogHeight ((D.filtration.associatedGradedBasis D.basis dw hdb).repr (generators i) j) ≤ p)
    (htopKernel : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0)
    (hOriginalNet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y, ‖observable x y - observable (oc i).val y‖ ≤ η)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      (finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s a) p) outputCost) :
    Nonempty (P₀.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  classical
  let C := candidatePrimitivePhysicalBudgetExponent s a
  let pGeo := candidatePrimitivePhysicalGeometryParameter s a p
  let Cfree := RationalFilteredNilmanifold.nativeMarkedFreezingExponent (s + 1) a
  have hC : 2 ≤ C := candidatePrimitivePhysicalBudgetExponent_ge_two s a
  have bounds := candidatePrimitivePhysicalScalarBounds s a hp0
  have hpBudget : p ≤ (p + C) ^ C := candidatePrimitivePhysical_input_budget s a hp0
  have hfreezeBudget : (p + Cfree) ^ Cfree ≤ (p + C) ^ C :=
    candidatePrimitivePhysical_freezing_budget s a hp0
  have hfloor : ∀ i : { i : LayerSamplerVariables G I n B // keep i },
      Real.exp densityCost * max 2 (2 * Real.exp ((p + Cfree) ^ Cfree) *
        max 1 (Real.exp ((p + Cfree) ^ Cfree))) ≤ (A.sides i.val : ℝ) := by
    intro i
    exact candidatePrimitiveFreezingCutoff_floor s a hp0 hdensityInput (hside i)
  have hpOuter := (RationalFilteredNilmanifold.nativeMarkedFreezingPhysicalParameter_bounds
    hp0 Cfree).1
  have hnet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((pGeo + Real.log (1 / η) + e) ^ e) ∧
      ∃ oc : Fin n → {x : X → ℤ // x ∈ integerBox N},
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (oc i).val y‖ ≤ η := by
    intro η hη hη1
    obtain ⟨count, hcount, centers, hcenters⟩ := hOriginalNet η hη hη1
    refine ⟨count, hcount.trans (Real.exp_le_exp.mpr ?_), centers, hcenters⟩
    have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη).mpr hη1)
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add (add_le_add (show p ≤ pGeo from bounds.input_geometry)
        (le_refl (Real.log (1 / η)))) (le_refl (e : ℝ))) e
  exact P₀.conclusion_of_generatedFreezing_nativeReset_degreeRule Fmark φ hφ keep hkeep W
    c ν hF factors reset hσ1 H hH hchart hsmall hp a C hp0 hC
    hDNative hRetainedCount hMarkedDimension hSectionMapHeight
    hdenominatorPos hdenominatorBound hSlowBound hslowMark hgrid hdensity hfloor
    hweight hscoreInput
    (hcostInput.trans (candidatePrimitiveFreezingCutoff_add_two_le_budget s a hp0))
    (hdensityInput.trans hpBudget)
    hfreezeBudget (hmassLog.trans hpBudget) hmassInput dw hdb hW hsurj hξ1 ℓ
    bounds.geometry_one bounds.input_geometry bounds.geometry_recursive bounds.covered_recursive hℓ
    (fun x hx i => (hmarkedPhysicalLeft x hx i).trans (Real.exp_le_exp.mpr hpOuter))
    bounds.physical_geometry bounds.right_geometry hOriginalLip hpositive
    (hFGeo.mono Fmark bounds.input_geometry) generators hspan
    (hgeneratorCount.trans bounds.input_geometry)
    (fun i j => (hmarkedBasis i j).trans bounds.input_geometry)
    (fun i j => (hmarkHeight i j).trans bounds.input_geometry)
    (fun i j => (hgeneratorHeight i j).trans bounds.input_geometry)
    htopKernel hnet outputCost lowerIH

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteNestedFrontNativeBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSampler.FrontSourceProfile

variable {degree e : ℕ} {p : ℝ} (source : A.FrontSourceProfile degree p e)

noncomputable def familyCap : ℝ :=
  p + AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) +
    source.u + source.pModel + source.nativeBudget + (m : ℝ) +
    Fintype.card (LayerSamplerVariables G I n B) + 3

noncomputable def familyParameter : ℝ := candidateFrontFamilyParameter source.familyCap

theorem familyCap_bounds (hp : 0 ≤ p) :
    0 ≤ source.familyCap ∧ p ≤ source.familyCap ∧
    AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) ≤
      source.familyCap ∧
    source.u ≤ source.familyCap ∧ source.pModel ≤ source.familyCap ∧
    source.nativeBudget ≤ source.familyCap ∧ (m : ℝ) ≤ source.familyCap ∧
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ source.familyCap ∧
    3 ≤ source.familyCap := by
  have hq := AllocatedExternalCandidateProblem.positiveKernelPreparationParameter_nonneg
    (show 0 ≤ 2 * p by positivity)
  have hu := source.u_nonneg
  have hmodel := source.model_nonneg
  have hnative := source.native_nonneg
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hvariables : (0 : ℝ) ≤ Fintype.card (LayerSamplerVariables G I n B) :=
    Nat.cast_nonneg _
  dsimp only [familyCap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hp, hq, hu, hmodel, hnative, hm, hvariables]

structure FamilyBudget : Prop where
  hpFamily : 0 ≤ source.familyParameter
  cost : p ≤ source.familyParameter
  projection : AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) ≤
    source.familyParameter
  native : max source.nativeBudget 3 ≤ source.familyParameter
  period : 2 * max source.nativeBudget 3 ≤ source.familyParameter
  variation : Real.exp (max source.nativeBudget 3) *
    (1 + (m : ℝ) * (((m + 1 : ℕ) : ℝ) *
      ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m)) ≤
        Real.exp source.familyParameter
  keepCard : ∀ keep : LayerSamplerVariables G I n B → Prop,
    (Fintype.card {i // keep i} : ℝ) ≤ source.familyParameter

theorem familyBudget (hp : 0 ≤ p) : source.FamilyBudget := by
  obtain ⟨hcap, hpCap, hqCap, _, _, hnCap, hmCap, hvCap, _⟩ := source.familyCap_bounds hp
  obtain ⟨hf0, hcf, hperiod, hvariation⟩ := candidateFrontFamilyBounds source.familyCap
    source.nativeBudget m (Fintype.card (LayerSamplerVariables G I n B))
    hcap hnCap hmCap hvCap
  refine ⟨hf0, hpCap.trans hcf, hqCap.trans hcf, ?_, hperiod, hvariation, ?_⟩
  · exact (by linarith [le_max_right source.nativeBudget (3 : ℝ)] :
      max source.nativeBudget 3 ≤ 2 * max source.nativeBudget 3).trans hperiod
  · intro keep
    have hcard : Fintype.card {i // keep i} ≤
        Fintype.card (LayerSamplerVariables G I n B) := Fintype.card_subtype_le _
    exact (Nat.cast_le.mpr hcard).trans (hvCap.trans hcf)

end AllocatedExternalCandidateSampler.FrontSourceProfile
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSampler.FrontSourceProfile

variable {degree e : ℕ} {p : ℝ} (source : A.FrontSourceProfile degree p e)

noncomputable def frontModelBudget : ℝ :=
  max (max source.nativeBudget 3) (2 * source.u + 4 * source.pModel + 20)

noncomputable def frontTermLog : ℝ :=
  2 * source.frontModelBudget + 2 * source.u + 4 * source.pModel + 34

noncomputable def frontCorrelationLoss : ℝ :=
  AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) +
    AllocatedExternalCandidateProblem.positiveKernelPreparationBinLog (2 * p) e +
    (source.frontModelBudget + 2) + 4

noncomputable def frontRawMassLoss : ℝ :=
  2 * p + AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) +
    p * (AllocatedExternalCandidateProblem.positiveKernelPreparationBinLog (2 * p) e +
      source.frontTermLog) + 2

structure LossBudget : Prop where
  projection_nonneg :
    0 ≤ AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p)
  bin_nonneg : 0 ≤ AllocatedExternalCandidateProblem.positiveKernelPreparationBinLog (2 * p) e
  bin_le_u : AllocatedExternalCandidateProblem.positiveKernelPreparationBinLog (2 * p) e ≤ source.u
  model_nonneg : 0 ≤ source.frontModelBudget
  model_bound : source.frontModelBudget ≤ 6 * source.familyCap + 20
  term_bound : source.frontTermLog ≤ 18 * source.familyCap + 74
  localPrecision : AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) ≤
    source.familyParameter
  correlation_nonneg : 0 ≤ source.frontCorrelationLoss
  correlation : source.frontCorrelationLoss ≤ source.familyParameter
  rawMass_nonneg : 0 ≤ source.frontRawMassLoss
  rawMass : source.frontRawMassLoss ≤ source.familyParameter

theorem lossBudget (hp : 0 ≤ p) : source.LossBudget := by
  have hp2 : 0 ≤ 2 * p := by positivity
  have hq := AllocatedExternalCandidateProblem.positiveKernelPreparationParameter_nonneg hp2
  have hbin := AllocatedExternalCandidateProblem.positiveKernelPreparationBinLog_nonneg hp2 e
  have hmarkov := source.markov_precision
  unfold AllocatedExternalCandidateProblem.positiveKernelMarkovPrecisionParameter at hmarkov
  have hbinU : AllocatedExternalCandidateProblem.positiveKernelPreparationBinLog (2 * p) e ≤
      source.u := by linarith only [hmarkov, hp, hq, hbin]
  obtain ⟨_, hpCap, hqCap, huCap, hmodelCap, hnativeCap, _, _, hcap⟩ :=
    source.familyCap_bounds hp
  obtain ⟨hQ0, hQ, hr0, hr, hM0, hM⟩ := candidateFrontSourceLossBounds
    source.familyCap p
    (AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p))
    source.u source.pModel source.nativeBudget
    (AllocatedExternalCandidateProblem.positiveKernelPreparationBinLog (2 * p) e)
    hcap hp hq source.u_nonneg source.model_nonneg source.native_nonneg hbin
    hpCap hqCap huCap hmodelCap hnativeCap hbinU
  refine ⟨hq, hbin, hbinU, hQ0, hQ, ?_, (source.familyBudget hp).projection,
    ?_, ?_, hM0, hM⟩
  · dsimp only [frontTermLog, frontModelBudget]
    linarith only [hQ, huCap, hmodelCap]
  · dsimp only [frontCorrelationLoss, frontModelBudget]
    linarith only [hr0]
  · change _ ≤ candidateFrontFamilyParameter source.familyCap
    dsimp only [frontCorrelationLoss, frontModelBudget, candidateFrontFamilyParameter]
    linarith only [hr]

theorem primitiveFrontLoss_bounds (hp : 0 ≤ p) :
    let q := AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p)
    let binLog := AllocatedExternalCandidateProblem.positiveKernelPreparationBinLog (2 * p) e
    let commonBudget := max source.nativeBudget 3
    let Qmodel := max commonBudget (2 * source.u + 4 * source.pModel + 20)
    let coefficientLog := Qmodel + 2
    let termLog := 2 * Qmodel + 2 * source.u + 4 * source.pModel + 34
    q ≤ source.familyParameter ∧
      q + binLog + coefficientLog + 4 ≤ source.familyParameter ∧
      2 * p + q + p * (binLog + termLog) + 2 ≤ source.familyParameter := by
  have budget := source.lossBudget hp
  exact ⟨budget.localPrecision, budget.correlation, budget.rawMass⟩

theorem exp_neg_familyParameter_le_rawMassLoss (hp : 0 ≤ p) :
    Real.exp (-source.familyParameter) ≤ Real.exp (-source.frontRawMassLoss) :=
  Real.exp_le_exp.mpr (neg_le_neg (source.lossBudget hp).rawMass)

theorem exp_neg_familyParameter_le_correlationLoss (hp : 0 ≤ p) :
    Real.exp (-source.familyParameter) ≤ Real.exp (-source.frontCorrelationLoss) :=
  Real.exp_le_exp.mpr (neg_le_neg (source.lossBudget hp).correlation)

end AllocatedExternalCandidateSampler.FrontSourceProfile
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open AllocatedExternalCandidateProblem

theorem exists_preparedFiniteForwardFrontFamilyScalar_budget (Cnative : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (m cardVars : ℕ) {t p u pModel native : ℝ},
      0 ≤ t → p ∈ Set.Icc 0 t → u ∈ Set.Icc 0 t → pModel ∈ Set.Icc 0 t →
      (m : ℝ) ≤ t → (cardVars : ℝ) ≤ t →
      native ∈ Set.Icc 0 ((t + Cnative) ^ Cnative) →
      candidateFrontFamilyParameter
        (p + positiveKernelPreparationParameter (2 * p) + u + pModel + native + m + cardVars + 3) ∈
          Set.Icc 0 ((t + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let Q : Polynomial ℕ :=
    (5 * X + (2 * X + 5) ^ positiveKernelPreparationExponent +
      (X + Polynomial.C Cnative) ^ Cnative + 6) ^ 4
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro m cardVars t p u pModel native ht hp hu hmodel hm hvars hn
  have hp2 : 0 ≤ 2 * p := by linarith only [hp.1]
  have hq0 := positiveKernelPreparationParameter_nonneg hp2
  have hq : positiveKernelPreparationParameter (2 * p) ≤
      (2 * t + 5) ^ positiveKernelPreparationExponent := by
    unfold positiveKernelPreparationParameter
    exact pow_le_pow_left₀ (by linarith only [hp.1])
      (by linarith only [hp.2]) _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hv0 : (0 : ℝ) ≤ cardVars := Nat.cast_nonneg _
  have hbase0 : 0 ≤ p + positiveKernelPreparationParameter (2 * p) + u + pModel +
      native + m + cardVars + 3 + 3 := by
    linarith only [hp.1, hq0, hu.1, hmodel.1, hn.1, hm0, hv0]
  have hbase : p + positiveKernelPreparationParameter (2 * p) + u + pModel +
      native + m + cardVars + 3 + 3 ≤
      5 * t + (2 * t + 5) ^ positiveKernelPreparationExponent +
        (t + Cnative) ^ Cnative + 6 := by
    linarith only [hp.2, hq, hu.2, hmodel.2, hn.2, hm, hvars]
  have hbudget : (5 * t + (2 * t + 5) ^ positiveKernelPreparationExponent +
      (t + Cnative) ^ Cnative + 6) ^ 4 ≤ (t + C) ^ C := by
    simpa [Q, X, Polynomial.eval₂_pow] using hpoly t ht
  exact ⟨pow_nonneg hbase0 4, (pow_le_pow_left₀ hbase0 hbase 4).trans hbudget⟩

theorem exists_preparedFiniteForwardFrontFamily_budget (Cnative : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ)
      (m cardVars : ℕ) {x p gainLog stageLog native : ℝ},
      2 ≤ A → 0 ≤ x → p ∈ Set.Icc 0 x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      (m : ℝ) ≤ x → (cardVars : ℝ) ≤ x →
      let u := preparedFiniteForwardModelPrecision A stageCountConstant 0 x gainLog stageLog
      let w := preparedFiniteForwardWork A stageCountConstant 0 x
      let t := preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant 0 false
        x gainLog stageLog + w
      native ∈ Set.Icc 0 ((t + Cnative) ^ Cnative) →
      candidateFrontFamilyParameter
        (p + positiveKernelPreparationParameter (2 * p) + u + w + native + m + cardVars + 3) ∈
          Set.Icc 0 ((t + C) ^ C) := by
  obtain ⟨C, hC, hbound⟩ := exists_preparedFiniteForwardFrontFamilyScalar_budget Cnative
  refine ⟨C, hC, ?_⟩
  intro A Cdirect stageCountConstant m cardVars x p gainLog stageLog native
    hA hx hp hg hs hm hvars u w t hn
  have hprecision := preparedFiniteForward_model_precision_bounds A stageCountConstant 0 hx hg hs
  have hu : 0 ≤ u := hprecision.1
  have hw : 0 ≤ w := preparedFiniteForwardWork_nonneg A stageCountConstant 0 hx
  have hxw : x ≤ w := by
    have hscalar := preparedFiniteForward_model_scalar_bounds A stageCountConstant 0 0
      hA hx (by simpa only [Nat.cast_zero] using hx)
    simpa only [preparedFiniteForwardParameter_zero] using hscalar.2.1
  have htEq : t = u + 3 * w + 1 := by
    dsimp only [t]
    rw [preparedFiniteForwardPairedSourcePrecision_model]
    have heq : preparedFiniteForwardSourcePrecision A stageCountConstant 0 x gainLog stageLog =
        u + 2 * w + 1 := hprecision.2.2.1
    rw [heq]
    ring
  have ht : 0 ≤ t := by linarith only [htEq, hu, hw]
  have hwt : w ≤ t := by linarith only [htEq, hu, hw]
  have hxt : x ≤ t := hxw.trans hwt
  exact hbound m cardVars ht ⟨hp.1, hp.2.trans hxt⟩
    ⟨hu, by linarith only [htEq, hw]⟩ ⟨hw, hwt⟩ (hm.trans hxt) (hvars.trans hxt) hn

theorem exists_preparedFiniteForwardFrontFamily_polynomial_later_work_budget
    (Cnative : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A : ℕ), C ≤ A → ∀ (Cdirect : ℕ)
      (stageCountConstant : ℕ → ℕ) (innerDepth m cardVars : ℕ)
      {x p gainLog stageLog native : ℝ},
      1 ≤ innerDepth → 0 ≤ x → p ∈ Set.Icc 0 x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      (m : ℝ) ≤ x → (cardVars : ℝ) ≤ x →
      let u := preparedFiniteForwardModelPrecision A stageCountConstant 0 x gainLog stageLog
      let w := preparedFiniteForwardWork A stageCountConstant 0 x
      let t := preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant 0 false
        x gainLog stageLog + w
      native ∈ Set.Icc 0 ((t + Cnative) ^ Cnative) →
      P.eval₂ (Nat.castRingHom ℝ)
        (candidateFrontFamilyParameter
          (p + positiveKernelPreparationParameter (2 * p) + u + w + native + m + cardVars + 3)) ≤
            preparedFiniteForwardWork A stageCountConstant innerDepth x := by
  obtain ⟨Cf, _, hfamily⟩ := exists_preparedFiniteForwardFrontFamily_budget Cnative
  obtain ⟨C, hC, hpoly⟩ := exists_preparedFiniteForward_local_polynomial_le_later_work Cf P
  refine ⟨C, hC, ?_⟩
  intro A hCA Cdirect stageCountConstant innerDepth m cardVars x p gainLog stageLog native
    hdepth hx hp hg hs hm hvars u w t hn
  have hf := hfamily A Cdirect stageCountConstant m cardVars (hC.trans hCA) hx hp hg hs hm hvars hn
  exact hpoly A Cdirect stageCountConstant innerDepth hx hg hs hCA hdepth hf

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSampler.FrontSourceProfile

variable {degree e : ℕ} {p : ℝ} (source : A.FrontSourceProfile degree p e)

noncomputable def geometryBudget : ℝ :=
  source.familyParameter +
    (source.familyParameter + 2) ^
      RationalFilteredNilmanifold.positiveKernelNativeDescentExponent degree + 2

noncomputable def factorBudget : ℝ :=
  2 * source.familyParameter +
    verticalDecompositionBudget (3 * source.familyParameter + 1) + 2

structure FactorGeometryBudget : Prop where
  geometry_two : 2 ≤ source.geometryBudget
  geometry_input : source.familyParameter ≤ source.geometryBudget
  geometry_descent :
    (source.familyParameter + 2) ^
      RationalFilteredNilmanifold.positiveKernelNativeDescentExponent degree ≤
        source.geometryBudget
  factor_input : source.familyParameter ≤ source.factorBudget
  factor_nonneg : 0 ≤ source.factorBudget
  vertical_nonneg : 0 ≤ 3 * source.familyParameter + 1
  native_vertical : max source.nativeBudget 3 ≤ 3 * source.familyParameter + 1
  local_vertical :
    AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) +
      source.frontCorrelationLoss + 1 ≤ 3 * source.familyParameter + 1
  vertical_factor : verticalDecompositionBudget (3 * source.familyParameter + 1) ≤
    source.factorBudget
  correlation_factor : source.frontCorrelationLoss +
    verticalDecompositionBudget (3 * source.familyParameter + 1) + 2 ≤ source.factorBudget

theorem factorGeometryBudget (hp : 0 ≤ p) : source.FactorGeometryBudget := by
  have family := source.familyBudget hp
  have loss := source.lossBudget hp
  have hP := family.hpFamily
  have hdesc : 0 ≤ (source.familyParameter + 2) ^
      RationalFilteredNilmanifold.positiveKernelNativeDescentExponent degree := by positivity
  have hvertical : 0 ≤ 3 * source.familyParameter + 1 := by positivity
  have hdecomp := verticalDecompositionBudget_nonneg hvertical
  have hn := family.native
  have hl := family.projection
  have hr := loss.correlation
  refine ⟨?_, ?_, ?_, ?_, ?_, hvertical, ?_, ?_, ?_, ?_⟩
  · dsimp only [geometryBudget]
    linarith only [hP, hdesc]
  · dsimp only [geometryBudget]
    linarith only [hdesc]
  · dsimp only [geometryBudget]
    linarith only [hP]
  · dsimp only [factorBudget]
    linarith only [hP, hdecomp]
  · dsimp only [factorBudget]
    linarith only [hP, hdecomp]
  · linarith only [hP, hn]
  · linarith only [hP, hl, hr]
  · dsimp only [factorBudget]
    linarith only [hP]
  · dsimp only [factorBudget]
    linarith only [hP, hr]

end AllocatedExternalCandidateSampler.FrontSourceProfile
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

theorem preparedFiniteNestedSourceNative_front_mem
    (q : ℕ) (G : Type) [Fintype G] (count nX : ℕ) (Pdetect : Polynomial ℕ)
    (exponent Cdirect : ℕ) (constants : ℕ → ℕ)
    {outerDepth innerDepth cutoff : ℕ}
    (outer : Fin (outerDepth + 1)) (degree : Fin (cutoff + 1))
    {Bstruct pnum Qstride gainLog stageLog : ℝ} (Plate : ℝ)
    (hA : 2 ≤ exponent) (hB : 0 ≤ Bstruct) (hdegree : degree.val ≤ q)
    (hnum : pnum ∈ Set.Icc 0 Bstruct) (hstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hg : gainLog ∈ Set.Icc 0 Bstruct) (hs : stageLog ∈ Set.Icc 0 Bstruct)
    (hcount : (count : ℝ) ≤ Bstruct) (hnX : (nX : ℝ) ≤ Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct) :
    let x := candidateNestedForwardSeed exponent constants innerDepth outer.val Bstruct
    let u := preparedFiniteForwardPairedSourcePrecision exponent Cdirect constants 0 false
      x gainLog stageLog
    let w := preparedFiniteForwardWork exponent constants 0 x
    let C := preparedFiniteForwardActualNativeBudgetExponent q Pdetect
    preparedFiniteNestedSourceNative q G count nX Pdetect exponent Cdirect constants
      Bstruct pnum Qstride gainLog stageLog Plate
      (outer, (0 : Fin (innerDepth + 1)), degree, false) ∈ Set.Icc 0 ((u + w + C) ^ C) := by
  intro x u w C
  have hx : 0 ≤ x := candidateNestedForwardSeed_nonneg exponent constants innerDepth outer.val hB
  have hBx : Bstruct ≤ x := le_candidateNestedForwardSeed exponent constants innerDepth outer.val hA hB
  have lift {r : ℝ} (hr : r ∈ Set.Icc 0 Bstruct) : r ∈ Set.Icc 0 x := ⟨hr.1, hr.2.trans hBx⟩
  have hresource := (Classical.choose_spec
      (exists_preparedFiniteForwardActualNativeBudget q Pdetect)).2
    ⟨degree.val, Nat.lt_succ_of_le hdegree⟩ exponent Cdirect constants 0 false
    (G := G) hA hx (lift hg) (lift hs) ⟨hB, hBx⟩ (lift hnum)
    ⟨hB, hBx⟩ (lift hstride) (hcount.trans hBx) (hnX.trans hBx) (hG.trans hBx) Plate
  exact hresource.2.2.1

theorem exists_preparedFiniteNestedFrontFamily_polynomial_next_seed
    (q : ℕ) (Pdetect P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ (exponent Cdirect : ℕ) (constants : ℕ → ℕ)
      (outerDepth innerDepth cutoff targetLayers count nX : ℕ)
      (G : Type) [Fintype G]
      (outer : Fin (outerDepth + 1)) (degree : Fin (cutoff + 1))
      (Bstruct pnum Qstride gainLog stageLog Plate p : ℝ),
      C ≤ exponent → 1 ≤ innerDepth → 0 ≤ Bstruct → degree.val ≤ q →
      pnum ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct →
      gainLog ∈ Set.Icc 0 Bstruct → stageLog ∈ Set.Icc 0 Bstruct →
      (targetLayers : ℝ) ≤ Bstruct → (count : ℝ) ≤ Bstruct →
      (nX : ℝ) ≤ Bstruct → (Fintype.card G : ℝ) ≤ Bstruct →
      let x := candidateNestedForwardSeed exponent constants innerDepth outer.val Bstruct
      p ∈ Set.Icc 0 x →
      let native := preparedFiniteNestedSourceNative q G count nX Pdetect exponent Cdirect constants
        Bstruct pnum Qstride gainLog stageLog Plate
        (outer, (0 : Fin (innerDepth + 1)), degree, false)
      let u := preparedFiniteForwardModelPrecision exponent constants 0 x gainLog stageLog
      let w := preparedFiniteForwardWork exponent constants 0 x
      P.eval₂ (Nat.castRingHom ℝ)
        (candidateFrontFamilyParameter (p +
          AllocatedExternalCandidateProblem.positiveKernelPreparationParameter (2 * p) +
          u + w + native + targetLayers + count + 3)) ≤
        candidateNestedForwardSeed exponent constants innerDepth (outer.val + 1) Bstruct := by
  let Cnative := preparedFiniteForwardActualNativeBudgetExponent q Pdetect
  obtain ⟨C, hC, hbound⟩ :=
    exists_preparedFiniteForwardFrontFamily_polynomial_later_work_budget Cnative P
  refine ⟨C, hC, ?_⟩
  intro exponent Cdirect constants outerDepth innerDepth cutoff targetLayers count nX G _
    outer degree Bstruct pnum Qstride gainLog stageLog Plate p hCA hdepth hB hdegree
    hnum hstride hg hs htarget hcount hnX hG x hp native u w
  have hA : 2 ≤ exponent := hC.trans hCA
  have hx : 0 ≤ x := candidateNestedForwardSeed_nonneg exponent constants innerDepth outer.val hB
  have hBx : Bstruct ≤ x := le_candidateNestedForwardSeed exponent constants innerDepth outer.val hA hB
  have lift {r : ℝ} (hr : r ∈ Set.Icc 0 Bstruct) : r ∈ Set.Icc 0 x := ⟨hr.1, hr.2.trans hBx⟩
  have hnative := preparedFiniteNestedSourceNative_front_mem q G count nX Pdetect
    exponent Cdirect constants (innerDepth := innerDepth) outer degree Plate hA hB hdegree hnum hstride hg hs hcount hnX hG
  exact (hbound exponent hCA Cdirect constants innerDepth targetLayers count
    hdepth hx hp (lift hg) (lift hs) (htarget.trans hBx) (hcount.trans hBx) hnative).trans
    (candidateNestedForwardWork_le_next_seed exponent constants innerDepth outer.val innerDepth hB le_rfl)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteNestedSourceLatePowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical

theorem probabilityProfileLipschitz_eight_le_exp :
    8 * (probabilityProfileLipschitz : ℝ) ≤
      Real.exp ((probabilityProfileLipschitz : ℝ) + 8) := by
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hprofile : (probabilityProfileLipschitz : ℝ) ≤
      Real.exp (probabilityProfileLipschitz : ℝ) := by
    linarith [Real.add_one_le_exp (probabilityProfileLipschitz : ℝ)]
  calc
    _ ≤ Real.exp 8 * Real.exp (probabilityProfileLipschitz : ℝ) :=
      mul_le_mul h8 hprofile (NNReal.coe_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_comm]

noncomputable def emptyLayerTailFixedLog (m d : ℕ) : ℝ :=
  (probabilityProfileLipschitz : ℝ) + 8 +
    (allocatedComparisonDimension m (d : ℝ) + 4)

theorem emptyLayerTailFixedLog_nonneg (m d : ℕ) :
    0 ≤ emptyLayerTailFixedLog m d := by
  have hD := (allocatedComparisonDimension_bounds m (Nat.cast_nonneg d)).1
  unfold emptyLayerTailFixedLog
  positivity

variable {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, IsEmpty (I j)]
    {n : Fin m → ℕ} [∀ j, IsEmpty (Fin (n j))]
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem emptyLayerTailScaleFloor_le_exp
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {pRadius Pscale : ℝ}
    (hradius : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (htolerance : ∀ j, (σ j)⁻¹ ≤ Real.exp Pscale) :
    ∀ j, layerSamplerTailScaleFloor (G := G) B R σ j ≤
      Real.exp ((probabilityProfileLipschitz : ℝ) + 8 +
        (allocatedComparisonDimension m (Fintype.card G : ℝ) + 4) + pRadius + Pscale) :=
  layerSamplerTailScaleFloor_le_exp B hR hσ
    probabilityProfileLipschitz_eight_le_exp (emptyLayerCoefficientCount_le_exp B)
    hradius htolerance

theorem exists_emptyLayerTailFixedLog_power_budget (m d inputPower : ℕ) :
    ∃ outputPower : ℕ, 2 ≤ outputPower ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ pRadius Pscale : ℝ,
        pRadius ≤ (p + 2) ^ inputPower →
        Pscale ≤ (p + 2) ^ inputPower →
        emptyLayerTailFixedLog m d + pRadius + Pscale ≤ (p + 2) ^ outputPower := by
  let bound : Polynomial ℕ := Polynomial.C ⌈emptyLayerTailFixedLog m d⌉₊ +
    2 * (Polynomial.X + 2) ^ inputPower
  obtain ⟨outputPower, houtputPower, hbound⟩ := exists_natPolynomial_fixed_power_budget bound
  refine ⟨outputPower, houtputPower, ?_⟩
  intro p hp pRadius Pscale hRadius hScale
  have hmajor : (⌈emptyLayerTailFixedLog m d⌉₊ : ℝ) +
      2 * (p + 2) ^ inputPower ≤ (p + 2) ^ outputPower := by
    simpa [bound, Polynomial.eval₂_pow] using hbound p hp
  have hfixed := Nat.le_ceil (emptyLayerTailFixedLog m d)
  linarith

theorem exists_emptyLayerTailScaleFloor_power_budget (inputPower : ℕ) :
    ∃ outputPower : ℕ, 2 ≤ outputPower ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ (R σ : Fin m → ℝ), (∀ j, 0 < R j) → (∀ j, 0 < σ j) →
      ∀ pRadius Pscale : ℝ,
        pRadius ≤ (p + 2) ^ inputPower →
        Pscale ≤ (p + 2) ^ inputPower →
        (∀ j, (R j)⁻¹ ≤ Real.exp pRadius) →
        (∀ j, (σ j)⁻¹ ≤ Real.exp Pscale) →
        ∀ j, layerSamplerTailScaleFloor (G := G) B R σ j ≤
          Real.exp ((p + 2) ^ outputPower) := by
  obtain ⟨outputPower, houtputPower, hbound⟩ :=
    exists_emptyLayerTailFixedLog_power_budget m (Fintype.card G) inputPower
  refine ⟨outputPower, houtputPower, ?_⟩
  intro p hp R σ hR hσ pRadius Pscale hRadius hScale hradius htolerance j
  apply (emptyLayerTailScaleFloor_le_exp B hR hσ hradius htolerance j).trans
  exact Real.exp_le_exp.mpr (hbound hp pRadius Pscale hRadius hScale)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem PreparedModularCanonicalDetectorResources.Bounds.mono
    {r : PreparedModularCanonicalDetectorResources ℝ} {B C : ℝ}
    (h : r.Bounds B) (hBC : B ≤ C) : r.Bounds C := by
  have lift {a : ℝ} (ha : a ∈ Set.Icc 0 B) : a ∈ Set.Icc 0 C :=
    ⟨ha.1, ha.2.trans hBC⟩
  cases h
  constructor <;> apply lift <;> assumption

theorem exists_preparedModularGeneral_cutoff_resource_budget (m cutoff : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P L : ℝ}, 0 ≤ P → P ≤ L → ∀ degree : ℕ,
      degree ≤ cutoff →
      let r := preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants m degree) (degree + 1) P L
      r.Bounds ((P + L + C) ^ C) := by
  let K (degree : Fin (cutoff + 1)) := preparedModularGeneralDetectorConstants m degree.val
  let A (degree : Fin (cutoff + 1)) := Classical.choose
    (exists_preparedModularGeneralDetector_resource_budget (K degree) (degree.val + 1))
  let poly : Polynomial ℕ := ∑ degree : Fin (cutoff + 1),
    (Polynomial.X + Polynomial.C (A degree)) ^ A degree
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro P L hP hPL degree hdegree r
  let i : Fin (cutoff + 1) := ⟨degree, Nat.lt_succ_of_le hdegree⟩
  have hsum : (P + L + A i) ^ A i ≤
      ∑ j : Fin (cutoff + 1), (P + L + A j) ^ A j :=
    Finset.single_le_sum
      (f := fun j : Fin (cutoff + 1) => (P + L + (A j : ℝ)) ^ A j)
      (fun j _ => by have hL := hP.trans hPL; positivity) (Finset.mem_univ i)
  have hbound : (P + L + A i) ^ A i ≤ (P + L + C) ^ C := by
    apply hsum.trans
    simpa [poly, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow] using
      hpoly (P + L) (add_nonneg hP (hP.trans hPL))
  have hstage := ((Classical.choose_spec
    (exists_preparedModularGeneralDetector_resource_budget (K i) (i.val + 1))).2 hP hPL).1
  exact hstage.mono hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

def PreparedEmptyLayerLocalScheduleBudget
    (m : ℕ) {K G : Type} [Fintype K] [Fintype G]
    (degree Cdetect : K → ℕ) (nX count : ℕ)
    (Bstruct pnum Qstride Qσ requestedCoarse extraLate : ℝ)
    (u model : K → ℝ) (cap : ℝ) : Prop :=
  let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
  let D := allocatedComparisonDimension m pnum
  let pDetect := fun k => allocatedModelTestLog (u k) (model k)
  let aDetect := fun k => 2 * u k + 4 * model k + 7
  let gain := fun k => slicedDetectionGainLog (degree k) (Cdetect k) count
    (pDetect k) (pDetect k) (aDetect k)
  let Pk := fun k => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
    (gain k + pDetect k + 4)
  let physical := fun k => preparedFiniteScheduleLocalPhysical m nX count Qstride (Pk k)
  let target := fun k => gain k + 40 + coefficientErrorSpatialLog (physical k)
  let E := fun k => target k + D * ((m * 2 ^ (m + 1) : ℕ) * Pk k) + 5
  let rho := fun k => 2 * affineProfileInputEnvelope D
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2) + 2
  let tail := fun k => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2)
  let scale := preparedUniformDegreeScaleLog (D + pRadius) tail Qσ
  let tmod := fun k => ((m + 1 : ℕ) : ℝ) * Pk k + nX * Qstride
  let lengths := fun k => allocatedAffineLengthLog m D scale (rho k) (Pk k)
    (target k) (pDetect k + 2) (tmod k)
  let master := fun k => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
    (physical k) (u k) (model k) (rho k) (target k) (gain k)
  let coarse := preparedFiniteScheduleDirectCoarse gain requestedCoarse
  let late := ∑ k, preparedUniformDegreeDirectLate (master k) scale (physical k) coarse extraLate
  pRadius ∈ Set.Icc 0 cap ∧ D ∈ Set.Icc 0 cap ∧ scale ∈ Set.Icc 0 cap ∧
    coarse ∈ Set.Icc 0 cap ∧ late ∈ Set.Icc 0 cap ∧
    ∀ k, gain k ∈ Set.Icc 0 cap ∧ Pk k ∈ Set.Icc 0 cap ∧
      physical k ∈ Set.Icc 0 cap ∧ target k ∈ Set.Icc 0 cap ∧
      rho k ∈ Set.Icc 0 cap ∧ tail k ∈ Set.Icc 0 cap ∧
      lengths k ∈ Set.Icc 0 cap ∧ master k ∈ Set.Icc 0 cap ∧
      (preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m (degree k))
        (degree k + 1) (master k) late).Bounds cap

theorem PreparedEmptyLayerLocalScheduleBudget.mono
    {m : ℕ} {K G : Type} [Fintype K] [Fintype G]
    {degree Cdetect : K → ℕ} {nX count : ℕ}
    {Bstruct pnum Qstride Qσ requestedCoarse extraLate : ℝ}
    {u model : K → ℝ} {cap cap' : ℝ}
    (h : PreparedEmptyLayerLocalScheduleBudget (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ requestedCoarse extraLate u model cap) (hcap : cap ≤ cap') :
    PreparedEmptyLayerLocalScheduleBudget (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ requestedCoarse extraLate u model cap' := by
  unfold PreparedEmptyLayerLocalScheduleBudget at h ⊢
  dsimp only at h ⊢
  have lift {x : ℝ} (hx : x ∈ Set.Icc 0 cap) : x ∈ Set.Icc 0 cap' := ⟨hx.1, hx.2.trans hcap⟩
  refine ⟨lift h.1, lift h.2.1, lift h.2.2.1, lift h.2.2.2.1, lift h.2.2.2.2.1, ?_⟩
  intro k
  obtain ⟨hg, hk, hp, ht, hr, htail, hl, hm, hres⟩ := h.2.2.2.2.2 k
  exact ⟨lift hg, lift hk, lift hp, lift ht, lift hr, lift htail, lift hl, lift hm,
    hres.mono hcap⟩

set_option maxHeartbeats 950000 in
theorem exists_preparedEmptyLayerLocalSchedule_budget (m nStages Cmax : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {K G : Type} [Fintype K] [Fintype G]
      (degree Cdetect : K → ℕ) {nX count : ℕ}
      {P Bstruct pnum Qstride Qσ requestedCoarse extraLate : ℝ}
      (u model : K → ℝ),
      Fintype.card K ≤ nStages → (∀ k, degree k ≤ m) → (∀ k, Cdetect k ≤ Cmax) →
      0 ≤ P → Bstruct ∈ Set.Icc 0 P → pnum ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P → Qσ ∈ Set.Icc 0 P →
      requestedCoarse ∈ Set.Icc 0 P → extraLate ∈ Set.Icc 0 P →
      (∀ k, u k ∈ Set.Icc 0 P) → (∀ k, model k ∈ Set.Icc 0 P) →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      PreparedEmptyLayerLocalScheduleBudget (G := G) m degree Cdetect nX count
        Bstruct pnum Qstride Qσ requestedCoarse extraLate u model ((P + 2) ^ C) := by
  obtain ⟨A, _, hEarly⟩ := exists_preparedFiniteScheduleEarlyBudget m nStages Cmax
  obtain ⟨B, _, hGeom⟩ := exists_preparedFiniteScheduleGeometryBudget m nStages Cmax
  obtain ⟨R, _, hResources⟩ := exists_preparedModularGeneral_cutoff_resource_budget m m
  let X : Polynomial ℕ := Polynomial.X
  let rawPoly := 7 * X + 12
  let earlyPoly := (rawPoly + Polynomial.C A) ^ A
  let physicalPoly := Polynomial.C (m + 2) + 3 * X + earlyPoly
  let precisionPoly := rawPoly + earlyPoly + physicalPoly + 40 + coefficientErrorSpatialLog physicalPoly
  let geomPoly := (precisionPoly + Polynomial.C B) ^ B
  let masterPoly := 11 * geomPoly + 32
  let coarsePoly := Polynomial.C nStages * (geomPoly + 32) + X
  let spatialPoly := spatialPrimitiveEnvelope geomPoly coarsePoly 0
  let latePoly := masterPoly + geomPoly + coarsePoly +
    (2 * (spatialPoly + spatialTupleToleranceLog spatialPoly) + 4) + X
  let sumLatePoly := Polynomial.C nStages * latePoly
  let resourcesPoly := (masterPoly + sumLatePoly + Polynomial.C R) ^ R
  obtain ⟨C, hC, hPoly⟩ := exists_natPolynomial_fixed_power_budget
    (geomPoly + masterPoly + coarsePoly + sumLatePoly + resourcesPoly)
  refine ⟨C, hC, ?_⟩
  intro K G _ _ degree Cdetect nX count P Bstruct pnum Qstride Qσ requestedCoarse extraLate
    u model hCard hdegree hCdetect hP hB hnum hQ hQσ hCoarse hExtra hu hmodel hcount hnX hG
  unfold PreparedEmptyLayerLocalScheduleBudget
  intro pRadius D pDetect aDetect gain Pk physical target E rho tail scale tmod lengths master coarse late
  let raw : ℝ := 7 * P + 12
  let early : ℝ := (raw + A) ^ A
  let physicalBound : ℝ := ((m + 2 : ℕ) : ℝ) + 3 * P + early
  let precision : ℝ := raw + early + physicalBound + 40 + coefficientErrorSpatialLog physicalBound
  let geom : ℝ := (precision + B) ^ B
  let masterBound : ℝ := 11 * geom + 32
  let coarseBound : ℝ := (nStages : ℝ) * (geom + 32) + P
  let spatial : ℝ := spatialPrimitiveEnvelope geom coarseBound 0
  let lateBound : ℝ := masterBound + geom + coarseBound +
    (2 * (spatial + spatialTupleToleranceLog spatial) + 4) + P
  let sumLateBound : ℝ := (nStages : ℝ) * lateBound
  let resourceBound : ℝ := (masterBound + sumLateBound + R) ^ R
  have hraw0 : 0 ≤ raw := by dsimp [raw]; positivity
  have hPraw : P ≤ raw := by dsimp [raw]; linarith
  have liftRaw {x : ℝ} (hx : x ∈ Set.Icc 0 P) : x ∈ Set.Icc 0 raw :=
    ⟨hx.1, hx.2.trans hPraw⟩
  have hp (k) : pDetect k ∈ Set.Icc 0 raw := by
    dsimp only [pDetect, allocatedModelTestLog, raw]
    constructor <;> linarith only [(hu k).1, (hu k).2, (hmodel k).1, (hmodel k).2]
  have ha (k) : aDetect k ∈ Set.Icc 0 raw := by
    dsimp only [aDetect, raw]
    constructor <;> linarith only [(hu k).1, (hu k).2, (hmodel k).1, (hmodel k).2, hP]
  obtain ⟨hrawEarly, _, _, hStageEarly⟩ :=
    hEarly degree Cdetect (G := G) pDetect aDetect (fun _ => 0)
      hCard hdegree hCdetect hraw0 (liftRaw hB) (liftRaw hnum) hp ha (liftRaw hQ)
      (fun _ => ⟨le_rfl, hraw0⟩) (hcount.trans hPraw) (hnX.trans hPraw) (hG.trans hPraw)
  have hgain (k) : gain k ∈ Set.Icc 0 early := (hStageEarly k).1
  have hkernel (k) : Pk k ∈ Set.Icc 0 early := (hStageEarly k).2.1
  have hearly0 : 0 ≤ early := hraw0.trans hrawEarly
  have hphysicalBound0 : 0 ≤ physicalBound := by dsimp [physicalBound]; positivity
  have hphysical (k) : physical k ∈ Set.Icc 0 physicalBound := by
    dsimp only [physical, preparedFiniteScheduleLocalPhysical, physicalBound]
    constructor
    · have := hQ.1; have := (hkernel k).1; positivity
    · linarith only [hnX, hcount, hQ.2, (hkernel k).2]
  have hprecision0 : 0 ≤ precision := by
    have := coefficientErrorSpatialLog_nonneg hphysicalBound0
    dsimp only [precision]; positivity
  have hrawPrecision : raw ≤ precision := by
    have := coefficientErrorSpatialLog_nonneg hphysicalBound0
    dsimp only [precision]; linarith
  have hearlyPrecision : early ≤ precision := by
    have := coefficientErrorSpatialLog_nonneg hphysicalBound0
    dsimp only [precision]; linarith
  have htarget (k) : target k ∈ Set.Icc 0 precision := by
    have hsp : coefficientErrorSpatialLog (physical k) ≤ coefficientErrorSpatialLog physicalBound := by
      have := (hphysical k).1
      unfold coefficientErrorSpatialLog coefficientErrorVolumeLog anisotropicSpatialCapLog
      gcongr <;> exact (hphysical k).2
    constructor
    · have := (hgain k).1
      have := coefficientErrorSpatialLog_nonneg (hphysical k).1
      dsimp only [target]; positivity
    · dsimp only [target, precision]
      linarith only [(hgain k).2, hsp, hraw0, hphysicalBound0]
  have hPprecision : P ≤ precision := hPraw.trans hrawPrecision
  have liftPrecision {x : ℝ} (hx : x ∈ Set.Icc 0 P) : x ∈ Set.Icc 0 precision :=
    ⟨hx.1, hx.2.trans hPprecision⟩
  obtain ⟨hprecisionGeom, hradius, hD, hStage, hscale, hlengthSum, _, _⟩ :=
    hGeom degree Cdetect (G := G) pDetect aDetect target
      hCard hdegree hCdetect hprecision0 (liftPrecision hB) (liftPrecision hnum)
      (fun k => ⟨(hp k).1, (hp k).2.trans hrawPrecision⟩)
      (fun k => ⟨(ha k).1, (ha k).2.trans hrawPrecision⟩)
      (liftPrecision hQ) htarget (hcount.trans hPprecision) (hnX.trans hPprecision)
      (hG.trans hPprecision) (liftPrecision hQσ) ⟨le_rfl, hprecision0⟩ ⟨le_rfl, hprecision0⟩
  change precision ≤ geom at hprecisionGeom
  change pRadius ∈ Set.Icc 0 geom at hradius
  change D ∈ Set.Icc 0 geom at hD
  change (∀ k, gain k ∈ Set.Icc 0 geom ∧ Pk k ∈ Set.Icc 0 geom ∧
    rho k ∈ Set.Icc 0 geom ∧ tail k ∈ Set.Icc 0 geom ∧ tmod k ∈ Set.Icc 0 geom) at hStage
  change scale ∈ Set.Icc 0 geom at hscale
  change (∑ k, lengths k) ∈ Set.Icc 0 geom at hlengthSum
  have hgeom0 : 0 ≤ geom := hprecision0.trans hprecisionGeom
  have hPgeom : P ≤ geom := hPprecision.trans hprecisionGeom
  have hpGeom (k) : pDetect k ∈ Set.Icc 0 geom :=
    ⟨(hp k).1, (hp k).2.trans (hrawPrecision.trans hprecisionGeom)⟩
  have hphysicalGeom (k) : physical k ∈ Set.Icc 0 geom := by
    refine ⟨(hphysical k).1, ?_⟩
    have hbase : physicalBound ≤ precision := by
      have hspatial := coefficientErrorSpatialLog_nonneg hphysicalBound0
      dsimp only [precision]
      linarith only [hspatial, hraw0, hearly0]
    exact (hphysical k).2.trans (hbase.trans hprecisionGeom)
  have htargetGeom (k) : target k ∈ Set.Icc 0 geom :=
    ⟨(htarget k).1, (htarget k).2.trans hprecisionGeom⟩
  have hlength (k) : lengths k ∈ Set.Icc 0 geom := by
    have hnonneg (j) : 0 ≤ lengths j :=
      (allocatedAffineLengthLog_bounds m hD.1 hscale.1 (hStage j).2.2.1.1
        (hStage j).2.1.1 (htarget j).1 (by linarith only [(hp j).1])
        (hStage j).2.2.2.2.1).2.2.1
    exact ⟨hnonneg k, (Finset.single_le_sum (fun j _ => hnonneg j)
      (Finset.mem_univ k)).trans hlengthSum.2⟩
  have hmaster (k) : master k ∈ Set.Icc 0 masterBound := by
    change 0 ≤ Bstruct + D + pRadius + Qstride + physical k +
      (u k + model k + pDetect k + rho k + target k + gain k + 32) ∧ _
    constructor
    · have := hB.1; have := hD.1; have := hradius.1; have := hQ.1
      have := (hphysical k).1; have := (hu k).1; have := (hmodel k).1
      have := (hp k).1; have := (hStage k).2.2.1.1; have := (htarget k).1
      have := (hgain k).1; positivity
    · change Bstruct + D + pRadius + Qstride + physical k +
        (u k + model k + pDetect k + rho k + target k + gain k + 32) ≤ 11 * geom + 32
      linarith only [hB.2.trans hPgeom, hD.2, hradius.2, hQ.2.trans hPgeom,
        (hphysicalGeom k).2, (hu k).2.trans hPgeom, (hmodel k).2.trans hPgeom,
        (hpGeom k).2, (hStage k).2.2.1.2, (htargetGeom k).2, (hStage k).1.2]
  have hmasterBound0 : 0 ≤ masterBound := by dsimp [masterBound]; positivity
  have hcoarseBound0 : 0 ≤ coarseBound := by dsimp [coarseBound]; positivity
  have hcoarse : coarse ∈ Set.Icc 0 coarseBound := by
    have hsum : (∑ k, (gain k + 32)) ≤ (nStages : ℝ) * (geom + 32) := by
      calc
        _ ≤ ∑ _k : K, (geom + 32) := Finset.sum_le_sum (fun k _ => by linarith [(hStage k).1.2])
        _ = (Fintype.card K : ℝ) * (geom + 32) := by simp [mul_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (by positivity)
    exact ⟨hCoarse.1.trans (le_max_right _ _), max_le
      (hsum.trans (le_add_of_nonneg_right hP))
      (hCoarse.2.trans (le_add_of_nonneg_left (by positivity)))⟩
  have hspatial0 : 0 ≤ spatial := (spatialPrimitiveEnvelope_bounds hgeom0 hcoarseBound0 (le_refl 0)).1
  have hlateBound0 : 0 ≤ lateBound := by
    have ht : 0 ≤ spatialTupleToleranceLog spatial := by unfold spatialTupleToleranceLog; positivity
    dsimp only [lateBound]; positivity
  have hsumLateBound0 : 0 ≤ sumLateBound := mul_nonneg (Nat.cast_nonneg _) hlateBound0
  have hlocalLate (k) : preparedUniformDegreeDirectLate (master k) scale (physical k) coarse extraLate
      ∈ Set.Icc 0 lateBound := by
    have hsp : spatialPrimitiveEnvelope (physical k) coarse 0 ≤ spatial :=
      spatialPrimitiveEnvelope_mono (hphysicalGeom k).1 hcoarse.1 (le_refl 0)
        (hphysicalGeom k).2 hcoarse.2 (le_refl 0)
    have hsp0 := (spatialPrimitiveEnvelope_bounds (hphysical k).1 hcoarse.1 (le_refl 0)).1
    have ht : spatialTupleToleranceLog (spatialPrimitiveEnvelope (physical k) coarse 0) ≤
        spatialTupleToleranceLog spatial := by unfold spatialTupleToleranceLog; gcongr
    have hxi : 2 * (spatialPrimitiveEnvelope (physical k) coarse 0 +
        spatialTupleToleranceLog (spatialPrimitiveEnvelope (physical k) coarse 0)) + 4 ≤
        2 * (spatial + spatialTupleToleranceLog spatial) + 4 := by linarith
    have hxi0 : 0 ≤ 2 * (spatial + spatialTupleToleranceLog spatial) + 4 := by
      unfold spatialTupleToleranceLog; positivity
    refine ⟨(hmaster k).1.trans (le_max_left _ _), ?_⟩
    unfold preparedUniformDegreeDirectLate
    apply max_le _ (max_le _ (max_le _ (max_le _ _))) <;>
      dsimp only [lateBound] <;>
      linarith only [(hmaster k).2, hscale.2, hcoarse.2, hxi, hExtra.2,
        hmasterBound0, hgeom0, hcoarseBound0, hxi0, hP]
  have hlate : late ∈ Set.Icc 0 sumLateBound := by
    refine ⟨Finset.sum_nonneg (fun k _ => (hlocalLate k).1), ?_⟩
    calc
      _ ≤ ∑ _k : K, lateBound := Finset.sum_le_sum (fun k _ => (hlocalLate k).2)
      _ = (Fintype.card K : ℝ) * lateBound := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hlateBound0
  have hmasterLate (k) : master k ≤ late :=
    (le_max_left _ _).trans (Finset.single_le_sum (fun j _ => (hlocalLate j).1) (Finset.mem_univ k))
  have hresourceBound0 : 0 ≤ resourceBound := by dsimp [resourceBound]; positivity
  let ev : Polynomial ℕ →+* ℝ := Polynomial.eval₂RingHom (Nat.castRingHom ℝ) P
  have heX : ev X = P := by simp [ev, X]
  have heC (n : ℕ) : ev (Polynomial.C n) = (n : ℝ) := by simp [ev]
  have heRaw : ev rawPoly = raw := by
    simp only [rawPoly, map_add, map_mul, map_ofNat, heX, raw]
  have heEarly : ev earlyPoly = early := by
    simp only [earlyPoly, map_pow, map_add, heRaw, heC, early]
  have hePhysical : ev physicalPoly = physicalBound := by
    simp only [physicalPoly, map_add, map_mul, heC, map_ofNat, heX, heEarly, physicalBound, Nat.cast_add, Nat.cast_ofNat]
  have hePrecision : ev precisionPoly = precision := by
    simp only [precisionPoly, map_add, map_ofNat, heRaw, heEarly, hePhysical,
      map_coefficientErrorSpatialLog, precision]
  have heGeom : ev geomPoly = geom := by
    simp only [geomPoly, map_pow, map_add, hePrecision, heC, geom]
  have heMaster : ev masterPoly = masterBound := by
    simp only [masterPoly, map_add, map_mul, map_ofNat, heGeom, masterBound]
  have heCoarse : ev coarsePoly = coarseBound := by
    simp only [coarsePoly, map_add, map_mul, map_ofNat, heGeom, heC, heX, coarseBound]
  have heSpatial : ev spatialPoly = spatial := by
    simp only [spatialPoly, map_spatialPrimitiveEnvelope, heGeom, heCoarse, map_zero, spatial]
  have heLate : ev latePoly = lateBound := by
    simp only [latePoly, map_add, map_mul, map_ofNat, heMaster, heGeom, heCoarse,
      heSpatial, map_spatialTupleToleranceLog, heX, lateBound]
  have heSumLate : ev sumLatePoly = sumLateBound := by
    simp only [sumLatePoly, map_mul, heC, heLate, sumLateBound]
  have heResource : ev resourcesPoly = resourceBound := by
    simp only [resourcesPoly, map_pow, map_add, heMaster, heSumLate, heC, resourceBound]
  have htotal := hPoly P hP
  change ev (geomPoly + masterPoly + coarsePoly + sumLatePoly + resourcesPoly) ≤ (P + 2) ^ C at htotal
  simp only [map_add, heGeom, heMaster, heCoarse, heSumLate, heResource] at htotal
  have hgeomCap : geom ≤ (P + 2) ^ C := by linarith only [htotal, hmasterBound0, hcoarseBound0, hsumLateBound0, hresourceBound0]
  have hmasterCap : masterBound ≤ (P + 2) ^ C := by linarith only [htotal, hgeom0, hcoarseBound0, hsumLateBound0, hresourceBound0]
  have hcoarseCap : coarseBound ≤ (P + 2) ^ C := by linarith only [htotal, hgeom0, hmasterBound0, hsumLateBound0, hresourceBound0]
  have hlateCap : sumLateBound ≤ (P + 2) ^ C := by linarith only [htotal, hgeom0, hmasterBound0, hcoarseBound0, hresourceBound0]
  have hresourceCap : resourceBound ≤ (P + 2) ^ C := by linarith only [htotal, hgeom0, hmasterBound0, hcoarseBound0, hsumLateBound0]
  have lift {x : ℝ} (hx : x ∈ Set.Icc 0 geom) : x ∈ Set.Icc 0 ((P + 2) ^ C) := ⟨hx.1, hx.2.trans hgeomCap⟩
  refine ⟨lift hradius, lift hD, lift hscale, ⟨hcoarse.1, hcoarse.2.trans hcoarseCap⟩,
    ⟨hlate.1, hlate.2.trans hlateCap⟩, ?_⟩
  intro k
  have hres := hResources (hmaster k).1 (hmasterLate k) (degree k) (hdegree k)
  have hresCap : (master k + late + R) ^ R ≤ (P + 2) ^ C := by
    apply le_trans _ hresourceCap
    apply pow_le_pow_left₀ (by have := (hmaster k).1; have := hlate.1; positivity)
    linarith only [(hmaster k).2, hlate.2]
  exact ⟨lift (hStage k).1, lift (hStage k).2.1, lift (hphysicalGeom k),
    lift (htargetGeom k), lift (hStage k).2.2.1, lift (hStage k).2.2.2.1,
    lift (hlength k), ⟨(hmaster k).1, (hmaster k).2.trans hmasterCap⟩, hres.mono hresCap⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical BigOperators NNReal

noncomputable def preparedEmptyLayerLocalTailWidthLog
    (m : ℕ) {K G : Type} [Fintype K] [Fintype G]
    (degree Cdetect : K → ℕ) (nX count : ℕ)
    (Bstruct pnum Qstride Qσ : ℝ) (u model : K → ℝ) : ℝ :=
  let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
  let D := allocatedComparisonDimension m pnum
  let pDetect := fun k => allocatedModelTestLog (u k) (model k)
  let aDetect := fun k => 2 * u k + 4 * model k + 7
  let gain := fun k => slicedDetectionGainLog (degree k) (Cdetect k) count
    (pDetect k) (pDetect k) (aDetect k)
  let Pk := fun k => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
    (gain k + pDetect k + 4)
  let physical := fun k => preparedFiniteScheduleLocalPhysical m nX count Qstride (Pk k)
  let target := fun k => gain k + 40 + coefficientErrorSpatialLog (physical k)
  let E := fun k => target k + D * ((m * 2 ^ (m + 1) : ℕ) * Pk k) + 5
  let tail := fun k => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2)
  let scale := preparedUniformDegreeScaleLog (D + pRadius) tail Qσ
  (probabilityProfileLipschitz : ℝ) + 8 + (D + 4) + pRadius + scale

theorem PreparedEmptyLayerLocalScheduleBudget.tailWidthLog_le
    {m : ℕ} {K G : Type} [Fintype K] [Fintype G]
    {degree Cdetect : K → ℕ} {nX count : ℕ}
    {Bstruct pnum Qstride Qσ requestedCoarse extraLate : ℝ}
    {u model : K → ℝ} {cap : ℝ}
    (h : PreparedEmptyLayerLocalScheduleBudget (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ requestedCoarse extraLate u model cap) :
    preparedEmptyLayerLocalTailWidthLog (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ u model ≤
        (probabilityProfileLipschitz : ℝ) + 12 + 3 * cap := by
  unfold PreparedEmptyLayerLocalScheduleBudget at h
  dsimp only at h
  unfold preparedEmptyLayerLocalTailWidthLog
  dsimp only
  linarith only [h.1.2, h.2.1.2, h.2.2.1.2]

theorem PreparedEmptyLayerLocalScheduleBudget.tailWidthLog_nonneg
    {m : ℕ} {K G : Type} [Fintype K] [Fintype G]
    {degree Cdetect : K → ℕ} {nX count : ℕ}
    {Bstruct pnum Qstride Qσ requestedCoarse extraLate : ℝ}
    {u model : K → ℝ} {cap : ℝ}
    (h : PreparedEmptyLayerLocalScheduleBudget (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ requestedCoarse extraLate u model cap) :
    0 ≤ preparedEmptyLayerLocalTailWidthLog (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ u model := by
  unfold PreparedEmptyLayerLocalScheduleBudget at h
  dsimp only at h
  unfold preparedEmptyLayerLocalTailWidthLog
  dsimp only
  linarith only [h.1.1, h.2.1.1, h.2.2.1.1, NNReal.coe_nonneg probabilityProfileLipschitz]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

noncomputable def preparedFiniteScheduleWitnessSeed
    (m : ℕ) {K G : Type} [Fintype K] [Fintype G]
    (degree Cdetect : K → ℕ) (nX count : ℕ)
    (Bstruct pnum Qstride Qσ Pmin : ℝ) (u model : K → ℝ) : ℝ :=
  let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
  let D := allocatedComparisonDimension m pnum
  let pDetect := fun k => allocatedModelTestLog (u k) (model k)
  let aDetect := fun k => 2 * u k + 4 * model k + 7
  let gain := fun k => slicedDetectionGainLog (degree k) (Cdetect k) count
    (pDetect k) (pDetect k) (aDetect k)
  let Pk := fun k => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
    (gain k + pDetect k + 4)
  let physical := fun k => preparedFiniteScheduleLocalPhysical m nX count Qstride (Pk k)
  let target := fun k => gain k + 40 + coefficientErrorSpatialLog (physical k)
  let E := fun k => target k + D * ((m * 2 ^ (m + 1) : ℕ) * Pk k) + 5
  let rho := fun k => 2 * affineProfileInputEnvelope D
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2) + 2
  let tail := fun k => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2)
  let scale := preparedUniformDegreeScaleLog (D + pRadius) tail Qσ
  let tmod := fun k => ((m + 1 : ℕ) : ℝ) * Pk k + nX * Qstride
  let lengths := fun k => allocatedAffineLengthLog m D scale (rho k) (Pk k)
    (target k) (pDetect k + 2) (tmod k)
  allocatedScaleLog (scale + ∑ k, lengths k + Pmin + 1)

def PreparedFiniteScheduleWitnessBudget
    (m : ℕ) {K G : Type} [Fintype K] [Fintype G]
    (degree Cdetect : K → ℕ) (nX count : ℕ)
    (Bstruct pnum Qstride Qσ Pmin Qw requestedCoarse : ℝ)
    (u model : K → ℝ) (cap : ℝ) : Prop :=
  let seed := preparedFiniteScheduleWitnessSeed (G := G) m degree Cdetect nX count
    Bstruct pnum Qstride Qσ Pmin u model
  seed ∈ Set.Icc 0 cap ∧ allocatedWitnessScaleLog seed Qw ∈ Set.Icc 0 cap ∧
    PreparedEmptyLayerLocalScheduleBudget (G := G) m degree Cdetect nX count
      Bstruct pnum Qstride Qσ requestedCoarse (allocatedWitnessScaleLog seed Qw) u model cap

theorem exists_preparedFiniteScheduleWitnessLate_power_budget
    (m nStages Cmax inputPower : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {K G : Type} [Fintype K] [Fintype G]
        (degree Cdetect : K → ℕ) {nX count : ℕ}
        {B Bstruct pnum Qstride Qσ Pmin Qw requestedCoarse : ℝ}
        (u model : K → ℝ),
        Fintype.card K ≤ nStages → (∀ k, degree k ≤ m) → (∀ k, Cdetect k ≤ Cmax) →
        0 ≤ B → Bstruct ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
        pnum ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
        Qstride ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
        Qσ ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
        Pmin ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
        Qw ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
        requestedCoarse ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
        (∀ k, u k ∈ Set.Icc 0 ((B + 2) ^ inputPower)) →
        (∀ k, model k ∈ Set.Icc 0 ((B + 2) ^ inputPower)) →
        (count : ℝ) ≤ (B + 2) ^ inputPower →
        (nX : ℝ) ≤ (B + 2) ^ inputPower →
        (Fintype.card G : ℝ) ≤ (B + 2) ^ inputPower →
        PreparedFiniteScheduleWitnessBudget (G := G) m degree Cdetect nX count
          Bstruct pnum Qstride Qσ Pmin Qw requestedCoarse u model ((B + 2) ^ C) := by
  obtain ⟨D0, _, hlocal⟩ := exists_preparedEmptyLayerLocalSchedule_budget m nStages Cmax
  let T : Polynomial ℕ := (Polynomial.X + 2) ^ inputPower
  obtain ⟨A, _, hfirstBound⟩ := exists_natPolynomial_fixed_power_budget
    (T + (T + 2) ^ D0)
  obtain ⟨W, _, hwitness⟩ := exists_preparedFiniteScheduleWitnessScalar_power_budget nStages A
  let nextPower := A + W
  let Final : Polynomial ℕ :=
    (Polynomial.X + 2) ^ W + ((Polynomial.X + 2) ^ nextPower + 2) ^ D0
  obtain ⟨C, hC, hfinalBound⟩ := exists_natPolynomial_fixed_power_budget Final
  refine ⟨C, hC, ?_⟩
  intro K G _ _ degree Cdetect nX count B Bstruct pnum Qstride Qσ Pmin Qw requestedCoarse
    u model hcard hdegree hdetect hB hstruct hnum hstride hσ hmin hQw hrequested
    hu hmodel hcount hnX hG
  let t : ℝ := (B + 2) ^ inputPower
  let first : ℝ := (t + 2) ^ D0
  let early : ℝ := (B + 2) ^ A
  let witnessCap : ℝ := (B + 2) ^ W
  let next : ℝ := (B + 2) ^ nextPower
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hfirst0 : 0 ≤ first := by dsimp only [first]; positivity
  have hearly0 : 0 ≤ early := by dsimp only [early]; positivity
  have hwitness0 : 0 ≤ witnessCap := by dsimp only [witnessCap]; positivity
  have hnext0 : 0 ≤ next := by dsimp only [next]; positivity
  have hfirstSum : t + first ≤ early := by
    simpa [T, t, first, early, Polynomial.eval₂_pow] using hfirstBound B hB
  have htEarly : t ≤ early := by linarith only [hfirstSum, hfirst0]
  have hfirstEarly : first ≤ early := by linarith only [hfirstSum, ht]
  have liftEarly {x : ℝ} (hx : x ∈ Set.Icc 0 t) : x ∈ Set.Icc 0 early :=
    ⟨hx.1, hx.2.trans htEarly⟩
  have hinitial := hlocal (G := G) degree Cdetect u model hcard hdegree hdetect ht
    hstruct hnum hstride hσ hrequested (show (0 : ℝ) ∈ Set.Icc 0 t from ⟨le_rfl, ht⟩)
    hu hmodel hcount hnX hG
  let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
  let D := allocatedComparisonDimension m pnum
  let pDetect := fun k => allocatedModelTestLog (u k) (model k)
  let aDetect := fun k => 2 * u k + 4 * model k + 7
  let gain := fun k => slicedDetectionGainLog (degree k) (Cdetect k) count
    (pDetect k) (pDetect k) (aDetect k)
  let Pk := fun k => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
    (gain k + pDetect k + 4)
  let physical := fun k => preparedFiniteScheduleLocalPhysical m nX count Qstride (Pk k)
  let target := fun k => gain k + 40 + coefficientErrorSpatialLog (physical k)
  let E := fun k => target k + D * ((m * 2 ^ (m + 1) : ℕ) * Pk k) + 5
  let rho := fun k => 2 * affineProfileInputEnvelope D
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2) + 2
  let tail := fun k => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
    (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2)
  let scale := preparedUniformDegreeScaleLog (D + pRadius) tail Qσ
  let tmod := fun k => ((m + 1 : ℕ) : ℝ) * Pk k + nX * Qstride
  let lengths := fun k => allocatedAffineLengthLog m D scale (rho k) (Pk k)
    (target k) (pDetect k + 2) (tmod k)
  let seed := allocatedScaleLog (scale + ∑ k, lengths k + Pmin + 1)
  have hscale : scale ∈ Set.Icc 0 first := hinitial.2.2.1
  have hlength (k : K) : lengths k ∈ Set.Icc 0 first := by
    obtain ⟨_, _, _, _, _, _, hl, _, _⟩ := hinitial.2.2.2.2.2 k
    exact hl
  have hseedWitness := hwitness (Pscale := scale) lengths hcard hB
    ⟨hscale.1, hscale.2.trans hfirstEarly⟩ (liftEarly hmin) (liftEarly hQw)
    (fun k => ⟨(hlength k).1, (hlength k).2.trans hfirstEarly⟩)
  change seed ∈ Set.Icc 0 witnessCap ∧
    allocatedWitnessScaleLog seed Qw ∈ Set.Icc 0 witnessCap at hseedWitness
  have hearlyNext : early ≤ next :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ B + 2) (Nat.le_add_right A W)
  have hwitnessNext : witnessCap ≤ next :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ B + 2) (Nat.le_add_left W A)
  have htNext : t ≤ next := htEarly.trans hearlyNext
  have liftNext {x : ℝ} (hx : x ∈ Set.Icc 0 t) : x ∈ Set.Icc 0 next :=
    ⟨hx.1, hx.2.trans htNext⟩
  have hactual := hlocal (G := G) degree Cdetect u model hcard hdegree hdetect hnext0
    (liftNext hstruct) (liftNext hnum) (liftNext hstride) (liftNext hσ)
    (liftNext hrequested) ⟨hseedWitness.2.1, hseedWitness.2.2.trans hwitnessNext⟩
    (fun k => liftNext (hu k)) (fun k => liftNext (hmodel k))
    (hcount.trans htNext) (hnX.trans htNext) (hG.trans htNext)
  have hfinalSum : witnessCap + (next + 2) ^ D0 ≤ (B + 2) ^ C := by
    simpa [Final, witnessCap, next, Polynomial.eval₂_pow] using hfinalBound B hB
  have hnextPower0 : 0 ≤ (next + 2) ^ D0 := by positivity
  have hwitnessFinal : witnessCap ≤ (B + 2) ^ C := by
    linarith only [hfinalSum, hnextPower0]
  have hactualFinal : (next + 2) ^ D0 ≤ (B + 2) ^ C := by
    linarith only [hfinalSum, hwitness0]
  change seed ∈ Set.Icc 0 ((B + 2) ^ C) ∧
    allocatedWitnessScaleLog seed Qw ∈ Set.Icc 0 ((B + 2) ^ C) ∧ _
  exact ⟨⟨hseedWitness.1.1, hseedWitness.1.2.trans hwitnessFinal⟩,
    ⟨hseedWitness.2.1, hseedWitness.2.2.trans hwitnessFinal⟩, hactual.mono hactualFinal⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical BigOperators NNReal

theorem exists_preparedScalarFiniteSchedule_power_budget
    (s nStages inputPower : ℕ) (Pdetect : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}, 0 ≤ p →
      ∀ {nX : ℕ} {K : Type} [Fintype K]
        (degree : K → ℕ) (Bstruct extraLate : ℝ) (sourceU modelLog : K → ℝ),
        Fintype.card K ≤ nStages → (∀ k, degree k ≤ s) → (nX : ℝ) ≤ p →
        Bstruct ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        extraLate ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
        (∀ k, sourceU k ∈ Set.Icc 0 ((p + 2) ^ inputPower)) →
        (∀ k, modelLog k ∈ Set.Icc 0 ((p + 2) ^ inputPower)) →
        let Cdetect := fun k => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
        PreparedEmptyLayerLocalScheduleBudget (G := Fin (scalarNativeDimension s))
          (max s 1) degree Cdetect nX (scalarNativeDimension s)
          Bstruct (scalarNativeDimension s : ℝ) 0 0 0 extraLate sourceU modelLog
          ((p + 2) ^ C) ∧
        preparedEmptyLayerLocalTailWidthLog (G := Fin (scalarNativeDimension s))
          (max s 1) degree Cdetect nX (scalarNativeDimension s)
          Bstruct (scalarNativeDimension s : ℝ) 0 0 sourceU modelLog ≤ (p + 2) ^ C := by
  let Cmax := ∑ d : Fin (s + 1), sampledSupportedSlicedDetectionConstant d.val Pdetect
  obtain ⟨Cbase, hCbase, hbase⟩ :=
    exists_preparedEmptyLayerLocalSchedule_budget (max s 1) nStages Cmax
  let input : Polynomial ℕ := (Polynomial.X + 2) ^ inputPower + Polynomial.X +
    Polynomial.C (scalarNativeDimension s)
  let capPoly : Polynomial ℕ := (input + 2) ^ Cbase
  let bound : Polynomial ℕ :=
    Polynomial.C (⌈(probabilityProfileLipschitz : ℝ)⌉₊ + 12) + 4 * capPoly
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget bound
  refine ⟨C, hC, ?_⟩
  intro p hp nX K _ degree Bstruct extraLate sourceU modelLog
    hCard hdegree hnX hB hExtra hu hmodel Cdetect
  let P : ℝ := (p + 2) ^ inputPower + p + scalarNativeDimension s
  have ht : 0 ≤ (p + 2) ^ inputPower := by positivity
  have hd : (0 : ℝ) ≤ scalarNativeDimension s := Nat.cast_nonneg _
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have htP : (p + 2) ^ inputPower ≤ P := by dsimp only [P]; linarith
  have hpP : p ≤ P := by dsimp only [P]; linarith
  have hdP : (scalarNativeDimension s : ℝ) ≤ P := by dsimp only [P]; linarith
  have lift {x : ℝ} (hx : x ∈ Set.Icc 0 ((p + 2) ^ inputPower)) :
      x ∈ Set.Icc 0 P := ⟨hx.1, hx.2.trans htP⟩
  have hCdetect (k : K) : Cdetect k ≤ Cmax := by
    let d : Fin (s + 1) := ⟨degree k, Nat.lt_succ_of_le (hdegree k)⟩
    have hsum := Finset.single_le_sum
      (f := fun d : Fin (s + 1) => sampledSupportedSlicedDetectionConstant d.val Pdetect)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
    exact hsum
  have hSchedule := hbase (G := Fin (scalarNativeDimension s)) degree Cdetect
    (nX := nX) (count := scalarNativeDimension s)
    (P := P) (Bstruct := Bstruct) (pnum := (scalarNativeDimension s : ℝ))
    (Qstride := 0) (Qσ := 0) (requestedCoarse := 0) (extraLate := extraLate)
    sourceU modelLog hCard (fun k => (hdegree k).trans (le_max_left s 1)) hCdetect
    hP (lift hB) ⟨hd, hdP⟩ ⟨le_rfl, hP⟩ ⟨le_rfl, hP⟩ ⟨le_rfl, hP⟩
    (lift hExtra) (fun k => lift (hu k)) (fun k => lift (hmodel k)) hdP
    (hnX.trans hpP) (by simpa only [Fintype.card_fin] using hdP)
  have hmajor : (⌈(probabilityProfileLipschitz : ℝ)⌉₊ : ℝ) + 12 +
      4 * (P + 2) ^ Cbase ≤ (p + 2) ^ C := by
    simpa [bound, capPoly, input, P, Polynomial.eval₂_pow] using hbound p hp
  have hcap0 : 0 ≤ (P + 2) ^ Cbase := by positivity
  have hceil0 : (0 : ℝ) ≤ ⌈(probabilityProfileLipschitz : ℝ)⌉₊ := Nat.cast_nonneg _
  have hcap : (P + 2) ^ Cbase ≤ (p + 2) ^ C := by
    linarith only [hmajor, hcap0, hceil0]
  refine ⟨hSchedule.mono hcap, ?_⟩
  have hwidth := hSchedule.tailWidthLog_le
  have hprofile := Nat.le_ceil (probabilityProfileLipschitz : ℝ)
  exact hwidth.trans (by linarith only [hmajor, hprofile, hcap0])

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

theorem exists_preparedScalarFiniteSchedule_two_stage_power_budget
    (s nStages inputPower : ℕ) (Pdetect : Polynomial ℕ) :
    ∃ Cearly : ℕ, 2 ≤ Cearly ∧ ∀ latePower : ℕ,
      ∃ Clate : ℕ, 2 ≤ Clate ∧ ∀ {p : ℝ}, 0 ≤ p →
        ∀ {nX : ℕ} {K : Type} [Fintype K]
          (degree : K → ℕ) (Bstruct extraLate : ℝ) (sourceU modelLog : K → ℝ),
          Fintype.card K ≤ nStages → (∀ k, degree k ≤ s) → (nX : ℝ) ≤ p →
          Bstruct ∈ Set.Icc 0 ((p + 2) ^ inputPower) →
          extraLate ∈ Set.Icc 0 ((p + 2) ^ latePower) →
          (∀ k, sourceU k ∈ Set.Icc 0 ((p + 2) ^ inputPower)) →
          (∀ k, modelLog k ∈ Set.Icc 0 ((p + 2) ^ inputPower)) →
          let Cdetect := fun k => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
          PreparedEmptyLayerLocalScheduleBudget (G := Fin (scalarNativeDimension s))
            (max s 1) degree Cdetect nX (scalarNativeDimension s)
            Bstruct (scalarNativeDimension s : ℝ) 0 0 0 0 sourceU modelLog
            ((p + 2) ^ Cearly) ∧
          preparedEmptyLayerLocalTailWidthLog (G := Fin (scalarNativeDimension s))
            (max s 1) degree Cdetect nX (scalarNativeDimension s)
            Bstruct (scalarNativeDimension s : ℝ) 0 0 sourceU modelLog ≤ (p + 2) ^ Cearly ∧
          PreparedEmptyLayerLocalScheduleBudget (G := Fin (scalarNativeDimension s))
            (max s 1) degree Cdetect nX (scalarNativeDimension s)
            Bstruct (scalarNativeDimension s : ℝ) 0 0 0 extraLate sourceU modelLog
            ((p + 2) ^ Clate) := by
  obtain ⟨Cearly, hCearly, hEarly⟩ :=
    exists_preparedScalarFiniteSchedule_power_budget s nStages inputPower Pdetect
  refine ⟨Cearly, hCearly, ?_⟩
  intro latePower
  obtain ⟨Clate, hClate, hLate⟩ :=
    exists_preparedScalarFiniteSchedule_power_budget s nStages (max inputPower latePower) Pdetect
  refine ⟨Clate, hClate, ?_⟩
  intro p hp nX K _ degree Bstruct extraLate sourceU modelLog
    hCard hdegree hnX hB hExtra hu hmodel Cdetect
  have hEarlyData := hEarly hp degree Bstruct 0 sourceU modelLog
    hCard hdegree hnX hB ⟨le_rfl, by positivity⟩ hu hmodel
  have hbase : 1 ≤ p + 2 := by linarith
  have hInput : (p + 2) ^ inputPower ≤ (p + 2) ^ max inputPower latePower :=
    pow_le_pow_right₀ hbase (le_max_left inputPower latePower)
  have hLatePower : (p + 2) ^ latePower ≤ (p + 2) ^ max inputPower latePower :=
    pow_le_pow_right₀ hbase (le_max_right inputPower latePower)
  have lift {x : ℝ} (hx : x ∈ Set.Icc 0 ((p + 2) ^ inputPower)) :
      x ∈ Set.Icc 0 ((p + 2) ^ max inputPower latePower) :=
    ⟨hx.1, hx.2.trans hInput⟩
  have hLateData := hLate hp degree Bstruct extraLate sourceU modelLog
    hCard hdegree hnX (lift hB) ⟨hExtra.1, hExtra.2.trans hLatePower⟩
    (fun k => lift (hu k)) (fun k => lift (hmodel k))
  exact ⟨hEarlyData.1, hEarlyData.2, hLateData.1⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

theorem exists_preparedFiniteNestedSourceLate_power_budget
    (m cutoff A Cdirect outerDepth innerDepth inputPower : ℕ)
    (constants : ℕ → ℕ) (hA : 2 ≤ A) (hcutoff : cutoff ≤ m) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (G : Type) [Fintype G] (count nX : ℕ)
      {Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse : ℝ},
      0 ≤ Bstruct → pnum ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct →
      gainLog ∈ Set.Icc 0 Bstruct → stageLog ∈ Set.Icc 0 Bstruct →
      (count : ℝ) ≤ Bstruct → (nX : ℝ) ≤ Bstruct → (Fintype.card G : ℝ) ≤ Bstruct →
      Vlog ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      Qσ ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      Pmin ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      requestedCoarse ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
      let degree : K → ℕ := preparedFiniteNestedForwardAllDegreeDegree
      let Cdetect := fun k : K => sampledSupportedSlicedDetectionConstant (degree k)
        (preparedFiniteForwardDetectorPolynomial cutoff)
      let u := fun k : K => preparedFiniteForwardPairedSourcePrecision A Cdirect constants
        (preparedFiniteNestedForwardAllDegreeStage k).val (preparedFiniteNestedForwardAllDegreeIsDirect k)
        (preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k) gainLog stageLog
      let model := fun k : K => preparedFiniteForwardWork A constants
        (preparedFiniteNestedForwardAllDegreeStage k).val
        (preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k)
      let Qw := 2 * Bstruct + 2 * Vlog + 5 * (gainLog + 8) + 24
      PreparedFiniteScheduleWitnessBudget (G := G) m degree Cdetect nX count
        Bstruct pnum Qstride Qσ Pmin Qw requestedCoarse u model ((Bstruct + 2) ^ C) := by
  let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
  let Cmax := ∑ d : Fin (m + 1), sampledSupportedSlicedDetectionConstant d.val
    (preparedFiniteForwardDetectorPolynomial cutoff)
  obtain ⟨Clocal, _, hlocal⟩ :=
    exists_candidateNestedForwardLocal_budget A Cdirect constants innerDepth outerDepth hA
  let inputPoly : Polynomial ℕ := 8 * Polynomial.X + (Polynomial.X + 2) ^ Clocal +
    3 * (Polynomial.X + 2) ^ inputPower + 64
  obtain ⟨Cin, _, hinput⟩ := exists_natPolynomial_fixed_power_budget inputPoly
  obtain ⟨C, hC, hcore⟩ := exists_preparedFiniteScheduleWitnessLate_power_budget
    m (Fintype.card K) Cmax Cin
  refine ⟨C, hC, ?_⟩
  intro G _ count nX Bstruct pnum Qstride gainLog stageLog Vlog Qσ Pmin requestedCoarse
    hB hnum hstride hg hs hcount hnX hG hV hQσ hPmin hcoarse K' degree Cdetect u model Qw
  let localBound := (Bstruct + 2) ^ Clocal
  let primitiveBound := (Bstruct + 2) ^ inputPower
  let inputBound := (Bstruct + 2) ^ Cin
  have hl0 : 0 ≤ localBound := by dsimp only [localBound]; positivity
  have hp0 : 0 ≤ primitiveBound := by dsimp only [primitiveBound]; positivity
  have hbound : 8 * Bstruct + localBound + 3 * primitiveBound + 64 ≤ inputBound := by
    simpa [inputPoly, localBound, primitiveBound, inputBound, Polynomial.eval₂_pow] using hinput Bstruct hB
  have hBinput : Bstruct ≤ inputBound := by linarith only [hbound, hB, hl0, hp0]
  have hlocalInput : localBound ≤ inputBound := by linarith only [hbound, hB, hp0]
  have hprimitiveInput : primitiveBound ≤ inputBound := by linarith only [hbound, hB, hl0, hp0]
  have liftBase {x : ℝ} (hx : x ∈ Set.Icc 0 Bstruct) : x ∈ Set.Icc 0 inputBound :=
    ⟨hx.1, hx.2.trans hBinput⟩
  have liftPrimitive {x : ℝ} (hx : x ∈ Set.Icc 0 primitiveBound) : x ∈ Set.Icc 0 inputBound :=
    ⟨hx.1, hx.2.trans hprimitiveInput⟩
  have hQw : Qw ∈ Set.Icc 0 inputBound := by
    constructor
    · dsimp only [Qw]; have := hV.1; have := hg.1; positivity
    · dsimp only [Qw]
      linarith only [hbound, hV.2, hg.2, hB, hl0, hp0]
  have hstage (k : K') := hlocal hB hg hs k.1.val (Nat.le_of_lt_succ k.1.isLt)
    k.2.1.val (Nat.le_of_lt_succ k.2.1.isLt)
  have hu (k : K') : u k ∈ Set.Icc 0 inputBound := by
    have h := (hstage k).2.2.2.2.2 (preparedFiniteNestedForwardAllDegreeIsDirect k)
    exact ⟨h.1, h.2.trans hlocalInput⟩
  have hmodel (k : K') : model k ∈ Set.Icc 0 inputBound := by
    have h := (hstage k).2.2.1
    exact ⟨h.1, h.2.trans hlocalInput⟩
  have hdegree (k : K') : degree k ≤ m :=
    preparedFiniteNestedForwardAllDegreeDegree_le hcutoff k
  have hCdetect (k : K') : Cdetect k ≤ Cmax := by
    let d : Fin (m + 1) := ⟨degree k, Nat.lt_succ_of_le (hdegree k)⟩
    exact Finset.single_le_sum
      (f := fun d : Fin (m + 1) => sampledSupportedSlicedDetectionConstant d.val
        (preparedFiniteForwardDetectorPolynomial cutoff))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
  exact hcore (G := G) degree Cdetect u model le_rfl hdegree hCdetect hB
    ⟨hB, hBinput⟩ (liftBase hnum) (liftBase hstride) (liftPrimitive hQσ)
    (liftPrimitive hPmin) hQw (liftPrimitive hcoarse) hu hmodel
    (hcount.trans hBinput) (hnX.trans hBinput) (hG.trans hBinput)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteNestedCanonicalEarlyPrimitiveBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

private theorem exists_commonRadiusPrimitive_bound (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      allocatedCommonProductRadiusLog m p p ∈ Set.Icc 0 ((p + C) ^ C) := by
  let Q : Polynomial ℕ := allocatedCommonProductRadiusLog m Polynomial.X Polynomial.X
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, fun p hp => ⟨(allocatedCommonProductRadius_bounds m hp hp).1, ?_⟩⟩
  simpa [Q, allocatedCommonProductRadiusLog, allocatedCommonRadiusLog,
    allocatedBufferedRadiusLog, allocatedBufferedRadiusInput, allocatedProductChartLog,
    allocatedIdealCoverPrimitiveLog, allocatedIdealCoverInputLog, allocatedSiteCoefficientLog,
    allocatedComparisonDimension, Polynomial.eval₂_pow] using hbound p hp

theorem exists_preparedCommonRadiusPrimitive_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ m : ℕ, m ≤ s → ∀ p : ℝ, 0 ≤ p →
      allocatedCommonProductRadiusLog m p p ∈ Set.Icc 0 ((p + C) ^ C) := by
  classical
  choose ex hex hb using fun j : Fin (s + 1) => exists_commonRadiusPrimitive_bound j.val
  let C := 2 + ∑ j, ex j
  refine ⟨C, by dsimp only [C]; omega, ?_⟩
  intro m hm p hp
  let j : Fin (s + 1) := ⟨m, by omega⟩
  have hsum : ex j ≤ ∑ i, ex i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have heC : ex j ≤ C := by dsimp only [C]; omega
  have hCReal : (2 : ℝ) ≤ C := Nat.cast_le.mpr ((hex j).trans heC)
  refine ⟨(hb j p hp).1, (hb j p hp).2.trans ?_⟩
  exact (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (Nat.cast_le.mpr heC)) _).trans
      (pow_le_pow_right₀ (by linarith only [hp, hCReal]) heC)

noncomputable def preparedCommonRadiusPrimitiveExponent (s : ℕ) : ℕ :=
  (exists_preparedCommonRadiusPrimitive_budget s).choose

theorem preparedCommonRadiusPrimitiveExponent_two_le (s : ℕ) :
    2 ≤ preparedCommonRadiusPrimitiveExponent s :=
  (exists_preparedCommonRadiusPrimitive_budget s).choose_spec.1

theorem preparedCommonRadiusPrimitive_bound (s m : ℕ) (hm : m ≤ s)
    {p : ℝ} (hp : 0 ≤ p) :
    allocatedCommonProductRadiusLog m p p ∈
      Set.Icc 0 ((p + preparedCommonRadiusPrimitiveExponent s) ^
        preparedCommonRadiusPrimitiveExponent s) :=
  (exists_preparedCommonRadiusPrimitive_budget s).choose_spec.2 m hm p hp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteForwardPairedSourcePrecision_le_direct
    (A Cdirect : ℕ) (constants : ℕ → ℕ) (stage : ℕ) (isDirect : Bool)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    preparedFiniteForwardPairedSourcePrecision A Cdirect constants stage isDirect x gainLog stageLog ≤
      preparedFiniteForwardPairedSourcePrecision A Cdirect constants stage true x gainLog stageLog := by
  cases isDirect with
  | true => exact le_rfl
  | false =>
    rw [preparedFiniteForwardPairedSourcePrecision_model,
      preparedFiniteForwardPairedSourcePrecision_direct]
    apply le_add_of_nonneg_right
    exact pow_nonneg (add_nonneg
      (add_nonneg (preparedFiniteForward_model_precision_bounds A constants stage hx hg hs).2.1
        (preparedFiniteForwardWork_nonneg A constants stage hx)) (Nat.cast_nonneg Cdirect)) _

theorem preparedFiniteForwardAllSlotResource_budget
    (A Cdirect Cresource : ℕ) (constants : ℕ → ℕ) (stage : ℕ) (isDirect : Bool)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    (preparedFiniteForwardPairedSourcePrecision A Cdirect constants stage isDirect x gainLog stageLog +
      preparedFiniteForwardWork A constants stage x + Cresource) ^ Cresource ≤
    (preparedFiniteForwardSourcePrecision A constants stage x gainLog stageLog +
      preparedFiniteForwardWork A constants stage x +
      preparedFiniteForwardInnerSourceExponent Cdirect Cresource) ^
        preparedFiniteForwardInnerSourceExponent Cdirect Cresource := by
  apply le_trans _ ((Classical.choose_spec
    (exists_preparedFiniteForwardPairedResource_budget Cdirect Cresource)).2
      A constants stage hx hg hs)
  apply pow_le_pow_left₀
    (add_nonneg
      (add_nonneg (preparedFiniteForwardPairedSourcePrecision_nonneg
        A Cdirect constants stage isDirect hx hg hs)
        (preparedFiniteForwardWork_nonneg A constants stage hx)) (Nat.cast_nonneg Cresource))
  exact add_le_add
    (add_le_add (preparedFiniteForwardPairedSourcePrecision_le_direct
      A Cdirect constants stage isDirect hx hg hs) le_rfl) le_rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteNestedSourceNative_budget
    {outerDepth innerDepth cutoff : ℕ} (m : ℕ) (G : Type) [Fintype G]
    (count nX A Cdirect : ℕ) (constants : ℕ → ℕ)
    {Bstruct pnum Qstride gainLog stageLog : ℝ}
    (hcutoff : cutoff ≤ m) (hA : 2 ≤ A) (hB : 0 ≤ Bstruct)
    (hnum : pnum ∈ Set.Icc 0 Bstruct) (hstride : Qstride ∈ Set.Icc 0 Bstruct)
    (hg : gainLog ∈ Set.Icc 0 Bstruct) (hs : stageLog ∈ Set.Icc 0 Bstruct)
    (hcount : (count : ℝ) ≤ Bstruct) (hnX : (nX : ℝ) ≤ Bstruct)
    (hG : (Fintype.card G : ℝ) ≤ Bstruct)
    (Plate : ℝ) (k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff) :
    let seed := preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k
    let stage := (preparedFiniteNestedForwardAllDegreeStage k).val
    let C := preparedFiniteNestedSourceNativeExponent m cutoff Cdirect
    preparedFiniteNestedSourceNative m G count nX (preparedFiniteForwardDetectorPolynomial cutoff)
      A Cdirect constants Bstruct pnum Qstride gainLog stageLog Plate k ∈ Set.Icc 0
        ((preparedFiniteForwardSourcePrecision A constants stage seed gainLog stageLog +
          preparedFiniteForwardWork A constants stage seed + C) ^ C) := by
  intro seed stage C
  let Pdetect := preparedFiniteForwardDetectorPolynomial cutoff
  let Cresource := preparedFiniteForwardActualNativeBudgetExponent m Pdetect
  have hseed : Bstruct ≤ seed :=
    le_preparedFiniteNestedForwardAllDegreeSeed A constants hA hB k
  have hseed0 : 0 ≤ seed := hB.trans hseed
  have hg' : gainLog ∈ Set.Icc 0 seed := ⟨hg.1, hg.2.trans hseed⟩
  have hs' : stageLog ∈ Set.Icc 0 seed := ⟨hs.1, hs.2.trans hseed⟩
  let d : Fin (m + 1) := ⟨preparedFiniteNestedForwardAllDegreeDegree k,
    Nat.lt_succ_of_le (preparedFiniteNestedForwardAllDegreeDegree_le hcutoff k)⟩
  have hresource := (Classical.choose_spec (exists_preparedFiniteForwardActualNativeBudget m Pdetect)).2
    d A Cdirect constants stage (preparedFiniteNestedForwardAllDegreeIsDirect k)
    (G := G) hA hseed0 hg' hs'
    ⟨hB, hseed⟩ ⟨hnum.1, hnum.2.trans hseed⟩ ⟨hB, hseed⟩
    ⟨hstride.1, hstride.2.trans hseed⟩
    (hcount.trans hseed) (hnX.trans hseed) (hG.trans hseed) Plate
  have hn := hresource.2.2.1
  refine ⟨hn.1, hn.2.trans ?_⟩
  exact preparedFiniteForwardAllSlotResource_budget A Cdirect Cresource constants stage
    (preparedFiniteNestedForwardAllDegreeIsDirect k) hseed0 hg' hs'

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedFiniteNestedEarlyPrimitive_budget
    (m cutoff A Cdirect outerDepth innerDepth : ℕ) (constants : ℕ → ℕ)
    (hA : 2 ≤ A) (hcutoff : cutoff ≤ m) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (G : Type) [Fintype G] (count nX M : ℕ)
      {Bstruct pnum Qstride gainLog stageLog : ℝ},
      0 ≤ Bstruct → pnum ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct →
      gainLog ∈ Set.Icc 0 Bstruct → stageLog ∈ Set.Icc 0 Bstruct →
      (count : ℝ) ≤ Bstruct → (nX : ℝ) ≤ Bstruct →
      (Fintype.card G : ℝ) ≤ Bstruct → (M : ℝ) ≤ Bstruct →
      allocatedCommonProductRadiusLog m Bstruct Bstruct ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      allocatedComparisonDimension m pnum ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      ((nX + m * M : ℕ) : ℝ) ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      preparedFiniteForwardParameter A constants innerDepth
        (candidateNestedForwardSeed A constants innerDepth outerDepth Bstruct) ∈
          Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      ∀ k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff,
      let seed := preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k
      let stage := (preparedFiniteNestedForwardAllDegreeStage k).val
      let sourceU := preparedFiniteForwardPairedSourcePrecision A Cdirect constants stage
        (preparedFiniteNestedForwardAllDegreeIsDirect k) seed gainLog stageLog
      let work := preparedFiniteForwardWork A constants stage seed
      preparedFiniteForwardParameter A constants stage seed ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      sourceU ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      preparedFiniteForwardModelPrecision A constants stage seed gainLog stageLog ∈
        Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      work ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      preparedFiniteNestedSourceNative m G count nX (preparedFiniteForwardDetectorPolynomial cutoff)
        A Cdirect constants Bstruct pnum Qstride gainLog stageLog 0 k ∈
          Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      (preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog sourceU work) ∈ Set.Icc 0 ((Bstruct + 2) ^ C) := by
  obtain ⟨D, _, hlocal⟩ :=
    exists_candidateNestedForwardLocal_budget A Cdirect constants innerDepth outerDepth hA
  let Cnative := preparedFiniteNestedSourceNativeExponent m cutoff Cdirect
  let Cradius := preparedCommonRadiusPrimitiveExponent m
  let X : Polynomial ℕ := Polynomial.X
  let T : Polynomial ℕ := (X + 2) ^ D
  let N : Polynomial ℕ := (2 * T + Polynomial.C Cnative) ^ Cnative
  let Radius : Polynomial ℕ := (X + Polynomial.C Cradius) ^ Cradius
  let Dimension : Polynomial ℕ := allocatedComparisonDimension m X
  let ModelDimension : Polynomial ℕ := Polynomial.C (m + 1) * X
  let Detector : Polynomial ℕ := 7 * T + 12 + Polynomial.C (preparedFiniteForwardDetectorOffset cutoff)
  let Q : Polynomial ℕ := T + N + Radius + Dimension + ModelDimension + Detector
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_fixed_power_budget Q
  refine ⟨C, hC, ?_⟩
  intro G _ count nX M Bstruct pnum Qstride gainLog stageLog
    hB hnum hstride hg hs hcount hnX hG hM
  let Treal : ℝ := (Bstruct + 2) ^ D
  let Nreal : ℝ := (2 * Treal + Cnative) ^ Cnative
  let RadiusReal : ℝ := (Bstruct + Cradius) ^ Cradius
  let DimensionReal : ℝ := allocatedComparisonDimension m Bstruct
  let ModelDimensionReal : ℝ := (m + 1 : ℕ) * Bstruct
  let DetectorReal : ℝ := 7 * Treal + 12 + preparedFiniteForwardDetectorOffset cutoff
  have hT0 : 0 ≤ Treal := by dsimp only [Treal]; positivity
  have hN0 : 0 ≤ Nreal := by dsimp only [Nreal]; positivity
  have hR0 : 0 ≤ RadiusReal := by dsimp only [RadiusReal]; positivity
  have hD0 : 0 ≤ DimensionReal := (allocatedComparisonDimension_bounds m hB).1
  have hMD0 : 0 ≤ ModelDimensionReal := by dsimp only [ModelDimensionReal]; positivity
  have hDet0 : 0 ≤ DetectorReal := by dsimp only [DetectorReal]; positivity
  have htotal : Treal + Nreal + RadiusReal + DimensionReal + ModelDimensionReal + DetectorReal ≤
      (Bstruct + 2) ^ C := by
    simpa [Q, T, N, Radius, Dimension, ModelDimension, Detector, X,
      Treal, Nreal, RadiusReal, DimensionReal, ModelDimensionReal, DetectorReal,
      allocatedComparisonDimension, Polynomial.eval₂_pow] using hpoly Bstruct hB
  have hT : Treal ≤ (Bstruct + 2) ^ C := by
    linarith only [htotal, hN0, hR0, hD0, hMD0, hDet0]
  have hN : Nreal ≤ (Bstruct + 2) ^ C := by
    linarith only [htotal, hT0, hR0, hD0, hMD0, hDet0]
  have hR : RadiusReal ≤ (Bstruct + 2) ^ C := by
    linarith only [htotal, hT0, hN0, hD0, hMD0, hDet0]
  have hD : DimensionReal ≤ (Bstruct + 2) ^ C := by
    linarith only [htotal, hT0, hN0, hR0, hMD0, hDet0]
  have hMD : ModelDimensionReal ≤ (Bstruct + 2) ^ C := by
    linarith only [htotal, hT0, hN0, hR0, hD0, hDet0]
  have hDet : DetectorReal ≤ (Bstruct + 2) ^ C := by
    linarith only [htotal, hT0, hN0, hR0, hD0, hMD0]
  have hradius := preparedCommonRadiusPrimitive_bound m m le_rfl hB
  have hdim : allocatedComparisonDimension m pnum ≤ DimensionReal :=
    allocatedComparisonDimension_mono m hnum.1 hnum.2
  have hmodeldim : ((nX + m * M : ℕ) : ℝ) ≤ ModelDimensionReal := by
    have hmul := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    dsimp only [ModelDimensionReal]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    nlinarith only [hnX, hmul]
  have hend := (hlocal hB hg hs outerDepth le_rfl innerDepth le_rfl).2.1
  refine ⟨⟨hradius.1, hradius.2.trans hR⟩,
    ⟨(allocatedComparisonDimension_bounds m hnum.1).1, hdim.trans hD⟩,
    ⟨Nat.cast_nonneg _, hmodeldim.trans hMD⟩, ⟨hend.1, hend.2.trans hT⟩, ?_⟩
  intro k seed stage sourceU work
  have hloc := hlocal hB hg hs k.1.val (Nat.le_of_lt_succ k.1.isLt)
    k.2.1.val (Nat.le_of_lt_succ k.2.1.isLt)
  have hparam := hloc.2.1
  have hwork := hloc.2.2.1
  have hmodel := hloc.2.2.2.2.1
  have hsource := hloc.2.2.2.2.2 (preparedFiniteNestedForwardAllDegreeIsDirect k)
  have hsourceFalse := hloc.2.2.2.2.2 false
  simp only [preparedFiniteForwardPairedSourcePrecision_model] at hsourceFalse
  have hnative := preparedFiniteNestedSourceNative_budget m G count nX A Cdirect constants
    hcutoff hA hB hnum hstride hg hs hcount hnX hG 0 k
  have hnativeBound : preparedFiniteNestedSourceNative m G count nX
      (preparedFiniteForwardDetectorPolynomial cutoff) A Cdirect constants
      Bstruct pnum Qstride gainLog stageLog 0 k ≤ Nreal := by
    apply hnative.2.trans
    apply pow_le_pow_left₀
      (add_nonneg (add_nonneg hsourceFalse.1 hwork.1) (Nat.cast_nonneg Cnative))
    dsimp only [Treal, Nreal]
    linarith only [hsourceFalse.2, hwork.2]
  have hdetector : (preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
      (allocatedModelTestLog sourceU work) ∈ Set.Icc 0 DetectorReal := by
    have hs0 : 0 ≤ sourceU := hsource.1
    have hsT : sourceU ≤ Treal := hsource.2
    have hw0 : 0 ≤ work := hwork.1
    have hwT : work ≤ Treal := hwork.2
    rw [preparedFiniteForwardDetectorPolynomial_eval]
    dsimp only [allocatedModelTestLog, DetectorReal]
    have hoffset : (0 : ℝ) ≤ preparedFiniteForwardDetectorOffset cutoff := Nat.cast_nonneg _
    exact ⟨by linarith only [hs0, hw0, hoffset], by linarith only [hsT, hwT]⟩
  exact ⟨⟨hparam.1, hparam.2.trans hT⟩, ⟨hsource.1, hsource.2.trans hT⟩,
    ⟨hmodel.1, hmodel.2.trans hT⟩, ⟨hwork.1, hwork.2.trans hT⟩,
    ⟨hnative.1, hnativeBound.trans hN⟩, ⟨hdetector.1, hdetector.2.trans hDet⟩⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

theorem exists_preparedFiniteNestedCanonicalEarlyPrimitive_budget
    (s outerDepth innerDepth cutoff e Cprimitive Cdirect extra : ℕ)
    (constants : ℕ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ m ≤ s, ∀ (G : Type) [Fintype G] (count nX M : ℕ)
      {Bstruct pnum Qstride gainLog stageLog : ℝ},
      let q := max m cutoff
      let A := preparedFiniteNestedSourceExponent q cutoff e Cprimitive Cdirect extra
      0 ≤ Bstruct → pnum ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct →
      gainLog ∈ Set.Icc 0 Bstruct → stageLog ∈ Set.Icc 0 Bstruct →
      (count : ℝ) ≤ Bstruct → (nX : ℝ) ≤ Bstruct →
      (Fintype.card G : ℝ) ≤ Bstruct → (M : ℝ) ≤ Bstruct →
      allocatedCommonProductRadiusLog q Bstruct Bstruct ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      allocatedComparisonDimension q pnum ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      ((nX + q * M : ℕ) : ℝ) ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      preparedFiniteForwardParameter A constants innerDepth
        (candidateNestedForwardSeed A constants innerDepth outerDepth Bstruct) ∈
          Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      ∀ k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff,
      let seed := preparedFiniteNestedForwardAllDegreeSeed A constants Bstruct k
      let stage := (preparedFiniteNestedForwardAllDegreeStage k).val
      let sourceU := preparedFiniteForwardPairedSourcePrecision A Cdirect constants stage
        (preparedFiniteNestedForwardAllDegreeIsDirect k) seed gainLog stageLog
      let work := preparedFiniteForwardWork A constants stage seed
      preparedFiniteForwardParameter A constants stage seed ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      sourceU ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      preparedFiniteForwardModelPrecision A constants stage seed gainLog stageLog ∈
        Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      work ∈ Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      preparedFiniteNestedSourceNative q G count nX (preparedFiniteForwardDetectorPolynomial cutoff)
        A Cdirect constants Bstruct pnum Qstride gainLog stageLog 0 k ∈
          Set.Icc 0 ((Bstruct + 2) ^ C) ∧
      (preparedFiniteForwardDetectorPolynomial cutoff).eval₂ (Nat.castRingHom ℝ)
        (allocatedModelTestLog sourceU work) ∈ Set.Icc 0 ((Bstruct + 2) ^ C) := by
  let q := fun i : Fin (s + 1) => max i.val cutoff
  let A := fun i : Fin (s + 1) =>
    preparedFiniteNestedSourceExponent (q i) cutoff e Cprimitive Cdirect extra
  have hA (i : Fin (s + 1)) : 2 ≤ A i :=
    (preparedFiniteNestedSourceExponent_bounds (q i) cutoff e Cprimitive Cdirect extra
      (A i) le_rfl).1
  let exponent := fun i : Fin (s + 1) => Classical.choose
    (exists_preparedFiniteNestedEarlyPrimitive_budget (q i) cutoff (A i) Cdirect
      outerDepth innerDepth constants (hA i) (Nat.le_max_right _ _))
  let C := max 2 (Finset.univ.sup exponent)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro m hm G _ count nX M Bstruct pnum Qstride gainLog stageLog q' A'
    hB hnum hstride hg hs hcount hnX hG hM
  let i : Fin (s + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have hlocal := (Classical.choose_spec
    (exists_preparedFiniteNestedEarlyPrimitive_budget (q i) cutoff (A i) Cdirect
      outerDepth innerDepth constants (hA i) (Nat.le_max_right _ _))).2
    G count nX M hB hnum hstride hg hs hcount hnX hG hM
  have hexponent : exponent i ≤ C :=
    (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  have hentry : (Bstruct + 2) ^ exponent i ≤ (Bstruct + 2) ^ C :=
    pow_le_pow_right₀ (by linarith only [hB]) hexponent
  have lift {z : ℝ} (hz : z ∈ Set.Icc 0 ((Bstruct + 2) ^ exponent i)) :
      z ∈ Set.Icc 0 ((Bstruct + 2) ^ C) := ⟨hz.1, hz.2.trans hentry⟩
  obtain ⟨hradius, hdimension, hmodelDimension, hendpoint, hslots⟩ := hlocal
  refine ⟨lift hradius, lift hdimension, lift hmodelDimension, lift hendpoint, ?_⟩
  intro k seed stage sourceU work
  obtain ⟨hparameter, hsource, hmodel, hwork, hnative, hdetector⟩ := hslots k
  exact ⟨lift hparameter, lift hsource, lift hmodel, lift hwork, lift hnative, lift hdetector⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CandidatePhysicalOrdinaryBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedCandidateTerminalFullInput
    (s m Cprimitive : ℕ) (x work cumulative : ℝ) : ℝ :=
  (x + Cprimitive) ^ Cprimitive + x + work +
    s * m * certifiedAffineCenterBudget cumulative +
    certifiedAffineCenterBudget cumulative + s + m + 10

private theorem terminal_affine_budget_arithmetic {c a b : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 2 * c + a + b + 1 ∧ b ≤ 2 * c + a + b + 1 := by
  constructor <;> linarith only [hc, ha, hb]

private theorem terminal_affine_budget_bounds {cumulative : ℝ} (hc : 0 ≤ cumulative) :
    0 ≤ certifiedAffineCenterBudget cumulative ∧
    ((cumulative + ((cumulative + 2) ^ 2 + 2) ^ 63) + 2) ^ 8 ≤
      certifiedAffineCenterBudget cumulative := by
  exact terminal_affine_budget_arithmetic hc (by positivity) (by positivity)

attribute [local irreducible] certifiedAffineCenterBudget

theorem allocatedCandidateTerminalFullInput_bounds
    (s m Cprimitive : ℕ) {x work cumulative : ℝ}
    (hx : 0 ≤ x) (hw : 0 ≤ work) (hc : 0 ≤ cumulative) :
    let p := allocatedCandidateTerminalFullInput s m Cprimitive x work cumulative
    0 ≤ p ∧ (x + Cprimitive) ^ Cprimitive ≤ p ∧ x ≤ p ∧ work ≤ p ∧
      (s : ℝ) ≤ p ∧ (m : ℝ) ≤ p ∧ certifiedAffineCenterBudget cumulative ≤ p ∧
      work + s * m * certifiedAffineCenterBudget cumulative ≤ p := by
  have hB := (terminal_affine_budget_bounds hc).1
  have hbase : 0 ≤ (x + Cprimitive) ^ Cprimitive := by positivity
  have hprod : 0 ≤ (s : ℝ) * m * certifiedAffineCenterBudget cumulative := by positivity
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  dsimp only [allocatedCandidateTerminalFullInput]
  exact ⟨by linarith only [hbase, hx, hw, hprod, hB, hs, hm],
    by linarith only [hx, hw, hprod, hB, hs, hm],
    by linarith only [hbase, hw, hprod, hB, hs, hm],
    by linarith only [hbase, hx, hprod, hB, hs, hm],
    by linarith only [hbase, hx, hw, hprod, hB, hm],
    by linarith only [hbase, hx, hw, hprod, hB, hs],
    by linarith only [hbase, hx, hw, hprod, hs, hm],
    by linarith only [hbase, hx, hB, hs, hm]⟩

theorem allocatedCandidateTerminalFullInput_denominator_bound
    (s m Cprimitive : ℕ) {x work cumulative : ℝ}
    (hx : 0 ≤ x) (hw : 0 ≤ work) (hc : 0 ≤ cumulative) :
    Real.exp work * (Real.exp ((m : ℝ) * certifiedAffineCenterBudget cumulative)) ^ s ≤
      Real.exp (allocatedCandidateTerminalFullInput s m Cprimitive x work cumulative) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simpa only [mul_assoc] using
    (allocatedCandidateTerminalFullInput_bounds s m Cprimitive hx hw hc).2.2.2.2.2.2.2

private theorem terminal_mass_budget_bound (m nVars : ℕ) {p H : ℝ}
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hn : (nVars : ℝ) ≤ p) (hH : H ≤ p) :
    actualCandidateSlowProjectionMassBudget m nVars p H ≤ Real.exp (p ^ 2 + 4 * p + 3) := by
  have hpExp : p ≤ Real.exp p := by linarith only [Real.add_one_le_exp p]
  have hmExp : ((m + 1 : ℕ) : ℝ) ≤ Real.exp (p + 1) := by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hm, Real.add_one_le_exp (p + 1)]
  have hnExp : ((nVars + 1 : ℕ) : ℝ) ≤ Real.exp (p + 1) := by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hn, Real.add_one_le_exp (p + 1)]
  have hnPow : (((nVars + 1 : ℕ) : ℝ) ^ m) ≤ Real.exp ((m : ℝ) * (p + 1)) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity) hnExp m
  have hmain : p * Real.exp H *
      (((m + 1 : ℕ) : ℝ) * ((nVars + 1 : ℕ) : ℝ) ^ m) ≤
        Real.exp (p ^ 2 + 4 * p + 1) := by
    calc
      _ ≤ Real.exp p * Real.exp p *
          (Real.exp (p + 1) * Real.exp ((m : ℝ) * (p + 1))) :=
        mul_le_mul
          (mul_le_mul hpExp (Real.exp_le_exp.mpr hH) (Real.exp_nonneg _) (Real.exp_nonneg _))
          (mul_le_mul hmExp hnPow (by positivity) (Real.exp_nonneg _))
          (by positivity) (by positivity)
      _ = Real.exp (p + p + ((p + 1) + (m : ℝ) * (p + 1))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hm (by linarith only [hp] : 0 ≤ p + 1)
        nlinarith only [hmul]
  have hQ : 0 ≤ p ^ 2 + 4 * p + 1 := by positivity
  have hone := Real.one_le_exp hQ
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by
    linarith only [Real.add_one_le_exp (2 : ℝ)]
  unfold actualCandidateSlowProjectionMassBudget
  calc
    _ ≤ 2 + Real.exp (p ^ 2 + 4 * p + 1) := add_le_add le_rfl hmain
    _ ≤ 3 * Real.exp (p ^ 2 + 4 * p + 1) := by linarith only [hone]
    _ ≤ Real.exp 2 * Real.exp (p ^ 2 + 4 * p + 1) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem actualCandidateSlowProjectionMassBudget_terminal_bound
    (s m nTags nVars : ℕ) {p work H : ℝ}
    (hp : 0 ≤ p) (hs : (s : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (htags : (nTags : ℝ) ≤ p) (hvars : (nVars : ℝ) ≤ p)
    (hwork : work ≤ p) (hH : H ≤ p) :
    ((nTags : ℝ) + 1) ^ s * Real.exp work *
      (actualCandidateSlowProjectionMassBudget m nVars p H) ^ s ≤
        Real.exp ((p + 2) ^ 4) := by
  have htagsExp : (nTags : ℝ) + 1 ≤ Real.exp (p + 1) := by
    linarith only [htags, Real.add_one_le_exp (p + 1)]
  have htagsPow : ((nTags : ℝ) + 1) ^ s ≤ Real.exp ((s : ℝ) * (p + 1)) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity) htagsExp s
  have hmass := terminal_mass_budget_bound m nVars hp hm hvars hH
  have hmass0 : 0 ≤ actualCandidateSlowProjectionMassBudget m nVars p H :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (actualCandidateSlowProjectionMassBudget_one_le m nVars hp)
  have hmassPow : (actualCandidateSlowProjectionMassBudget m nVars p H) ^ s ≤
      Real.exp ((s : ℝ) * (p ^ 2 + 4 * p + 3)) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ hmass0 hmass s
  calc
    _ ≤ Real.exp ((s : ℝ) * (p + 1)) * Real.exp p *
        Real.exp ((s : ℝ) * (p ^ 2 + 4 * p + 3)) :=
      mul_le_mul
        (mul_le_mul htagsPow (Real.exp_le_exp.mpr hwork) (Real.exp_nonneg _) (Real.exp_nonneg _))
        hmassPow (pow_nonneg hmass0 _) (by positivity)
    _ = Real.exp ((s : ℝ) * (p + 1) + p + s * (p ^ 2 + 4 * p + 3)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hs1 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ p + 1)
      have hs2 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ p ^ 2 + 4 * p + 3)
      have hpoly : p * (p + 1) + p + p * (p ^ 2 + 4 * p + 3) ≤ (p + 2) ^ 4 := by
        nlinarith only [hp, sq_nonneg p, pow_nonneg hp 3, pow_nonneg hp 4]
      linarith only [hs1, hs2, hpoly]

theorem allocatedCandidateTerminalFullInput_mass_bound
    (s m Cprimitive nTags nVars : ℕ) {x work cumulative : ℝ}
    (hx : 0 ≤ x) (hw : 0 ≤ work) (hc : 0 ≤ cumulative)
    (htags : (nTags : ℝ) ≤ x) (hvars : (nVars : ℝ) ≤ x) :
    let p := allocatedCandidateTerminalFullInput s m Cprimitive x work cumulative
    ((nTags : ℝ) + 1) ^ s * Real.exp work *
      (actualCandidateSlowProjectionMassBudget m nVars p
        (((cumulative + ((cumulative + 2) ^ 2 + 2) ^ 63) + 2) ^ 8)) ^ s ≤
          Real.exp ((p + 2) ^ 4) := by
  obtain ⟨hp, _, hxp, hwp, hsp, hmp, hBp, _⟩ :=
    allocatedCandidateTerminalFullInput_bounds s m Cprimitive hx hw hc
  exact actualCandidateSlowProjectionMassBudget_terminal_bound s m nTags nVars hp hsp hmp
    (htags.trans hxp) (hvars.trans hxp) hwp ((terminal_affine_budget_bounds hc).2.trans hBp)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def candidatePhysicalOrdinaryBudget (pFull : ℝ) : ℝ :=
  (pFull + 4) ^ 10

theorem candidatePhysicalOrdinaryBudget_bounds {pFull : ℝ} (hp : 0 ≤ pFull) :
    0 ≤ candidatePhysicalOrdinaryBudget pFull ∧
      pFull ≤ candidatePhysicalOrdinaryBudget pFull ∧
      (2 * pFull + 3) ^ 3 + pFull ≤ candidatePhysicalOrdinaryBudget pFull ∧
      pFull + 2 + 2 * (pFull + 4) ^ 2 ≤ candidatePhysicalOrdinaryBudget pFull ∧
      3 * pFull ≤ candidatePhysicalOrdinaryBudget pFull := by
  have hfour : (pFull + 4) ^ 4 ≤ candidatePhysicalOrdinaryBudget pFull :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ pFull + 4) (by norm_num : 4 ≤ 10)
  have hpow3 : 0 ≤ pFull ^ 3 := pow_nonneg hp _
  have hpow4 : 0 ≤ pFull ^ 4 := pow_nonneg hp _
  have hmass : (2 * pFull + 3) ^ 3 + pFull ≤ (pFull + 4) ^ 4 := by
    nlinarith [sq_nonneg pFull]
  have hlip : pFull + 2 + 2 * (pFull + 4) ^ 2 ≤ (pFull + 4) ^ 4 := by
    nlinarith [sq_nonneg pFull]
  have hlinear : 3 * pFull ≤ (pFull + 4) ^ 4 := by
    nlinarith [sq_nonneg pFull]
  exact ⟨by unfold candidatePhysicalOrdinaryBudget; positivity,
    (show pFull ≤ (pFull + 4) ^ 4 by linarith only [hp, hlinear]).trans hfour,
    hmass.trans hfour, hlip.trans hfour, hlinear.trans hfour⟩

theorem candidatePhysicalOrdinaryBudget_observable {pFull pGeometry : ℝ}
    (hp : 0 ≤ pFull) (hgeometry : (pGeometry + 3) ^ 2 ≤ pFull) :
    RationalFilteredNilmanifold.nativeOptionTargetObservableBudget pGeometry ≤
      candidatePhysicalOrdinaryBudget pFull := by
  apply le_trans _ (candidatePhysicalOrdinaryBudget_bounds hp).2.2.2.1
  unfold RationalFilteredNilmanifold.nativeOptionTargetObservableBudget
  gcongr

private theorem certifiedAffine_budget_lower_arithmetic {p q : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ q) :
    p ≤ 2 * p + (q + 2) ^ 10 + (q + 2) ^ 8 + 1 ∧
      (p + 2) ^ 9 ≤ 2 * p + (q + 2) ^ 10 + (q + 2) ^ 8 + 1 := by
  have hq0 : 0 ≤ q := hp.trans hq
  have hbase : p + 2 ≤ q + 2 := by linarith only [hq]
  have hpowers : (p + 2) ^ 9 ≤ (q + 2) ^ 10 :=
    (pow_le_pow_left₀ (by positivity) hbase 9).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ q + 2) (by norm_num : 9 ≤ 10))
  have hten : 0 ≤ (q + 2) ^ 10 := pow_nonneg (by positivity) _
  have height : 0 ≤ (q + 2) ^ 8 := pow_nonneg (by positivity) _
  constructor <;> linarith only [hp, hten, height, hpowers]

theorem certifiedAffineCenterBudget_primitive_bounds {p : ℝ} (hp : 0 ≤ p) :
    p ≤ certifiedAffineCenterBudget p ∧ (p + 2) ^ 9 ≤ certifiedAffineCenterBudget p := by
  have hnonneg : 0 ≤ ((p + 2) ^ 2 + 2) ^ 63 := pow_nonneg (by positivity) _
  have hq : p ≤ p + ((p + 2) ^ 2 + 2) ^ 63 := le_add_of_nonneg_right hnonneg
  simpa only [certifiedAffineCenterBudget] using certifiedAffine_budget_lower_arithmetic hp hq

theorem candidatePhysicalOrdinaryBudget_mass {pFull pAffine mass : ℝ}
    (hp : 0 ≤ pFull) (ha : 0 ≤ pAffine)
    (hcenter : certifiedAffineCenterBudget pAffine ≤ pFull)
    (hmass : Real.exp (-pFull) ≤ mass) :
    Real.exp (-candidatePhysicalOrdinaryBudget pFull) ≤
      Real.exp (-((2 * certifiedAffineCenterBudget pAffine + 3) ^ 3)) * mass := by
  have hcenter0 : 0 ≤ certifiedAffineCenterBudget pAffine :=
    ha.trans (certifiedAffineCenterBudget_primitive_bounds ha).1
  have hloss : (2 * certifiedAffineCenterBudget pAffine + 3) ^ 3 + pFull ≤
      candidatePhysicalOrdinaryBudget pFull := by
    apply le_trans _ (candidatePhysicalOrdinaryBudget_bounds hp).2.2.1
    gcongr
  calc
    _ ≤ Real.exp (-((2 * certifiedAffineCenterBudget pAffine + 3) ^ 3)) *
        Real.exp (-pFull) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hloss]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Real.exp_nonneg _)

theorem candidatePhysicalOrdinaryBudget_separation (s : ℕ) {pFull pAffine : ℝ}
    (hp : 0 ≤ pFull) (ha : 0 ≤ pAffine)
    (hcenter : certifiedAffineCenterBudget pAffine ≤ pFull) :
    certifiedAffineLongSideBound pAffine ≤ Real.exp (candidatePrimitiveFreezingCutoff s 1
      (allocatedAffineCanonicalBudget s (candidatePhysicalOrdinaryBudget pFull) pFull)) := by
  have hbase := certifiedAffineCenterBudget_primitive_bounds ha
  have hlog : 2 * (pAffine + 2) ^ 9 + pAffine ≤ candidatePhysicalOrdinaryBudget pFull := by
    have hpA := hbase.1.trans hcenter
    have hpN := hbase.2.trans hcenter
    linarith only [hpA, hpN, (candidatePhysicalOrdinaryBudget_bounds hp).2.2.2.2]
  have hordinary := (candidatePhysicalOrdinaryBudget_bounds hp).1
  have hcanonical := allocatedAffineCanonicalBudget_bounds s hordinary hp
  have hcut := candidatePrimitiveFreezingCutoff_ge_input s 1 hcanonical.nonnegative
  unfold certifiedAffineLongSideBound
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  norm_num only [Nat.cast_ofNat]
  exact hlog.trans (hcanonical.input.trans hcut)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedNestedEndpointReturnBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedNestedEndpointReturnExponent (degree : ℕ) : ℕ :=
  (exists_candidateDegreeReturn_next_seed degree).choose

theorem preparedNestedEndpointReturnExponent_two_le (degree : ℕ) :
    2 ≤ preparedNestedEndpointReturnExponent degree :=
  (exists_candidateDegreeReturn_next_seed degree).choose_spec.1

theorem candidateDegreeReturnBudget_le_endpointParameter
    (degree A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth inner : ℕ)
    {x : ℝ} (hA : preparedNestedEndpointReturnExponent degree ≤ A)
    (hdepth : 1 ≤ innerDepth) (houter : 2 * degree + 1 ≤ outerDepth) (hx : 0 ≤ x) :
    candidateDegreeReturnBudget degree
      (candidateNestedForwardSeed A constants innerDepth (2 * degree) x) ≤
        preparedFiniteForwardParameter A constants inner
          (candidateNestedForwardSeed A constants innerDepth outerDepth x) := by
  have hnext := (exists_candidateDegreeReturn_next_seed degree).choose_spec.2
    A constants innerDepth (2 * degree) hA hdepth hx
  have hAtwo := (preparedNestedEndpointReturnExponent_two_le degree).trans hA
  exact hnext.trans
    ((candidateNestedForwardSeed_monotone A constants innerDepth hAtwo hx houter).trans
      (le_preparedFiniteForwardParameter A constants inner
        (candidateNestedForwardSeed_nonneg A constants innerDepth outerDepth hx)))

end Erdos3.VectorPolynomial

end

end OAI
end

