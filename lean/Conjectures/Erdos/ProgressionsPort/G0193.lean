import Conjectures.Erdos.ProgressionsPort.G0190

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFrozenPrefixStageData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedCandidateStageBaseExponent (s m Cprimitive : ℕ) : ℕ :=
  max 2 (max (s + 3)
    (max (4 * allocatedCandidateTerminalControlConstant s m 1) Cprimitive))

noncomputable def allocatedCandidateStageSliceExponent (s m Cprimitive : ℕ) : ℕ :=
  Classical.choose (exists_allocatedCandidateStageSliceLog_budget s m
    (allocatedCandidateStageBaseExponent s m Cprimitive))

noncomputable def allocatedCandidateStageBase (s m Cprimitive : ℕ) (b : ℝ) : ℝ :=
  (b + allocatedCandidateStageBaseExponent s m Cprimitive) ^
    allocatedCandidateStageBaseExponent s m Cprimitive

noncomputable def allocatedCandidateStageSlice (s m Cprimitive : ℕ) (b : ℝ) : ℝ :=
  (b + allocatedCandidateStageSliceExponent s m Cprimitive) ^
    allocatedCandidateStageSliceExponent s m Cprimitive

 theorem allocatedCandidateStageBaseExponent_bounds (s m Cprimitive : ℕ) :
    2 ≤ allocatedCandidateStageBaseExponent s m Cprimitive ∧
    s + 3 ≤ allocatedCandidateStageBaseExponent s m Cprimitive ∧
    4 * allocatedCandidateTerminalControlConstant s m 1 ≤
      allocatedCandidateStageBaseExponent s m Cprimitive ∧
    Cprimitive ≤ allocatedCandidateStageBaseExponent s m Cprimitive := by
  unfold allocatedCandidateStageBaseExponent
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩

 theorem allocatedCandidateStageBase_bounds (s m Cprimitive : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    2 ≤ allocatedCandidateStageBase s m Cprimitive b ∧
    b ≤ allocatedCandidateStageBase s m Cprimitive b := by
  let C := allocatedCandidateStageBaseExponent s m Cprimitive
  have hC : (2 : ℝ) ≤ C := Nat.cast_le.mpr (allocatedCandidateStageBaseExponent_bounds s m Cprimitive).1
  have hbase : 1 ≤ b + C := by linarith
  have hp : b + C ≤ (b + C) ^ C := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase
      (show 1 ≤ C by have := (allocatedCandidateStageBaseExponent_bounds s m Cprimitive).1; omega)
  change 2 ≤ (b + C) ^ C ∧ b ≤ (b + C) ^ C
  exact ⟨(show 2 ≤ b + C by linarith).trans hp, (le_add_of_nonneg_right (Nat.cast_nonneg C)).trans hp⟩

 theorem allocatedCandidateStage_primitive_le_base (s m Cprimitive : ℕ)
    {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) :
    (x + Cprimitive) ^ Cprimitive ≤ allocatedCandidateStageBase s m Cprimitive b := by
  let C := allocatedCandidateStageBaseExponent s m Cprimitive
  have hC := (allocatedCandidateStageBaseExponent_bounds s m Cprimitive).2.2.2
  have hCtwo : (2 : ℝ) ≤ C := Nat.cast_le.mpr
    (allocatedCandidateStageBaseExponent_bounds s m Cprimitive).1
  change _ ≤ (b + C) ^ C
  exact (pow_le_pow_left₀ (add_nonneg hx (Nat.cast_nonneg _))
    (add_le_add hxb (Nat.cast_le.mpr hC)) Cprimitive).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ b + C) hC)

 theorem allocatedCandidateStage_control_le_base (s m Cprimitive d : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (hd : (d : ℝ) ≤ b) :
    (allocatedCandidateForwardControlInput s d b + allocatedCandidateTerminalControlConstant s m 1) ^
      allocatedCandidateTerminalControlConstant s m 1 ≤ allocatedCandidateStageBase s m Cprimitive b := by
  have h := allocatedCandidateStageBaseExponent_bounds s m Cprimitive
  exact allocatedCandidateForwardControlInput_power_bound s d
    (allocatedCandidateTerminalControlConstant s m 1)
    (allocatedCandidateStageBaseExponent s m Cprimitive) hb hd h.1 h.2.1 h.2.2.1

 theorem allocatedCandidateStageSlice_bounds (s m Cprimitive : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    2 ≤ allocatedCandidateStageSliceExponent s m Cprimitive ∧
    allocatedCandidateStageSliceLog s m (allocatedCandidateStageBase s m Cprimitive b) ≤
      allocatedCandidateStageSlice s m Cprimitive b := by
  have h := Classical.choose_spec (exists_allocatedCandidateStageSliceLog_budget s m
    (allocatedCandidateStageBaseExponent s m Cprimitive))
  exact ⟨h.1, h.2 b hb⟩

 theorem allocatedCandidateStageBase_le_forwardWork (s m Cprimitive A : ℕ)
    (count : ℕ → ℕ) (r : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hCA : allocatedCandidateStageBaseExponent s m Cprimitive ≤ A) :
    allocatedCandidateStageBase s m Cprimitive (preparedFiniteForwardParameter A count r x) ≤
      preparedFiniteForwardWork A count r x := by
  let b := preparedFiniteForwardParameter A count r x
  let C := allocatedCandidateStageBaseExponent s m Cprimitive
  have hb : 0 ≤ b := preparedFiniteForwardParameter_nonneg A count r hx
  have hA : (2 : ℝ) ≤ A := Nat.cast_le.mpr
    ((allocatedCandidateStageBaseExponent_bounds s m Cprimitive).1.trans hCA)
  rw [preparedFiniteForwardWork_eq]
  change (b + C) ^ C ≤ (b + A) ^ A
  exact (pow_le_pow_left₀ (add_nonneg hb (Nat.cast_nonneg _))
    (add_le_add (le_refl b) (Nat.cast_le.mpr hCA)) C).trans
      (pow_le_pow_right₀ (by linarith) hCA)

 theorem allocatedCandidateStageSlice_forward_bounds (s m Cprimitive A : ℕ)
    (count : ℕ → ℕ) (r dimCount : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hdimCount : (dimCount : ℝ) ≤ x)
    (hCA : allocatedCandidateStageSliceExponent s m Cprimitive + 1 ≤ A) :
    let pSlice := allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter A count r x)
    0 ≤ pSlice ∧ pSlice ≤ preparedFiniteForwardWork A count r x ∧
      pSlice * dimCount ≤ preparedFiniteForwardWork A count r x := by
  exact preparedFiniteForward_controlled_slice_bounds A
    (allocatedCandidateStageSliceExponent s m Cprimitive) count r dimCount
    (by have h := (allocatedCandidateStageSlice_bounds s m Cprimitive hx).1; omega)
    hCA hx hdimCount

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

theorem allocatedCandidateStage_cost_lt_slice (s m Cprimitive : ℕ)
    {x b cost : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive) :
    cost < allocatedCandidateStageSlice s m Cprimitive b := by
  have hb : 0 ≤ b := hx.trans hxb
  have hv := (allocatedCandidateStageBase_bounds s m Cprimitive hb).1
  have hcostBase := hcost.trans
    (allocatedCandidateStage_primitive_le_base s m Cprimitive hx hxb)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hstrict : allocatedCandidateStageBase s m Cprimitive b <
      allocatedCandidateStageBase s m Cprimitive b + (s : ℝ) + 1 := by
    linarith only [hs0]
  have hraw := (allocatedCandidateStage_slice_bounds s m hv).2.2.1
  have hcanonical := (allocatedCandidateStageSlice_bounds s m Cprimitive hb).2
  exact hcostBase.trans_lt (hstrict.trans_le (hraw.trans hcanonical))

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    {D : RationalFilteredNilmanifold L s d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

theorem exists_axisFreezing_of_side_bounds
    (keep : LayerSamplerVariables G I n B → Prop) (pSlice : ℝ)
    (hcost : cost < pSlice)
    (hkept : ∀ i, keep i → Real.exp pSlice ≤ (A.sides i : ℝ))
    (hfrozen : ∀ i, ¬keep i → (A.sides i : ℝ) ≤ Real.exp pSlice) :
    Nonempty (P.AxisFreezing (fun _ => keep) pSlice) := by
  refine P.exists_axisFreezing (fun _ => keep) ?_ pSlice ?_
  · intro z i hi
    by_contra hnot
    have hupper := P.frozen_side z ⟨i, hnot⟩
    have hlower := (Real.exp_lt_exp.mpr hcost).trans_le (hkept i hi)
    exact (not_lt_of_ge hupper) hlower
  · intro z i hi
    exact hfrozen i.val hi

local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

set_option maxHeartbeats 950000 in
theorem exists_forward_axisFreezing
    (keep : LayerSamplerVariables G I n B → Prop)
    (Cprimitive scheduleExponent r : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (hkept : ∀ i, keep i →
      Real.exp (allocatedCandidateStageSlice s m Cprimitive
        (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ i, ¬keep i → (A.sides i : ℝ) ≤
      Real.exp (allocatedCandidateStageSlice s m Cprimitive
        (preparedFiniteForwardParameter scheduleExponent countConstants r x))) :
    Nonempty (P.AxisFreezing (fun _ => keep)
      (allocatedCandidateStageSlice s m Cprimitive
        (preparedFiniteForwardParameter scheduleExponent countConstants r x))) := by
  exact P.exists_axisFreezing_of_side_bounds keep _
    (allocatedCandidateStage_cost_lt_slice s m Cprimitive hx
      (le_preparedFiniteForwardParameter scheduleExponent countConstants r hx) hcost)
    hkept hfrozen

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer allocatedFrozenCurrentGradeResetConstant

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : P.productive, (P.chart z).keep = keep)
    {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "Vars" => {i : LayerSamplerVariables G I n B // keep i}
local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "Q" => P.withKeep keep hkeep

noncomputable def historyStageData_of_prefix_bounds
    [instSymbolD : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [instSymbolF : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (r : ℕ) (hr : r ≤ s)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Cprimitive : ℕ) (x b Bstage Rrank : ℝ) (C : ℕ)
    (hx : 0 ≤ x) (hxb : x ≤ b) (hBstage : Bstage ≤ b)
    (sliceCost : ℝ) (hSliceCost : sliceCost ≤ (x + Cprimitive) ^ Cprimitive)
    (hdense : ∀ z : P.productive, IsDenseCommonStrideBox (fun i : Vars => A.sides i.val)
      sliceCost ((Q).chart z).slice.integerPoints)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHExp : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHθExp : (Hθ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hχ : (Fintype.card χ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hη : (Fintype.card η : ℝ) ≤ x)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (vg : χ → Fmark.PolynomialSymbol (fun _ : Vars => 1))
    (hspan : span ℚ (Set.range vg) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ : Vars => 1) fast).toSubmodule)
    (hvg : ∀ i z, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF (fun _ : Vars => 1)).repr (vg i) z) H)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hfactor : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : Vars => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates _ ((Q).candidate z).orbit))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (pTest sourceNative α : ℝ)
    (hsourceNative : 0 ≤ sourceNative)
    (hkept : ∀ i, keep i → Real.exp (allocatedCandidateStageSlice s m Cprimitive b) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ i, ¬keep i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive b))
    (hTest : OrdinaryPolynomialPhase.budget r ≤ pTest)
    (hα : α ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive b) pTest sourceNative α)
    (hNmajor : ∀ i, Real.exp ((allocatedCandidateNativeMajorBudget
      (sourceNative + allocatedCandidateStageBase s m Cprimitive b + 2)
      (allocatedCandidateStageBase s m Cprimitive b) + C) ^ C) ≤ (N i : ℝ))
    (hRrank : Real.exp ((allocatedCandidateNativeMajorBudget
      (sourceNative + allocatedCandidateStageBase s m Cprimitive b + 2)
      (allocatedCandidateStageBase s m Cprimitive b) + C) ^ C) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    HistoryStageData (χ := χ) (instSymbolD := instSymbolD) (instSymbolF := instSymbolF)
      (P := P) (keep := keep) (hkeep := hkeep) (bD := bD) (ω := ω) (hD := hD)
      (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W)
      eQ r 1 Bstage
        ((allocatedCandidateForwardControlInput s (Fintype.card η) b +
          allocatedCandidateTerminalControlConstant s m 1) ^
          allocatedCandidateTerminalControlConstant s m 1)
        (allocatedCandidateNativeMajorBudget
          (sourceNative + allocatedCandidateStageBase s m Cprimitive b + 2)
          (allocatedCandidateStageBase s m Cprimitive b)) Rrank C := by
  have hb0 : 0 ≤ b := hx.trans hxb
  have hprimitive := allocatedCandidateStage_primitive_le_base s m Cprimitive hx hxb
  obtain ⟨hv, hbBase⟩ := allocatedCandidateStageBase_bounds s m Cprimitive hb0
  have hcontrol := allocatedCandidateStage_control_le_base s m Cprimitive
    (Fintype.card η) hb0 (hη.trans hxb)
  have hslice := (allocatedCandidateStageSlice_bounds s m Cprimitive hb0).2
  have hexp := Real.exp_le_exp.mpr hprimitive
  exact P.historyStageData_of_native_source keep hkeep bD ω hD bF ν hF hφ W
    eQ r hr Bstage
    ((allocatedCandidateForwardControlInput s (Fintype.card η) b +
      allocatedCandidateTerminalControlConstant s m 1) ^
      allocatedCandidateTerminalControlConstant s m 1)
    Rrank C (allocatedCandidateStageBase s m Cprimitive b) hv hcontrol
    (hBstage.trans hbBase) sliceCost (hSliceCost.trans hprimitive) hdense
    HMap l H Hθ qNative hHMap hl hH
    (hHMapExp.trans hexp) (hlExp.trans hexp) (hHExp.trans hexp) (hHθExp.trans hexp)
    (hqNative.trans hprimitive) hentries (hsource.trans hprimitive) (htarget.trans hprimitive)
    (hκ.trans hprimitive) (hχ.trans hprimitive) ((hη.trans hxb).trans hbBase)
    (htags.trans hprimitive) (hsampler.trans hprimitive) (fun j => (hJ j).trans hprimitive)
    hbracket vg hspan hvg hθ hfactor hτ hξ hσone Cgeo hCgeo hchart hsmall hpoly
    (allocatedCandidateStageSlice s m Cprimitive b) pTest sourceNative α
    hslice hkept hfrozen hsourceNative hTest hα hdirect hNmajor hRrank hrank

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open NilpotentLieFiltration
open scoped Classical

local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

theorem allocatedCandidateStage_keep_subset_initialLong
    {σ : Type*} (side : σ → ℝ) (initialLong keep : σ → Prop)
    (s m Cprimitive scheduleExponent r : ℕ) {x initialShortCost : ℝ}
    (hx : 0 ≤ x)
    (hshortCost : initialShortCost ≤ (x + Cprimitive) ^ Cprimitive)
    (hshort : ∀ i, ¬initialLong i → side i ≤ Real.exp initialShortCost)
    (hkept : ∀ i, keep i →
      Real.exp (allocatedCandidateStageSlice s m Cprimitive
        (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ side i) :
    ∀ i, keep i → initialLong i := by
  intro i hi
  by_contra hnot
  have hstrict := Real.exp_lt_exp.mpr
    (allocatedCandidateStage_cost_lt_slice s m Cprimitive hx
      (le_preparedFiniteForwardParameter scheduleExponent countConstants r hx) hshortCost)
  exact (not_lt_of_ge (hshort i hnot)) (hstrict.trans_le (hkept i hi))

theorem allocatedCandidateStage_canonical_masks
    {σ : Type*} (side : σ → ℝ) (initialLong : σ → Prop)
    (s m Cprimitive scheduleExponent : ℕ) {x initialShortCost : ℝ}
    (hx : 0 ≤ x)
    (hshortCost : initialShortCost ≤ (x + Cprimitive) ^ Cprimitive)
    (hshort : ∀ i, ¬initialLong i → side i ≤ Real.exp initialShortCost) :
    let slice := fun r => allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)
    let keep := fun r i => Real.exp (slice r) ≤ side i
    (∀ r i, keep r i → Real.exp (slice r) ≤ side i) ∧
      (∀ r i, ¬keep r i → side i ≤ Real.exp (slice r)) ∧
      (∀ r i, keep r i → initialLong i) := by
  intro slice keep
  refine ⟨fun _ _ hi => hi, ?_, ?_⟩
  · intro r i hi
    exact (lt_of_not_ge hi).le
  · intro r
    exact allocatedCandidateStage_keep_subset_initialLong side initialLong (keep r)
      s m Cprimitive scheduleExponent r hx hshortCost hshort (fun _ hi => hi)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    {D : RationalFilteredNilmanifold L s d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

theorem expLongAxes_subset_keep {threshold : ℝ} (hcost : cost < threshold)
    (z : P.productive) (i : LayerSamplerVariables G I n B)
    (hi : Real.exp threshold ≤ (A.sides i : ℝ)) : (P.chart z).keep i := by
  by_contra hn
  have hupper := P.frozen_side z ⟨i, hn⟩
  have hlower := (Real.exp_lt_exp.mpr hcost).trans_le hi
  exact (not_lt_of_ge hupper) hlower

theorem exists_common_scalar_long_axis [Nonempty G] {threshold : ℝ}
    (hcost : cost < threshold) (hscale : Real.exp threshold ≤ (S.value : ℝ)) :
    ∃ i : LayerSamplerVariables G I n B,
      Real.exp threshold ≤ (A.sides i : ℝ) ∧ ∀ z : P.productive, (P.chart z).keep i := by
  let i : LayerSamplerVariables G I n B := Sum.inl (Classical.arbitrary G)
  have hi : Real.exp threshold ≤ (A.sides i : ℝ) := hscale
  exact ⟨i, hi, fun z => P.expLongAxes_subset_keep hcost z i hi⟩

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in

theorem expLongAxes_nonempty [Nonempty G] {threshold : ℝ}
    (hscale : Real.exp threshold ≤ (S.value : ℝ)) :
    Nonempty {i : LayerSamplerVariables G I n B // Real.exp threshold ≤ (A.sides i : ℝ)} := by
  exact ⟨⟨Sum.inl (Classical.arbitrary G), hscale⟩⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer allocatedFrozenCurrentGradeResetConstant

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.AxisFreezing

variable {cost massThreshold scoreThreshold : ℝ}
    {P0 : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {keepOld : P0.productive → LayerSamplerVariables G I n B → Prop}
    {shortCost : ℝ} (freezing : P0.AxisFreezing keepOld shortCost)
    (commonKeep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : freezing.problem.productive,
      (freezing.problem.chart z).keep = commonKeep)
    {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "Vars" => {i : LayerSamplerVariables G I n B // commonKeep i}
local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "Q" => freezing.problem.withKeep commonKeep hkeep

noncomputable def historyStageData_of_original_factors
    [instSymbolD : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [instSymbolF : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (r : ℕ) (hr : r ≤ s)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Cprimitive : ℕ) (x b Bstage Rrank : ℝ) (C : ℕ)
    (hx : 0 ≤ x) (hxb : x ≤ b) (hBstage : Bstage ≤ b)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHExp : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHθExp : (Hθ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hχ : (Fintype.card χ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hη : (Fintype.card η : ℝ) ≤ x)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (vg : χ → Fmark.PolynomialSymbol (fun _ : Vars => 1))
    (hspan : span ℚ (Set.range vg) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ : Vars => 1) fast).toSubmodule)
    (hvg : ∀ i z, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF (fun _ : Vars => 1)).repr (vg i) z) H)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hOriginal : ∀ z : P0.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (P0.chart z).Variables => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (P0.candidate z).orbit))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (pTest sourceNative α : ℝ)
    (hsourceNative : 0 ≤ sourceNative)
    (hkept : ∀ i, commonKeep i → Real.exp (allocatedCandidateStageSlice s m Cprimitive b) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ i, ¬commonKeep i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive b))
    (hTest : OrdinaryPolynomialPhase.budget r ≤ pTest)
    (hα : α ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive b) pTest sourceNative α)
    (hNmajor : ∀ i, Real.exp ((allocatedCandidateNativeMajorBudget
      (sourceNative + allocatedCandidateStageBase s m Cprimitive b + 2)
      (allocatedCandidateStageBase s m Cprimitive b) + C) ^ C) ≤ (N i : ℝ))
    (hRrank : Real.exp ((allocatedCandidateNativeMajorBudget
      (sourceNative + allocatedCandidateStageBase s m Cprimitive b + 2)
      (allocatedCandidateStageBase s m Cprimitive b) + C) ^ C) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    HistoryStageData (χ := χ) (instSymbolD := instSymbolD) (instSymbolF := instSymbolF)
      (P := freezing.problem) (keep := commonKeep) (hkeep := hkeep) (bD := bD) (ω := ω) (hD := hD)
      (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W)
      eQ r 1 Bstage
        ((allocatedCandidateForwardControlInput s (Fintype.card η) b +
          allocatedCandidateTerminalControlConstant s m 1) ^
          allocatedCandidateTerminalControlConstant s m 1)
        (allocatedCandidateNativeMajorBudget
          (sourceNative + allocatedCandidateStageBase s m Cprimitive b + 2)
          (allocatedCandidateStageBase s m Cprimitive b)) Rrank C := by
  exact freezing.problem.historyStageData_of_prefix_bounds
    commonKeep hkeep bD ω hD bF ν hF hφ W eQ r hr
    Cprimitive x b Bstage Rrank C hx hxb hBstage
    cost hcost (fun z => freezing.withKeep_slice_dense commonKeep hkeep z)
    HMap l H Hθ qNative hHMap hl hH hHMapExp hlExp hHExp hHθExp
    hqNative hentries hsource htarget hκ hχ hη htags hsampler hJ
    hbracket vg hspan hvg hθ
    (fun z => freezing.withKeep_nativeFactors commonKeep hkeep bD ω hD qNative l W z
      (hOriginal z))
    hτ hξ hσone Cgeo hCgeo hchart hsmall hpoly
    pTest sourceNative α hsourceNative hkept hfrozen hTest hα hdirect hNmajor hRrank hrank

end AllocatedExternalCandidateProblem.AxisFreezing
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCandidateGeneratedFastTerminal
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

theorem ordinarySymbolSubtype_card_le {σ ι : Type*}
    (keep : σ → Prop) (ω : ι → ℕ)
    [Fintype (SymbolBasisIndex (fun _ : {i // keep i} => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : σ => 1) ω)] :
    Fintype.card (SymbolBasisIndex (fun _ : {i // keep i} => 1) ω) ≤
      Fintype.card (SymbolBasisIndex (fun _ : σ => 1) ω) := by
  let embed : SymbolBasisIndex (fun _ : {i // keep i} => 1) ω →
      SymbolBasisIndex (fun _ : σ => 1) ω := fun z =>
    ⟨(z.val.1.mapDomain Subtype.val, z.val.2), by
      simpa only [← Finsupp.degree_eq_weight_one, Finsupp.degree_mapDomain] using z.property⟩
  apply Fintype.card_le_of_injective embed
  intro x y hxy
  apply Subtype.ext
  apply Prod.ext
  · exact Finsupp.mapDomain_injective Subtype.val_injective
      (congrArg (fun z => z.val.1) hxy)
  · exact congrArg (fun z => z.val.2) hxy

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (stageCost stageMass stageScore : ℕ → ℝ)
    (Pstage : ∀ r, AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      (stageCost r) (stageMass r) (stageScore r))
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ r, ∀ z : (Pstage r).productive, ((Pstage r).chart z).keep = keep r)
    {ι κ η : Type} {χ : ℕ → Type} [Fintype ι] [Fintype κ] [∀ r, Fintype (χ r)] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark

theorem exists_budgeted_tree_terminal_of_stage_refinements
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (aControl aLocal : ℕ)
    (Bphase Bbound pTree Rrank : ℝ) (Hbr qS : ℕ)
    (cap cumulative pControl pPhase : ℕ → ℝ)
    (T : CertifiedFullChartFiniteHistory.BudgetedBranchTree Fmark bF ν hF J
      (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N Bphase cap s pTree)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hpControl : ∀ r ≤ s, 0 ≤ pControl r)
    (hcumulative : ∀ r ≤ s, 0 ≤ cumulative r)
    (hmono : ∀ r < s, cumulative r ≤ cumulative (r + 1))
    (hcap : ∀ r < s, cap r ≤ cumulative (r + 1))
    (hprefix : ∀ r ≤ s, ∀ j < r, cap j ≤ cumulative r)
    (hdetect : ∀ r < s,
      (pPhase r + allocatedCandidateTerminalPhaseConstant s m aControl r) ^
        allocatedCandidateTerminalPhaseConstant s m aControl r ≤ cap r)
    (hκControl : ∀ r ≤ s, (Fintype.card κ : ℝ) ≤ pControl r)
    (hTagsControl : ∀ r ≤ s, (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ pControl r)
    (hHbrExp : ∀ r ≤ s, (Hbr : ℝ) ≤ Real.exp (pControl r))
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hden : ∀ r ≤ s, (qS : ℝ) * Real.exp ((s : ℝ) * (Fintype.card η : ℝ) * cumulative r) ≤
      Real.exp (pControl r))
    (hcost : ∀ r ≤ s, (Fintype.card η : ℝ) * Bbound * Real.exp (cumulative r) ≤
      Real.exp ((pControl r + 2) ^ aControl))
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hdata : ∀ r, r < s → Nonempty
      (HistoryStageData (χ := χ r) (P := Pstage r) (keep := keep r) (hkeep := hkeep r)
        (bD := bD) (ω := ω) (hD := hD) (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W) eQ r aLocal
        (cumulative r)
        ((pControl r + allocatedCandidateTerminalControlConstant s m aControl) ^
          allocatedCandidateTerminalControlConstant s m aControl)
        (pPhase r) Rrank (allocatedCandidateTerminalPhaseConstant s m aControl r))) :
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        ((pControl s + allocatedCandidateTerminalControlConstant s m aControl) ^
          allocatedCandidateTerminalControlConstant s m aControl) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K (cumulative s)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  have hconstants := Classical.choose_spec (Classical.choose_spec
    (exists_certified_budgeted_tree_terminal_constants s m aControl)).2
  obtain ⟨hcontrolled, hterminal⟩ := hconstants.2
    Fmark bF ν hF J (fast).toSubmodule (eQ.baseChange ℝ) lift hfast hsection
    Z U poly N Bphase Bbound pTree Rrank Hbr qS cap cumulative pControl pPhase T
    hHbr hqS hpControl hcumulative hmono hcap hprefix hdetect hκControl hTagsControl
    hHbrExp hstructure hden hcost hentry hgrid
  apply hterminal
  intro r hr history hmem
  obtain ⟨data⟩ := hdata r hr
  exact (Pstage r).exists_history_full_chart_major_correlation_witness_of_lengths (keep r) (hkeep r) bD ω hD bF ν hF hφ W
    eQ lift r aLocal data.hr Bphase (cumulative r)
    ((pControl r + allocatedCandidateTerminalControlConstant s m aControl) ^
      allocatedCandidateTerminalControlConstant s m aControl)
    history (hcontrolled r (Nat.le_of_lt hr) history hmem)
    (T.stage_bounds hmono hcap r (Nat.le_of_lt hr) history hmem).certificate
    data.HMap data.l data.pMap data.hHMap data.hl data.hpMap data.hentries data.hsource
    data.htarget data.hHMapExp data.hlExp data.H data.p data.qNative data.hH data.hp
    data.hκ data.hVars data.hχ data.hHExp data.hbracket data.hcommon data.hmapSlow
    data.hallowance data.hNreset data.vg data.hspan data.hvg data.hτ data.hξ data.hσone
    data.Cgeo data.hCgeo data.hchart data.hsmall data.hpoly data.pK data.Mbound data.LongSide
    data.hpK data.hBstage data.hJ data.hM data.hcap data.hLong data.hlong data.hthreshold
    data.hlength data.hfactor data.Hθ data.pLocal data.hθ data.hpLocal data.hLocalDim
    data.hLocalSize data.hLocalDen data.hNLocal data.pSlice data.pTest data.pNative (pPhase r)
    Rrank (allocatedCandidateTerminalPhaseConstant s m aControl r) data.hpNative data.hη
    data.hNativeMajor data.hproduct data.hdim data.hNmajor data.hRrank data.hrank
    data.Bshort data.hBshort data.hshort data.α data.hα data.hdirect data.hslice data.htest

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

noncomputable def allocatedCandidateCompositePhaseConstant
    (s m a Cnative r : ℕ) : ℕ :=
  Classical.choose (exists_preparedFiniteForward_composed_phase_cap Cnative
    (allocatedCandidateTerminalPhaseConstant s m a r))

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (stageCost stageMass stageScore : ℕ → ℝ)
    (Pstage : ∀ r, AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      (stageCost r) (stageMass r) (stageScore r))
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ r, ∀ z : (Pstage r).productive, ((Pstage r).chart z).keep = keep r)
    {ι κ η : Type} {χ : ℕ → Type} [Fintype ι] [Fintype κ] [∀ r, Fintype (χ r)] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark

local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

set_option maxHeartbeats 950000 in
theorem exists_forward_controlled_terminal_of_stage_refinements
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (aLocal : ℕ)
    (Bphase Bbound pTree Rrank : ℝ) (Hbr qS : ℕ)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (T : CertifiedFullChartFiniteHistory.BudgetedBranchTree Fmark bF ν hF J
      (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N Bphase
      (fun r => preparedFiniteForwardCap scheduleExponent countConstants r x) s pTree)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cnative : ℕ) (pMajor : ℕ → ℝ)
    (hMajorNonneg : ∀ r < s, 0 ≤ pMajor r)
    (hMajorBound : ∀ r < s, pMajor r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x + Cnative) ^ Cnative)
    (hphaseExponent : ∀ r < s,
      allocatedCandidateCompositePhaseConstant s m 1 Cnative r ≤ scheduleExponent)
    (hSchedule : 2 ≤ scheduleExponent) (hsSchedule : s + 3 ≤ scheduleExponent)
    (hControlSchedule : 4 * allocatedCandidateTerminalControlConstant s m 1 ≤ scheduleExponent)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hκBase : (Fintype.card κ : ℝ) ≤ x)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hηBase : (Fintype.card η : ℝ) ≤ x)
    (hHbrBase : (Hbr : ℝ) ≤ Real.exp x) (hqSBase : (qS : ℝ) ≤ Real.exp x)
    (hBboundBase : Bbound ≤ Real.exp x)
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hdata : ∀ r, r < s → Nonempty
      (HistoryStageData (χ := χ r) (P := Pstage r) (keep := keep r) (hkeep := hkeep r)
        (bD := bD) (ω := ω) (hD := hD) (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W) eQ r aLocal
        (preparedFiniteForwardCumulative scheduleExponent countConstants r x)
        ((allocatedCandidateForwardControlInput s (Fintype.card η)
          (preparedFiniteForwardParameter scheduleExponent countConstants r x) +
          allocatedCandidateTerminalControlConstant s m 1) ^
          allocatedCandidateTerminalControlConstant s m 1)
        (pMajor r) Rrank (allocatedCandidateTerminalPhaseConstant s m 1 r))) :
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  let pControl : ℕ → ℝ := fun r => allocatedCandidateForwardControlInput s (Fintype.card η)
    (preparedFiniteForwardParameter scheduleExponent countConstants r x)
  have hinput (r : ℕ) := allocatedCandidateForwardControlInput_bounds s (Fintype.card η)
    (preparedFiniteForwardParameter_nonneg scheduleExponent countConstants r hx)
  have hbase (r : ℕ) : x ≤ pControl r :=
    (le_preparedFiniteForwardParameter scheduleExponent countConstants r hx).trans (hinput r).2.1
  have hwork (r : ℕ) :
      (pControl r + allocatedCandidateTerminalControlConstant s m 1) ^
        allocatedCandidateTerminalControlConstant s m 1 ≤
      preparedFiniteForwardWork scheduleExponent countConstants r x := by
    rw [preparedFiniteForwardWork_eq]
    exact allocatedCandidateForwardControlInput_power_bound s (Fintype.card η)
      (allocatedCandidateTerminalControlConstant s m 1) scheduleExponent
      (preparedFiniteForwardParameter_nonneg scheduleExponent countConstants r hx)
      (hηBase.trans (le_preparedFiniteForwardParameter scheduleExponent countConstants r hx))
      hSchedule hsSchedule hControlSchedule
  have hden : ∀ r ≤ s, (qS : ℝ) * Real.exp ((s : ℝ) * (Fintype.card η : ℝ) *
      preparedFiniteForwardCumulative scheduleExponent countConstants r x) ≤ Real.exp (pControl r) := by
    intro r hr
    exact allocatedCandidateForwardControlInput_denominator_bound s (Fintype.card η) qS
      (preparedFiniteForwardParameter_nonneg scheduleExponent countConstants r hx)
      (le_preparedFiniteForwardParameter scheduleExponent countConstants r hx)
      (preparedFiniteForward_prefix_bounds scheduleExponent countConstants r hx).1.2 hqSBase
  have hcost : ∀ r ≤ s, (Fintype.card η : ℝ) * Bbound *
      Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants r x) ≤
        Real.exp ((pControl r + 2) ^ (1 : ℕ)) := by
    intro r hr
    simpa only [pow_one] using allocatedCandidateForwardControlInput_cost_bound s (Fintype.card η)
      (le_preparedFiniteForwardParameter scheduleExponent countConstants r hx)
      (preparedFiniteForward_prefix_bounds scheduleExponent countConstants r hx).1.2 hηBase hBboundBase
  have hdetect (r : ℕ) (hr : r < s) :
      (pMajor r + allocatedCandidateTerminalPhaseConstant s m 1 r) ^
        allocatedCandidateTerminalPhaseConstant s m 1 r ≤
      preparedFiniteForwardCap scheduleExponent countConstants r x := by
    have h := Classical.choose_spec (exists_preparedFiniteForward_composed_phase_cap Cnative
      (allocatedCandidateTerminalPhaseConstant s m 1 r))
    exact h.2 scheduleExponent countConstants r (hphaseExponent r hr) hx hgain hstage
      (hMajorNonneg r hr) (hMajorBound r hr)
  obtain ⟨history, hmem, hcontrol, hcertificate, hterminal⟩ :=
    exists_budgeted_tree_terminal_of_stage_refinements stageCost stageMass stageScore Pstage keep hkeep
      bD ω hD bF ν hF hφ W eQ lift hfast hsection 1 aLocal Bphase Bbound pTree Rrank Hbr qS
      (fun r => preparedFiniteForwardCap scheduleExponent countConstants r x)
      (fun r => preparedFiniteForwardCumulative scheduleExponent countConstants r x)
      pControl pMajor T hHbr hqS (fun r _ => (hinput r).1)
      (fun r _ => (preparedFiniteForward_prefix_bounds scheduleExponent countConstants r hx).1.1)
      (fun r _ => preparedFiniteForwardCumulative_le_succ scheduleExponent countConstants r hx)
      (fun r _ => preparedFiniteForwardCap_le_cumulative_succ scheduleExponent countConstants r hx)
      (fun r _ j hj => preparedFiniteForwardCap_le_cumulative scheduleExponent countConstants hx hj)
      hdetect (fun r _ => hκBase.trans (hbase r)) (fun r _ => hTagsBase.trans (hbase r))
      (fun r _ => hHbrBase.trans (Real.exp_le_exp.mpr (hbase r))) hstructure hden hcost hentry hgrid hdata
  exact ⟨history, hmem,
    FullChartControlledFactors.mono Fmark bF ν hF J poly N history.outer.1 history.outer.2 hcontrol (hwork s),
    hcertificate, hterminal⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

noncomputable def allocatedCandidatePromotedMajorConstant (Csource : ℕ) : ℕ :=
  Classical.choose (exists_allocated_candidate_promoted_native_major_budget Csource)

noncomputable def allocatedCandidateForwardScheduleExponent
    (s m Cprimitive Csource extra : ℕ) : ℕ :=
  max extra (max (allocatedCandidateStageBaseExponent s m Cprimitive)
    (max (allocatedCandidateStageSliceExponent s m Cprimitive + 1)
      ((Finset.range s).sup fun r => allocatedCandidateCompositePhaseConstant s m 1
        (allocatedCandidatePromotedMajorConstant Csource) r)))

theorem allocatedCandidateForwardScheduleExponent_bounds
    (s m Cprimitive Csource extra : ℕ) :
    extra ≤ allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra ∧
    allocatedCandidateStageBaseExponent s m Cprimitive ≤
      allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra ∧
    allocatedCandidateStageSliceExponent s m Cprimitive + 1 ≤
      allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra ∧
    ∀ r < s, allocatedCandidateCompositePhaseConstant s m 1
      (allocatedCandidatePromotedMajorConstant Csource) r ≤
        allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra := by
  unfold allocatedCandidateForwardScheduleExponent
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _), ?_⟩
  intro r hr
  exact (Finset.le_sup (f := fun r => allocatedCandidateCompositePhaseConstant s m 1
    (allocatedCandidatePromotedMajorConstant Csource) r) (Finset.mem_range.mpr hr)).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (stageCost stageMass stageScore : ℕ → ℝ)
    (Pstage : ∀ r, AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      (stageCost r) (stageMass r) (stageScore r))
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ r, ∀ z : (Pstage r).productive, ((Pstage r).chart z).keep = keep r)
    {ι κ η : Type} {χ : ℕ → Type} [Fintype ι] [Fintype κ] [∀ r, Fintype (χ r)] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark

local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

theorem exists_forward_terminal_of_native_stage_data
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (Bphase Bbound pTree Rrank : ℝ) (Hbr qS : ℕ)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (T : CertifiedFullChartFiniteHistory.BudgetedBranchTree Fmark bF ν hF J
      (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N Bphase
      (fun r => preparedFiniteForwardCap scheduleExponent countConstants r x) s pTree)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cprimitive Csource : ℕ) (sourceNative : ℕ → ℝ)
    (hSourceNonneg : ∀ r < s, 0 ≤ sourceNative r)
    (hSourceBound : ∀ r < s, sourceNative r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ scheduleExponent)
    (hphaseExponent : ∀ r < s,
      allocatedCandidateCompositePhaseConstant s m 1
        (allocatedCandidatePromotedMajorConstant Csource) r ≤ scheduleExponent)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hκBase : (Fintype.card κ : ℝ) ≤ x)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hηBase : (Fintype.card η : ℝ) ≤ x)
    (hHbrBase : (Hbr : ℝ) ≤ Real.exp x) (hqSBase : (qS : ℝ) ≤ Real.exp x)
    (hBboundBase : Bbound ≤ Real.exp x)
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hdata : ∀ r, r < s → Nonempty
      (HistoryStageData (χ := χ r) (P := Pstage r) (keep := keep r) (hkeep := hkeep r)
        (bD := bD) (ω := ω) (hD := hD) (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W) eQ r 1
        (preparedFiniteForwardCumulative scheduleExponent countConstants r x)
        ((allocatedCandidateForwardControlInput s (Fintype.card η)
          (preparedFiniteForwardParameter scheduleExponent countConstants r x) +
          allocatedCandidateTerminalControlConstant s m 1) ^
          allocatedCandidateTerminalControlConstant s m 1)
        (allocatedCandidateNativeMajorBudget
          (sourceNative r + allocatedCandidateStageBase s m Cprimitive
            (preparedFiniteForwardParameter scheduleExponent countConstants r x) + 2)
          (allocatedCandidateStageBase s m Cprimitive
            (preparedFiniteForwardParameter scheduleExponent countConstants r x))) Rrank (allocatedCandidateTerminalPhaseConstant s m 1 r))) :
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  let v : ℕ → ℝ := fun r => allocatedCandidateStageBase s m Cprimitive
    (preparedFiniteForwardParameter scheduleExponent countConstants r x)
  let pMajor : ℕ → ℝ := fun r =>
    allocatedCandidateNativeMajorBudget (sourceNative r + v r + 2) (v r)
  have hv (r : ℕ) : 0 ≤ v r := (by norm_num : (0 : ℝ) ≤ 2).trans
    (allocatedCandidateStageBase_bounds s m Cprimitive
      (preparedFiniteForwardParameter_nonneg scheduleExponent countConstants r hx)).1
  have ht (r : ℕ) : 0 ≤ preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
      preparedFiniteForwardWork scheduleExponent countConstants r x :=
    add_nonneg (preparedFiniteForward_model_precision_bounds scheduleExponent countConstants r hx hgain hstage).2.1
      (preparedFiniteForwardWork_nonneg scheduleExponent countConstants r hx)
  have hvt (r : ℕ) : v r ≤ preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
      preparedFiniteForwardWork scheduleExponent countConstants r x :=
    (allocatedCandidateStageBase_le_forwardWork s m Cprimitive scheduleExponent countConstants r hx hBaseExponent).trans
      (le_add_of_nonneg_left
        (preparedFiniteForward_model_precision_bounds scheduleExponent countConstants r hx hgain hstage).2.1)
  have hMajorNonneg (r : ℕ) (hr : r < s) : 0 ≤ pMajor r := by
    apply allocatedCandidateNativeMajorBudget_nonneg _ (hv r)
    linarith only [hSourceNonneg r hr, hv r]
  have hMajorBound (r : ℕ) (hr : r < s) : pMajor r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x +
        allocatedCandidatePromotedMajorConstant Csource) ^ allocatedCandidatePromotedMajorConstant Csource := by
    exact (Classical.choose_spec
      (exists_allocated_candidate_promoted_native_major_budget Csource)).2 _ _ _
      (ht r) (hv r) (hvt r) (hSourceNonneg r hr) (hSourceBound r hr)
  have hBase := allocatedCandidateStageBaseExponent_bounds s m Cprimitive
  exact exists_forward_controlled_terminal_of_stage_refinements stageCost stageMass stageScore Pstage keep hkeep
    bD ω hD bF ν hF hφ W eQ lift hfast hsection 1 Bphase Bbound pTree Rrank Hbr qS
    scheduleExponent x gainLog stageLog T hx hgain hstage
    (allocatedCandidatePromotedMajorConstant Csource) pMajor hMajorNonneg hMajorBound hphaseExponent
    (hBase.1.trans hBaseExponent) (hBase.2.1.trans hBaseExponent)
    (hBase.2.2.1.trans hBaseExponent) hHbr hqS hκBase hTagsBase hηBase hHbrBase hqSBase
    hBboundBase hstructure hentry hgrid hdata

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

local notation "countConstants" =>
  (fun n => NilpotentLieFiltration.fullChartStageCountConstant (n + 1) 254)

theorem allocatedCandidateForwardMajor_cap
    (s m Cprimitive Csource A r : ℕ)
    {x gainLog stageLog sourceNative : ℝ}
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (hSourceNonneg : 0 ≤ sourceNative)
    (hSourceBound : sourceNative ≤
      (preparedFiniteForwardSourcePrecision A countConstants r x gainLog stageLog +
        preparedFiniteForwardWork A countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ A)
    (hphaseExponent : allocatedCandidateCompositePhaseConstant s m 1
      (allocatedCandidatePromotedMajorConstant Csource) r ≤ A) :
    (allocatedCandidateNativeMajorBudget
        (sourceNative + allocatedCandidateStageBase s m Cprimitive
          (preparedFiniteForwardParameter A countConstants r x) + 2)
        (allocatedCandidateStageBase s m Cprimitive
          (preparedFiniteForwardParameter A countConstants r x)) +
      allocatedCandidateTerminalPhaseConstant s m 1 r) ^
        allocatedCandidateTerminalPhaseConstant s m 1 r ≤
      preparedFiniteForwardCap A countConstants r x := by
  let v := allocatedCandidateStageBase s m Cprimitive
    (preparedFiniteForwardParameter A countConstants r x)
  let pMajor := allocatedCandidateNativeMajorBudget (sourceNative + v + 2) v
  have hv : 0 ≤ v := (by norm_num : (0 : ℝ) ≤ 2).trans
    (allocatedCandidateStageBase_bounds s m Cprimitive
      (preparedFiniteForwardParameter_nonneg A countConstants r hx)).1
  have hprecision :=
    (preparedFiniteForward_model_precision_bounds A countConstants r hx hgain hstage).2.1
  have ht : 0 ≤ preparedFiniteForwardSourcePrecision A countConstants r x gainLog stageLog +
      preparedFiniteForwardWork A countConstants r x :=
    add_nonneg hprecision (preparedFiniteForwardWork_nonneg A countConstants r hx)
  have hvt : v ≤ preparedFiniteForwardSourcePrecision A countConstants r x gainLog stageLog +
      preparedFiniteForwardWork A countConstants r x :=
    (allocatedCandidateStageBase_le_forwardWork s m Cprimitive A countConstants r hx
      hBaseExponent).trans (le_add_of_nonneg_left hprecision)
  have hMajorNonneg : 0 ≤ pMajor := by
    apply allocatedCandidateNativeMajorBudget_nonneg _ hv
    linarith only [hSourceNonneg, hv]
  have hMajorBound : pMajor ≤
      (preparedFiniteForwardSourcePrecision A countConstants r x gainLog stageLog +
        preparedFiniteForwardWork A countConstants r x +
        allocatedCandidatePromotedMajorConstant Csource) ^ allocatedCandidatePromotedMajorConstant Csource :=
    (Classical.choose_spec
      (exists_allocated_candidate_promoted_native_major_budget Csource)).2 _ _ _
      ht hv hvt hSourceNonneg hSourceBound
  exact (Classical.choose_spec
    (exists_preparedFiniteForward_composed_phase_cap
      (allocatedCandidatePromotedMajorConstant Csource)
      (allocatedCandidateTerminalPhaseConstant s m 1 r))).2
    A countConstants r hphaseExponent hx hgain hstage hMajorNonneg hMajorBound

theorem allocatedCandidateForwardMajor_exp_le_cumulative
    (s m Cprimitive Csource A r : ℕ)
    {x gainLog stageLog sourceNative : ℝ}
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (hSourceNonneg : 0 ≤ sourceNative)
    (hSourceBound : sourceNative ≤
      (preparedFiniteForwardSourcePrecision A countConstants r x gainLog stageLog +
        preparedFiniteForwardWork A countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ A)
    (hphaseExponent : allocatedCandidateCompositePhaseConstant s m 1
      (allocatedCandidatePromotedMajorConstant Csource) r ≤ A)
    (hr : r < s) :
    Real.exp ((allocatedCandidateNativeMajorBudget
        (sourceNative + allocatedCandidateStageBase s m Cprimitive
          (preparedFiniteForwardParameter A countConstants r x) + 2)
        (allocatedCandidateStageBase s m Cprimitive
          (preparedFiniteForwardParameter A countConstants r x)) +
      allocatedCandidateTerminalPhaseConstant s m 1 r) ^
        allocatedCandidateTerminalPhaseConstant s m 1 r) ≤
      Real.exp (preparedFiniteForwardCumulative A countConstants s x) := by
  exact Real.exp_le_exp.mpr
    ((allocatedCandidateForwardMajor_cap s m Cprimitive Csource A r hx hgain hstage
      hSourceNonneg hSourceBound hBaseExponent hphaseExponent).trans
      (preparedFiniteForwardCap_le_cumulative A countConstants hx hr))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open NilpotentLieFiltration

local notation "countConstants" => (fun r => fullChartStageCountConstant (r + 1) 254)

noncomputable def allocatedCandidateForwardTerminalScaleConstant
    (s m Cprimitive Csource extra : ℕ) : ℕ :=
  Classical.choose (exists_preparedFiniteForwardStage_budget s
    (allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra) countConstants)

theorem allocatedCandidateForwardTerminalScaleConstant_ge_two
    (s m Cprimitive Csource extra : ℕ) :
    2 ≤ allocatedCandidateForwardTerminalScaleConstant s m Cprimitive Csource extra :=
  (Classical.choose_spec (exists_preparedFiniteForwardStage_budget s
    (allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra) countConstants)).1

theorem allocatedCandidateForwardTerminalScale_bounds
    (s m Cprimitive Csource extra : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) (hn : n ≤ s) :
    let A := allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra
    let C := allocatedCandidateForwardTerminalScaleConstant s m Cprimitive Csource extra
    preparedFiniteForwardCumulative A countConstants n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      preparedFiniteForwardWork A countConstants n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
      allocatedCandidateStageSlice s m Cprimitive
        (preparedFiniteForwardParameter A countConstants n x) ∈ Set.Icc 0 ((x + C) ^ C) := by
  let A := allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra
  let C := allocatedCandidateForwardTerminalScaleConstant s m Cprimitive Csource extra
  obtain ⟨_hp, hw, _hcap, _hcount, _hbranch, hcum, _hprefix, _hmodel, _hsource⟩ :=
    (Classical.choose_spec (exists_preparedFiniteForwardStage_budget s A countConstants)).2
      x 0 0 hx ⟨le_rfl, hx⟩ ⟨le_rfl, hx⟩ n hn
  have hA := allocatedCandidateForwardScheduleExponent_bounds s m Cprimitive Csource extra
  obtain ⟨hslice0, hsliceWork, _⟩ :=
    allocatedCandidateStageSlice_forward_bounds s m Cprimitive A countConstants n 0 hx
      (by simpa using hx) hA.2.2.1
  exact ⟨hcum, hw, hslice0, hsliceWork.trans hw.2⟩

theorem exists_allocatedCandidateForwardTerminalScale_budget
    (s m Cprimitive Csource extra : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      let A := allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra
      ∀ n : ℕ, n ≤ s →
        preparedFiniteForwardCumulative A countConstants n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
        preparedFiniteForwardWork A countConstants n x ∈ Set.Icc 0 ((x + C) ^ C) ∧
        allocatedCandidateStageSlice s m Cprimitive
          (preparedFiniteForwardParameter A countConstants n x) ∈ Set.Icc 0 ((x + C) ^ C) := by
  refine ⟨allocatedCandidateForwardTerminalScaleConstant s m Cprimitive Csource extra,
    allocatedCandidateForwardTerminalScaleConstant_ge_two s m Cprimitive Csource extra, ?_⟩
  intro x hx
  dsimp only
  intro n hn
  exact allocatedCandidateForwardTerminalScale_bounds s m Cprimitive Csource extra hx n hn

theorem allocatedCandidateForwardTerminalScale_thresholds
    (s m Cprimitive Csource extra : ℕ) {x scale : ℝ} (hx : 0 ≤ x)
    (hscale : Real.exp ((x + allocatedCandidateForwardTerminalScaleConstant
      s m Cprimitive Csource extra) ^
        allocatedCandidateForwardTerminalScaleConstant s m Cprimitive Csource extra) ≤ scale)
    (n : ℕ) (hn : n ≤ s) :
    let A := allocatedCandidateForwardScheduleExponent s m Cprimitive Csource extra
    Real.exp (preparedFiniteForwardCumulative A countConstants n x) ≤ scale ∧
      Real.exp (preparedFiniteForwardWork A countConstants n x) ≤ scale ∧
      Real.exp (allocatedCandidateStageSlice s m Cprimitive
        (preparedFiniteForwardParameter A countConstants n x)) ≤ scale := by
  obtain ⟨hcum, hwork, hslice⟩ :=
    allocatedCandidateForwardTerminalScale_bounds s m Cprimitive Csource extra hx n hn
  exact ⟨(Real.exp_le_exp.mpr hcum.2).trans hscale,
    (Real.exp_le_exp.mpr hwork.2).trans hscale,
    (Real.exp_le_exp.mpr hslice.2).trans hscale⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    {ι κ η : Type} {χ : ℕ → Type} [Fintype ι] [Fintype κ] [∀ r, Fintype (χ r)] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

set_option maxHeartbeats 950000 in
theorem exists_forward_terminal_of_frozen_candidates
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ν)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (Bphase Bbound pTree Rrank : ℝ) (Hbr qS : ℕ)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (T : CertifiedFullChartFiniteHistory.BudgetedBranchTree Fmark bF ν hF J
      (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N Bphase
      (fun r => preparedFiniteForwardCap scheduleExponent countConstants r x) s pTree)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cprimitive Csource : ℕ) (sourceNative pTest α : ℕ → ℝ)
    (hSourceNonneg : ∀ r < s, 0 ≤ sourceNative r)
    (hSourceBound : ∀ r < s, sourceNative r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ scheduleExponent)
    (hphaseExponent : ∀ r < s,
      allocatedCandidateCompositePhaseConstant s m 1
        (allocatedCandidatePromotedMajorConstant Csource) r ≤ scheduleExponent)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hκBase : (Fintype.card κ : ℝ) ≤ x)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hηBase : (Fintype.card η : ℝ) ≤ x)
    (hHbrBase : (Hbr : ℝ) ≤ Real.exp x) (hqSBase : (qS : ℝ) ≤ Real.exp x)
    (hBboundBase : Bbound ≤ Real.exp x)
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHExp : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHθExp : (Hθ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ω) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (htarget : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ν) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hχ : ∀ r < s, (Fintype.card (χ r) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (vg : ∀ r, χ r → Fmark.PolynomialSymbol
      (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1))
    (hspan : ∀ r < s, span ℚ (Set.range (vg r)) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) fast).toSubmodule)
    (hvg : ∀ r < s, ∀ i z, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1)).repr (vg r i) z) H)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hOriginal : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hkept : ∀ r, ∀ i, keep r i → Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ r, ∀ i, ¬keep r i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)))
    (hTest : ∀ r < s, OrdinaryPolynomialPhase.budget r ≤ pTest r)
    (hα : ∀ r < s, α r ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : ∀ r < s, A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) (pTest r) (sourceNative r) (α r))
    (hN : ∀ i, Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ (N i : ℝ))
    (hRrank : Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  let shortCost : ℕ → ℝ := fun r => allocatedCandidateStageSlice s m Cprimitive
    (preparedFiniteForwardParameter scheduleExponent countConstants r x)
  have hrefinement (r : ℕ) : Nonempty (P.AxisFreezing (fun _ => keep r) (shortCost r)) :=
    P.exists_forward_axisFreezing (keep r) Cprimitive scheduleExponent r x hx hcost
      (hkept r) (hfrozen r)
  let freezing : ∀ r, P.AxisFreezing (fun _ => keep r) (shortCost r) :=
    fun r => Classical.choice (hrefinement r)
  have hkeep : ∀ r, ∀ z : (freezing r).problem.productive,
      ((freezing r).problem.chart z).keep = keep r := fun _ _ => rfl
  apply exists_forward_terminal_of_native_stage_data (χ := χ)
    (fun r => max cost (shortCost r)) (fun _ => massThreshold) (fun _ => scoreThreshold)
    (fun r => (freezing r).problem) keep hkeep bD ω hD bF ν hF hφ W
    eQ lift hfast hsection Bphase Bbound pTree Rrank Hbr qS
    scheduleExponent x gainLog stageLog T hx hgain hstage Cprimitive Csource sourceNative
    hSourceNonneg hSourceBound hBaseExponent hphaseExponent hHbr hqS hκBase hTagsBase
    hηBase hHbrBase hqSBase hBboundBase hstructure hentry hgrid
  intro r hr
  have hphase := allocatedCandidateForwardMajor_cap s m Cprimitive Csource
    scheduleExponent r hx hgain hstage (hSourceNonneg r hr) (hSourceBound r hr)
    hBaseExponent (hphaseExponent r hr)
  have hscale := Real.exp_le_exp.mpr (hphase.trans
    (preparedFiniteForwardCap_le_cumulative scheduleExponent countConstants hx hr))
  exact ⟨(freezing r).historyStageData_of_original_factors (χ := χ r) (keep r) (hkeep r)
    bD ω hD bF ν hF hφ W eQ r (Nat.le_of_lt hr)
    Cprimitive x (preparedFiniteForwardParameter scheduleExponent countConstants r x)
    (preparedFiniteForwardCumulative scheduleExponent countConstants r x) Rrank
    (allocatedCandidateTerminalPhaseConstant s m 1 r) hx
    (le_preparedFiniteForwardParameter scheduleExponent countConstants r hx)
    (preparedFiniteForward_prefix_bounds scheduleExponent countConstants r hx).1.2
    hcost HMap l H Hθ qNative hHMap hl hH hHMapExp hlExp hHExp hHθExp hqNative hentries
    ((Nat.cast_le.mpr (ordinarySymbolSubtype_card_le (keep r) ω)).trans hsource)
    ((Nat.cast_le.mpr (ordinarySymbolSubtype_card_le (keep r) ν)).trans htarget)
    hκ (hχ r hr) hηBase htags hsampler hJ hbracket
    (vg r) (hspan r hr) (hvg r hr) hθ hOriginal hτ hξ hσone Cgeo hCgeo hchart hsmall hpoly
    (pTest r) (sourceNative r) (α r) (hSourceNonneg r hr) (hkept r) (hfrozen r)
    (hTest r hr) (hα r hr) (hdirect r hr) (fun i => hscale.trans (hN i))
    (hscale.trans hRrank) hrank⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    {ι κ η : Type} {χ : ℕ → Type} [Fintype ι] [Fintype κ] [∀ r, Fintype (χ r)] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

set_option maxHeartbeats 950000 in
theorem exists_early_forward_terminal_of_frozen_candidates
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ν)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (Bbound Rrank : ℝ) (Hbr qS : ℕ)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cprimitive Csource : ℕ) (sourceNative pTest α : ℕ → ℝ)
    (hSourceNonneg : ∀ r < s, 0 ≤ sourceNative r)
    (hSourceBound : ∀ r < s, sourceNative r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ scheduleExponent)
    (hphaseExponent : ∀ r < s,
      allocatedCandidateCompositePhaseConstant s m 1
        (allocatedCandidatePromotedMajorConstant Csource) r ≤ scheduleExponent)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hκBase : (Fintype.card κ : ℝ) ≤ x)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hηBase : (Fintype.card η : ℝ) ≤ x)
    (hmEarly : (m : ℝ) ≤ x)
    (hblocksEarly : ((s * (Fintype.card η * m) : ℕ) : ℝ) ≤ x)
    (hHbrBase : (Hbr : ℝ) ≤ Real.exp x) (hqSBase : (qS : ℝ) ≤ Real.exp x)
    (hBboundBase : Bbound ≤ Real.exp x)
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHExp : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHθExp : (Hθ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ω) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (htarget : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ν) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hχ : ∀ r < s, (Fintype.card (χ r) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (vg : ∀ r, χ r → Fmark.PolynomialSymbol
      (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1))
    (hspan : ∀ r < s, span ℚ (Set.range (vg r)) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) fast).toSubmodule)
    (hvg : ∀ r < s, ∀ i z, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1)).repr (vg r i) z) H)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hOriginal : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hkept : ∀ r, ∀ i, keep r i → Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ r, ∀ i, ¬keep r i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)))
    (hTest : ∀ r < s, OrdinaryPolynomialPhase.budget r ≤ pTest r)
    (hα : ∀ r < s, α r ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : ∀ r < s, A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) (pTest r) (sourceNative r) (α r))
    (hN : ∀ i, Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ (N i : ℝ))
    (hRrank : Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    let hXEarly : (Fintype.card X : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hsum
    let hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsum
    let hNEarly : ∀ i, 1 ≤ N i := by
      intro i
      have hpos : 0 < N i := by
        exact_mod_cast ((Real.exp_pos _).trans_le (hN i))
      exact Nat.succ_le_iff.mpr hpos
    let T := CertifiedFullChartFiniteHistory.earlyForwardBranchTree
      Fmark bF ν hF J (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N
      s scheduleExponent x hx hXEarly hmEarly hJEarly hηBase hblocksEarly
      (fun j ex _ => hm j ex) hNEarly
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  intro hXEarly hJEarly hNEarly T
  exact P.exists_forward_terminal_of_frozen_candidates keep bD ω hD bF ν hF hφ W
    eQ lift hfast hsection (preparedFiniteForwardCumulative scheduleExponent countConstants s x) Bbound
    (preparedFiniteForwardParameter scheduleExponent countConstants s x) Rrank Hbr qS scheduleExponent x
    gainLog stageLog T hx hgain hstage Cprimitive Csource sourceNative pTest α hSourceNonneg hSourceBound
    hBaseExponent hphaseExponent hHbr hqS hκBase hTagsBase hηBase hHbrBase hqSBase hBboundBase hstructure
    hentry hgrid hcost HMap l H Hθ qNative hHMap hl hH hHMapExp hlExp hHExp hHθExp hqNative hentries
    hsource htarget hκ hχ htags hsampler hJ hbracket vg hspan hvg hθ hOriginal hτ hξ hσone Cgeo hCgeo
    hchart hsmall hpoly hkept hfrozen hTest hα hdirect hN hRrank hrank

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    {ι κ η γ : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype γ]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

set_option maxHeartbeats 950000 in
theorem exists_early_forward_terminal_of_common_fast_generators
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ν)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (Bbound Rrank : ℝ) (Hbr qS : ℕ)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cprimitive Csource : ℕ) (sourceNative pTest α : ℕ → ℝ)
    (hSourceNonneg : ∀ r < s, 0 ≤ sourceNative r)
    (hSourceBound : ∀ r < s, sourceNative r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ scheduleExponent)
    (hphaseExponent : ∀ r < s,
      allocatedCandidateCompositePhaseConstant s m 1
        (allocatedCandidatePromotedMajorConstant Csource) r ≤ scheduleExponent)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hκBase : (Fintype.card κ : ℝ) ≤ x)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hηBase : (Fintype.card η : ℝ) ≤ x)
    (hmEarly : (m : ℝ) ≤ x)
    (hblocksEarly : ((s * (Fintype.card η * m) : ℕ) : ℝ) ≤ x)
    (hHbrBase : (Hbr : ℝ) ≤ Real.exp x) (hqSBase : (qS : ℝ) ≤ Real.exp x)
    (hBboundBase : Bbound ≤ Real.exp x)
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHExp : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHθExp : (Hθ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ω) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (htarget : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ν) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (fastGenerators : γ → Fmark.AssociatedGraded)
    (hfastSpan : span ℚ (Set.range fastGenerators) = (fast).toSubmodule)
    (hfastHeight : ∀ a i, RationalHeightLE
      ((Fmark.associatedGradedBasis bF ν hF).repr (fastGenerators a) i) H)
    (hgeneratorCount :
      ((Fintype.card (SymbolBasisIndex
        (fun _ : LayerSamplerVariables G I n B => 1) ν) * Fintype.card γ : ℕ) : ℝ) ≤
          (x + Cprimitive) ^ Cprimitive)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (hOriginal : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hkept : ∀ r, ∀ i, keep r i → Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ r, ∀ i, ¬keep r i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)))
    (hTest : ∀ r < s, OrdinaryPolynomialPhase.budget r ≤ pTest r)
    (hα : ∀ r < s, α r ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : ∀ r < s, A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) (pTest r) (sourceNative r) (α r))
    (hN : ∀ i, Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ (N i : ℝ))
    (hRrank : Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    let hXEarly : (Fintype.card X : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hsum
    let hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsum
    let hNEarly : ∀ i, 1 ≤ N i := by
      intro i
      have hpos : 0 < N i := by
        exact_mod_cast ((Real.exp_pos _).trans_le (hN i))
      exact Nat.succ_le_iff.mpr hpos
    let T := CertifiedFullChartFiniteHistory.earlyForwardBranchTree
      Fmark bF ν hF J (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N
      s scheduleExponent x hx hXEarly hmEarly hJEarly hηBase hblocksEarly
      (fun j ex _ => hm j ex) hNEarly
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  intro hXEarly hJEarly hNEarly T
  let χ : ℕ → Type := fun r =>
    SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν × γ
  let vg := fun r => Fmark.pointwiseSymbolSpanningFamily bF ν hF
    (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) fastGenerators
  have hχ (r : ℕ) (_hr : r < s) : (Fintype.card (χ r) : ℝ) ≤
      (x + Cprimitive) ^ Cprimitive := by
    have hcard := ordinarySymbolSubtype_card_le (keep r) ν
    have hmul := Nat.mul_le_mul_right (Fintype.card γ) hcard
    exact (Nat.cast_le.mpr (by simpa only [χ, Fintype.card_prod] using hmul)).trans hgeneratorCount
  have hspan (r : ℕ) (_hr : r < s) : span ℚ (Set.range (vg r)) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) fast).toSubmodule :=
    Fmark.pointwiseSymbolSpanningFamily_span bF ν hF _ fast hfast fastGenerators hfastSpan
  have hvg (r : ℕ) (_hr : r < s) : ∀ a i, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1)).repr (vg r a) i) H :=
    Fmark.pointwiseSymbolSpanningFamily_height bF ν hF _ fastGenerators hH hfastHeight
  exact P.exists_early_forward_terminal_of_frozen_candidates keep bD ω hD bF ν hF hφ W
    eQ lift hfast hsection Bbound Rrank Hbr qS scheduleExponent x
    gainLog stageLog hx hgain hstage Cprimitive Csource sourceNative pTest α hSourceNonneg hSourceBound
    hBaseExponent hphaseExponent hHbr hqS hκBase hTagsBase hηBase hmEarly hblocksEarly
    hHbrBase hqSBase hBboundBase hstructure hentry hgrid hcost HMap l H Hθ qNative
    hHMap hl hH hHMapExp hlExp hHExp hHθExp hqNative hentries hsource htarget hκ hχ htags
    hsampler hJ hbracket vg hspan hvg hθ hOriginal hτ hξ hσone Cgeo hCgeo hchart hsmall
    hpoly hkept hfrozen hTest hα hdirect hN hRrank hrank

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteForwardActualNativeBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedFiniteScheduleLocalPrecisionBudget
    (m Cdetect : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ (degree : ℕ), degree ≤ m →
    ∀ {G : Type} [Fintype G] {count nX : ℕ}
      {P pDetect aDetect Qstride : ℝ},
      0 ≤ P → pDetect ∈ Set.Icc 0 P → aDetect ∈ Set.Icc 0 P →
      Qstride ∈ Set.Icc 0 P →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      let gainLog := slicedDetectionGainLog degree Cdetect count
        pDetect pDetect aDetect
      let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G
        (gainLog + pDetect + 4)
      let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
      let target := gainLog + 40 + coefficientErrorSpatialLog Pphysical
      let budget := (P + C) ^ C
      P ≤ budget ∧ gainLog ∈ Set.Icc 0 budget ∧ Pk ∈ Set.Icc 0 budget ∧
        Pphysical ∈ Set.Icc 0 budget ∧ target ∈ Set.Icc 0 budget := by
  obtain ⟨C, hC, hUniform⟩ :=
    exists_preparedUniformDegreePrecisionBudget m (fun _ => Cdetect)
  refine ⟨C, hC, ?_⟩
  intro degree hdegree G _ count nX P pDetect aDetect Qstride
    hP hp ha hQ hcount hnX hG gainLog Pk Pphysical target budget
  let s : Fin (m + 1) := ⟨degree, Nat.lt_succ_of_le hdegree⟩
  let allGain := fun t : Fin (m + 1) =>
    slicedDetectionGainLog t.val Cdetect count pDetect pDetect aDetect
  let allKernel := fun t : Fin (m + 1) =>
    scalarKernelLogarithmicBudget (Fin (t.val + 1)) G (allGain t + pDetect + 4)
  let allPhysical : ℝ := ((m + 2 : ℕ) : ℝ) + nX + count + Qstride + ∑ t, allKernel t
  have hAll := hUniform (G := G) hP hp ha hQ hcount hnX hG
  change P ≤ budget ∧ allPhysical ∈ Set.Icc 0 budget ∧
    ∀ t, allGain t ∈ Set.Icc 0 budget ∧ allKernel t ∈ Set.Icc 0 budget ∧
      allGain t + 40 + coefficientErrorSpatialLog allPhysical ∈ Set.Icc 0 budget at hAll
  have hgain : gainLog ∈ Set.Icc 0 budget := (hAll.2.2 s).1
  have hkernel : Pk ∈ Set.Icc 0 budget := (hAll.2.2 s).2.1
  have hsingle : allKernel s ≤ ∑ t, allKernel t :=
    Finset.single_le_sum (fun t _ => (hAll.2.2 t).2.1.1) (Finset.mem_univ s)
  have hphysical0 : 0 ≤ Pphysical := by
    have hkernel0 := hkernel.1
    have hstride0 := hQ.1
    dsimp only [Pphysical, preparedFiniteScheduleLocalPhysical]
    positivity
  have hphysical : Pphysical ≤ allPhysical := by
    change ((m + 2 : ℕ) : ℝ) + nX + count + Qstride + allKernel s ≤
      ((m + 2 : ℕ) : ℝ) + nX + count + Qstride + ∑ t, allKernel t
    exact add_le_add le_rfl hsingle
  have hspatial : coefficientErrorSpatialLog Pphysical ≤
      coefficientErrorSpatialLog allPhysical := by
    have hallPhysical0 := hAll.2.1.1
    unfold coefficientErrorSpatialLog coefficientErrorVolumeLog anisotropicSpatialCapLog
    gcongr
  refine ⟨hAll.1, hgain, hkernel, ⟨hphysical0, hphysical.trans hAll.2.1.2⟩, ?_⟩
  constructor
  · have hgain0 := hgain.1
    have hspatial0 := coefficientErrorSpatialLog_nonneg hphysical0
    dsimp only [target]
    positivity
  · apply le_trans _ (hAll.2.2 s).2.2.2
    change gainLog + 40 + coefficientErrorSpatialLog Pphysical ≤
      gainLog + 40 + coefficientErrorSpatialLog allPhysical
    exact add_le_add le_rfl hspatial

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedFiniteScheduleLocalResourceBudget
    (m degree Cdetect : ℕ) (K : PreparedModularCanonicalDetectorResourceConstants) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G : Type} [Fintype G] {count nX : ℕ}
      {P Bstruct pnum Pchart Qstride u pModel : ℝ},
      degree ≤ m → 0 ≤ P → Bstruct ∈ Set.Icc 0 P → pnum ∈ Set.Icc 0 P →
      Pchart ∈ Set.Icc 0 P → Qstride ∈ Set.Icc 0 P →
      u ∈ Set.Icc 0 P → pModel ∈ Set.Icc 0 P →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let pDetect := allocatedModelTestLog u pModel
      let gainLog := slicedDetectionGainLog degree Cdetect count
        pDetect pDetect (2 * u + 4 * pModel + 7)
      let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G
        (gainLog + pDetect + 4)
      let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
      let target := gainLog + 40 + coefficientErrorSpatialLog Pphysical
      let Eprofile := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let Prho := 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ)
        Eprofile (pDetect + 2) + 2
      let Pmaster := preparedFiniteScheduleLocalMaster Pchart D pRadius Qstride
        Pphysical u pModel Prho target gainLog
      ∀ L : ℝ,
      let r := preparedModularGeneralDetectorResources K (degree + 1) Pmaster L
      let budget := (P + C) ^ C
      Pmaster ∈ Set.Icc 0 budget ∧ r.Pnative ∈ Set.Icc 0 budget ∧
      r.nativeBudget ∈ Set.Icc 0 budget ∧ r.E ∈ Set.Icc 0 budget := by
  obtain ⟨Cp, _, hprecision⟩ := exists_preparedFiniteScheduleLocalPrecisionBudget m Cdetect
  obtain ⟨Ce, _, hearly⟩ := exists_preparedFiniteScheduleEarlyBudget m 1 Cdetect
  obtain ⟨Cn, _, hnative⟩ :=
    exists_preparedModularGeneralDetector_early_native_budget K (degree + 1)
  let X : Polynomial ℕ := Polynomial.X
  let rawPoly := 7 * X + 12
  let precisionPoly := (rawPoly + Polynomial.C Cp) ^ Cp
  let earlyPoly := (precisionPoly + Polynomial.C Ce) ^ Ce
  let masterPoly := 17 * earlyPoly + 44
  let nativePoly := (2 * masterPoly + Polynomial.C Cn) ^ Cn
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget (masterPoly + nativePoly)
  refine ⟨C, hC, ?_⟩
  intro G _ count nX P Bstruct pnum Pchart Qstride u pModel
    hdegree hP hB hnum hchart hstride hu hmodel hcount hnX hG
    pRadius D pDetect gainLog Pk Pphysical target Eprofile Prho Pmaster L r budget
  let raw : ℝ := 7 * P + 12
  let precision : ℝ := (raw + Cp) ^ Cp
  let early : ℝ := (precision + Ce) ^ Ce
  let master : ℝ := 17 * early + 44
  let native : ℝ := (2 * master + Cn) ^ Cn
  have hraw0 : 0 ≤ raw := by dsimp only [raw]; positivity
  have hPraw : P ≤ raw := by dsimp only [raw]; linarith only [hP]
  have hp : pDetect ∈ Set.Icc 0 raw := by
    dsimp only [pDetect, allocatedModelTestLog, raw]
    constructor <;> linarith only [hu.1, hu.2, hmodel.1, hmodel.2]
  have ha : 2 * u + 4 * pModel + 7 ∈ Set.Icc 0 raw := by
    dsimp only [raw]
    constructor <;> linarith only [hu.1, hu.2, hmodel.1, hmodel.2, hP]
  have liftRaw {a : ℝ} (ha : a ∈ Set.Icc 0 P) : a ∈ Set.Icc 0 raw :=
    ⟨ha.1, ha.2.trans hPraw⟩
  obtain ⟨hrawPrecision, hgain, hkernel, hphysical, htarget⟩ :=
    hprecision degree hdegree (G := G) hraw0 hp ha (liftRaw hstride)
      (hcount.trans hPraw) (hnX.trans hPraw) (hG.trans hPraw)
  change raw ≤ precision at hrawPrecision
  change gainLog ∈ Set.Icc 0 precision at hgain
  change Pk ∈ Set.Icc 0 precision at hkernel
  change Pphysical ∈ Set.Icc 0 precision at hphysical
  change target ∈ Set.Icc 0 precision at htarget
  have hprecision0 : 0 ≤ precision := hraw0.trans hrawPrecision
  have hPprecision : P ≤ precision := hPraw.trans hrawPrecision
  have liftPrecision {a : ℝ} (ha : a ∈ Set.Icc 0 P) : a ∈ Set.Icc 0 precision :=
    ⟨ha.1, ha.2.trans hPprecision⟩
  obtain ⟨hprecisionEarly, hradius, hD, hdata⟩ :=
    hearly (fun _ : Unit => degree) (fun _ : Unit => Cdetect) (G := G)
      (fun _ => pDetect) (fun _ => 2 * u + 4 * pModel + 7) (fun _ => target)
      (by simp) (fun _ => hdegree) (fun _ => le_rfl)
      hprecision0 (liftPrecision hB) (liftPrecision hnum)
      (fun _ => ⟨hp.1, hp.2.trans hrawPrecision⟩)
      (fun _ => ⟨ha.1, ha.2.trans hrawPrecision⟩) (liftPrecision hstride)
      (fun _ => htarget) (hcount.trans hPprecision) (hnX.trans hPprecision)
      (hG.trans hPprecision)
  change precision ≤ early at hprecisionEarly
  change pRadius ∈ Set.Icc 0 early at hradius
  change D ∈ Set.Icc 0 early at hD
  have hrho : Prho ∈ Set.Icc 0 early := (hdata ()).2.2.1
  have hearly0 : 0 ≤ early := hprecision0.trans hprecisionEarly
  have hPearly : P ≤ early := hPprecision.trans hprecisionEarly
  have hdetectEarly : pDetect ≤ early := hp.2.trans (hrawPrecision.trans hprecisionEarly)
  have hmaster0 : 0 ≤ Pmaster := by
    have hchart0 := hchart.1
    have hD0 := hD.1
    have hradius0 := hradius.1
    have hstride0 := hstride.1
    have hphysical0 := hphysical.1
    have hu0 := hu.1
    have hmodel0 := hmodel.1
    have hrho0 := hrho.1
    have htarget0 := htarget.1
    have hgain0 := hgain.1
    have hdetect0 := hp.1
    change 0 ≤ Pchart + D + pRadius + Qstride + Pphysical +
      (u + pModel + pDetect + Prho + target + gainLog + 32)
    positivity
  have hmaster : Pmaster ≤ master := by
    change Pchart + D + pRadius + Qstride + Pphysical +
      (u + pModel + pDetect + Prho + target + gainLog + 32) ≤ 17 * early + 44
    linarith only [hchart.2.trans hPearly, hD.2, hradius.2, hstride.2.trans hPearly,
      hphysical.2.trans hprecisionEarly, hu.2.trans hPearly, hmodel.2.trans hPearly,
      hdetectEarly, hrho.2, htarget.2.trans hprecisionEarly,
      hgain.2.trans hprecisionEarly, hearly0]
  have hmasterBound0 : 0 ≤ master := hmaster0.trans hmaster
  have hnativeBound0 : 0 ≤ native := by dsimp only [native]; positivity
  have htotal : master + native ≤ budget := by
    simpa [masterPoly, nativePoly, earlyPoly, precisionPoly, rawPoly, X,
      master, native, early, precision, raw, budget, Polynomial.eval₂_pow]
      using hpoly P hP
  have hmasterCap : master ≤ budget := by linarith only [htotal, hnativeBound0]
  have hnativeCap : native ≤ budget := by linarith only [htotal, hmasterBound0]
  have hraise : (2 * Pmaster + Cn) ^ Cn ≤ budget := by
    apply le_trans _ hnativeCap
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hmaster]
  obtain ⟨hnative, hbudget, hE⟩ := hnative hmaster0 L
  exact ⟨⟨hmaster0, hmaster.trans hmasterCap⟩,
    ⟨hnative.1, hnative.2.trans hraise⟩,
    ⟨hbudget.1, hbudget.2.trans hraise⟩, ⟨hE.1, hE.2.trans hraise⟩⟩

theorem exists_preparedFiniteScheduleLocalResourceBudget_source_model
    (m degree Cdetect : ℕ) (K : PreparedModularCanonicalDetectorResourceConstants) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G : Type} [Fintype G] {count nX : ℕ}
      {Bstruct pnum Pchart Qstride u pModel : ℝ},
      degree ≤ m → 0 ≤ u → 0 ≤ pModel →
      Bstruct ∈ Set.Icc 0 (u + pModel) → pnum ∈ Set.Icc 0 (u + pModel) →
      Pchart ∈ Set.Icc 0 (u + pModel) → Qstride ∈ Set.Icc 0 (u + pModel) →
      (count : ℝ) ≤ u + pModel → (nX : ℝ) ≤ u + pModel →
      (Fintype.card G : ℝ) ≤ u + pModel →
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let pDetect := allocatedModelTestLog u pModel
      let gainLog := slicedDetectionGainLog degree Cdetect count
        pDetect pDetect (2 * u + 4 * pModel + 7)
      let Pk := scalarKernelLogarithmicBudget (Fin (degree + 1)) G
        (gainLog + pDetect + 4)
      let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
      let target := gainLog + 40 + coefficientErrorSpatialLog Pphysical
      let Eprofile := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let Prho := 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ)
        Eprofile (pDetect + 2) + 2
      let Pmaster := preparedFiniteScheduleLocalMaster Pchart D pRadius Qstride
        Pphysical u pModel Prho target gainLog
      ∀ L : ℝ,
      let r := preparedModularGeneralDetectorResources K (degree + 1) Pmaster L
      let budget := (u + pModel + C) ^ C
      Pmaster ∈ Set.Icc 0 budget ∧ r.Pnative ∈ Set.Icc 0 budget ∧
      r.nativeBudget ∈ Set.Icc 0 budget ∧ r.E ∈ Set.Icc 0 budget := by
  obtain ⟨C, hC, hbound⟩ := exists_preparedFiniteScheduleLocalResourceBudget m degree Cdetect K
  refine ⟨C, hC, ?_⟩
  intro G _ count nX Bstruct pnum Pchart Qstride u pModel
    hdegree hu hmodel hB hnum hchart hstride hcount hnX hG
  exact hbound hdegree (add_nonneg hu hmodel) hB hnum hchart hstride
    ⟨hu, le_add_of_nonneg_right hmodel⟩ ⟨hmodel, le_add_of_nonneg_left hu⟩
    hcount hnX hG

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedFiniteScheduleUniformLocalResourceBudget
    (m : ℕ) (Pdetect : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ s : Fin (m + 1), ∀ {G : Type} [Fintype G] {count nX : ℕ}
      {P Bstruct pnum Pchart Qstride u pModel : ℝ},
      0 ≤ P → Bstruct ∈ Set.Icc 0 P → pnum ∈ Set.Icc 0 P →
      Pchart ∈ Set.Icc 0 P → Qstride ∈ Set.Icc 0 P →
      u ∈ Set.Icc 0 P → pModel ∈ Set.Icc 0 P →
      (count : ℝ) ≤ P → (nX : ℝ) ≤ P → (Fintype.card G : ℝ) ≤ P →
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let pDetect := allocatedModelTestLog u pModel
      let gainLog := slicedDetectionGainLog s.val (sampledSupportedSlicedDetectionConstant s.val Pdetect) count
        pDetect pDetect (2 * u + 4 * pModel + 7)
      let Pk := scalarKernelLogarithmicBudget (Fin (s.val + 1)) G
        (gainLog + pDetect + 4)
      let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
      let target := gainLog + 40 + coefficientErrorSpatialLog Pphysical
      let Eprofile := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let Prho := 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ)
        Eprofile (pDetect + 2) + 2
      let Pmaster := preparedFiniteScheduleLocalMaster Pchart D pRadius Qstride
        Pphysical u pModel Prho target gainLog
      ∀ L : ℝ,
      let r := preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants m s.val) (s.val + 1) Pmaster L
      let budget := (P + C) ^ C
      Pmaster ∈ Set.Icc 0 budget ∧ r.Pnative ∈ Set.Icc 0 budget ∧
      r.nativeBudget ∈ Set.Icc 0 budget ∧ r.E ∈ Set.Icc 0 budget := by
  let Cs (s : Fin (m + 1)) := Classical.choose
    (exists_preparedFiniteScheduleLocalResourceBudget m s.val
      (sampledSupportedSlicedDetectionConstant s.val Pdetect)
      (preparedModularGeneralDetectorConstants m s.val))
  let poly : Polynomial ℕ := ∑ s : Fin (m + 1),
    (Polynomial.X + Polynomial.C (Cs s)) ^ Cs s
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro s G _ count nX P Bstruct pnum Pchart Qstride u pModel
    hP hB hnum hchart hstride hu hmodel hcount hnX hG
    pRadius D pDetect gainLog Pk Pphysical target Eprofile Prho Pmaster L r budget
  have hbound : (P + Cs s) ^ Cs s ≤ budget := by
    have hsum : (P + Cs s) ^ Cs s ≤
        ∑ t : Fin (m + 1), (P + Cs t) ^ Cs t :=
      Finset.single_le_sum (f := fun t : Fin (m + 1) => (P + (Cs t : ℝ)) ^ Cs t)
        (fun t _ => by positivity) (Finset.mem_univ s)
    apply hsum.trans
    simpa [poly, budget, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow] using hpoly P hP
  have hlocal := (Classical.choose_spec
    (exists_preparedFiniteScheduleLocalResourceBudget m s.val
      (sampledSupportedSlicedDetectionConstant s.val Pdetect)
      (preparedModularGeneralDetectorConstants m s.val))).2
    (G := G) (Nat.le_of_lt_succ s.isLt) hP hB hnum hchart hstride hu hmodel
    hcount hnX hG L
  have lift {a : ℝ} (ha : a ∈ Set.Icc 0 ((P + Cs s) ^ Cs s)) :
      a ∈ Set.Icc 0 budget := ⟨ha.1, ha.2.trans hbound⟩
  exact ⟨lift hlocal.1, lift hlocal.2.1, lift hlocal.2.2.1, lift hlocal.2.2.2⟩

theorem exists_preparedFiniteScheduleUniformLocalResourceBudget_source_model
    (m : ℕ) (Pdetect : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ s : Fin (m + 1), ∀ {G : Type} [Fintype G] {count nX : ℕ}
      {Bstruct pnum Pchart Qstride u pModel : ℝ},
      0 ≤ u → 0 ≤ pModel →
      Bstruct ∈ Set.Icc 0 (u + pModel) → pnum ∈ Set.Icc 0 (u + pModel) →
      Pchart ∈ Set.Icc 0 (u + pModel) → Qstride ∈ Set.Icc 0 (u + pModel) →
      (count : ℝ) ≤ u + pModel → (nX : ℝ) ≤ u + pModel →
      (Fintype.card G : ℝ) ≤ u + pModel →
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let pDetect := allocatedModelTestLog u pModel
      let gainLog := slicedDetectionGainLog s.val (sampledSupportedSlicedDetectionConstant s.val Pdetect) count
        pDetect pDetect (2 * u + 4 * pModel + 7)
      let Pk := scalarKernelLogarithmicBudget (Fin (s.val + 1)) G
        (gainLog + pDetect + 4)
      let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
      let target := gainLog + 40 + coefficientErrorSpatialLog Pphysical
      let Eprofile := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let Prho := 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ)
        Eprofile (pDetect + 2) + 2
      let Pmaster := preparedFiniteScheduleLocalMaster Pchart D pRadius Qstride
        Pphysical u pModel Prho target gainLog
      ∀ L : ℝ,
      let r := preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants m s.val) (s.val + 1) Pmaster L
      let budget := (u + pModel + C) ^ C
      Pmaster ∈ Set.Icc 0 budget ∧ r.Pnative ∈ Set.Icc 0 budget ∧
      r.nativeBudget ∈ Set.Icc 0 budget ∧ r.E ∈ Set.Icc 0 budget := by
  obtain ⟨C, hC, hbound⟩ := exists_preparedFiniteScheduleUniformLocalResourceBudget m Pdetect
  refine ⟨C, hC, ?_⟩
  intro s G _ count nX Bstruct pnum Pchart Qstride u pModel
    hu hmodel hB hnum hchart hstride hcount hnX hG
  exact hbound s (add_nonneg hu hmodel) hB hnum hchart hstride
    ⟨hu, le_add_of_nonneg_right hmodel⟩ ⟨hmodel, le_add_of_nonneg_left hu⟩
    hcount hnX hG

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedFiniteForwardActualNativeBudget
    (m : ℕ) (Pdetect : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ s : Fin (m + 1),
      ∀ (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ) (isDirect : Bool),
      ∀ {G : Type} [Fintype G] {count nX : ℕ}
      {x gainLog stageLog Bstruct pnum Pchart Qstride : ℝ},
      2 ≤ A → 0 ≤ x → gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      Bstruct ∈ Set.Icc 0 x → pnum ∈ Set.Icc 0 x →
      Pchart ∈ Set.Icc 0 x → Qstride ∈ Set.Icc 0 x →
      (count : ℝ) ≤ x → (nX : ℝ) ≤ x → (Fintype.card G : ℝ) ≤ x →
      let u := preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n
        isDirect x gainLog stageLog
      let pModel := preparedFiniteForwardWork A stageCountConstant n x
      let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
      let D := allocatedComparisonDimension m pnum
      let pDetect := allocatedModelTestLog u pModel
      let gainLog := slicedDetectionGainLog s.val (sampledSupportedSlicedDetectionConstant s.val Pdetect) count
        pDetect pDetect (2 * u + 4 * pModel + 7)
      let Pk := scalarKernelLogarithmicBudget (Fin (s.val + 1)) G
        (gainLog + pDetect + 4)
      let Pphysical := preparedFiniteScheduleLocalPhysical m nX count Qstride Pk
      let target := gainLog + 40 + coefficientErrorSpatialLog Pphysical
      let Eprofile := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
      let Prho := 2 * affineProfileInputEnvelope D
        (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ)
        Eprofile (pDetect + 2) + 2
      let Pmaster := preparedFiniteScheduleLocalMaster Pchart D pRadius Qstride
        Pphysical u pModel Prho target gainLog
      ∀ Plate : ℝ,
      let r := preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants m s.val) (s.val + 1) Pmaster Plate
      let budget := (u + pModel + C) ^ C
      Pmaster ∈ Set.Icc 0 budget ∧ r.Pnative ∈ Set.Icc 0 budget ∧
      r.nativeBudget ∈ Set.Icc 0 budget ∧ r.E ∈ Set.Icc 0 budget := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_preparedFiniteScheduleUniformLocalResourceBudget_source_model m Pdetect
  refine ⟨C, hC, ?_⟩
  intro s A Cdirect stageCountConstant n isDirect G _ count nX
    x gainLog stageLog Bstruct pnum Pchart Qstride
    hA hx hg hs hB hnum hchart hstride hcount hnX hG u pModel
  have hu : 0 ≤ u :=
    preparedFiniteForwardPairedSourcePrecision_nonneg A Cdirect stageCountConstant n isDirect hx hg hs
  have hpModel : 0 ≤ pModel := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  have hxWork : x ≤ pModel := by
    have h := preparedFiniteForward_shiftedPower_le_work A 1 stageCountConstant n
      hA (by omega) hx
    simp only [Nat.cast_one, pow_one] at h
    exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans h
  have hxTotal : x ≤ u + pModel := hxWork.trans (le_add_of_nonneg_left hu)
  exact hbound s hu hpModel ⟨hB.1, hB.2.trans hxTotal⟩
    ⟨hnum.1, hnum.2.trans hxTotal⟩ ⟨hchart.1, hchart.2.trans hxTotal⟩
    ⟨hstride.1, hstride.2.trans hxTotal⟩
    (hcount.trans hxTotal) (hnX.trans hxTotal) (hG.trans hxTotal)

noncomputable def preparedFiniteForwardActualNativeBudgetExponent
    (m : ℕ) (Pdetect : Polynomial ℕ) : ℕ :=
  Classical.choose (exists_preparedFiniteForwardActualNativeBudget m Pdetect)

theorem preparedFiniteForwardActualNativeBudgetExponent_two_le
    (m : ℕ) (Pdetect : Polynomial ℕ) :
    2 ≤ preparedFiniteForwardActualNativeBudgetExponent m Pdetect :=
  (Classical.choose_spec (exists_preparedFiniteForwardActualNativeBudget m Pdetect)).1

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCandidateZeroRestrictedNativeCommonTerminal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

theorem hasCommonRefilteredOrbitFactors_axisPolynomial_of_zero_restriction
    (keep initialLong : LayerSamplerVariables G I n B → Prop)
    (hsub : ∀ i, keep i → initialLong i)
    {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
    (F : NilpotentLieFiltration L s) (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (fixed : {i : C.Variables // ¬keep i.val} → ℤ)
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : C.Variables => 1)).Group)
    (h : F.HasCommonRefilteredOrbitFactors bD ω hF
      (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
      (F.weightedAdaptedRealChartHom (fun _ : C.Variables => 1)
        (fun _ : {i // initialLong i} => 1) (C.axisPolynomial initialLong (fun _ => 0))
        (C.axisPolynomial_support initialLong (fun _ => 0)) g)) :
    F.HasCommonRefilteredOrbitFactors bD ω hF
      (fun i : {i // keep i} => (A.sides i.val : ℝ)) q l W
      (F.weightedAdaptedRealChartHom (fun _ : C.Variables => 1)
        (fun _ : {i // keep i} => 1) (C.axisPolynomial keep fixed)
        (C.axisPolynomial_support keep fixed) g) := by
  let pureLong := F.weightedAdaptedRealChartHom (fun _ : C.Variables => 1)
    (fun _ : {i // initialLong i} => 1) (C.axisPolynomial initialLong (fun _ => 0))
    (C.axisPolynomial_support initialLong (fun _ => 0)) g
  have hpure := HasCommonRefilteredOrbitFactors.nested_freeze F bD ω hF
    initialLong keep hsub 0 (fun i => (A.sides i : ℝ)) q l W pureLong h
  apply HasCommonRefilteredOrbitFactors.of_symbol_eq F bD ω hF
    (fun i : {i // keep i} => (A.sides i.val : ℝ)) q l W _ _ hpure
  have haxis : C.axisPolynomial keep fixed =
      nestedFrozenCoordinate C.keep keep (fun i => (fixed i : ℝ)) := rfl
  have hzero : C.axisPolynomial initialLong (fun _ => 0) =
      nestedFrozenCoordinate C.keep initialLong 0 := by
    funext i
    simp only [axisPolynomial, nestedFrozenCoordinate, Pi.zero_apply, Int.cast_zero]
  have hactual : F.weightedAdaptedRealChartHom (fun _ : C.Variables => 1)
      (fun _ : {i // keep i} => 1) (C.axisPolynomial keep fixed)
      (C.axisPolynomial_support keep fixed) g =
      F.weightedAdaptedRealChartHom (fun _ : C.Variables => 1)
        (fun _ : {i // keep i} => 1)
        (nestedFrozenCoordinate C.keep keep (fun i => (fixed i : ℝ)))
        (nestedFrozenCoordinate_support C.keep keep (fun i => (fixed i : ℝ))) g := by
    apply NilpotentLieBCHGroup.ext
    apply Subtype.ext
    simp only [weightedAdaptedRealChartHom_coord]
    rw [haxis]
  have hlong : pureLong =
      F.weightedAdaptedRealChartHom (fun _ : C.Variables => 1)
        (fun _ : {i // initialLong i} => 1)
        (nestedFrozenCoordinate C.keep initialLong 0)
        (nestedFrozenCoordinate_support C.keep initialLong 0) g := by
    dsimp only [pureLong]
    apply NilpotentLieBCHGroup.ext
    apply Subtype.ext
    simp only [weightedAdaptedRealChartHom_coord]
    rw [hzero]
  rw [hactual, hlong]
  exact F.realPolynomialSymbolHom_nested_nested_frozenCoordinate bD ω hF
    C.keep initialLong keep hsub (fun i => (fixed i : ℝ)) g

end AllocatedExternalLocalChart

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalLocalCandidate

variable {cost shortCost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ i, keep i → C.keep i)
    (fixed : {i : C.Variables // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (C.slice.start i.val : ℤ) C.step (C.slice.length i.val))

theorem hasCommonRefilteredOrbitFactors_freezeAxes_of_zero_restriction
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hsub : ∀ i, keep i → initialLong i)
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (h : D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.weightedAdaptedRealChartHom (fun _ : C.Variables => 1)
        (fun _ : {i // initialLong i} => 1) (C.axisPolynomial initialLong (fun _ => 0))
        (C.axisPolynomial_support initialLong (fun _ => 0))
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) candidate.orbit))) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // keep i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (candidate.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).orbit) := by
  change D.filtration.HasCommonRefilteredOrbitFactors bD ω hD _ q l W
    (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
      (D.filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
        (C.axisPolynomial keep fixed) (C.axisPolynomial_support keep fixed) candidate.orbit))
  rw [D.filtration.polynomialOrbitRealChart_polynomialCoordinates]
  exact C.hasCommonRefilteredOrbitFactors_axisPolynomial_of_zero_restriction keep initialLong hsub
    D.filtration bD ω hD fixed q l W _ h

end AllocatedExternalLocalCandidate

namespace AllocatedExternalCandidateProblem.AxisFreezing

variable {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {keep : P.productive → LayerSamplerVariables G I n B → Prop}
    {shortCost : ℝ} (freezing : P.AxisFreezing keep shortCost)

theorem problem_nativeFactors_of_zero_restriction
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hstageLong : ∀ z i, keep z i → initialLong i)
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (z : P.productive)
    (h : D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
        (fun _ : {i // initialLong i} => 1) ((P.chart z).axisPolynomial initialLong (fun _ => 0))
        ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit))) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (freezing.problem.chart z).Variables => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (freezing.problem.candidate z).orbit) :=
  (P.candidate z).hasCommonRefilteredOrbitFactors_freezeAxes_of_zero_restriction
    (shortCost := shortCost) (keep z) (freezing.keep_subset z) (freezing.fixed z)
    (freezing.fixed_mem z) initialLong (hstageLong z) bD ω hD q l W h

theorem withKeep_nativeFactors_of_zero_restriction
    (commonKeep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : freezing.problem.productive,
      (freezing.problem.chart z).keep = commonKeep)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hstageLong : ∀ z i, keep z i → initialLong i)
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (z : P.productive)
    (h : D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
        (fun _ : {i // initialLong i} => 1) ((P.chart z).axisPolynomial initialLong (fun _ => 0))
        ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit))) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // commonKeep i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        ((freezing.problem.withKeep commonKeep hkeep).candidate z).orbit) :=
  (freezing.problem.candidate z).hasCommonRefilteredOrbitFactors_withKeep
    commonKeep (hkeep z) bD ω hD q l W
    (freezing.problem_nativeFactors_of_zero_restriction initialLong hstageLong bD ω hD q l W z h)

end AllocatedExternalCandidateProblem.AxisFreezing

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer allocatedFrozenCurrentGradeResetConstant

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.AxisFreezing

variable {cost massThreshold scoreThreshold : ℝ}
    {P0 : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {keepOld : P0.productive → LayerSamplerVariables G I n B → Prop}
    {shortCost : ℝ} (freezing : P0.AxisFreezing keepOld shortCost)
    (commonKeep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : freezing.problem.productive,
      (freezing.problem.chart z).keep = commonKeep)
    {ι κ χ η : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "Vars" => {i : LayerSamplerVariables G I n B // commonKeep i}
local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "Q" => freezing.problem.withKeep commonKeep hkeep

noncomputable def historyStageData_of_zero_restricted_factors
    [instSymbolD : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω)]
    [instSymbolF : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (r : ℕ) (hr : r ≤ s)
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (Cprimitive : ℕ) (x b Bstage Rrank : ℝ) (C : ℕ)
    (hx : 0 ≤ x) (hxb : x ≤ b) (hBstage : Bstage ≤ b)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHExp : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHθExp : (Hθ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (htarget : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hχ : (Fintype.card χ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hη : (Fintype.card η : ℝ) ≤ x)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (vg : χ → Fmark.PolynomialSymbol (fun _ : Vars => 1))
    (hspan : span ℚ (Set.range vg) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF (fun _ : Vars => 1) fast).toSubmodule)
    (hvg : ∀ i z, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF (fun _ : Vars => 1)).repr (vg i) z) H)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hstageLong : ∀ z : P0.productive, ∀ i, keepOld z i → initialLong i)
    (hOriginal : ∀ z : P0.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i : LayerSamplerVariables G I n B // initialLong i} => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.weightedAdaptedRealChartHom (fun _ : (P0.chart z).Variables => 1)
        (fun _ : {i : LayerSamplerVariables G I n B // initialLong i} => 1)
        ((P0.chart z).axisPolynomial initialLong (fun _ => 0))
        ((P0.chart z).axisPolynomial_support initialLong (fun _ => 0))
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P0.candidate z).orbit)))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (pTest sourceNative α : ℝ)
    (hsourceNative : 0 ≤ sourceNative)
    (hkept : ∀ i, commonKeep i → Real.exp (allocatedCandidateStageSlice s m Cprimitive b) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ i, ¬commonKeep i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive b))
    (hTest : OrdinaryPolynomialPhase.budget r ≤ pTest)
    (hα : α ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive b) pTest sourceNative α)
    (hNmajor : ∀ i, Real.exp ((allocatedCandidateNativeMajorBudget
      (sourceNative + allocatedCandidateStageBase s m Cprimitive b + 2)
      (allocatedCandidateStageBase s m Cprimitive b) + C) ^ C) ≤ (N i : ℝ))
    (hRrank : Real.exp ((allocatedCandidateNativeMajorBudget
      (sourceNative + allocatedCandidateStageBase s m Cprimitive b + 2)
      (allocatedCandidateStageBase s m Cprimitive b) + C) ^ C) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    HistoryStageData (χ := χ) (instSymbolD := instSymbolD) (instSymbolF := instSymbolF)
      (P := freezing.problem) (keep := commonKeep) (hkeep := hkeep) (bD := bD) (ω := ω) (hD := hD)
      (bF := bF) (ν := ν) (hF := hF) (hφ := hφ) (W := W)
      eQ r 1 Bstage
        ((allocatedCandidateForwardControlInput s (Fintype.card η) b +
          allocatedCandidateTerminalControlConstant s m 1) ^
          allocatedCandidateTerminalControlConstant s m 1)
        (allocatedCandidateNativeMajorBudget
          (sourceNative + allocatedCandidateStageBase s m Cprimitive b + 2)
          (allocatedCandidateStageBase s m Cprimitive b)) Rrank C := by
  exact freezing.problem.historyStageData_of_prefix_bounds
    commonKeep hkeep bD ω hD bF ν hF hφ W eQ r hr
    Cprimitive x b Bstage Rrank C hx hxb hBstage
    cost hcost (fun z => freezing.withKeep_slice_dense commonKeep hkeep z)
    HMap l H Hθ qNative hHMap hl hH hHMapExp hlExp hHExp hHθExp
    hqNative hentries hsource htarget hκ hχ hη htags hsampler hJ
    hbracket vg hspan hvg hθ
    (fun z => freezing.withKeep_nativeFactors_of_zero_restriction commonKeep hkeep
      initialLong hstageLong bD ω hD qNative l W z
      (hOriginal z))
    hτ hξ hσone Cgeo hCgeo hchart hsmall hpoly
    pTest sourceNative α hsourceNative hkept hfrozen hTest hα hdirect hNmajor hRrank hrank

end AllocatedExternalCandidateProblem.AxisFreezing
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    {ι κ η : Type} {χ : ℕ → Type} [Fintype ι] [Fintype κ] [∀ r, Fintype (χ r)] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

set_option maxHeartbeats 950000 in
theorem exists_forward_terminal_of_zero_restricted_candidates
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ν)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (Bphase Bbound pTree Rrank : ℝ) (Hbr qS : ℕ)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (T : CertifiedFullChartFiniteHistory.BudgetedBranchTree Fmark bF ν hF J
      (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N Bphase
      (fun r => preparedFiniteForwardCap scheduleExponent countConstants r x) s pTree)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cprimitive Csource : ℕ) (sourceNative pTest α : ℕ → ℝ)
    (hSourceNonneg : ∀ r < s, 0 ≤ sourceNative r)
    (hSourceBound : ∀ r < s, sourceNative r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ scheduleExponent)
    (hphaseExponent : ∀ r < s,
      allocatedCandidateCompositePhaseConstant s m 1
        (allocatedCandidatePromotedMajorConstant Csource) r ≤ scheduleExponent)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hκBase : (Fintype.card κ : ℝ) ≤ x)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hηBase : (Fintype.card η : ℝ) ≤ x)
    (hHbrBase : (Hbr : ℝ) ≤ Real.exp x) (hqSBase : (qS : ℝ) ≤ Real.exp x)
    (hBboundBase : Bbound ≤ Real.exp x)
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHExp : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHθExp : (Hθ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ω) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (htarget : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ν) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hχ : ∀ r < s, (Fintype.card (χ r) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (vg : ∀ r, χ r → Fmark.PolynomialSymbol
      (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1))
    (hspan : ∀ r < s, span ℚ (Set.range (vg r)) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) fast).toSubmodule)
    (hvg : ∀ r < s, ∀ i z, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1)).repr (vg r i) z) H)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hstageLong : ∀ r < s, ∀ i, keep r i → initialLong i)
    (hOriginal : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i : LayerSamplerVariables G I n B // initialLong i} => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
        (fun _ : {i : LayerSamplerVariables G I n B // initialLong i} => 1)
        ((P.chart z).axisPolynomial initialLong (fun _ => 0))
        ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit)))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hkept : ∀ r, ∀ i, keep r i → Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ r, ∀ i, ¬keep r i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)))
    (hTest : ∀ r < s, OrdinaryPolynomialPhase.budget r ≤ pTest r)
    (hα : ∀ r < s, α r ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : ∀ r < s, A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) (pTest r) (sourceNative r) (α r))
    (hN : ∀ i, Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ (N i : ℝ))
    (hRrank : Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  let shortCost : ℕ → ℝ := fun r => allocatedCandidateStageSlice s m Cprimitive
    (preparedFiniteForwardParameter scheduleExponent countConstants r x)
  have hrefinement (r : ℕ) : Nonempty (P.AxisFreezing (fun _ => keep r) (shortCost r)) :=
    P.exists_forward_axisFreezing (keep r) Cprimitive scheduleExponent r x hx hcost
      (hkept r) (hfrozen r)
  let freezing : ∀ r, P.AxisFreezing (fun _ => keep r) (shortCost r) :=
    fun r => Classical.choice (hrefinement r)
  have hkeep : ∀ r, ∀ z : (freezing r).problem.productive,
      ((freezing r).problem.chart z).keep = keep r := fun _ _ => rfl
  apply exists_forward_terminal_of_native_stage_data (χ := χ)
    (fun r => max cost (shortCost r)) (fun _ => massThreshold) (fun _ => scoreThreshold)
    (fun r => (freezing r).problem) keep hkeep bD ω hD bF ν hF hφ W
    eQ lift hfast hsection Bphase Bbound pTree Rrank Hbr qS
    scheduleExponent x gainLog stageLog T hx hgain hstage Cprimitive Csource sourceNative
    hSourceNonneg hSourceBound hBaseExponent hphaseExponent hHbr hqS hκBase hTagsBase
    hηBase hHbrBase hqSBase hBboundBase hstructure hentry hgrid
  intro r hr
  have hphase := allocatedCandidateForwardMajor_cap s m Cprimitive Csource
    scheduleExponent r hx hgain hstage (hSourceNonneg r hr) (hSourceBound r hr)
    hBaseExponent (hphaseExponent r hr)
  have hscale := Real.exp_le_exp.mpr (hphase.trans
    (preparedFiniteForwardCap_le_cumulative scheduleExponent countConstants hx hr))
  exact ⟨(freezing r).historyStageData_of_zero_restricted_factors (χ := χ r) (keep r) (hkeep r)
    bD ω hD bF ν hF hφ W eQ r (Nat.le_of_lt hr)
    Cprimitive x (preparedFiniteForwardParameter scheduleExponent countConstants r x)
    (preparedFiniteForwardCumulative scheduleExponent countConstants r x) Rrank
    (allocatedCandidateTerminalPhaseConstant s m 1 r) hx
    (le_preparedFiniteForwardParameter scheduleExponent countConstants r hx)
    (preparedFiniteForward_prefix_bounds scheduleExponent countConstants r hx).1.2
    hcost HMap l H Hθ qNative hHMap hl hH hHMapExp hlExp hHExp hHθExp hqNative hentries
    ((Nat.cast_le.mpr (ordinarySymbolSubtype_card_le (keep r) ω)).trans hsource)
    ((Nat.cast_le.mpr (ordinarySymbolSubtype_card_le (keep r) ν)).trans htarget)
    hκ (hχ r hr) hηBase htags hsampler hJ hbracket
    (vg r) (hspan r hr) (hvg r hr) hθ initialLong
    (fun z i hi => hstageLong r hr i hi) hOriginal hτ hξ hσone Cgeo hCgeo hchart hsmall hpoly
    (pTest r) (sourceNative r) (α r) (hSourceNonneg r hr) (hkept r) (hfrozen r)
    (hTest r hr) (hα r hr) (hdirect r hr) (fun i => hscale.trans (hN i))
    (hscale.trans hRrank) hrank⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    {ι κ η : Type} {χ : ℕ → Type} [Fintype ι] [Fintype κ] [∀ r, Fintype (χ r)] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

set_option maxHeartbeats 950000 in
theorem exists_early_forward_terminal_of_zero_restricted_candidates
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ν)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (Bbound Rrank : ℝ) (Hbr qS : ℕ)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cprimitive Csource : ℕ) (sourceNative pTest α : ℕ → ℝ)
    (hSourceNonneg : ∀ r < s, 0 ≤ sourceNative r)
    (hSourceBound : ∀ r < s, sourceNative r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ scheduleExponent)
    (hphaseExponent : ∀ r < s,
      allocatedCandidateCompositePhaseConstant s m 1
        (allocatedCandidatePromotedMajorConstant Csource) r ≤ scheduleExponent)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hκBase : (Fintype.card κ : ℝ) ≤ x)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hηBase : (Fintype.card η : ℝ) ≤ x)
    (hmEarly : (m : ℝ) ≤ x)
    (hblocksEarly : ((s * (Fintype.card η * m) : ℕ) : ℝ) ≤ x)
    (hHbrBase : (Hbr : ℝ) ≤ Real.exp x) (hqSBase : (qS : ℝ) ≤ Real.exp x)
    (hBboundBase : Bbound ≤ Real.exp x)
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHExp : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHθExp : (Hθ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ω) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (htarget : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ν) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hχ : ∀ r < s, (Fintype.card (χ r) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (vg : ∀ r, χ r → Fmark.PolynomialSymbol
      (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1))
    (hspan : ∀ r < s, span ℚ (Set.range (vg r)) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) fast).toSubmodule)
    (hvg : ∀ r < s, ∀ i z, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1)).repr (vg r i) z) H)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hstageLong : ∀ r < s, ∀ i, keep r i → initialLong i)
    (hOriginal : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i : LayerSamplerVariables G I n B // initialLong i} => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
        (fun _ : {i : LayerSamplerVariables G I n B // initialLong i} => 1)
        ((P.chart z).axisPolynomial initialLong (fun _ => 0))
        ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit)))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hkept : ∀ r, ∀ i, keep r i → Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ r, ∀ i, ¬keep r i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)))
    (hTest : ∀ r < s, OrdinaryPolynomialPhase.budget r ≤ pTest r)
    (hα : ∀ r < s, α r ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : ∀ r < s, A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) (pTest r) (sourceNative r) (α r))
    (hN : ∀ i, Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ (N i : ℝ))
    (hRrank : Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    let hXEarly : (Fintype.card X : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hsum
    let hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsum
    let hNEarly : ∀ i, 1 ≤ N i := by
      intro i
      have hpos : 0 < N i := by
        exact_mod_cast ((Real.exp_pos _).trans_le (hN i))
      exact Nat.succ_le_iff.mpr hpos
    let T := CertifiedFullChartFiniteHistory.earlyForwardBranchTree
      Fmark bF ν hF J (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N
      s scheduleExponent x hx hXEarly hmEarly hJEarly hηBase hblocksEarly
      (fun j ex _ => hm j ex) hNEarly
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  intro hXEarly hJEarly hNEarly T
  exact P.exists_forward_terminal_of_zero_restricted_candidates keep bD ω hD bF ν hF hφ W
    eQ lift hfast hsection (preparedFiniteForwardCumulative scheduleExponent countConstants s x) Bbound
    (preparedFiniteForwardParameter scheduleExponent countConstants s x) Rrank Hbr qS scheduleExponent x
    gainLog stageLog T hx hgain hstage Cprimitive Csource sourceNative pTest α hSourceNonneg hSourceBound
    hBaseExponent hphaseExponent hHbr hqS hκBase hTagsBase hηBase hHbrBase hqSBase hBboundBase hstructure
    hentry hgrid hcost HMap l H Hθ qNative hHMap hl hH hHMapExp hlExp hHExp hHθExp hqNative hentries
    hsource htarget hκ hχ htags hsampler hJ hbracket vg hspan hvg hθ initialLong hstageLong hOriginal hτ hξ hσone Cgeo hCgeo
    hchart hsmall hpoly hkept hfrozen hTest hα hdirect hN hRrank hrank

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    {ι κ η γ : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype γ]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

set_option maxHeartbeats 950000 in
theorem exists_early_forward_terminal_of_zero_restricted_fast_generators
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ν)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (eQ : Basis η ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hsection : ∀ y, (fast).toSubmodule.mkQ (lift y) = y)
    (Bbound Rrank : ℝ) (Hbr qS : ℕ)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cprimitive Csource : ℕ) (sourceNative pTest α : ℕ → ℝ)
    (hSourceNonneg : ∀ r < s, 0 ≤ sourceNative r)
    (hSourceBound : ∀ r < s, sourceNative r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ scheduleExponent)
    (hphaseExponent : ∀ r < s,
      allocatedCandidateCompositePhaseConstant s m 1
        (allocatedCandidatePromotedMajorConstant Csource) r ≤ scheduleExponent)
    (hHbr : 1 ≤ Hbr) (hqS : 0 < qS)
    (hκBase : (Fintype.card κ : ℝ) ≤ x)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hηBase : (Fintype.card η : ℝ) ≤ x)
    (hmEarly : (m : ℝ) ≤ x)
    (hblocksEarly : ((s * (Fintype.card η * m) : ℕ) : ℝ) ≤ x)
    (hHbrBase : (Hbr : ℝ) ≤ Real.exp x) (hqSBase : (qS : ℝ) ≤ Real.exp x)
    (hBboundBase : Bbound ≤ Real.exp x)
    (hstructure : ∀ i j z, RationalHeightLE ((Fmark.associatedGradedBasis bF ν hF).repr
      ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr)
    (hentry : ∀ i j, |((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i| ≤ Bbound)
    (hgrid : ∀ j, (fun i => ((Fmark.associatedGradedBasis bF ν hF).baseChange ℝ).repr
      (lift.baseChange ℝ ((eQ.baseChange ℝ) j)) i) ∈ realDenominatorGrid qS)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (HMap l H Hθ : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l) (hH : 1 ≤ H)
    (hHMapExp : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHExp : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hHθExp : (Hθ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hsource : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ω) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (htarget : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ν) : ℝ) ≤
        (x + Cprimitive) ^ Cprimitive)
    (hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) H)
    (fastGenerators : γ → Fmark.AssociatedGraded)
    (hfastSpan : span ℚ (Set.range fastGenerators) = (fast).toSubmodule)
    (hfastHeight : ∀ a i, RationalHeightLE
      ((Fmark.associatedGradedBasis bF ν hF).repr (fastGenerators a) i) H)
    (hgeneratorCount :
      ((Fintype.card (SymbolBasisIndex
        (fun _ : LayerSamplerVariables G I n B => 1) ν) * Fintype.card γ : ℕ) : ℝ) ≤
          (x + Cprimitive) ^ Cprimitive)
    (hθ : ∀ j i, RationalHeightLE (((eQ.coord j).comp (fast).toSubmodule.mkQ)
      (Fmark.associatedGradedBasis bF ν hF i)) Hθ)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hstageLong : ∀ r < s, ∀ i, keep r i → initialLong i)
    (hOriginal : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i : LayerSamplerVariables G I n B // initialLong i} =>
        (A.sides i.val : ℝ)) qNative l W
      (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
        (fun _ : {i : LayerSamplerVariables G I n B // initialLong i} => 1)
        ((P.chart z).axisPolynomial initialLong (fun _ => 0))
        ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit)))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hkept : ∀ r, ∀ i, keep r i → Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ r, ∀ i, ¬keep r i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)))
    (hTest : ∀ r < s, OrdinaryPolynomialPhase.budget r ≤ pTest r)
    (hα : ∀ r < s, α r ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : ∀ r < s, A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) (pTest r) (sourceNative r) (α r))
    (hN : ∀ i, Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ (N i : ℝ))
    (hRrank : Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    let hXEarly : (Fintype.card X : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hsum
    let hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsum
    let hNEarly : ∀ i, 1 ≤ N i := by
      intro i
      have hpos : 0 < N i := by
        exact_mod_cast ((Real.exp_pos _).trans_le (hN i))
      exact Nat.succ_le_iff.mpr hpos
    let T := CertifiedFullChartFiniteHistory.earlyForwardBranchTree
      Fmark bF ν hF J (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N
      s scheduleExponent x hx hXEarly hmEarly hJEarly hηBase hblocksEarly
      (fun j ex _ => hm j ex) hNEarly
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  intro hXEarly hJEarly hNEarly T
  let χ : ℕ → Type := fun r =>
    SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν × γ
  let vg := fun r => Fmark.pointwiseSymbolSpanningFamily bF ν hF
    (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) fastGenerators
  have hχ (r : ℕ) (_hr : r < s) : (Fintype.card (χ r) : ℝ) ≤
      (x + Cprimitive) ^ Cprimitive := by
    have hcard := ordinarySymbolSubtype_card_le (keep r) ν
    have hmul := Nat.mul_le_mul_right (Fintype.card γ) hcard
    exact (Nat.cast_le.mpr (by simpa only [χ, Fintype.card_prod] using hmul)).trans hgeneratorCount
  have hspan (r : ℕ) (_hr : r < s) : span ℚ (Set.range (vg r)) =
      (Fmark.symbolPointwiseSubalgebra bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) fast).toSubmodule :=
    Fmark.pointwiseSymbolSpanningFamily_span bF ν hF _ fast hfast fastGenerators hfastSpan
  have hvg (r : ℕ) (_hr : r < s) : ∀ a i, RationalHeightLE
      ((Fmark.polynomialSymbolBasis bF ν hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1)).repr (vg r a) i) H :=
    Fmark.pointwiseSymbolSpanningFamily_height bF ν hF _ fastGenerators hH hfastHeight
  exact P.exists_early_forward_terminal_of_zero_restricted_candidates keep bD ω hD bF ν hF hφ W
    eQ lift hfast hsection Bbound Rrank Hbr qS scheduleExponent x
    gainLog stageLog hx hgain hstage Cprimitive Csource sourceNative pTest α hSourceNonneg hSourceBound
    hBaseExponent hphaseExponent hHbr hqS hκBase hTagsBase hηBase hmEarly hblocksEarly
    hHbrBase hqSBase hBboundBase hstructure hentry hgrid hcost HMap l H Hθ qNative
    hHMap hl hH hHMapExp hlExp hHExp hHθExp hqNative hentries hsource htarget hκ hχ htags
    hsampler hJ hbracket vg hspan hvg hθ initialLong hstageLong hOriginal hτ hξ hσone Cgeo hCgeo hchart hsmall
    hpoly hkept hfrozen hTest hα hdirect hN hRrank hrank

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

set_option maxHeartbeats 950000 in
theorem exists_early_forward_terminal_of_zero_restricted_native_common_factors
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ν)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ω)]
    [∀ r, Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (v : γ → D.filtration.AssociatedGraded)
    (hv : span ℚ (Set.range v) = W.toSubmodule)
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis bD ω hD) ω W.toSubmodule)
    (pGeometry Rrank : ℝ) (Hbr : ℕ)
    (hpGeometry : 0 ≤ pGeometry)
    (hιGeometry : (Fintype.card ι : ℝ) ≤ pGeometry)
    (hκGeometry : (Fintype.card κ : ℝ) ≤ pGeometry)
    (hγGeometry : (Fintype.card γ : ℝ) ≤ pGeometry)
    (hsamplerGeometry : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pGeometry)
    (hvGeometry : ∀ a i, rationalLogHeight
      ((D.filtration.associatedGradedBasis bD ω hD).repr (v a) i) ≤ pGeometry)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cprimitive Csource : ℕ) (sourceNative pTest α : ℕ → ℝ)
    (hSourceNonneg : ∀ r < s, 0 ≤ sourceNative r)
    (hSourceBound : ∀ r < s, sourceNative r ≤
      (preparedFiniteForwardSourcePrecision scheduleExponent countConstants r x gainLog stageLog +
        preparedFiniteForwardWork scheduleExponent countConstants r x + Csource) ^ Csource)
    (hBaseExponent : allocatedCandidateStageBaseExponent s m Cprimitive ≤ scheduleExponent)
    (hphaseExponent : ∀ r < s,
      allocatedCandidateCompositePhaseConstant s m 1
        (allocatedCandidatePromotedMajorConstant Csource) r ≤ scheduleExponent)
    (hCprimitive : 1 ≤ Cprimitive)
    (hGeometryBase : allocatedCandidateCommonFastBudget s pGeometry ≤ x)
    (hHbr : 1 ≤ Hbr)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hmEarly : (m : ℝ) ≤ x)
    (hblocksEarly : ((s * (Fintype.card κ * m) : ℕ) : ℝ) ≤ x)
    (hHbrBase : (Hbr : ℝ) ≤ Real.exp x)
    (hcost : cost ≤ (x + Cprimitive) ^ Cprimitive)
    (HMap l : ℕ) (qNative : ℝ)
    (hHMap : 1 ≤ HMap) (hl : 0 < l)
    (hHMapGeometry : (HMap : ℝ) ≤ Real.exp pGeometry)
    (hlExp : (l : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive))
    (hqNative : qNative ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bF.repr (φ (bD j)) i) HMap)
    (hbracket : ∀ i j z, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ z) Hbr)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hstageLong : ∀ r < s, ∀ i, keep r i → initialLong i)
    (hOriginal : ∀ z : P.productive, D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) qNative l W
      (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
        (fun _ : {i // initialLong i} => 1)
        ((P.chart z).axisPolynomial initialLong (fun _ => 0))
        ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit)))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hkept : ∀ r, ∀ i, keep r i → Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ (A.sides i : ℝ))
    (hfrozen : ∀ r, ∀ i, ¬keep r i → (A.sides i : ℝ) ≤ Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)))
    (hTest : ∀ r < s, OrdinaryPolynomialPhase.budget r ≤ pTest r)
    (hα : ∀ r < s, α r ≤ (9 / 10 : ℝ) * massThreshold)
    (hdirect : ∀ r < s, A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) (pTest r) (sourceNative r) (α r))
    (hN : ∀ i, Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ (N i : ℝ))
    (hRrank : Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    ∃ (qDim : ℕ) (hdim : qDim ≤ Fintype.card κ)
      (eQ : Basis (Fin qDim) ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
      (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded),
    BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule ∧
    Function.RightInverse lift (fast).toSubmodule.mkQ ∧
    let hηBase : (Fintype.card (Fin qDim) : ℝ) ≤ x := by
      simpa only [Fintype.card_fin] using (Nat.cast_le.mpr hdim).trans (hκGeometry.trans
        ((allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.2.trans hGeometryBase))
    let hblocks : ((s * (Fintype.card (Fin qDim) * m) : ℕ) : ℝ) ≤ x := by
      simpa only [Fintype.card_fin] using
        (Nat.cast_le.mpr (Nat.mul_le_mul_left s (Nat.mul_le_mul_right m hdim))).trans hblocksEarly
    let hXEarly : (Fintype.card X : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hsum
    let hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
      have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
        simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsum
    let hNEarly : ∀ i, 1 ≤ N i := by
      intro i
      have hpos : 0 < N i := by
        exact_mod_cast ((Real.exp_pos _).trans_le (hN i))
      exact Nat.succ_le_iff.mpr hpos
    let T := CertifiedFullChartFiniteHistory.earlyForwardBranchTree
      Fmark bF ν hF J (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N
      s scheduleExponent x hx hXEarly hmEarly hJEarly hηBase hblocks
      (fun j ex _ => hm j ex) hNEarly
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card (Fin qDim) * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ := by
  classical
  have hpGeometryX : pGeometry ≤ x :=
    (allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.2.trans hGeometryBase
  have hGeomX : allocatedCandidateCommonFastGeometryLog pGeometry ≤ x :=
    (allocatedCandidateCommonFastBudget_bounds s hpGeometry).1.trans hGeometryBase
  have hprimitive : x ≤ (x + Cprimitive) ^ Cprimitive := by
    have hC : (1 : ℝ) ≤ Cprimitive := by exact_mod_cast hCprimitive
    have hbase : 1 ≤ x + Cprimitive := by linarith
    exact (le_add_of_nonneg_right (Nat.cast_nonneg Cprimitive)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hbase hCprimitive)
  have hκBase : (Fintype.card κ : ℝ) ≤ x := hκGeometry.trans hpGeometryX
  have hκ : (Fintype.card κ : ℝ) ≤ (x + Cprimitive) ^ Cprimitive := hκBase.trans hprimitive
  have htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤
      (x + Cprimitive) ^ Cprimitive := hTagsBase.trans hprimitive
  have hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      (x + Cprimitive) ^ Cprimitive := (hsamplerGeometry.trans hpGeometryX).trans hprimitive
  have hsymbolPower : (pGeometry + (s + 3)) ^ (s + 3) ≤ pointwiseFastSectionInput s pGeometry := by
    have hnonneg : 0 ≤ (pGeometry + (s + 3)) ^ (s + 3) := by positivity
    unfold pointwiseFastSectionInput
    nlinarith only [hnonneg, sq_nonneg ((pGeometry + (s + 3)) ^ (s + 3)), hpGeometry]
  have hsymbolBase : (pGeometry + (s + 3)) ^ (s + 3) ≤ (x + Cprimitive) ^ Cprimitive :=
    ((hsymbolPower.trans (allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.1).trans
      hGeometryBase).trans hprimitive
  have hsource : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ω) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive :=
    (D.filtration.symbolBasisIndex_card_le_spanning_budget bD ω hD _ (fun _ => Nat.zero_lt_one)
      hpGeometry hιGeometry hsamplerGeometry).trans hsymbolBase
  have htarget : (Fintype.card (SymbolBasisIndex
      (fun _ : LayerSamplerVariables G I n B => 1) ν) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive :=
    (Fmark.symbolBasisIndex_card_le_spanning_budget bF ν hF _ (fun _ => Nat.zero_lt_one)
      hpGeometry hκGeometry hsamplerGeometry).trans hsymbolBase
  have hJ (j : Fin m) : (Fintype.card (J j) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive := by
    have hinj : Function.Injective (fun z : J j => (Sum.inr ⟨j, z⟩ : X ⊕ (Σ j, J j))) := by
      intro a b hab
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj hab)).2
    exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hinj)).trans htags
  have hφGeometry (i : ι) (j : κ) : rationalLogHeight (bF.repr (φ (bD i)) j) ≤ pGeometry :=
    rationalLogHeight_le_of_height (hentries j i) hHMapGeometry
  obtain ⟨qDim, hdim, eQ, lift, qS, hfast, hsection, _hsectionReal, hqS,
      hqSBound, hentry, hgrid, hθ, _hHθ, hHθBound⟩ :=
    D.filtration.exists_allocatedCandidateCommonFastGeometry Fmark φ hφ bD ω hD bF ν hF
      W v hv hW hpGeometry hιGeometry hκGeometry hγGeometry hvGeometry hφGeometry
  refine ⟨qDim, hdim, eQ, lift, hfast, hsection, ?_⟩
  intro hηBase hblocks hXEarly hJEarly hNEarly T
  let Hfast : ℕ := ⌈Real.exp ((pGeometry + 2) ^ 4)⌉₊
  let H : ℕ := max Hbr Hfast
  have hH : 1 ≤ H := hHbr.trans (Nat.le_max_left _ _)
  have hHfastBound : (Hfast : ℝ) ≤ Real.exp x :=
    (allocatedCandidateCommonFastGeneratorHeight_le hpGeometry).trans (Real.exp_le_exp.mpr hGeomX)
  have hHBound : (H : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive) := by
    have hmax : (H : ℝ) ≤ Real.exp x := by
      simpa only [H, Nat.cast_max] using max_le hHbrBase hHfastBound
    exact hmax.trans (Real.exp_le_exp.mpr hprimitive)
  have hHMapBound : (HMap : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive) :=
    hHMapGeometry.trans (Real.exp_le_exp.mpr (hpGeometryX.trans hprimitive))
  have hstructure (i j z : κ) : RationalHeightLE
      ((Fmark.associatedGradedBasis bF ν hF).repr
        ⁅Fmark.associatedGradedBasis bF ν hF i, Fmark.associatedGradedBasis bF ν hF j⁆ z) Hbr := by
    rw [Fmark.associatedGradedBasis_bracket]
    split_ifs
    · exact hbracket i j z
    · exact rationalHeightLE_zero hHbr
  let fastGenerators := D.filtration.gradedImageSpanningFamily Fmark φ hφ v
  have hfastSpan : span ℚ (Set.range fastGenerators) = (fast).toSubmodule :=
    D.filtration.gradedImageSpanningFamily_span Fmark φ hφ W v hv
  have hfastHeight (a : γ) (i : κ) : RationalHeightLE
      ((Fmark.associatedGradedBasis bF ν hF).repr (fastGenerators a) i) H := by
    apply (rationalHeightLE_ceil_exp
      (D.filtration.gradedImageSpanningFamily_logHeight Fmark φ hφ bD ω hD bF ν hF v
        hpGeometry hιGeometry hvGeometry hφGeometry a i)).mono
    exact Nat.le_max_right _ _
  have hgeneratorCount :
      ((Fintype.card (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ν) *
        Fintype.card γ : ℕ) : ℝ) ≤ (x + Cprimitive) ^ Cprimitive := by
    have hcount := Fmark.pointwiseSpanningIndex_card_le (γ := γ) bF ν hF
      (fun _ : LayerSamplerVariables G I n B => 1) (fun _ => Nat.zero_lt_one)
      hpGeometry hκGeometry hγGeometry hsamplerGeometry
    apply (show _ ≤ pointwiseFastSectionInput s pGeometry by
      simpa only [Fintype.card_prod, Nat.cast_mul] using hcount).trans
    exact ((allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.1.trans hGeometryBase).trans hprimitive
  exact P.exists_early_forward_terminal_of_zero_restricted_fast_generators keep bD ω hD bF ν hF hφ W
    eQ lift hfast hsection (Real.exp (allocatedCandidateCommonFastGeometryLog pGeometry))
    Rrank Hbr qS scheduleExponent x gainLog stageLog hx hgain hstage Cprimitive Csource
    sourceNative pTest α hSourceNonneg hSourceBound hBaseExponent hphaseExponent hHbr hqS
    hκBase hTagsBase hηBase hmEarly hblocks hHbrBase
    (hqSBound.trans (Real.exp_le_exp.mpr hGeomX)) (Real.exp_le_exp.mpr hGeomX)
    hstructure hentry hgrid hcost HMap l H (allocatedCandidateCommonFastCoordinateHeight pGeometry)
    qNative hHMap hl hH hHMapBound hlExp hHBound
    (hHθBound.trans (Real.exp_le_exp.mpr (hGeomX.trans hprimitive))) hqNative hentries
    hsource htarget hκ htags hsampler hJ
    (fun i j z => (hbracket i j z).mono (Nat.le_max_left _ _))
    fastGenerators hfastSpan hfastHeight hgeneratorCount hθ initialLong hstageLong hOriginal hτ hξ hσone Cgeo hCgeo
    hchart hsmall hpoly hkept hfrozen hTest hα hdirect hN hRrank hrank

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CertifiedAffineNormalizedBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration
open scoped BigOperators Classical TensorProduct

attribute [local irreducible] integerProgressionSupport

noncomputable def certifiedAffineLongSideBound (p : ℝ) : ℝ :=
  Real.exp ((p + 2) ^ 9) ^ 2 * Real.exp p

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

structure CertifiedThresholdAffineRefinement
    (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) (p separation : ℝ) where
  freezing : P.AxisFreezing (P.realThresholdKeep separation) (candidateSideCutoffCost separation)
  affine : freezing.problem.CertifiedAffineRefinement K p

namespace CertifiedThresholdAffineRefinement

variable {P} {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p separation : ℝ}
    (selected : P.CertifiedThresholdAffineRefinement K p separation)

noncomputable abbrev problem := selected.affine.refinement.problem

theorem long (z : selected.problem.productive) (i : LayerSamplerVariables G I n B)
    (hi : (selected.problem.chart z).keep i) :
    separation < layerSamplerBox B U b S i :=
  selected.freezing.realThreshold_strict_long
    ⟨z.val, selected.affine.refinement.subset z.property⟩ i hi

noncomputable def conclusion {outputCost outputMass outputScore : ℝ}
    (out : selected.problem.Conclusion outputCost outputMass outputScore) :
    P.Conclusion (max outputCost (candidateSideCutoffCost separation)) outputMass outputScore :=
  selected.freezing.conclusion (selected.affine.refinement.conclusion out)

end CertifiedThresholdAffineRefinement

theorem exists_certifiedThresholdAffineRefinement
    (hσone : ∀ j, σ j ≤ 1)
    (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) {p : ℝ} {blocks : ℕ}
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ K p blocks)
    (hretained : ∀ t, (∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ U j) → t ∈ K)
    (hp : 0 ≤ p) (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hblocks : (blocks : ℝ) ≤ p)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hcap : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ Real.exp p)
    (separation : ℝ) (hseparation : certifiedAffineLongSideBound p ≤ separation)
    (hmass : 0 < massThreshold) :
    Nonempty (P.CertifiedThresholdAffineRefinement K p separation) := by
  obtain ⟨freezing, hlong, _⟩ := P.exists_realThresholdAxisFreezing separation
  have hthreshold : Real.exp ((p + 2) ^ 9) ^ 2 * Real.exp p <
      (candidateSideCutoff separation : ℝ) :=
    hseparation.trans_lt (lt_candidateSideCutoff separation)
  obtain ⟨affine⟩ := freezing.problem.exists_certifiedAffineRefinement
    hσone K hcertificate hretained hp hdim hblocks Cgeo hCgeo hchart hpoly hcap
    hlong hthreshold hmass
  exact ⟨⟨freezing, affine⟩⟩

theorem exists_certifiedAffineRefinement_after_freezing
    (hσone : ∀ j, σ j ≤ 1)
    (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) {p : ℝ} {blocks : ℕ}
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ K p blocks)
    (hretained : ∀ t, (∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ U j) → t ∈ K)
    (hp : 0 ≤ p) (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hblocks : (blocks : ℝ) ≤ p)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hcap : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ Real.exp p)
    (hmass : 0 < massThreshold) :
    Nonempty (P.CertifiedThresholdAffineRefinement K p (certifiedAffineLongSideBound p)) :=
  P.exists_certifiedThresholdAffineRefinement hσone K hcertificate hretained hp hdim hblocks
    Cgeo hCgeo hchart hpoly hcap (certifiedAffineLongSideBound p) le_rfl hmass

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.CertifiedThresholdAffineRefinement

variable {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p separation : ℝ}

theorem common_keep (selected : P.CertifiedThresholdAffineRefinement K p separation)
    (hcost : Real.exp cost ≤ separation) (z : selected.problem.productive) :
    (selected.problem.chart z).keep =
      fun i => candidateSideCutoff separation ≤ A.sides i := by
  funext i
  apply propext
  change ((P.chart ⟨z.val, selected.affine.refinement.subset z.property⟩).keep i ∧
    candidateSideCutoff separation ≤ A.sides i) ↔ _
  constructor
  · exact fun hi => hi.2
  · intro hi
    refine ⟨?_, hi⟩
    by_contra hnot
    have hfrozen := P.frozen_side
      ⟨z.val, selected.affine.refinement.subset z.property⟩ ⟨i, hnot⟩
    have hside : (candidateSideCutoff separation : ℝ) ≤ (A.sides i : ℝ) :=
      Nat.cast_le.mpr hi
    exact (not_lt_of_ge (hfrozen.trans hcost))
      ((lt_candidateSideCutoff separation).trans_le hside)

end AllocatedExternalCandidateProblem.CertifiedThresholdAffineRefinement
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration
open scoped BigOperators Classical TensorProduct

attribute [local irreducible] HasCommonRefilteredOrbitFactors polynomialOrbitCoordinates
  weightedAdaptedRealChartHom

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}

namespace Refinement

variable {newCost newMass newScore : ℝ}
    (refinement : P.Refinement newCost newMass newScore)

theorem nativeFactors
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (hOriginal : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
        (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) q l W
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit))
    (z : refinement.problem.productive) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (refinement.problem.chart z).Variables => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (refinement.problem.candidate z).orbit) :=
  hOriginal ⟨z.val, refinement.subset z.property⟩

end Refinement

namespace CertifiedThresholdAffineRefinement

variable {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p separation : ℝ}
    (selected : P.CertifiedThresholdAffineRefinement K p separation)

theorem nativeFactors
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (hOriginal : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
        (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) q l W
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit))
    (z : selected.problem.productive) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (selected.problem.chart z).Variables => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (selected.problem.candidate z).orbit) :=
  selected.affine.refinement.nativeFactors bD ω hD q l W
    (fun a => selected.freezing.problem_nativeFactors bD ω hD q l W a (hOriginal a)) z

theorem withKeep_nativeFactors
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : selected.problem.productive, (selected.problem.chart z).keep = keep)
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (hOriginal : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
        (fun i : (P.chart z).Variables => (A.sides i.val : ℝ)) q l W
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit))
    (z : selected.problem.productive) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // keep i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        ((selected.problem.withKeep keep hkeep).candidate z).orbit) :=
  (selected.problem.candidate z).hasCommonRefilteredOrbitFactors_withKeep
    keep (hkeep z) bD ω hD q l W (selected.nativeFactors bD ω hD q l W hOriginal z)

end CertifiedThresholdAffineRefinement
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.CertifiedThresholdAffineRefinement

variable {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p separation : ℝ}

theorem original_dense (selected : P.CertifiedThresholdAffineRefinement K p separation)
    (z : selected.problem.productive) :
    IsDenseCommonStrideBox
      (fun i : (selected.problem.chart z).Variables => A.sides i.val) cost
      (selected.problem.chart z).slice.integerPoints := by
  rw [selected.affine.slice_points z]
  exact selected.freezing.problem_slice_dense
    ⟨z.val, selected.affine.refinement.subset z.property⟩

theorem slice_length_gt (selected : P.CertifiedThresholdAffineRefinement K p separation)
    (degree : ℕ)
    (hseparation : Real.exp cost * ((degree + 1 : ℕ) : ℝ) ≤ separation)
    (z : selected.problem.productive) (i : (selected.problem.chart z).Variables) :
    degree < (selected.problem.chart z).slice.length i :=
  (selected.problem.chart z).slice_length_gt_of_dense_cutoff
    (selected.original_dense z) degree hseparation
    (fun a ha => (selected.long z a ha).le) i

end AllocatedExternalCandidateProblem.CertifiedThresholdAffineRefinement
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration
open scoped BigOperators Classical TensorProduct

attribute [local irreducible] HasCommonRefilteredOrbitFactors polynomialOrbitCoordinates
  weightedAdaptedRealChartHom

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}

namespace CertifiedThresholdAffineRefinement

variable {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p separation : ℝ}
    (selected : P.CertifiedThresholdAffineRefinement K p separation)

theorem nativeFactors_of_zero_restriction
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hsub : ∀ z i, P.realThresholdKeep separation z i → initialLong i)
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (hzero : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
        (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
        (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
          (fun _ : {i // initialLong i} => 1)
          ((P.chart z).axisPolynomial initialLong (fun _ => 0))
          ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
          (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
            (P.candidate z).orbit)))
    (z : selected.problem.productive) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : (selected.problem.chart z).Variables => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        (selected.problem.candidate z).orbit) :=
  selected.affine.refinement.nativeFactors bD ω hD q l W
    (fun a => selected.freezing.problem_nativeFactors_of_zero_restriction
      initialLong hsub bD ω hD q l W a (hzero a)) z

theorem withKeep_nativeFactors_of_zero_restriction
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : selected.problem.productive, (selected.problem.chart z).keep = keep)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hsub : ∀ z i, P.realThresholdKeep separation z i → initialLong i)
    {ι : Type*} [Fintype ι] (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (bD '' {i | j ≤ ω i}))
    (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (hzero : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
        (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
        (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
          (fun _ : {i // initialLong i} => 1)
          ((P.chart z).axisPolynomial initialLong (fun _ => 0))
          ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
          (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
            (P.candidate z).orbit)))
    (z : selected.problem.productive) :
    D.filtration.HasCommonRefilteredOrbitFactors bD ω hD
      (fun i : {i // keep i} => (A.sides i.val : ℝ)) q l W
      (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
        ((selected.problem.withKeep keep hkeep).candidate z).orbit) :=
  (selected.problem.candidate z).hasCommonRefilteredOrbitFactors_withKeep
    keep (hkeep z) bD ω hD q l W (selected.nativeFactors_of_zero_restriction initialLong hsub bD ω hD q l W hzero z)

end CertifiedThresholdAffineRefinement
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical TensorProduct
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  symbolPointwiseSubalgebra realificationLieSubalgebra PolynomialRationalGrid PolynomialSlowBound
  HasCommonRefilteredOrbitFactors polynomialOrbitCoordinates associatedGradedMap realPolynomialGroupMap
  AllocatedExternalCandidateProblem.Refinement.problem

set_option maxHeartbeats 950000 in
theorem exists_allocatedThresholdAffineFamilyReset (s a : ℕ) :
    ∃ Ccompare Cf Cnative : ℕ, 2 ≤ Ccompare ∧ 2 ≤ Cf ∧ 2 ≤ Cnative ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
      {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ i, Fintype (B i)]
      {U : ∀ j, Submodule ℝ (J j → ℝ)}
      {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
      {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
      {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
      {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
      {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
      {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
      {hm : ∀ j e, coefficients (poly j) e ∈ U j}
      {τ narrow : ℝ} {stride : X → ℕ}
      {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
      {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
      [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
      {sampler : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ narrow stride cells center}
      {L M κ ξ μ χ : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [Fintype κ] [Fintype ξ] [Fintype μ] [Fintype χ]
      {d f : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      (Fmark : RationalFilteredNilmanifold M (s + 1) f)
      (φ : L →ₗ⁅ℚ⁆ M)
      (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
      (ω : Fin d → ℕ)
      (hD : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ ω i}))
      (bF : Basis κ ℚ M) (ν : κ → ℕ)
      (hF : ∀ j, Fmark.filtration.layer j = span ℚ (bF '' {i | j ≤ ν i})),
      (∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
    ∀ (separation : ℝ),
      let keep : LayerSamplerVariables G I n B → Prop :=
        fun i => candidateSideCutoff separation ≤ sampler.sides i;
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : μ → D.filtration.AssociatedGraded),
      BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hD) ω W.toSubmodule →
      Submodule.span ℚ (Set.range v) = W.toSubmodule →
    ∀ (vg : χ → Fmark.filtration.PolynomialSymbol (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)),
      Submodule.span ℚ (Set.range vg) =
        (Fmark.filtration.symbolPointwiseSubalgebra bF ν hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
          (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))).toSubmodule →
    ∀ [Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ω)]
      [Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ν)]
      (H l nFinal : ℕ) (pMap pNative : ℝ),
      1 ≤ H → 0 < l → 0 < nFinal → 0 ≤ pMap → 0 ≤ pNative →
      (Fintype.card (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ω) : ℝ) ≤ pMap →
      (Fintype.card (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ν) : ℝ) ≤ pMap →
      (H : ℝ) ≤ Real.exp pMap → ((l * nFinal : ℕ) : ℝ) ≤ Real.exp pMap →
      Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pNative →
      (d : ℝ) ≤ pNative → (Fintype.card κ : ℝ) ≤ pNative →
      (Fintype.card ξ : ℝ) ≤ pNative → (Fintype.card μ : ℝ) ≤ pNative →
      (Fintype.card χ : ℝ) ≤ pNative → (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ pNative →
      (H : ℝ) ≤ Real.exp pNative →
      (∀ i j k, RationalHeightLE (D.basis.repr ⁅D.basis i, D.basis j⁆ k) H) →
      (∀ i j k, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ k) H) →
      (∀ i j, RationalHeightLE (D.basis.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (bF.repr (φ (D.basis i)) k) H) →
      (∀ j i, RationalHeightLE ((D.filtration.associatedGradedBasis D.basis ω hD).repr (v j) i) H) →
      (∀ i z, RationalHeightLE
        ((Fmark.filtration.polynomialSymbolBasis bF ν hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)).repr (vg i) z) H) →
    ∃ mMap mReset : ℕ, 0 < mMap ∧ (mMap : ℝ) ≤ Real.exp ((pMap + 2) ^ 4) ∧
      l * nFinal ∣ mMap ∧ 0 < mReset ∧
      (mReset : ℝ) ≤ Real.exp ((markedNativeLiftInput
        (fullMarkedNativeInput (s + 1) a Cf pNative) + Cnative) ^ Cnative) ∧ mMap ∣ mReset ∧
    ∀ (marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
      (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
      {cost massThreshold scoreThreshold : ℝ}
      (P : AllocatedExternalCandidateProblem (E := E) sampler D Fmark.filtration φ marked
        observable weight cost massThreshold scoreThreshold)
      {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {pAffine : ℝ}
      (selected : P.CertifiedThresholdAffineRefinement K pAffine separation)
      (hcost : Real.exp cost ≤ separation)
      (EF RF : Fmark.filtration.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (factors : GlobalMarkedNativeFactors Fmark.filtration bF ν hF
        (fullTaggedVariableWeight J)
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))
        (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
          (fullTaggedVariableWeight J) selected.affine.globalChart selected.affine.globalChart_support
          (Fmark.filtration.realification.polynomialOrbitCoordinates _ marked)) EF RF),
      Fmark.filtration.PolynomialRationalGrid bF (fullTaggedVariableWeight J) nFinal factors.right →
      (∀ z : selected.problem.productive,
        let C := selected.problem.chart z
        Fmark.filtration.PolynomialSlowBound bF (fun _ : C.Variables => 1)
          (fun i => (sampler.sides i.val : ℝ)) (Real.exp ((pNative + 2) ^ a))
          (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
            (fun _ : C.Variables => 1) (integerSampledRealChart C.integerChart)
            C.integerChart_support factors.left)) →
      Real.exp ((pNative + Ccompare) ^ Ccompare) ≤ separation →
    ∀ (q : ℝ),
      Real.exp q ≤ Real.exp ((pNative + 2) ^ a) →
      Real.exp ((pMap + 2) ^ 3 + q) ≤ Real.exp ((pNative + 2) ^ a) →
      Real.exp cost * ((s + 1 + 1 : ℕ) : ℝ) ≤ separation →
      (∀ z : P.productive,
        D.filtration.HasCommonRefilteredOrbitFactors D.basis ω hD
          (fun i : (P.chart z).Variables => (sampler.sides i.val : ℝ)) q l W
          (D.filtration.realification.polynomialOrbitCoordinates _ (P.candidate z).orbit)) →
      Nonempty (AllocatedExternalGlobalNativeResetFamily Fmark φ hφ
        selected.problem keep (selected.common_keep hcost) W factors
        (Real.exp ((markedNativeLiftInput (fullMarkedNativeInput (s + 1) a Cf pNative)
          + Cnative) ^ Cnative)) mReset) := by
  classical
  obtain ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, hreset⟩ :=
    exists_allocatedCertifiedAffineFamilyReset s a
  refine ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, ?_⟩
  intro m G X _ _ I E J _ _ n B _ U btag Rad σ S hb o hRad hσ N poly hm
    τ narrow stride cells center _ sampler L M κ ξ μ χ _ _ _ _ _ _ _ _ d f
    D Fmark φ hφ ω hD bF ν hF hsurj separation keep bk W v hW hvspan vg hvgspan _ _
    H l nFinal pMap pNative hH hl hnFinal hpMap hpNative hsrc htgt hHmap hlmap hmabsorb
    hd hκ hξ hμ hχ hvars hHp hbracketD hbracketF hkernel hentries hv hvg
  obtain ⟨mMap, mReset, hmMap, hmMapBound, hdiv, hmReset, hmResetBound, hmMapReset, hrun⟩ :=
    hreset (sampler := sampler) (E := E) D Fmark φ hφ ω hD bF ν hF hsurj keep
      bk W v hW hvspan vg hvgspan H l nFinal pMap pNative hH hl hnFinal hpMap hpNative
      hsrc htgt hHmap hlmap hmabsorb hd hκ hξ hμ hχ (by
        convert hvars using 1
        simp only [Fintype.card_eq_nat_card]) hHp
      hbracketD hbracketF hkernel hentries hv hvg
  refine ⟨mMap, mReset, hmMap, hmMapBound, hdiv, hmReset, hmResetBound, hmMapReset, ?_⟩
  intro marked observable weight cost massThreshold scoreThreshold P K pAffine selected hcost
    EF RF factors hgrid hslow hsideBound q hq hqmap hcutoff hOriginal
  have hside (i : {i : LayerSamplerVariables G I n B // keep i}) :
      Real.exp ((pNative + Ccompare) ^ Ccompare) ≤ (sampler.sides i.val : ℝ) := by
    exact hsideBound.trans ((lt_candidateSideCutoff separation).le.trans
      (Nat.cast_le.mpr i.property))
  have hlong (i : LayerSamplerVariables G I n B) (hi : keep i) :
      separation ≤ layerSamplerBox B U btag S i := by
    rw [allocatedParameterBox_side_eq B U btag S i]
    exact (lt_candidateSideCutoff separation).le.trans (Nat.cast_le.mpr hi)
  exact hrun marked observable weight selected.freezing.problem selected.affine
    (selected.common_keep hcost) EF RF factors hgrid hslow hside q cost separation hq hqmap
    selected.original_dense hcutoff hlong
    (selected.withKeep_nativeFactors keep (selected.common_keep hcost)
      D.basis ω hD q l W hOriginal)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

private theorem affine_selection_budget_arithmetic {p l loss c cutoff R : ℝ}
    (_hp : 0 ≤ p) (hl : 0 ≤ l) (hloss : 0 ≤ loss)
    (hpc : p ≤ c) (hcut : cutoff ≤ c) (hR : l+loss+c ≤ R) :
    max p cutoff ≤ R ∧
      Real.exp (-R) ≤ Real.exp (-loss) * Real.exp (-p) ∧
      Real.exp (-R) ≤ Real.exp (-p) := by
  have hpR : p ≤ R := by linarith only [_hp, hl, hloss, hpc, hR]
  refine ⟨max_le hpR (by linarith only [_hp, hl, hloss, hpc, hcut, hR]), ?_,
    Real.exp_le_exp.mpr (neg_le_neg hpR)⟩
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hl, hpc, hR]

theorem exists_certified_affine_normalized_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      max p (candidateSideCutoffCost (certifiedAffineLongSideBound p)) ≤ (p+C)^C ∧
      Real.exp (-(p+C)^C) ≤
        Real.exp (-((2*certifiedAffineCenterBudget p+3)^3)) * Real.exp (-p) ∧
      Real.exp (-(p+C)^C) ≤ Real.exp (-p) := by
  obtain ⟨C,hC,hbudget⟩ := exists_certifiedAffineCenterBudget_power
  refine ⟨C,hC,?_⟩
  intro p hp
  have hL : 0 ≤ certifiedAffineCenterBudget p := by
    unfold certifiedAffineCenterBudget
    positivity
  apply affine_selection_budget_arithmetic hp hL (by positivity)
    (show p ≤ 2*(p+2)^9+p+2 by
      have h := show 0 ≤ 2*(p+2)^9 from by positivity
      linarith only [h])
    (candidateSideCutoffCost_canonical_affine hp) (hbudget p hp)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffinePhysicalTerminalReset
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct BigOperators
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realChartSubstitute PolynomialRationalGrid PolynomialSlowBound
  CertifiedFullChartFiniteHistory.outer

set_option maxHeartbeats 950000 in
theorem exists_allocatedCertifiedAffineControlledGlobalTerminal (t a : ℕ) :
    ∃ Ce Cr : ℕ, 2 ≤ Ce ∧ 2 ≤ Cr ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
      {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ i, Fintype (B i)]
      {U : ∀ j, Submodule ℝ (J j → ℝ)}
      {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
      {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
      {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
      {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
      {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
      {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
      {hm : ∀ j e, coefficients (poly j) e ∈ U j}
      {τ ξ : ℝ} {stride : X → ℕ}
      {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
      {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
      [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
      {sampler : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
      {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
      {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
      {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
      {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
      {cost massThreshold scoreThreshold : ℝ}
      (P : AllocatedExternalCandidateProblem (E := E) sampler D Fmark φ marked observable weight
        cost massThreshold scoreThreshold)
      {ι η : Type} [Fintype ι] [Fintype η]
      (bF : Basis ι ℚ M) (ω : ι → ℕ)
      (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ω i}))
      (W : LieSubalgebra ℚ Fmark.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (Fmark.AssociatedGraded ⧸ W.toSubmodule)))
      (lift : (Fmark.AssociatedGraded ⧸ W.toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
      (Z : Fmark.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (Bphase budget pAffine : ℝ)
      (history : CertifiedFullChartFiniteHistory Fmark bF ω hF J W.toSubmodule basis lift
        Z Set.univ U poly N Bphase t)
      (affine : P.CertifiedAffineRefinement history.K pAffine),
      BasisGradedSubmodule (Fmark.associatedGradedBasis bF ω hF) ω W.toSubmodule →
      FullChartControlledFactors Fmark bF ω hF J poly N history.outer.1 history.outer.2 budget →
      (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
      Fmark.realPolynomialSymbolHom bF ω hF (fullTaggedVariableWeight (X := X) J)
        (Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked) = Z →
      τ ≤ 1 → ξ ≤ 1 → (∀ j, σ j ≤ 1) →
    ∀ (Cgeo : Fin m → ℝ), (∀ j, 0 ≤ Cgeo j) →
      (∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖) →
      (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1) →
    ∀ (H : ℕ) (pFull : ℝ), 1 ≤ H → 0 ≤ pFull →
      (Fintype.card ι : ℝ) ≤ pFull →
      (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ pFull →
      (H : ℝ) ≤ Real.exp pFull →
      Real.exp budget * (Real.exp ((m : ℝ) * certifiedAffineCenterBudget pAffine)) ^ t ≤
        Real.exp pFull →
      (∀ i j k, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ k) H) →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pFull →
      (((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ t * Real.exp budget *
        (actualCandidateSlowProjectionMassBudget m
          (Fintype.card (LayerSamplerVariables G I n B)) pFull
          (((pAffine + ((pAffine+2)^2+2)^63)+2)^8)) ^ t ≤ Real.exp ((pFull + 2) ^ a)) →
      let wt := fullTaggedVariableWeight (X := X) J
      let β := affine.globalChart
      let δ := affine.slowChart
      let pull := Fmark.realSymbolHomogeneousPullbackHom bF ω hF wt wt
        (fun i => weightedHomogeneousComponent wt (wt i) (β i))
        (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
      0 < affine.commonDenominator ∧
      (affine.commonDenominator : ℝ) ≤ Real.exp ((m : ℝ) * certifiedAffineCenterBudget pAffine) ∧
      ∃ q nFinal : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
        0 < nFinal ∧ (nFinal : ℝ) ≤ Real.exp ((pFull + Cr) ^ Cr) ∧
        q * affine.commonDenominator ^ t ∣ nFinal ∧
        ∃ factors : GlobalMarkedNativeFactors Fmark bF ω hF wt W
          (Fmark.weightedAdaptedRealChartHom wt wt β affine.globalChart_support
            (Fmark.realification.polynomialOrbitCoordinates wt marked))
          (pull history.outer.1) (pull history.outer.2),
          Fmark.PolynomialRationalGrid bF wt nFinal factors.right ∧
          (∀ z : affine.refinement.problem.productive,
            let C := affine.refinement.problem.chart z
            Fmark.PolynomialSlowBound bF (fun _ : C.Variables => 1)
              (fun i => (sampler.sides i.val : ℝ)) (Real.exp ((pFull + Ce) ^ Ce))
              (Fmark.weightedAdaptedRealChartHom wt (fun _ : C.Variables => 1)
                (integerSampledRealChart C.integerChart) C.integerChart_support factors.left)) ∧
          ∀ {Υ : Type} [Fintype Υ] (v : Υ → ℕ), (∀ i, 0 < v i) →
            (Fintype.card Υ : ℝ) ≤ pFull →
            ∀ (γ : (X ⊕ (Σ j, J j)) → MvPolynomial Υ ℝ)
              (hγ : ∀ i, γ i ∈ weightedSupportLE v (wt i))
              (T : Υ → ℝ), (∀ i, 0 < T i) →
            ∀ mass : ℝ, 1 ≤ mass →
              (∀ i, realPolynomialMass
                (scaleMvPolynomialAxes T (MvPolynomial.aeval γ (δ i))) ≤ mass) →
              (((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ t *
                Real.exp budget * mass ^ t ≤ Real.exp ((pFull + 2) ^ a)) →
              Fmark.PolynomialSlowBound bF v T (Real.exp ((pFull + Ce) ^ Ce))
                (Fmark.weightedAdaptedRealChartHom wt v γ hγ factors.left) := by
  classical
  obtain ⟨Ce, Cr, hCe, hCr, hterminal⟩ := exists_allocatedCertifiedAffineGlobalTerminal t a
  refine ⟨Ce, Cr, hCe, hCr, ?_⟩
  intro m G X _ _ I E J _ _ n B _ U btag Rad σ S hb o hRad hσ N poly hm
    τ ξ stride cells center _ sampler L M _ _ _ _ s d D Fmark φ marked observable weight
    cost massThreshold scoreThreshold P ι η _ _ bF ω hF W basis lift Z Bphase budget pAffine
    history affine hW hcontrol hpoly hZ hτ1 hξ1 hσ1 Cgeo hCgeo hchart hsmall
    H pFull hH hpFull hι hvars hHp hden hbracket hsample hmass
  obtain ⟨hDpos, hDbound, q, nFinal, hq, hqB, hn, hnB, hdiv, factors, hgrid, hslow⟩ :=
    hterminal P bF ω hF W basis lift Z Bphase budget pAffine history affine hW hcontrol
      hpoly hZ H pFull hH hpFull hι hvars hHp hden hbracket
  refine ⟨hDpos, hDbound, q, nFinal, hq, hqB, hn, hnB, hdiv, factors,
    hgrid, ?_, hslow⟩
  intro z
  let C := affine.refinement.problem.chart z
  have hretained (x) (hx : ∀ j, (fun i => x (Sum.inr ⟨j,i⟩)) ∈ U j) : x ∈ history.K :=
    history.retained x (Set.mem_univ _) hx
  have hdim (j : Fin m) : (Fintype.card (J j) : ℝ) ≤ pFull := by
    exact (Nat.cast_le.mpr (Fintype.card_le_of_injective
      (fun i : J j => (Sum.inr ⟨j,i⟩ : X ⊕ (Σ j,J j)))
      (by intro i k h; simpa using h))).trans hvars
  have hlocal : (Fintype.card C.Variables : ℝ) ≤ pFull :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le C.keep)).trans hsample
  have hside (i : C.Variables) : (0 : ℝ) < sampler.sides i.val :=
    Nat.cast_pos.mpr (sampler.sides_pos i.val)
  apply hslow (fun _ : C.Variables => 1) (fun _ => Nat.zero_lt_one) hlocal
    (integerSampledRealChart C.integerChart) C.integerChart_support
    (fun i => (sampler.sides i.val : ℝ)) hside
    (actualCandidateSlowProjectionMassBudget m
      (Fintype.card (LayerSamplerVariables G I n B)) pFull
      (((pAffine + ((pAffine+2)^2+2)^63)+2)^8))
    (actualCandidateSlowProjectionMassBudget_one_le _ _ hpFull) ?_ hmass
  intro i
  exact affine.slowChart_mass_sides hretained hpFull hdim hτ1 hξ1 hpoly hσ1
    Cgeo hCgeo hchart hsmall z i

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct BigOperators Classical
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realChartSubstitute PolynomialRationalGrid PolynomialSlowBound
  CertifiedFullChartFiniteHistory.outer

set_option maxHeartbeats 950000 in
theorem exists_allocatedCertifiedAffineGlobalPhysicalTerminal (t a : ℕ) :
    ∃ Ce Cr : ℕ, 2 ≤ Ce ∧ 2 ≤ Cr ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
      {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ i, Fintype (B i)]
      {U : ∀ j, Submodule ℝ (J j → ℝ)}
      {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
      {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
      {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
      {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
      {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
      {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
      {hm : ∀ j e, coefficients (poly j) e ∈ U j}
      {τ ξ : ℝ} {stride : X → ℕ}
      {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
      {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
      [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
      {sampler : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
      {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
      {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
      {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
      {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
      {cost massThreshold scoreThreshold : ℝ}
      (P : AllocatedExternalCandidateProblem (E := E) sampler D Fmark φ marked observable weight
        cost massThreshold scoreThreshold)
      {ι η : Type} [Fintype ι] [Fintype η]
      (bF : Basis ι ℚ M) (ω : ι → ℕ)
      (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ω i}))
      (W : LieSubalgebra ℚ Fmark.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (Fmark.AssociatedGraded ⧸ W.toSubmodule)))
      (lift : (Fmark.AssociatedGraded ⧸ W.toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
      (Z : Fmark.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (Bphase budget pAffine : ℝ)
      (history : CertifiedFullChartFiniteHistory Fmark bF ω hF J W.toSubmodule basis lift
        Z Set.univ U poly N Bphase t)
      (affine : P.CertifiedAffineRefinement history.K pAffine),
      BasisGradedSubmodule (Fmark.associatedGradedBasis bF ω hF) ω W.toSubmodule →
      FullChartControlledFactors Fmark bF ω hF J poly N history.outer.1 history.outer.2 budget →
      (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
      Fmark.realPolynomialSymbolHom bF ω hF (fullTaggedVariableWeight (X := X) J)
        (Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked) = Z →
      τ ≤ 1 → ξ ≤ 1 → (∀ j, σ j ≤ 1) →
    ∀ (Cgeo : Fin m → ℝ), (∀ j, 0 ≤ Cgeo j) →
      (∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖) →
      (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1) →
    ∀ (H : ℕ) (pFull : ℝ), 1 ≤ H → 0 ≤ pFull →
      (Fintype.card ι : ℝ) ≤ pFull →
      (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ pFull →
      (H : ℝ) ≤ Real.exp pFull →
      Real.exp budget * (Real.exp ((m : ℝ) * certifiedAffineCenterBudget pAffine)) ^ t ≤
        Real.exp pFull →
      (∀ i j k, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ k) H) →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pFull →
      (((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ t * Real.exp budget *
        (actualCandidateSlowProjectionMassBudget m
          (Fintype.card (LayerSamplerVariables G I n B)) pFull
          (((pAffine + ((pAffine+2)^2+2)^63)+2)^8)) ^ t ≤ Real.exp ((pFull + 2) ^ a)) →
      let wt := fullTaggedVariableWeight (X := X) J
      let β := affine.globalChart
      let δ := affine.slowChart
      let pull := Fmark.realSymbolHomogeneousPullbackHom bF ω hF wt wt
        (fun i => weightedHomogeneousComponent wt (wt i) (β i))
        (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
      0 < affine.commonDenominator ∧
      (affine.commonDenominator : ℝ) ≤ Real.exp ((m : ℝ) * certifiedAffineCenterBudget pAffine) ∧
      ∃ q nFinal : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
        0 < nFinal ∧ (nFinal : ℝ) ≤ Real.exp ((pFull + Cr) ^ Cr) ∧
        q * affine.commonDenominator ^ t ∣ nFinal ∧
        ∃ factors : GlobalMarkedNativeFactors Fmark bF ω hF wt W
          (Fmark.weightedAdaptedRealChartHom wt wt β affine.globalChart_support
            (Fmark.realification.polynomialOrbitCoordinates wt marked))
          (pull history.outer.1) (pull history.outer.2),
          Fmark.PolynomialRationalGrid bF wt nFinal factors.right ∧
          (∀ z : affine.refinement.problem.productive,
            let C := affine.refinement.problem.chart z
            Fmark.PolynomialSlowBound bF (fun _ : C.Variables => 1)
              (fun i => (sampler.sides i.val : ℝ)) (Real.exp ((pFull + Ce) ^ Ce))
              (Fmark.weightedAdaptedRealChartHom wt (fun _ : C.Variables => 1)
                (integerSampledRealChart C.integerChart) C.integerChart_support factors.left)) ∧
          (∀ x ∈ integerBox N, ∀ i,
            |(bF.baseChange ℝ).repr
              (Fmark.realification.polynomialOrbitEval wt (P.physicalIntegerPoint x)
                ((Fmark.realification.polynomialOrbitCoordinates wt).symm factors.left)).coord i| ≤
              Real.exp ((pFull + Ce) ^ Ce)) ∧
          (∀ x : X → ℤ, (bF.baseChange ℝ).equivFun
            (Fmark.realification.polynomialOrbitEval wt (P.physicalIntegerPoint x)
              ((Fmark.realification.polynomialOrbitCoordinates wt).symm factors.right)).coord ∈
              realDenominatorGrid nFinal) ∧
          ∀ {Υ : Type} [Fintype Υ] (v : Υ → ℕ), (∀ i, 0 < v i) →
            (Fintype.card Υ : ℝ) ≤ pFull →
            ∀ (γ : (X ⊕ (Σ j, J j)) → MvPolynomial Υ ℝ)
              (hγ : ∀ i, γ i ∈ weightedSupportLE v (wt i))
              (T : Υ → ℝ), (∀ i, 0 < T i) →
            ∀ mass : ℝ, 1 ≤ mass →
              (∀ i, realPolynomialMass
                (scaleMvPolynomialAxes T (MvPolynomial.aeval γ (δ i))) ≤ mass) →
              (((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ t *
                Real.exp budget * mass ^ t ≤ Real.exp ((pFull + 2) ^ a)) →
              Fmark.PolynomialSlowBound bF v T (Real.exp ((pFull + Ce) ^ Ce))
                (Fmark.weightedAdaptedRealChartHom wt v γ hγ factors.left) := by
  classical
  obtain ⟨Ce, Cr, hCe, hCr, hterminal⟩ :=
    exists_allocatedCertifiedAffineControlledGlobalTerminal t a
  refine ⟨Ce, Cr, hCe, hCr, ?_⟩
  intro m G X _ _ I E J _ _ n B _ U btag Rad σ S hb o hRad hσ N poly hm
    τ ξ stride cells center _ sampler L M _ _ _ _ s d D Fmark φ marked observable weight
    cost massThreshold scoreThreshold P ι η _ _ bF ω hF W basis lift Z Bphase budget pAffine
    history affine hW hcontrol hpoly hZ hτ1 hξ1 hσ1 Cgeo hCgeo hchart hsmall
    H pFull hH hpFull hι hvars hHp hden hbracket hsample hmass
  obtain ⟨hDpos, hDbound, q, nFinal, hq, hqB, hn, hnB, hdiv, factors,
      hgrid, hlocal, hcharts⟩ :=
    hterminal P bF ω hF W basis lift Z Bphase budget pAffine history affine hW hcontrol
      hpoly hZ hτ1 hξ1 hσ1 Cgeo hCgeo hchart hsmall H pFull hH hpFull hι hvars hHp
      hden hbracket hsample hmass
  refine ⟨hDpos, hDbound, q, nFinal, hq, hqB, hn, hnB, hdiv, factors,
    hgrid, hlocal, ?_, ?_, hcharts⟩
  · intro x hx i
    have hretained (y) (hy : ∀ j, (fun i => y (Sum.inr ⟨j,i⟩)) ∈ U j) : y ∈ history.K :=
      history.retained y (Set.mem_univ _) hy
    have hdim (j : Fin m) : (Fintype.card (J j) : ℝ) ≤ pFull := by
      exact (Nat.cast_le.mpr (Fintype.card_le_of_injective
        (fun i : J j => (Sum.inr ⟨j,i⟩ : X ⊕ (Σ j,J j)))
        (by intro i k h; simpa using h))).trans hvars
    rw [← Fmark.realification.polynomialOrbitRealEval_integer,
      Fmark.nativeFrozenMarkedOrbitCoordinates_symm_realEval]
    apply Fmark.value_bound_of_terminal_chart_control bF (fullTaggedVariableWeight J)
      affine.slowChart pFull budget a Ce hpFull factors.left hcharts _
      (actualCandidateSlowProjectionMassBudget m
        (Fintype.card (LayerSamplerVariables G I n B)) pFull
        (((pAffine + ((pAffine+2)^2+2)^63)+2)^8))
      (actualCandidateSlowProjectionMassBudget_one_le _ _ hpFull) ?_ hmass i
    intro z
    exact (affine.slowChart_physical_abs_le hretained hdim x hx z).trans
      (actualCandidateSlowProjectionMassBudget_max_le _ _ hpFull)
  · intro x
    rw [← Fmark.realification.polynomialOrbitRealEval_integer,
      Fmark.nativeFrozenMarkedOrbitCoordinates_symm_realEval]
    exact Fmark.polynomialRationalGrid_value bF (fullTaggedVariableWeight J)
      nFinal factors.right hgrid (P.physicalIntegerPoint x)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped Classical TensorProduct BigOperators
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

noncomputable def allocatedEarlyAffineLeftExponent (s a : ℕ) : ℕ :=
  Classical.choose (exists_allocatedCertifiedAffineGlobalPhysicalTerminal s a)

noncomputable def allocatedEarlyAffineRightExponent (s a : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (exists_allocatedCertifiedAffineGlobalPhysicalTerminal s a))

theorem allocatedEarlyAffine_exponent_bounds (s a : ℕ) :
    2 ≤ allocatedEarlyAffineLeftExponent s a ∧ 2 ≤ allocatedEarlyAffineRightExponent s a := by
  have h := Classical.choose_spec
    (Classical.choose_spec (exists_allocatedCertifiedAffineGlobalPhysicalTerminal s a))
  exact ⟨h.1, h.2.1⟩

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ ξ stride cells center}
    {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (keep : ℕ → LayerSamplerVariables G I n B → Prop)
    {ι κ η : Type} {χ : ℕ → Type} [Fintype ι] [Fintype κ] [∀ r, Fintype (χ r)] [Fintype η]
    (bD : Basis ι ℚ L) (ω : ι → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (bD '' {i | j ≤ ω i}))
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark

structure AffinePhysicalTerminalData
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (Fmark.AssociatedGraded ⧸ (fast).toSubmodule)))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (Bphase budget pAffine pFull : ℝ) (a : ℕ)
    (history : CertifiedFullChartFiniteHistory Fmark bF ν hF J (fast).toSubmodule
      basis lift Z Set.univ U poly N Bphase s)
    (separation : ℝ) where
  selected : P.CertifiedThresholdAffineRefinement history.K pAffine separation
  denominator_pos : 0 < selected.affine.commonDenominator
  denominator_bound : (selected.affine.commonDenominator : ℝ) ≤
    Real.exp ((m : ℝ) * certifiedAffineCenterBudget pAffine)
  q : ℕ
  nFinal : ℕ
  q_pos : 0 < q
  q_bound : (q : ℝ) ≤ Real.exp budget
  nFinal_pos : 0 < nFinal
  nFinal_bound : (nFinal : ℝ) ≤
    Real.exp ((pFull + allocatedEarlyAffineRightExponent s a) ^ allocatedEarlyAffineRightExponent s a)
  denominator_dvd : q * selected.affine.commonDenominator ^ s ∣ nFinal
  factors :
    let wt := fullTaggedVariableWeight (X := X) J
    let β := selected.affine.globalChart
    let pull := Fmark.realSymbolHomogeneousPullbackHom bF ν hF wt wt
      (fun i => weightedHomogeneousComponent wt (wt i) (β i))
      (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    GlobalMarkedNativeFactors Fmark bF ν hF wt fast
      (Fmark.weightedAdaptedRealChartHom wt wt β selected.affine.globalChart_support
        (Fmark.realification.polynomialOrbitCoordinates wt marked))
      (pull history.outer.1) (pull history.outer.2)
  right_grid : Fmark.PolynomialRationalGrid bF (fullTaggedVariableWeight J) nFinal factors.right
  local_left : ∀ z : selected.affine.refinement.problem.productive,
    let C := selected.affine.refinement.problem.chart z
    Fmark.PolynomialSlowBound bF (fun _ : C.Variables => 1)
      (fun i => (A.sides i.val : ℝ))
      (Real.exp ((pFull + allocatedEarlyAffineLeftExponent s a) ^ allocatedEarlyAffineLeftExponent s a))
      (Fmark.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : C.Variables => 1)
        (integerSampledRealChart C.integerChart) C.integerChart_support factors.left)
  physical_left : ∀ x ∈ integerBox N, ∀ i,
    |(bF.baseChange ℝ).repr
      (Fmark.realification.polynomialOrbitEval (fullTaggedVariableWeight J) (P.physicalIntegerPoint x)
        ((Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J)).symm factors.left)).coord i| ≤
      Real.exp ((pFull + allocatedEarlyAffineLeftExponent s a) ^ allocatedEarlyAffineLeftExponent s a)
  physical_right : ∀ x : X → ℤ, (bF.baseChange ℝ).equivFun
    (Fmark.realification.polynomialOrbitEval (fullTaggedVariableWeight J) (P.physicalIntegerPoint x)
      ((Fmark.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J)).symm factors.right)).coord ∈
      realDenominatorGrid nFinal

theorem exists_affinePhysicalTerminalData
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (Fmark.AssociatedGraded ⧸ (fast).toSubmodule)))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (Bphase budget pAffine : ℝ)
    (history : CertifiedFullChartFiniteHistory Fmark bF ν hF J (fast).toSubmodule
      basis lift Z Set.univ U poly N Bphase s)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule)
    (hcontrol : FullChartControlledFactors Fmark bF ν hF J poly N
      history.outer.1 history.outer.2 budget)
    {blocks : ℕ}
    (hcertificate : RationalTaggedConstraintCertificate J Set.univ history.K pAffine blocks)
    (hpAffine : 0 ≤ pAffine) (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ pAffine)
    (hblocks : (blocks : ℝ) ≤ pAffine)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hτ : τ ≤ 1) (hξ : ξ ≤ 1) (hσone : ∀ j, σ j ≤ 1)
    (Cgeo : Fin m → ℝ) (hCgeo : ∀ j, 0 ≤ Cgeo j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖)
    (hsmall : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1)
    (hmass : 0 < massThreshold) (H : ℕ) (a : ℕ) (pFull : ℝ)
    (hH : 1 ≤ H) (hpFull : 0 ≤ pFull)
    (hκ : (Fintype.card κ : ℝ) ≤ pFull)
    (htags : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ pFull)
    (hHExp : (H : ℝ) ≤ Real.exp pFull)
    (hden : Real.exp budget * (Real.exp ((m : ℝ) * certifiedAffineCenterBudget pAffine)) ^ s ≤
      Real.exp pFull)
    (hbracket : ∀ i j k, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ k) H)
    (hsampler : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pFull)
    (hmassFull : (((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s * Real.exp budget *
      (actualCandidateSlowProjectionMassBudget m (Fintype.card (LayerSamplerVariables G I n B)) pFull
        (((pAffine + ((pAffine+2)^2+2)^63)+2)^8)) ^ s ≤ Real.exp ((pFull + 2) ^ a)))
    (separation : ℝ) (hseparation : certifiedAffineLongSideBound pAffine ≤ separation) :
    Nonempty (P.AffinePhysicalTerminalData bF ν hF hφ W basis lift
      Bphase budget pAffine pFull a history separation) := by
  classical
  have hretained (point) (hpoint : ∀ j, (fun i => point (Sum.inr ⟨j,i⟩)) ∈ U j) :
      point ∈ history.K := history.retained point (Set.mem_univ _) hpoint
  have hcap (j : Fin m) :
      Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ Real.exp pAffine :=
    (hsmall j).trans (Real.one_le_exp_iff.mpr hpAffine)
  obtain ⟨selected⟩ := P.exists_certifiedThresholdAffineRefinement hσone history.K
    (p := pAffine) (blocks := blocks) hcertificate hretained hpAffine hdim hblocks
    Cgeo hCgeo hchart hpoly hcap separation hseparation hmass
  obtain ⟨hDpos, hDbound, q, nFinal, hq, hqB, hn, hnB, hdiv, factors,
      hgrid, hlocal, hphysicalLeft, hphysicalRight, _⟩ :=
    ((Classical.choose_spec
      (Classical.choose_spec (exists_allocatedCertifiedAffineGlobalPhysicalTerminal s a))).2.2)
      selected.freezing.problem bF ν hF fast basis lift Z Bphase budget pAffine
      history selected.affine hfast hcontrol hpoly rfl hτ hξ hσone Cgeo hCgeo hchart hsmall
      H pFull hH hpFull hκ htags hHExp hden hbracket hsampler hmassFull
  exact ⟨{
    selected := selected
    denominator_pos := hDpos
    denominator_bound := hDbound
    q := q
    nFinal := nFinal
    q_pos := hq
    q_bound := hqB
    nFinal_pos := hn
    nFinal_bound := hnB
    denominator_dvd := hdiv
    factors := factors
    right_grid := hgrid
    local_left := hlocal
    physical_left := hphysicalLeft
    physical_right := hphysicalRight
  }⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  symbolPointwiseSubalgebra realificationLieSubalgebra PolynomialRationalGrid PolynomialSlowBound
  HasCommonRefilteredOrbitFactors polynomialOrbitCoordinates associatedGradedMap realPolynomialGroupMap
  AllocatedExternalCandidateProblem.Refinement.problem
  realSymbolHomogeneousPullbackHom CertifiedFullChartFiniteHistory.outer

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
    {D : RationalFilteredNilmanifold L (s + 1) d}
    (Fmark : RationalFilteredNilmanifold M (s + 1) f)
    (φ : L →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
    {marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (c : Basis (Fin nMarkedBasis) ℚ M)
    (ν : Fin nMarkedBasis → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    {η : Type} [Fintype η]
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (Fmark.filtration.AssociatedGraded ⧸
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)).toSubmodule)))
    (lift : (Fmark.filtration.AssociatedGraded ⧸
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)).toSubmodule) →ₗ[ℚ]
        Fmark.filtration.AssociatedGraded)
    (Bphase budget pAffine pFull separation : ℝ)
    (history : CertifiedFullChartFiniteHistory Fmark.filtration c ν hF J
      (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)).toSubmodule
      basis lift
      (Fmark.filtration.realPolynomialSymbolHom c ν hF (fullTaggedVariableWeight J)
        (Fmark.filtration.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked))
      Set.univ U poly N Bphase (s + 1))
    (data : P.AffinePhysicalTerminalData c ν hF hφ W basis lift
      Bphase budget pAffine pFull 4 history separation)
    (hcost : Real.exp cost ≤ separation)

local notation "kept" => (fun i : LayerSamplerVariables G I n B =>
  candidateSideCutoff separation ≤ A.sides i)

theorem exists_affinePhysicalTerminal_nativeReset_of_zero_restriction
    {κK μ χ : Type} [Fintype κK] [Fintype μ] [Fintype χ]
    (ω : Fin d → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ ω i}))
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (bk : Basis κK ℚ (LinearMap.ker φ.toLinearMap))
    (v : μ → D.filtration.AssociatedGraded)
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hD) ω W.toSubmodule)
    (hvspan : span ℚ (Set.range v) = W.toSubmodule)
    (vg : χ → Fmark.filtration.PolynomialSymbol (fun _ : {i // kept i} => 1))
    (hvgspan : span ℚ (Set.range vg) =
      (Fmark.filtration.symbolPointwiseSubalgebra c ν hF (fun _ : {i // kept i} => 1)
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))).toSubmodule)
    [Fintype (SymbolBasisIndex (fun _ : {i // kept i} => 1) ω)]
    [Fintype (SymbolBasisIndex (fun _ : {i // kept i} => 1) ν)]
    (H l : ℕ) (pMap pNative : ℝ)
    (hH : 1 ≤ H) (hl : 0 < l) (hpMap : 0 ≤ pMap) (hpNative : 0 ≤ pNative)
    (hsrc : (Fintype.card (SymbolBasisIndex (fun _ : {i // kept i} => 1) ω) : ℝ) ≤ pMap)
    (htgt : (Fintype.card (SymbolBasisIndex (fun _ : {i // kept i} => 1) ν) : ℝ) ≤ pMap)
    (hHmap : (H : ℝ) ≤ Real.exp pMap)
    (hlmap : ((l * data.nFinal : ℕ) : ℝ) ≤ Real.exp pMap)
    (hmabsorb : Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pNative)
    (hd : (d : ℝ) ≤ pNative) (hc : (nMarkedBasis : ℝ) ≤ pNative)
    (hk : (Fintype.card κK : ℝ) ≤ pNative)
    (hμ : (Fintype.card μ : ℝ) ≤ pNative)
    (hχ : (Fintype.card χ : ℝ) ≤ pNative)
    (hvars : (Fintype.card {i // kept i} : ℝ) ≤ pNative)
    (hHp : (H : ℝ) ≤ Real.exp pNative)
    (hbracketD : ∀ i j k, RationalHeightLE (D.basis.repr ⁅D.basis i, D.basis j⁆ k) H)
    (hbracketF : ∀ i j k, RationalHeightLE (c.repr ⁅c i, c j⁆ k) H)
    (hkernel : ∀ i j, RationalHeightLE (D.basis.repr (bk j : L) i) H)
    (hentries : ∀ k i, RationalHeightLE (c.repr (φ (D.basis i)) k) H)
    (hv : ∀ j i, RationalHeightLE
      ((D.filtration.associatedGradedBasis D.basis ω hD).repr (v j) i) H)
    (hvg : ∀ i z, RationalHeightLE
      ((Fmark.filtration.polynomialSymbolBasis c ν hF (fun _ : {i // kept i} => 1)).repr (vg i) z) H)
    (hslow : Real.exp ((pFull + allocatedEarlyAffineLeftExponent (s + 1) 4) ^
      allocatedEarlyAffineLeftExponent (s + 1) 4) ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)))
    (hsideBound : Real.exp ((pNative + allocatedAffineResetCompareExponent s) ^
      allocatedAffineResetCompareExponent s) ≤ separation)
    (q : ℝ)
    (hq : Real.exp q ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)))
    (hqmap : Real.exp ((pMap + 2) ^ 3 + q) ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)))
    (hcutoff : Real.exp cost * ((s + 1 + 1 : ℕ) : ℝ) ≤ separation)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hsub : ∀ i, kept i → initialLong i)
    (hzero : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors D.basis ω hD
        (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
        (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
          (fun _ : {i // initialLong i} => 1) ((P.chart z).axisPolynomial initialLong (fun _ => 0))
          ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
          (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit))) :
    ∃ denominator : ℕ, 0 < denominator ∧
      (denominator : ℝ) ≤ Real.exp (allocatedAffineResetLogBudget s pNative) ∧
      data.nFinal ∣ denominator ∧
      Nonempty (AllocatedExternalGlobalNativeResetFamily Fmark φ hφ
        data.selected.problem kept (data.selected.common_keep hcost) W data.factors
        (Real.exp (allocatedAffineResetLogBudget s pNative)) denominator) := by
  classical
  have hreset := Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_allocatedCertifiedAffineFamilyReset s 1)))
  obtain ⟨mMap, denominator, hmMap, hmMapBound, hdiv, hden, hdenBound, hmMapDen, hrun⟩ :=
    hreset.2.2.2 (sampler := A) (E := E) D Fmark φ hφ ω hD c ν hF hsurj kept
      bk W v hW hvspan vg hvgspan H l data.nFinal pMap pNative hH hl data.nFinal_pos
      hpMap hpNative hsrc htgt hHmap hlmap hmabsorb hd (by simpa using hc) hk hμ hχ
      (by convert hvars using 1; simp only [Fintype.card_eq_nat_card]) hHp
      hbracketD hbracketF hkernel hentries hv hvg
  refine ⟨denominator, hden, hdenBound, (dvd_mul_left data.nFinal l).trans (hdiv.trans hmMapDen), ?_⟩
  have hside (i : {i // kept i}) :
      Real.exp ((pNative + allocatedAffineResetCompareExponent s) ^
        allocatedAffineResetCompareExponent s) ≤ (A.sides i.val : ℝ) :=
    hsideBound.trans ((lt_candidateSideCutoff separation).le.trans (Nat.cast_le.mpr i.property))
  have hlong (i : LayerSamplerVariables G I n B) (hi : kept i) :
      separation ≤ layerSamplerBox B U b S i := by
    rw [allocatedParameterBox_side_eq B U b S i]
    exact (lt_candidateSideCutoff separation).le.trans (Nat.cast_le.mpr hi)
  apply hrun marked observable weight data.selected.freezing.problem data.selected.affine
    (data.selected.common_keep hcost) _ _ data.factors data.right_grid
  · intro z
    exact Fmark.filtration.polynomialSlowBound_mono c
      (fun _ : (data.selected.problem.chart z).Variables => 1)
      (fun i => (A.sides i.val : ℝ)) (fun i => Nat.cast_pos.mpr (A.sides_pos i.val))
      hslow _ (data.local_left z)
  · exact hside
  · exact hq
  · exact hqmap
  · exact data.selected.original_dense
  · exact hcutoff
  · exact hlong
  · exact data.selected.withKeep_nativeFactors_of_zero_restriction
      kept (data.selected.common_keep hcost) initialLong
      (fun z i hi => hsub i hi.2) D.basis ω hD q l W hzero

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def affineResetNativeBudget (C : ℕ) (pFull pMap q : ℝ) : ℝ :=
  pFull + pMap + max q 0 + (pFull + C) ^ C + (pMap + 2) ^ 4

theorem affineResetNativeBudget_bounds (C : ℕ) {pFull pMap q : ℝ}
    (hFull : 0 ≤ pFull) (hMap : 0 ≤ pMap) :
    let pNative := affineResetNativeBudget C pFull pMap q
    0 ≤ pNative ∧ pFull ≤ pNative ∧ pMap ≤ pNative ∧ q ≤ pNative ∧
      (pFull + C) ^ C ≤ pNative ∧ (pMap + 2) ^ 4 ≤ pNative ∧
      (pMap + 2) ^ 3 + q ≤ pNative := by
  have hq0 : 0 ≤ max q 0 := le_max_right _ _
  have hq : q ≤ max q 0 := le_max_left _ _
  have hslow : 0 ≤ (pFull + C) ^ C := pow_nonneg (by positivity) _
  have hmap4 : 0 ≤ (pMap + 2) ^ 4 := pow_nonneg (by linarith) _
  have h34 : (pMap + 2) ^ 3 ≤ (pMap + 2) ^ 4 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  dsimp only [affineResetNativeBudget]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem affineResetNativeBudget_exp_bounds (C : ℕ) {pFull pMap q : ℝ}
    (hFull : 0 ≤ pFull) (hMap : 0 ≤ pMap) :
    let pNative := affineResetNativeBudget C pFull pMap q
    0 ≤ pNative ∧ pFull ≤ pNative ∧ pMap ≤ pNative ∧
      Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pNative ∧
      Real.exp ((pFull + C) ^ C) ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)) ∧
      Real.exp q ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)) ∧
      Real.exp ((pMap + 2) ^ 3 + q) ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)) := by
  obtain ⟨hp, hfull, hmap, hq, hslow, hmap4, hmapq⟩ :=
    affineResetNativeBudget_bounds C hFull hMap (q := q)
  refine ⟨hp, hfull, hmap, Real.exp_le_exp.mpr hmap4, ?_, ?_, ?_⟩ <;>
    apply Real.exp_le_exp.mpr <;> simp only [pow_one] <;> linarith

noncomputable def allocatedAffineResetNativeBudget (s : ℕ) (pFull pMap q : ℝ) : ℝ :=
  affineResetNativeBudget (allocatedEarlyAffineLeftExponent (s + 1) 4) pFull pMap q

theorem allocatedAffineResetNativeBudget_exp_bounds (s : ℕ) {pFull pMap q : ℝ}
    (hFull : 0 ≤ pFull) (hMap : 0 ≤ pMap) :
    let pNative := allocatedAffineResetNativeBudget s pFull pMap q
    let Ce := allocatedEarlyAffineLeftExponent (s + 1) 4
    0 ≤ pNative ∧ pFull ≤ pNative ∧ pMap ≤ pNative ∧
      Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pNative ∧
      Real.exp ((pFull + Ce) ^ Ce) ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)) ∧
      Real.exp q ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)) ∧
      Real.exp ((pMap + 2) ^ 3 + q) ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)) :=
  affineResetNativeBudget_exp_bounds (allocatedEarlyAffineLeftExponent (s + 1) 4) hFull hMap

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical TensorProduct
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  symbolPointwiseSubalgebra realificationLieSubalgebra PolynomialRationalGrid PolynomialSlowBound
  HasCommonRefilteredOrbitFactors polynomialOrbitCoordinates associatedGradedMap realPolynomialGroupMap
  AllocatedExternalCandidateProblem.Refinement.problem
  realSymbolHomogeneousPullbackHom CertifiedFullChartFiniteHistory.outer

set_option maxHeartbeats 950000 in
theorem exists_allocatedAffinePhysicalTerminalReset (s : ℕ) :
    ∃ Ccompare Cf Cnative : ℕ, 2 ≤ Ccompare ∧ 2 ≤ Cf ∧ 2 ≤ Cnative ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
      {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
      {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ i, Fintype (B i)]
      {U : ∀ j, Submodule ℝ (J j → ℝ)}
      {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
      {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
      {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
      {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
      {hRad : ∀ j, 0 < Rad j} {hσ : ∀ j, 0 < σ j}
      {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
      {hm : ∀ j e, coefficients (poly j) e ∈ U j}
      {τ narrow : ℝ} {stride : X → ℕ}
      {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
      {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
      [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
      {sampler : AllocatedExternalCandidateSampler B U btag S hb o hRad hσ N poly hm τ narrow stride cells center}
      {L M κ ξ μ χ : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [Fintype κ] [Fintype ξ] [Fintype μ] [Fintype χ]
      {d f : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      (Fmark : RationalFilteredNilmanifold M (s + 1) f)
      (φ : L →ₗ⁅ℚ⁆ M)
      (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.filtration.layer j)
      (ω : Fin d → ℕ)
      (hD : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ ω i}))
      (bF : Basis κ ℚ M) (ν : κ → ℕ)
      (hF : ∀ j, Fmark.filtration.layer j = span ℚ (bF '' {i | j ≤ ν i})),
      (∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
    ∀ (separation : ℝ),
      let keep : LayerSamplerVariables G I n B → Prop :=
        fun i => candidateSideCutoff separation ≤ sampler.sides i;
    ∀ (bk : Basis ξ ℚ (LinearMap.ker φ.toLinearMap))
      (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (v : μ → D.filtration.AssociatedGraded),
      BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hD) ω W.toSubmodule →
      Submodule.span ℚ (Set.range v) = W.toSubmodule →
    ∀ (vg : χ → Fmark.filtration.PolynomialSymbol (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)),
      Submodule.span ℚ (Set.range vg) =
        (Fmark.filtration.symbolPointwiseSubalgebra bF ν hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
          (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ))).toSubmodule →
    ∀ [Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ω)]
      [Fintype (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ν)]
      (H l nFinal : ℕ) (pMap pNative : ℝ),
      1 ≤ H → 0 < l → 0 < nFinal → 0 ≤ pMap → 0 ≤ pNative →
      (Fintype.card (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ω) : ℝ) ≤ pMap →
      (Fintype.card (SymbolBasisIndex (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) ν) : ℝ) ≤ pMap →
      (H : ℝ) ≤ Real.exp pMap → ((l * nFinal : ℕ) : ℝ) ≤ Real.exp pMap →
      Real.exp ((pMap + 2) ^ 4) ≤ Real.exp pNative →
      (d : ℝ) ≤ pNative → (Fintype.card κ : ℝ) ≤ pNative →
      (Fintype.card ξ : ℝ) ≤ pNative → (Fintype.card μ : ℝ) ≤ pNative →
      (Fintype.card χ : ℝ) ≤ pNative → (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ pNative →
      (H : ℝ) ≤ Real.exp pNative →
      (∀ i j k, RationalHeightLE (D.basis.repr ⁅D.basis i, D.basis j⁆ k) H) →
      (∀ i j k, RationalHeightLE (bF.repr ⁅bF i, bF j⁆ k) H) →
      (∀ i j, RationalHeightLE (D.basis.repr (bk j : L) i) H) →
      (∀ k i, RationalHeightLE (bF.repr (φ (D.basis i)) k) H) →
      (∀ j i, RationalHeightLE ((D.filtration.associatedGradedBasis D.basis ω hD).repr (v j) i) H) →
      (∀ i z, RationalHeightLE
        ((Fmark.filtration.polynomialSymbolBasis bF ν hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)).repr (vg i) z) H) →
    ∃ mMap mReset : ℕ, 0 < mMap ∧ (mMap : ℝ) ≤ Real.exp ((pMap + 2) ^ 4) ∧
      l * nFinal ∣ mMap ∧ 0 < mReset ∧
      (mReset : ℝ) ≤ Real.exp ((markedNativeLiftInput
        (fullMarkedNativeInput (s + 1) 1 Cf pNative) + Cnative) ^ Cnative) ∧ mMap ∣ mReset ∧
    ∀ (marked : Fmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
      (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
      {cost massThreshold scoreThreshold : ℝ}
      (P : AllocatedExternalCandidateProblem (E := E) sampler D Fmark.filtration φ marked
        observable weight cost massThreshold scoreThreshold)
      {η : Type} [Fintype η]
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (Fmark.filtration.AssociatedGraded ⧸
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)).toSubmodule)))
      (lift : (Fmark.filtration.AssociatedGraded ⧸
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)).toSubmodule) →ₗ[ℚ]
          Fmark.filtration.AssociatedGraded)
      (Bphase budget pAffine pFull : ℝ)
      (history : CertifiedFullChartFiniteHistory Fmark.filtration bF ν hF J
        (W.map (D.filtration.associatedGradedMap Fmark.filtration φ hφ)).toSubmodule
        basis lift
        (Fmark.filtration.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J)
          (Fmark.filtration.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J) marked))
        Set.univ U poly N Bphase (s + 1))
      (data : P.AffinePhysicalTerminalData bF ν hF hφ W basis lift
        Bphase budget pAffine pFull 4 history separation)
      (hcost : Real.exp cost ≤ separation),
      data.nFinal = nFinal →
      Real.exp ((pFull + allocatedEarlyAffineLeftExponent (s + 1) 4) ^
        allocatedEarlyAffineLeftExponent (s + 1) 4) ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)) →
      Real.exp ((pNative + Ccompare) ^ Ccompare) ≤ separation →
    ∀ (q : ℝ),
      Real.exp q ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)) →
      Real.exp ((pMap + 2) ^ 3 + q) ≤ Real.exp ((pNative + 2) ^ (1 : ℕ)) →
      Real.exp cost * ((s + 1 + 1 : ℕ) : ℝ) ≤ separation →
      (∀ z : P.productive,
        D.filtration.HasCommonRefilteredOrbitFactors D.basis ω hD
          (fun i : (P.chart z).Variables => (sampler.sides i.val : ℝ)) q l W
          (D.filtration.realification.polynomialOrbitCoordinates _ (P.candidate z).orbit)) →
      Nonempty (AllocatedExternalGlobalNativeResetFamily Fmark φ hφ
        data.selected.problem keep (data.selected.common_keep hcost) W data.factors
        (Real.exp ((markedNativeLiftInput (fullMarkedNativeInput (s + 1) 1 Cf pNative)
          + Cnative) ^ Cnative)) mReset) := by
  classical
  obtain ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, hreset⟩ :=
    exists_allocatedThresholdAffineFamilyReset s 1
  refine ⟨Ccompare, Cf, Cnative, hCcompare, hCf, hCnative, ?_⟩
  intro m G X _ _ I E J _ _ n B _ U btag Rad σ S hb o hRad hσ N poly hm
    τ narrow stride cells center _ sampler L M κ ξ μ χ _ _ _ _ _ _ _ _ d f
    D Fmark φ hφ ω hD bF ν hF hsurj separation keep bk W v hW hvspan vg hvgspan _ _
    H l nFinal pMap pNative hH hl hnFinal hpMap hpNative hsrc htgt hHmap hlmap hmabsorb
    hd hκ hξ hμ hχ hvars hHp hbracketD hbracketF hkernel hentries hv hvg
  obtain ⟨mMap, mReset, hmMap, hmMapBound, hdiv, hmReset, hmResetBound, hmMapReset, hrun⟩ :=
    hreset (sampler := sampler) (E := E) D Fmark φ hφ ω hD bF ν hF hsurj separation
      bk W v hW hvspan vg hvgspan H l nFinal pMap pNative hH hl hnFinal hpMap hpNative
      hsrc htgt hHmap hlmap hmabsorb hd hκ hξ hμ hχ hvars hHp
      hbracketD hbracketF hkernel hentries hv hvg
  refine ⟨mMap, mReset, hmMap, hmMapBound, hdiv, hmReset, hmResetBound, hmMapReset, ?_⟩
  intro marked observable weight cost massThreshold scoreThreshold P η _ basis lift
    Bphase budget pAffine pFull history data hcost hn hslow hside q hq hqmap hcutoff hOriginal
  apply hrun marked observable weight P data.selected hcost _ _ data.factors
  · simpa only [← hn] using data.right_grid
  · intro z
    exact Fmark.filtration.polynomialSlowBound_mono bF
      (fun _ : (data.selected.problem.chart z).Variables => 1)
      (fun i => (sampler.sides i.val : ℝ))
      (fun i => Nat.cast_pos.mpr (sampler.sides_pos i.val)) hslow _ (data.local_left z)
  · exact hside
  · exact hq
  · exact hqmap
  · exact hcutoff
  · exact hOriginal

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedEmptyLayerFiniteScheduleLocalDirectSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

set_option maxHeartbeats 950000 in
theorem exists_preparedEmptyLayerFiniteScheduleLocalDirectSource
    {m s nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ j, IsEmpty (I j)] [∀ j, IsEmpty (J j)]
    {n : Fin m → ℕ} [∀ j, IsEmpty (Fin (n j))]
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ)
    (Vtail : Fin m → ℝ≥0) (τ : ℝ)
    (Q : Fin m → Type) [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {K : Type} [Fintype K] (degree : K → ℕ)
    (selection : ∀ k, Fin (degree k + 1) ↪ G)
    (hm : 0 < m) (hsm : s ≤ m) (hdegree : ∀ k, degree k ≤ s)
    (hcapacity : (s + 1) * (s + 3) ≤ Fintype.card G)
    (Bstruct Qstride Qσ requestedCoarse extraLate : ℝ)
    (sourceU modelLog sliceLog : K → ℝ)
    (hB : 0 ≤ Bstruct) (hnum : (Fintype.card G : ℝ) ≤ Bstruct)
    (hsourceU : ∀ k, 0 ≤ sourceU k) (hmodelLog : ∀ k, 0 ≤ modelLog k)
    (hsliceModel : ∀ k, sliceLog k ≤ modelLog k)
    (hcountModel : ∀ k, (Fintype.card G : ℝ) ≤ Real.exp (modelLog k))
    (hQstride : 0 ≤ Qstride) (hQσ : 0 ≤ Qσ) :
    let count := Fintype.card (LayerSamplerVariables G I n B)
    let pnum : ℝ := Fintype.card G
    let Cdetect := fun k => sampledSupportedSlicedDetectionConstant (degree k) Pdetect
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let pDetect := fun k => allocatedModelTestLog (sourceU k) (modelLog k)
    let aDetect := fun k => 2 * sourceU k + 4 * modelLog k + 7
    let detectionGain := fun k => slicedDetectionGainLog (degree k) (Cdetect k)
      count (pDetect k) (pDetect k) (aDetect k)
    let Pk := fun k => scalarKernelLogarithmicBudget (Fin (degree k + 1)) G
      (detectionGain k + pDetect k + 4)
    let Pphysical := fun k : K => preparedFiniteScheduleLocalPhysical m nX count Qstride (Pk k)
    let target := fun k => detectionGain k + 40 + coefficientErrorSpatialLog (Pphysical k)
    let E := fun k => target k + D * ((m * 2 ^ (m + 1) : ℕ) * Pk k) + 5
    let Prho := fun k => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2) + 2
    let Ptail := fun k => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E k) (pDetect k + 2)
    let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
    let Tmod := fun k => ((m + 1 : ℕ) : ℝ) * Pk k + nX * Qstride
    let lengthLogs := fun k => allocatedAffineLengthLog m D Pscale (Prho k) (Pk k)
      (target k) (pDetect k + 2) (Tmod k)
    let Pmaster := fun k : K => preparedFiniteScheduleLocalMaster Bstruct D pRadius Qstride
      (Pphysical k) (sourceU k) (modelLog k) (Prho k) (target k) (detectionGain k)
    let coarseTarget := preparedFiniteScheduleDirectCoarse detectionGain requestedCoarse
    let localLate := fun k : K => preparedUniformDegreeDirectLate
      (Pmaster k) Pscale (Pphysical k) coarseTarget extraLate
    let Plate := ∑ k : K, localLate k
    ∃ (hR : ∀ j, 0 < R j) (σ : ℝ) (hσ : 0 < σ),
      0 ≤ pRadius ∧ (∀ j, R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧
      σ ≤ 1 ∧ σ ≤ Real.exp (-Qσ) ∧ σ⁻¹ ≤ Real.exp Pscale ∧
      ∀ S : LayerSamplerScale (G := G) B U b R (fun _ => σ),
        (∀ k, Real.exp (lengthLogs k) ≤ S.value) →
        (S.value : ℝ) ≤ Real.exp extraLate →
        (∀ k, PreparedUniformDegreeDirectScalarBounds m (degree k) nX count (Cdetect k)
          Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
          (detectionGain k) (Pphysical k) coarseTarget pRadius (sourceU k) (modelLog k) (sliceLog k)) ∧
        (∀ k, PreparedUniformDegreeGeometryAt B U b S (degree k) (Cdetect k) nX
          Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (pDetect k) pRadius
          (aDetect k) (detectionGain k)) ∧
        (∀ k, PreparedScheduledDirectSourceAvailability
          (B := B) (U := U) (basis := b) (S := S) (hR := hR) (hσ := fun _ => hσ)
          (selection := selection k) (stride := stride) (N := N) (Pdetect := Pdetect)
          (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
          (Vtail := Vtail) (τ := τ) (hb := hb) (o := o)
          Bstruct Qstride (Pmaster k) Plate (detectionGain k) (Pphysical k) coarseTarget) := by
  intro count pnum Cdetect R pRadius D pDetect aDetect detectionGain Pk Pphysical target E
    Prho Ptail Pscale Tmod lengthLogs Pmaster coarseTarget localLate Plate
  let : ∀ j, CompactSpace (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) :=
    fun j => latticeQuotient_compact _
  let ν := fun j => probabilityAddHaar (euclideanSubspace (U j) ⧸
    (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup)
  let : ∀ j, (ν j).IsAddLeftInvariant := fun j => probabilityAddHaar_invariant _
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j => probabilityAddHaar_probability _
  let : CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U) :=
    coefficientTorus_compact_of_lattice U
  let : MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U) := borel _
  let : BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U) := ⟨rfl⟩
  let μ := probabilityAddHaar (CoefficientTorus (K := LayerSamplerVariables G I n B) U)
  let : μ.IsAddLeftInvariant := probabilityAddHaar_invariant _
  let : IsProbabilityMeasure μ := probabilityAddHaar_probability _
  have hcount : count = Fintype.card G := emptyLayerVariables_card B
  have hpnum : 0 ≤ pnum := Nat.cast_nonneg _
  have hvars : (count : ℝ) ≤ pnum := by simp only [hcount, pnum, le_refl]
  have hI (j) : (Fintype.card (I j) : ℝ) ≤ pnum := by
    simpa only [Fintype.card_eq_zero, Nat.cast_zero] using hpnum
  have hn (j) : (n j : ℝ) ≤ pnum := by
    have hnzero : n j = 0 := by
      have := Fintype.card_eq_zero (α := Fin (n j))
      simpa only [Fintype.card_fin] using this
    simpa only [hnzero, Nat.cast_zero] using hpnum
  have hblocks (k : K) (a : LayerSamplerAxis I n) :
      (boundedBooleanJetRows (Fin (degree k + 1)) (a.1.val + 1)).card ≤ Fintype.card (B a) := by
    exact Sum.elim isEmptyElim isEmptyElim a.2
  have hpDetect (k) : 0 ≤ pDetect k := by
    dsimp only [pDetect, allocatedModelTestLog]
    linarith only [hsourceU k, hmodelLog k]
  have haDetect (k) : 0 ≤ aDetect k := by
    dsimp only [aDetect]
    linarith only [hsourceU k, hmodelLog k]
  have hgain (k) : 0 ≤ detectionGain k :=
    slicedDetectionGainLog_nonneg (degree k) (Cdetect k) count
      (hpDetect k) (hpDetect k) (haDetect k)
  have hkernel (k) : 0 ≤ Pk k := by
    dsimp only [Pk]
    rw [scalarKernelLogarithmicBudget_eq]
    have := hgain k
    have := hpDetect k
    positivity
  have hphysical (k) : 0 ≤ Pphysical k := by
    dsimp only [Pphysical, preparedFiniteScheduleLocalPhysical]
    have := hkernel k
    positivity
  have htarget (k) : 0 ≤ target k := by
    have he := coefficientErrorSpatialLog_nonneg (hphysical k)
    dsimp only [target]
    linarith only [hgain k, he]
  have hgeometry := exists_preparedFiniteScheduleGeometryPrescribedScale m degree Cdetect B
    nX pDetect aDetect target hm (fun k => (hdegree k).trans hsm)
    hB ⟨hpnum, hnum⟩ hvars hI hn hblocks hpDetect haDetect hQstride htarget
  obtain ⟨hpRadius, hR, hD, hlogs, t, ht, hsamplers⟩ := hgeometry
  obtain ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hDscale, hPkScale, hscales⟩ := hsamplers hQσ
  let σ := preparedUniformDegreeTolerance t Qσ
  refine ⟨(fun j => (hR j).1), σ, hσ, hpRadius.1, (fun j => (hR j).2),
    hσone, hσexp, hσinv, ?_⟩
  intro S hlength hS
  have hGeometryAll := hscales U b S hlength
  have hcoarse (k) : detectionGain k + 32 ≤ coarseTarget :=
    (Finset.single_le_sum (f := fun t : K => detectionGain t + 32)
      (fun t _ => by linarith only [hgain t])
      (Finset.mem_univ k)).trans (le_max_left _ _)
  have scalarLocal (k) := preparedFiniteScheduleLocalScalarBounds_explicit
    m (degree k) (Cdetect k) ((hdegree k).trans hsm) G nX count
    Bstruct D pRadius Qstride Pscale coarseTarget extraLate
    (sourceU k) (modelLog k) (sliceLog k) (Prho k)
    hB hD hpRadius.1 (hsourceU k) (hmodelLog k) hQstride (hlogs k).2.2.1
    (hsliceModel k) (by simpa only [hcount] using hcountModel k)
    (hPkScale k) (hcoarse k) (Plate := localLate k) le_rfl
  have hlocalLate0 (k) : 0 ≤ localLate k :=
    (scalarLocal k).master_nonneg.trans (scalarLocal k).late
  have hLate (k) : localLate k ≤ Plate :=
    Finset.single_le_sum (f := localLate)
      (fun t _ => hlocalLate0 t) (Finset.mem_univ k)
  have scalarAll (k) := (scalarLocal k).late_mono (hLate k)
  refine ⟨scalarAll, hGeometryAll, ?_⟩
  intro k
  exact preparedFiniteScheduleGeometryDirectSource
    (B := B) (U := U) (basis := b) (S := S)
    (hR := fun j => (hR j).1) (hσ := fun _ => hσ)
    (selection := selection k) (stride := stride) (N := N) (Pdetect := Pdetect)
    (sourceU := sourceU k) (pModel := modelLog k) (pSlice := sliceLog k)
    (Vtail := Vtail) (τ := τ) (Q := Q) (hb := hb) (o := o)
    (bW := bW) (ν := ν) (μ := μ)
    (Cdetect k) rfl ((hdegree k).trans hsm)
    Bstruct Pscale D (target k) (Pk k) (Prho k) Qstride (Pmaster k) Plate
    (detectionGain k) (Pphysical k) coarseTarget pRadius (scalarAll k) (hGeometryAll k)
    (fun j => (hR j).2.1) (fun j => (hR j).2.2) (fun _ => hσone)
    (hS.trans (Real.exp_le_exp.mpr
      ((preparedUniformDegreeDirectLate_extra (Pmaster k) Pscale
        (Pphysical k) coarseTarget extraLate).trans (hLate k))))
    (fun j i => isEmptyElim i) (fun j i => isEmptyElim i)
    ((Nat.mul_le_mul (Nat.add_le_add_right (hdegree k) 1)
      (Nat.add_le_add_right (hdegree k) 3)).trans hcapacity)

end Erdos3.VectorPolynomial

end

end OAI
end

