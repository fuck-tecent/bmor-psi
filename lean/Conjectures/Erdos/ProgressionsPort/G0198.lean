import Conjectures.Erdos.ProgressionsPort.G0182
import Conjectures.Erdos.ProgressionsPort.G0197

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.AllocatedAffinePhysicalBoundsSuccessor
noncomputable section
namespace OAI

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

variable (selected : P.CertifiedThresholdAffineRefinement K p separation)

@[simp] theorem problem_physicalIntegerPoint (x : X → ℤ) :
    selected.problem.physicalIntegerPoint x = P.physicalIntegerPoint x := rfl

@[simp] theorem withKeep_physicalIntegerPoint
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : selected.problem.productive, (selected.problem.chart z).keep = keep)
    (x : X → ℤ) :
    (selected.problem.withKeep keep hkeep).physicalIntegerPoint x =
      P.physicalIntegerPoint x := rfl

theorem withKeep_original_dense
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : selected.problem.productive, (selected.problem.chart z).keep = keep)
    (z : (selected.problem.withKeep keep hkeep).productive) :
    IsDenseCommonStrideBox
      (fun i : ((selected.problem.withKeep keep hkeep).chart z).Variables => A.sides i.val)
      cost ((selected.problem.withKeep keep hkeep).chart z).slice.integerPoints := by
  suffices h : ∀ (keep' : LayerSamplerVariables G I n B → Prop)
      (heq : (selected.problem.chart z).keep = keep'),
      IsDenseCommonStrideBox
        (fun i : ((selected.problem.chart z).withKeep keep' heq).Variables => A.sides i.val)
        cost ((selected.problem.chart z).withKeep keep' heq).slice.integerPoints by
    exact h keep (hkeep z)
  intro keep' heq
  cases heq
  exact selected.original_dense z

noncomputable def conclusion_normalized {outputCost : ℝ}
    (hcutoff : candidateSideCutoffCost separation ≤ outputCost)
    (out : selected.problem.Conclusion outputCost
      (Real.exp (-outputCost)) (Real.exp (-outputCost))) :
    P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost)) := by
  simpa only [max_eq_left hcutoff] using selected.conclusion out

noncomputable def conclusion_of_withKeep_normalized
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z : selected.problem.productive, (selected.problem.chart z).keep = keep)
    {outputCost : ℝ} (hcutoff : candidateSideCutoffCost separation ≤ outputCost)
    (out : (selected.problem.withKeep keep hkeep).Conclusion outputCost
      (Real.exp (-outputCost)) (Real.exp (-outputCost))) :
    P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost)) :=
  selected.conclusion_normalized hcutoff
    (selected.problem.conclusion_of_withKeep keep hkeep out)

theorem canonical_cutoff_le_recursive (degree slowExponent : ℕ) {input : ℝ}
    (hinput : 0 ≤ input) :
    candidateSideCutoffCost (Real.exp
      (candidatePrimitiveFreezingCutoff degree slowExponent input)) ≤
      finiteFreezingRecursiveParameter
        (candidatePrimitivePhysicalBudgetExponent degree slowExponent) input := by
  apply (candidatePrimitiveFreezingCutoff_integer_cost degree slowExponent hinput).trans
  apply (candidatePrimitiveFreezingCutoff_add_two_le_budget degree slowExponent hinput).trans
  unfold finiteFreezingRecursiveParameter
  have hbudget : 0 ≤ (input + candidatePrimitivePhysicalBudgetExponent degree slowExponent) ^
      candidatePrimitivePhysicalBudgetExponent degree slowExponent := by positivity
  linarith

end AllocatedExternalCandidateProblem.CertifiedThresholdAffineRefinement
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realChartSubstitute realPolynomialGroupMap associatedGradedMap gradedRefiltrationMap
  PolynomialRationalGrid PolynomialSlowBound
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
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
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

set_option maxHeartbeats 950000 in
theorem conclusion_of_affinePhysicalTerminal_nativeReset_degreeRule
    {p logSlow massLog : ℝ} {denominator e : ℕ}
    (reset : AllocatedExternalGlobalNativeResetFamily Fmark φ hφ
      data.selected.problem (fun i => candidateSideCutoff separation ≤ A.sides i)
      (data.selected.common_keep hcost) W data.factors (Real.exp logSlow) denominator)
    (hp0 : 0 ≤ p)
    (hseparation : separation = Real.exp (candidatePrimitiveFreezingCutoff s 1 p))
    (hDNative : D.GeometryComplexityLE p)
    (hRetainedCount : (Fintype.card { i : LayerSamplerVariables G I n B //
      candidateSideCutoff separation ≤ A.sides i } : ℝ) ≤ p)
    (hMarkedDimension : (nMarkedBasis : ℝ) ≤ p)
    (hSectionMapHeight : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p)
    (hdenominatorPos : 0 < denominator)
    (hdenominatorBound : (denominator : ℝ) ≤ Real.exp p)
    (hdenominatorDvd : data.nFinal ∣ denominator)
    (hlogSlow : logSlow ≤ p)
    (hphysical : (pFull + allocatedEarlyAffineLeftExponent (s + 1) 4) ^
      allocatedEarlyAffineLeftExponent (s + 1) 4 ≤ p)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hscoreInput : Real.exp (-p) ≤ scoreThreshold)
    (hcostInput : cost ≤ p)
    (hmassLog : massLog ≤ p)
    (hmassInput : Real.exp (-massLog) ≤
      Real.exp (-((2 * certifiedAffineCenterBudget pAffine + 3) ^ 3)) * massThreshold)
    (dw : Fin d → ℕ)
    (hdb : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ dw i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis dw hdb) dw W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1)
    (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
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
      (finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1) p) outputCost) :
    Nonempty (P.Conclusion (max outputCost (candidateSideCutoffCost separation))
      (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  classical
  let keep : LayerSamplerVariables G I n B → Prop :=
    fun i => candidateSideCutoff separation ≤ A.sides i
  let hkeep := data.selected.common_keep hcost
  let reset' : AllocatedExternalGlobalNativeResetFamily Fmark φ hφ
      data.selected.problem keep hkeep W data.factors (Real.exp p) denominator :=
    { reset with
      slow_left := fun z => D.filtration.polynomialSlowBound_mono D.basis
        (fun _ : {i // keep i} => 1) (fun i => (A.sides i.val : ℝ))
        (fun i => Nat.cast_pos.mpr (A.sides_pos i.val))
        (Real.exp_le_exp.mpr hlogSlow) _ (reset.slow_left z) }
  have hslowMark : ∀ z, Fmark.filtration.PolynomialSlowBound c
      (fun _ : {i // keep i} => 1) (fun i => (A.sides i.val : ℝ)) (Real.exp p)
      (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : {i // keep i} => 1)
        (integerSampledRealChart ((data.selected.problem.withKeep keep hkeep).chart z).integerChart)
        ((data.selected.problem.withKeep keep hkeep).chart z).integerChart_support data.factors.left) := by
    intro z
    suffices h : ∀ (keep' : LayerSamplerVariables G I n B → Prop)
        (heq : (data.selected.problem.chart z).keep = keep'),
        Fmark.filtration.PolynomialSlowBound c
          (fun _ : ((data.selected.problem.chart z).withKeep keep' heq).Variables => 1)
          (fun i => (A.sides i.val : ℝ)) (Real.exp p)
          (Fmark.filtration.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
            (fun _ : ((data.selected.problem.chart z).withKeep keep' heq).Variables => 1)
            (integerSampledRealChart ((data.selected.problem.chart z).withKeep keep' heq).integerChart)
            ((data.selected.problem.chart z).withKeep keep' heq).integerChart_support data.factors.left) by
      exact h keep (hkeep z)
    intro keep' heq
    cases heq
    exact Fmark.filtration.polynomialSlowBound_mono c
      (fun _ : (data.selected.problem.chart z).Variables => 1)
      (fun i => (A.sides i.val : ℝ))
      (fun i => Nat.cast_pos.mpr (A.sides_pos i.val))
      (Real.exp_le_exp.mpr hphysical) _ (data.local_left z)
  have hgrid := Fmark.filtration.polynomialRationalGrid_of_dvd c
    (fullTaggedVariableWeight J) data.nFinal_pos hdenominatorDvd data.factors.right data.right_grid
  have hside (i : {i // keep i}) :
      Real.exp (candidatePrimitiveFreezingCutoff s 1 p) ≤ (A.sides i.val : ℝ) := by
    rw [← hseparation]
    exact (lt_candidateSideCutoff separation).le.trans (Nat.cast_le.mpr i.property)
  have hcostRounded : max cost (candidateSideCutoffCost separation) ≤
      candidatePrimitiveFreezingCutoff s 1 p + 2 := by
    apply max_le
    · have h := candidatePrimitiveFreezingCutoff_ge_input s 1 hp0
      linarith
    · rw [hseparation]
      exact candidatePrimitiveFreezingCutoff_integer_cost s 1 hp0
  have hmarkedPhysicalLeft : ∀ x ∈ integerBox N, ∀ i,
      |(c.baseChange ℝ).repr
        (Fmark.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
          ((data.selected.problem.withKeep keep hkeep).physicalIntegerPoint x) reset'.leftMark).coord i| ≤
        Real.exp p := by
    intro x hx i
    rw [data.selected.withKeep_physicalIntegerPoint keep hkeep x]
    exact (data.physical_left x hx i).trans (Real.exp_le_exp.mpr hphysical)
  obtain ⟨out⟩ := data.selected.problem.conclusion_of_roundedThreshold_nativeReset_degreeRule
    Fmark φ hφ keep hkeep W c ν hF data.factors reset' hσ1 H hH hchart hsmall hp
    1 hp0 hDNative (by simpa only [Fintype.card_eq_nat_card] using hRetainedCount)
    hMarkedDimension hSectionMapHeight
    hdenominatorPos hdenominatorBound (Real.exp_le_exp.mpr (by simp)) hslowMark hgrid
    (data.selected.withKeep_original_dense keep hkeep) hside hweight hscoreInput
    hcostRounded hcostInput hmassLog hmassInput dw hdb hW hsurj hξ1 ℓ hℓ
    hmarkedPhysicalLeft hOriginalLip hpositive hFGeo generators hspan hgeneratorCount
    hmarkedBasis hmarkHeight hgeneratorHeight htopKernel hOriginalNet outputCost lowerIH
  exact ⟨data.selected.conclusion out⟩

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
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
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

variable {Fmark φ hφ P W c ν hF basis lift Bphase budget pAffine pFull separation history data hcost}

structure AffinePhysicalTerminalData.SuccessorInputs
    (data : P.AffinePhysicalTerminalData c ν hF hφ W basis lift
      Bphase budget pAffine pFull 4 history separation)
    (p : ℝ) (e : ℕ) (outputCost : ℝ) where
  nonnegative : 0 ≤ p
  separation_eq : separation = Real.exp (candidatePrimitiveFreezingCutoff s 1 p)
  source_geometry : D.GeometryComplexityLE p
  retained_count : (Fintype.card { i : LayerSamplerVariables G I n B //
    candidateSideCutoff separation ≤ A.sides i } : ℝ) ≤ p
  marked_dimension : (nMarkedBasis : ℝ) ≤ p
  section_height : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p
  physical_budget : (pFull + allocatedEarlyAffineLeftExponent (s + 1) 4) ^
    allocatedEarlyAffineLeftExponent (s + 1) 4 ≤ p
  scale_le_one : ∀ j, σ j ≤ 1
  chart_bound : Fin m → ℝ
  chart_nonnegative : ∀ j, 0 ≤ chart_bound j
  chart_norm : ∀ j v,
    ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ chart_bound j * ‖v‖
  chart_small : ∀ j, chart_bound j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8
  polynomial_degree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)
  weight_bound : ∀ x, ‖weight x‖ ≤ Real.exp p
  score_bound : Real.exp (-p) ≤ scoreThreshold
  cost_bound : cost ≤ p
  mass_log : ℝ
  mass_log_bound : mass_log ≤ p
  mass_bound : Real.exp (-mass_log) ≤
    Real.exp (-((2 * certifiedAffineCenterBudget pAffine + 3) ^ 3)) * massThreshold
  weights : Fin d → ℕ
  adapted : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ weights i})
  graded : BasisGradedSubmodule
    (D.filtration.associatedGradedBasis D.basis weights adapted) weights W.toSubmodule
  surjective : ∀ j, ∀ y ∈ Fmark.filtration.layer j,
    ∃ x ∈ D.filtration.layer j, φ x = y
  width_le_one : ξ ≤ 1
  lipschitz_constant : ℝ≥0
  lipschitz_bound : (lipschitz_constant : ℝ) ≤ Real.exp p
  lipschitz : ∀ x, letI := D.metricSpace; LipschitzWith lipschitz_constant (observable x)
  positive : ∀ x y, (observable x y).im = 0 ∧
    0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1
  marked_geometry : Fmark.GeometryComplexityLE p
  Generator : Type
  generator_fintype : Fintype Generator
  generators : Generator → D.filtration.AssociatedGraded
  generator_span : span ℚ (Set.range generators) = W.toSubmodule
  generator_count : (@Fintype.card Generator generator_fintype : ℝ) ≤ p
  marked_basis_height : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p
  mark_height : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p
  generator_height : ∀ i j,
    rationalLogHeight
      ((D.filtration.associatedGradedBasis D.basis weights adapted).repr (generators i) j) ≤ p
  top_kernel : ∀ x : L,
    x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0
  net : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
    (count : ℝ) ≤ Real.exp ((p + Real.log (1 / accuracy) + e) ^ e) ∧
    ∃ centers : Fin count → {x : X → ℤ // x ∈ integerBox N},
      ∀ x ∈ integerBox N, ∃ i, ∀ y,
        ‖observable x y - observable (centers i).val y‖ ≤ accuracy
  lower_degree : A.DegreeGlobalizationAt (E := E) weight s
    (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
    (finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1) p) outputCost

theorem AffinePhysicalTerminalData.SuccessorInputs.conclusion_of_reset
    {p logSlow outputCost : ℝ} {denominator e : ℕ}
    (input : data.SuccessorInputs p e outputCost)
    (reset : AllocatedExternalGlobalNativeResetFamily Fmark φ hφ
      data.selected.problem (fun i => candidateSideCutoff separation ≤ A.sides i)
      (data.selected.common_keep hcost) W data.factors (Real.exp logSlow) denominator)
    (hlogSlow : logSlow ≤ p)
    (hdenominatorPos : 0 < denominator)
    (hdenominatorBound : (denominator : ℝ) ≤ Real.exp p)
    (hdenominatorDvd : data.nFinal ∣ denominator) :
    Nonempty (P.Conclusion (max outputCost (candidateSideCutoffCost separation))
      (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  let _ := input.generator_fintype
  exact P.conclusion_of_affinePhysicalTerminal_nativeReset_degreeRule Fmark φ hφ W c ν hF
    basis lift Bphase budget pAffine pFull separation history data hcost reset
    input.nonnegative input.separation_eq input.source_geometry input.retained_count
    input.marked_dimension input.section_height hdenominatorPos hdenominatorBound hdenominatorDvd
    hlogSlow input.physical_budget input.scale_le_one input.chart_bound input.chart_nonnegative
    input.chart_norm input.chart_small input.polynomial_degree input.weight_bound input.score_bound
    input.cost_bound input.mass_log_bound input.mass_bound input.weights input.adapted input.graded
    input.surjective input.width_le_one input.lipschitz_constant input.lipschitz_bound input.lipschitz
    input.positive input.marked_geometry input.generators input.generator_span input.generator_count
    input.marked_basis_height input.mark_height input.generator_height input.top_kernel input.net
    outputCost input.lower_degree

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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

variable {Fmark φ hφ P W c ν hF basis lift Bphase budget pAffine pFull separation history data hcost}

noncomputable def AffinePhysicalTerminalData.successorInputsOfBounds
    (data : P.AffinePhysicalTerminalData c ν hF hφ W basis lift
      Bphase budget pAffine pFull 4 history separation)
    (p0 : ℝ) (hp0 : 0 ≤ p0) (hpFull : 0 ≤ pFull)
    (hseparation : separation = Real.exp (candidatePrimitiveFreezingCutoff s 1
      (allocatedAffineCanonicalBudget s p0 pFull)))
    (hDgeo : D.GeometryComplexityLE p0) (hFgeo : Fmark.GeometryComplexityLE p0)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p0)
    (hmarkedDim : (nMarkedBasis : ℝ) ≤ p0)
    (hsection : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p0)
    (hσ1 : ∀ j, σ j ≤ 1)
    (Hchart : Fin m → ℝ) (hHchart : ∀ j, 0 ≤ Hchart j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Hchart j * ‖v‖)
    (hsmall : ∀ j, Hchart j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p0)
    (hscore : Real.exp (-p0) ≤ scoreThreshold)
    (hcost0 : cost ≤ p0)
    (hmass : Real.exp (-p0) ≤
      Real.exp (-((2 * certifiedAffineCenterBudget pAffine + 3) ^ 3)) * massThreshold)
    (ω : Fin d → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ ω i}))
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hD) ω W.toSubmodule)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1) (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p0)
    (hLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    {Generator : Type} [Fintype Generator]
    (v : Generator → D.filtration.AssociatedGraded)
    (hspan : span ℚ (Set.range v) = W.toSubmodule)
    (hcount : (Fintype.card Generator : ℝ) ≤ p0)
    (hcForward : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p0)
    (hmark : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p0)
    (hv : ∀ i j, rationalLogHeight
      ((D.filtration.associatedGradedBasis D.basis ω hD).repr (v i) j) ≤ p0)
    (htop : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0)
    {e : ℕ}
    (hnet : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((p0 + Real.log (1 / accuracy) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (centers i).val y‖ ≤ accuracy)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      (finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
        (allocatedAffineCanonicalBudget s p0 pFull)) outputCost) :
    data.SuccessorInputs (allocatedAffineCanonicalBudget s p0 pFull) e outputCost := by
  have bounds := allocatedAffineCanonicalBudget_bounds s hp0 hpFull
  refine {
    nonnegative := bounds.nonnegative
    separation_eq := hseparation
    source_geometry := hDgeo.mono D bounds.input
    retained_count := ?_
    marked_dimension := hmarkedDim.trans bounds.input
    section_height := fun i j => (hsection i j).trans bounds.input
    physical_budget := bounds.physical
    scale_le_one := hσ1
    chart_bound := Hchart
    chart_nonnegative := hHchart
    chart_norm := hchart
    chart_small := hsmall
    polynomial_degree := hpoly
    weight_bound := fun x => (hweight x).trans (Real.exp_le_exp.mpr bounds.input)
    score_bound := (Real.exp_le_exp.mpr (neg_le_neg bounds.input)).trans hscore
    cost_bound := hcost0.trans bounds.input
    mass_log := p0
    mass_log_bound := bounds.input
    mass_bound := hmass
    weights := ω
    adapted := hD
    graded := hW
    surjective := hsurj
    width_le_one := hξ1
    lipschitz_constant := ℓ
    lipschitz_bound := hℓ.trans (Real.exp_le_exp.mpr bounds.input)
    lipschitz := hLip
    positive := hpositive
    marked_geometry := hFgeo.mono Fmark bounds.input
    Generator := Generator
    generator_fintype := inferInstance
    generators := v
    generator_span := hspan
    generator_count := hcount.trans bounds.input
    marked_basis_height := fun i j => (hcForward i j).trans bounds.input
    mark_height := fun i j => (hmark i j).trans bounds.input
    generator_height := fun i j => (hv i j).trans bounds.input
    top_kernel := htop
    net := ?_
    lower_degree := lowerIH }
  · exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans
      (hvariables.trans bounds.input)
  · intro accuracy hacc hacc1
    obtain ⟨count, hcount, centers, hcenters⟩ := hnet accuracy hacc hacc1
    refine ⟨count, hcount.trans (Real.exp_le_exp.mpr ?_), centers, hcenters⟩
    have hlog : 0 ≤ Real.log (1 / accuracy) :=
      Real.log_nonneg ((one_le_div hacc).mpr hacc1)
    exact pow_le_pow_left₀ (by positivity) (by linarith [bounds.input]) e

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal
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
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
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

set_option maxHeartbeats 950000 in
theorem conclusion_of_affinePhysicalTerminal_zeroRestricted_degreeRule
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
          (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit)))
    {p outputCost : ℝ} {e : ℕ}
    (input : data.SuccessorInputs p e outputCost)
    (hresetBudget : allocatedAffineResetLogBudget s pNative ≤ p) :
    Nonempty (P.Conclusion (max outputCost (candidateSideCutoffCost separation))
      (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  have hcost : Real.exp cost ≤ separation := by
    rw [input.separation_eq]
    exact Real.exp_le_exp.mpr
      (input.cost_bound.trans (candidatePrimitiveFreezingCutoff_ge_input s 1 input.nonnegative))
  obtain ⟨denominator, hden, hdenBound, hdenDvd, ⟨reset⟩⟩ :=
    P.exists_affinePhysicalTerminal_nativeReset_of_zero_restriction Fmark φ hφ W c ν hF
      basis lift Bphase budget pAffine pFull separation history data hcost
      ω hD hsurj bk v hW hvspan vg hvgspan H l pMap pNative hH hl hpMap hpNative
      hsrc htgt hHmap hlmap hmabsorb hd hc hk hμ hχ hvars hHp
      hbracketD hbracketF hkernel hentries hv hvg hslow hsideBound q hq hqmap hcutoff
      initialLong hsub hzero
  exact input.conclusion_of_reset (hcost := hcost) reset hresetBudget hden
    (hdenBound.trans (Real.exp_le_exp.mpr hresetBudget)) hdenDvd

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal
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
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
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

set_option maxHeartbeats 950000 in
theorem conclusion_of_normalized_affinePhysicalTerminal_zeroRestricted_degreeRule
    {γ : Type} [Fintype γ]
    (p0 : ℝ) (hp0 : 0 ≤ p0) (hpFull : 0 ≤ pFull)
    (hDgeo : D.GeometryComplexityLE p0) (hFgeo : Fmark.GeometryComplexityLE p0)
    (hcForward : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p0)
    (hMap : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p0)
    (ω : Fin d → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ ω i}))
    (v : γ → D.filtration.AssociatedGraded)
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hD) ω W.toSubmodule)
    (hvspan : span ℚ (Set.range v) = W.toSubmodule)
    (hγ : (Fintype.card γ : ℝ) ≤ p0)
    (hvHeight : ∀ j i, rationalLogHeight
      ((D.filtration.associatedGradedBasis D.basis ω hD).repr (v j) i) ≤ p0)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p0)
    (q : ℝ) (l : ℕ) (hq0 : q ≤ p0) (hl : 0 < l) (hlBound : (l : ℝ) ≤ Real.exp p0)
    (hcost0 : cost ≤ p0)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hshort : ∀ i, ¬initialLong i → (A.sides i : ℝ) ≤ Real.exp p0)
    (hzero : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors D.basis ω hD
        (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
        (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
          (fun _ : {i // initialLong i} => 1) ((P.chart z).axisPolynomial initialLong (fun _ => 0))
          ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
          (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit)))
    {outputCost : ℝ} {e : ℕ}
    (input : data.SuccessorInputs (allocatedAffineCanonicalBudget s p0 pFull) e outputCost) :
    Nonempty (P.Conclusion (max outputCost (candidateSideCutoffCost separation))
      (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  classical
  let Vars := {i : LayerSamplerVariables G I n B // kept i}
  have hvars : (Fintype.card Vars : ℝ) ≤ p0 :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le kept)).trans hvariables
  obtain ⟨hHeight0, hHeightInput, hHeightBracket, hHeightKernel, hHeightPoint⟩ :=
    allocatedAffineResetHeightLog_bounds hp0
  let H := ⌈Real.exp (allocatedAffineResetHeightLog p0)⌉₊
  obtain ⟨hH, hHBound, hd, hc, hbracketD, hbracketF⟩ :=
    D.nativeResetBracketGeometry_of_logBudget Fmark c hp0 hDgeo hFgeo hcForward hHeightBracket
  obtain ⟨r, hr, hrp, bk, hbk⟩ := exists_marked_kernel_basis_commonHeight_of_dim
    D.basis c φ hp0 (by simpa using hd) hc hMap
  let : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ω) :=
    D.filtration.ordinarySymbolBasisFintype D.basis ω hD
  let : Fintype (SymbolBasisIndex (fun _ : Vars => 1) ν) :=
    Fmark.filtration.ordinarySymbolBasisFintype c ν hF
  let vg := D.filtration.gradedImagePointwiseSpanningFamily Fmark.filtration φ hφ
    c ν hF (fun _ : Vars => 1) v
  obtain ⟨hvgspan, _, hvgHeight, hsrcCount, htgtCount, hvgCount, _, _⟩ :=
    D.filtration.ordinaryGradedImagePointwiseSpanning_controlled Fmark.filtration φ hφ
      D.basis ω hD c ν hF W v hW hvspan hp0 (by simpa using hd) hc hγ hvars hvHeight
      (fun i j => hMap j i)
  have mapBounds := allocatedAffineResetMapBudget_bounds s hp0 hpFull
  have bounds := allocatedAffineCanonicalBudget_bounds s hp0 hpFull
  have expBounds := allocatedAffineCanonicalBudget_exp_bounds s hp0 hpFull
  have hsrc : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ω) : ℝ) ≤
      allocatedAffineResetMapBudget s p0 pFull := by
    simpa only [Nat.card_eq_fintype_card] using hsrcCount.trans mapBounds.pointwise
  have htgt : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν) : ℝ) ≤
      allocatedAffineResetMapBudget s p0 pFull := by
    simpa only [Nat.card_eq_fintype_card] using htgtCount.trans mapBounds.pointwise
  have hχ : (Fintype.card (SymbolBasisIndex (fun _ : Vars => 1) ν × γ) : ℝ) ≤
      allocatedAffineCanonicalNativeBudget s p0 pFull := by
    simpa only [Nat.card_eq_fintype_card] using
      (hvgCount.trans mapBounds.pointwise).trans bounds.native_map
  have hHmap : (H : ℝ) ≤ Real.exp (allocatedAffineResetMapBudget s p0 pFull) :=
    hHBound.trans (Real.exp_le_exp.mpr mapBounds.height)
  have hlmap : ((l * data.nFinal : ℕ) : ℝ) ≤
      Real.exp (allocatedAffineResetMapBudget s p0 pFull) :=
    allocatedAffineResetMapBudget_denominator s hp0 hpFull hlBound data.nFinal_bound
  have hkernel : ∀ i j, RationalHeightLE (D.basis.repr (bk j : L) i) H := by
    intro i j
    exact (hbk j i).mono (Nat.ceil_mono (Real.exp_le_exp.mpr hHeightKernel))
  have hentries : ∀ i j, RationalHeightLE (c.repr (φ (D.basis j)) i) H :=
    fun i j => rationalHeightLE_ceil_exp ((hMap i j).trans hHeightInput)
  have hv : ∀ j i, RationalHeightLE
      ((D.filtration.associatedGradedBasis D.basis ω hD).repr (v j) i) H :=
    fun j i => rationalHeightLE_ceil_exp ((hvHeight j i).trans hHeightInput)
  have hvg : ∀ i z, RationalHeightLE
      ((Fmark.filtration.polynomialSymbolBasis c ν hF (fun _ : Vars => 1)).repr (vg i) z) H := by
    intro i z
    exact (hvgHeight i z).mono (Nat.ceil_mono (Real.exp_le_exp.mpr hHeightPoint))
  have hside : Real.exp ((allocatedAffineCanonicalNativeBudget s p0 pFull +
      allocatedAffineResetCompareExponent s) ^ allocatedAffineResetCompareExponent s) ≤ separation := by
    rw [input.separation_eq]
    exact expBounds.compare_cutoff
  have hcutoff : Real.exp cost * ((s + 1 + 1 : ℕ) : ℝ) ≤ separation := by
    rw [input.separation_eq]
    simpa only [Nat.add_assoc] using expBounds.interpolation cost hcost0
  have hsub : ∀ i, kept i → initialLong i := by
    intro i hi
    by_contra hn
    have hside0 : Real.exp p0 ≤ separation := by
      rw [input.separation_eq]
      exact expBounds.cost_cutoff p0 le_rfl
    have hlong : separation < (A.sides i : ℝ) :=
      (lt_candidateSideCutoff separation).trans_le (Nat.cast_le.mpr hi)
    exact (not_lt_of_ge ((hshort i hn).trans hside0)) hlong
  exact P.conclusion_of_affinePhysicalTerminal_zeroRestricted_degreeRule Fmark φ hφ W c ν hF
    basis lift Bphase budget pAffine pFull separation history data
    ω hD input.surjective bk v hW hvspan vg hvgspan H l
    (allocatedAffineResetMapBudget s p0 pFull) (allocatedAffineCanonicalNativeBudget s p0 pFull)
    hH hl bounds.map_nonnegative bounds.native_nonnegative hsrc htgt hHmap hlmap
    expBounds.map_absorption (hd.trans bounds.native_input)
    (by simpa only [Fintype.card_fin] using hc.trans bounds.native_input)
    (by simpa only [Fintype.card_fin] using hrp.trans bounds.native_input)
    (hγ.trans bounds.native_input) hχ (hvars.trans bounds.native_input)
    (hHmap.trans (Real.exp_le_exp.mpr bounds.native_map)) hbracketD hbracketF
    hkernel hentries hv hvg expBounds.physical_absorption hside q
    ((Real.exp_le_exp.mpr hq0).trans expBounds.original_absorption)
    ((Real.exp_le_exp.mpr (add_le_add le_rfl hq0)).trans expBounds.mapped_absorption)
    hcutoff initialLong hsub hzero input bounds.reset

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal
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
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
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

include data in
theorem conclusion_of_affinePhysicalTerminal_bounds_degreeRule
    {γ : Type} [Fintype γ]
    (p0 : ℝ) (hp0 : 0 ≤ p0) (hpFull : 0 ≤ pFull)
    (hDgeo : D.GeometryComplexityLE p0) (hFgeo : Fmark.GeometryComplexityLE p0)
    (hcForward : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p0)
    (hMap : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p0)
    (ω : Fin d → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ ω i}))
    (v : γ → D.filtration.AssociatedGraded)
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hD) ω W.toSubmodule)
    (hvspan : span ℚ (Set.range v) = W.toSubmodule)
    (hγ : (Fintype.card γ : ℝ) ≤ p0)
    (hvHeight : ∀ j i, rationalLogHeight
      ((D.filtration.associatedGradedBasis D.basis ω hD).repr (v j) i) ≤ p0)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p0)
    (q : ℝ) (l : ℕ) (hq0 : q ≤ p0) (hl : 0 < l) (hlBound : (l : ℝ) ≤ Real.exp p0)
    (hcost0 : cost ≤ p0)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hshort : ∀ i, ¬initialLong i → (A.sides i : ℝ) ≤ Real.exp p0)
    (hzero : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors D.basis ω hD
        (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
        (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
          (fun _ : {i // initialLong i} => 1) ((P.chart z).axisPolynomial initialLong (fun _ => 0))
          ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
          (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit)))
    (hseparation : separation = Real.exp (candidatePrimitiveFreezingCutoff s 1
      (allocatedAffineCanonicalBudget s p0 pFull)))
    (hσ1 : ∀ j, σ j ≤ 1)
    (Hchart : Fin m → ℝ) (hHchart : ∀ j, 0 ≤ Hchart j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Hchart j * ‖v‖)
    (hsmall : ∀ j, Hchart j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p0)
    (hscore : Real.exp (-p0) ≤ scoreThreshold)
    (hmass : Real.exp (-p0) ≤
      Real.exp (-((2 * certifiedAffineCenterBudget pAffine + 3) ^ 3)) * massThreshold)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1) (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p0)
    (hLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hmark : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p0)
    (htop : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0)
    {e : ℕ}
    (hnet : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((p0 + Real.log (1 / accuracy) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (centers i).val y‖ ≤ accuracy)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      (finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
        (allocatedAffineCanonicalBudget s p0 pFull)) outputCost) :
    Nonempty (P.Conclusion (max outputCost (candidateSideCutoffCost separation))
      (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  have hc := (D.nativeResetBracketGeometry Fmark c hp0 hDgeo hFgeo hcForward).2.1
  let input := data.successorInputsOfBounds p0 hp0 hpFull hseparation hDgeo hFgeo
    hvariables (by simpa only [Fintype.card_fin] using hc) hMap hσ1 Hchart hHchart hchart
    hsmall hpoly hweight hscore hcost0 hmass ω hD hW hsurj hξ1 ℓ hℓ hLip hpositive
    v hvspan hγ hcForward hmark hvHeight htop hnet outputCost lowerIH
  exact P.conclusion_of_normalized_affinePhysicalTerminal_zeroRestricted_degreeRule
    Fmark φ hφ W c ν hF basis lift Bphase budget pAffine pFull separation history data
    p0 hp0 hpFull hDgeo hFgeo hcForward hMap ω hD v hW hvspan hγ hvHeight hvariables
    q l hq0 hl hlBound hcost0 initialLong hshort hzero input

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidatePrimitiveFrontDescentData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.PositiveKernelPreparation

variable {cost massThreshold scoreThreshold p : ℝ} {e : ℕ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    (prep : P.PositiveKernelPreparation p e)

noncomputable abbrev nativeQuotientIdeal : LieIdeal ℚ L :=
  D.filtration.pivotAnnihilatorIdeal φ
    (fun k => prep.early.eta (kernelProjectionSelectedPivot prep.selected.code k))
    (Finset.univ : Finset (KernelProjectionPresentPivot prep.selected.code)).toList

theorem nativeQuotientIdeal_terminal :
    D.filtration.layer (s + 1) ≤ prep.nativeQuotientIdeal.toSubmodule := by
  rw [D.filtration.terminal]
  exact bot_le

set_option maxHeartbeats 950000 in
theorem exists_native_descended_quotient
    {nMarkedBasis : ℕ} (markBasis : Basis (Fin nMarkedBasis) ℚ M)
    (pBudget : ℝ) (hs : 1 ≤ s) (hpBudget : 0 ≤ pBudget)
    (hD : D.GeometryComplexityLE pBudget) (hmarkDim : (nMarkedBasis : ℝ) ≤ pBudget)
    (hmark : ∀ i j, rationalLogHeight (markBasis.repr (φ (D.basis j)) i) ≤ pBudget)
    (hqBudget : positiveKernelPreparationParameter p ≤ pBudget) :
    (∀ x ∈ prep.nativeQuotientIdeal, φ x = 0) ∧
    ∃ dQ : ℕ, dQ ≤ d ∧ ∃ Q : RationalFilteredNilmanifold (L ⧸ prep.nativeQuotientIdeal) s dQ,
      Q.filtration = D.filtration.quotientLie prep.nativeQuotientIdeal prep.nativeQuotientIdeal_terminal ∧
      Q.lattice = D.lattice.map (D.filtration.quotientStepHom prep.nativeQuotientIdeal prep.nativeQuotientIdeal_terminal) ∧
      Q.GeometryComplexityLE
        ((pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s) ∧
      (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap prep.nativeQuotientIdeal (D.basis j)) i) ≤
        (pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s) ∧
      (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ prep.nativeQuotientIdeal))
       letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ prep.nativeQuotientIdeal)) :=
         IsModuleTopology.isTopologicalAddGroup ℝ _
       letI := realification_moduleTopology_t2 Q.basis
       ∃ descended : (X → ℤ) → Q.Niltest (fullTaggedVariableWeight (X := X) J),
         (∀ x, (descended x).UnitIntervalValued) ∧
         (∀ x y, ‖(descended x).observable y‖ ≤ 1) ∧
         (∀ x, (descended x).ComplexityLE
           ((pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s)) ∧
         (∀ x, letI := Q.metricSpace;
           LipschitzWith
             ⟨Real.exp ((pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s),
               Real.exp_nonneg _⟩ (descended x).observable) ∧
         (∀ x (g : D.RealGroup), (descended x).observable (QuotientGroup.mk
           (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
             (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap prep.nativeQuotientIdeal) g)) =
             (prep.selected.tests x).observable (QuotientGroup.mk g)) ∧
         (∀ x y η, (∀ z, ‖observable x z - observable y z‖ ≤ η) →
           ∀ z, ‖(descended x).observable z - (descended y).observable z‖ ≤ η) ∧
         ∀ entropy : ℝ → ℝ,
           (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ, (n : ℝ) ≤ entropy η ∧
             ∃ rep : Fin n → {x : X → ℤ // x ∈ integerBox N},
               ∀ x ∈ integerBox N, ∃ i, ∀ y,
                 ‖observable x y - observable (rep i).val y‖ ≤ η) →
           ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ, (n : ℝ) ≤ entropy η ∧
             ∃ rep : Fin n → {x : X → ℤ // x ∈ integerBox N},
               ∀ x ∈ integerBox N, ∃ i, ∀ y,
                 ‖(descended x).observable y - (descended (rep i).val).observable y‖ ≤ η) := by
  classical
  let ideal := prep.nativeQuotientIdeal
  let hI := prep.nativeQuotientIdeal_terminal
  have hcode : (finrank ℚ ↥(D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap) : ℝ) ≤ pBudget := by
    let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
    have hdim := Submodule.finrank_le (D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap)
    rw [finrank_eq_card_basis D.basis, Fintype.card_fin] at hdim
    exact (Nat.cast_le.mpr hdim).trans hD.1
  have hkernel : ideal.toSubmodule = frequencyCodeKernel
      (D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap) prep.early.eta prep.selected.code :=
    D.filtration.pivotAnnihilatorIdeal_presentPivots_toSubmodule φ prep.early.eta prep.selected.code
  have hker (x : L) (hx : x ∈ ideal) : φ x = 0 := by
    have hx' : x ∈ frequencyCodeKernel
        (D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap) prep.early.eta prep.selected.code := by
      rw [← hkernel]
      exact hx
    exact ((mem_frequencyCodeKernel _ _ _ x).mp hx').1.2
  obtain ⟨dQ, hdQ, Q, hQF, hQL, hQ, hmap⟩ :=
    (Classical.choose_spec
      (RationalFilteredNilmanifold.exists_nativePresentPivotQuotient_budget.{0, 0, 0})).2
      D markBasis φ prep.early.eta prep.selected.code pBudget hs hpBudget hD hmarkDim hcode
      hmark (fun i j => (prep.early.eta_height i j).trans hqBudget)
  let pDesc := pBudget + (pBudget + 2) ^
    RationalFilteredNilmanifold.nativePresentPivotQuotientExponent + 1
  have hb := RationalFilteredNilmanifold.positiveKernelNativeDescentBudget_bounds s hpBudget
  refine ⟨hker, dQ, hdQ, Q, hQF, hQL, hQ.mono Q (hb.2.2.1.trans hb.2.2.2.1),
    fun i j => (hmap i j).trans (hb.2.2.1.trans hb.2.2.2.1), ?_⟩
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ ideal))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ ideal)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (L ⧸ ideal)) := realification_moduleTopology_t2 Q.basis
  obtain ⟨descended, _, hunit, hnorm, hcomplex, hLip, hrec, hcontract, hnets⟩ :=
    prep.selected.exists_native_descent ideal hkernel hI Q hQF hQL pDesc hb.2.1
      (hqBudget.trans hb.1) (hQ.mono Q hb.2.2.1)
      (fun i j => (hmap i j).trans hb.2.2.1)
  refine ⟨descended, hunit, hnorm, fun x => (hcomplex x).mono hb.2.2.2.2,
    ?_, hrec, ?_, ?_⟩
  · intro x
    let := Q.metricSpace
    exact (hLip x).weaken (show
      Real.exp ((pDesc + 2) ^ RationalFilteredNilmanifold.nativeInvariantFamilyDescentExponent s) ≤
        Real.exp ((pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s)
      from Real.exp_le_exp.mpr hb.2.2.2.2)
  · intro x y η hxy
    apply hcontract x y η
    simpa only [prep.tests_observable] using hxy
  · intro entropy hnet
    apply hnets entropy
    simpa only [prep.tests_observable] using hnet

end AllocatedExternalCandidateProblem.PositiveKernelPreparation
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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
    {f : ℕ} (FmarkNative : RationalFilteredNilmanifold M t f) {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.PositiveKernelPreparation

variable {cost massThreshold scoreThreshold p : ℝ} {e : ℕ}
    {P : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked observable weight
      cost massThreshold scoreThreshold}
    (prep : P.PositiveKernelPreparation p e)

theorem exists_native_marked_descended_quotient
    (pBudget : ℝ) (hs : 1 ≤ s) (hpBudget : 0 ≤ pBudget)
    (hD : D.GeometryComplexityLE pBudget) (hFmark : FmarkNative.GeometryComplexityLE pBudget)
    (hmark : ∀ i j, rationalLogHeight (FmarkNative.basis.repr (φ (D.basis j)) i) ≤ pBudget)
    (hqBudget : positiveKernelPreparationParameter p ≤ pBudget) :
    ∃ hker : ∀ x ∈ prep.nativeQuotientIdeal, φ x = 0,
    ∃ dQ : ℕ, dQ ≤ d ∧ ∃ Q : RationalFilteredNilmanifold (L ⧸ prep.nativeQuotientIdeal) s dQ,
      Q.filtration = D.filtration.quotientLie prep.nativeQuotientIdeal prep.nativeQuotientIdeal_terminal ∧
      Q.lattice = D.lattice.map (D.filtration.quotientStepHom prep.nativeQuotientIdeal prep.nativeQuotientIdeal_terminal) ∧
      Q.GeometryComplexityLE
        ((pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s) ∧
      (∀ i j, rationalLogHeight (Q.basis.repr (lieQuotientMap prep.nativeQuotientIdeal (D.basis j)) i) ≤
        (pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s) ∧
      (∀ i j, rationalLogHeight
        (FmarkNative.basis.repr
          (quotientInducedMark prep.nativeQuotientIdeal φ hker (Q.basis j)) i) ≤
        quotientInducedMarkHeightBudget
          ((pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s)) ∧
      (letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ prep.nativeQuotientIdeal))
       letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ prep.nativeQuotientIdeal)) :=
         IsModuleTopology.isTopologicalAddGroup ℝ _
       letI := realification_moduleTopology_t2 Q.basis
       ∃ descended : (X → ℤ) → Q.Niltest (fullTaggedVariableWeight (X := X) J),
         (∀ x, (descended x).UnitIntervalValued) ∧
         (∀ x y, ‖(descended x).observable y‖ ≤ 1) ∧
         (∀ x, (descended x).ComplexityLE
           ((pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s)) ∧
         (∀ x, letI := Q.metricSpace;
           LipschitzWith
             ⟨Real.exp ((pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s),
               Real.exp_nonneg _⟩ (descended x).observable) ∧
         (∀ x (g : D.RealGroup), (descended x).observable (QuotientGroup.mk
           (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
             (hM := Q.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap prep.nativeQuotientIdeal) g)) =
             (prep.selected.tests x).observable (QuotientGroup.mk g)) ∧
         (∀ x y η, (∀ z, ‖observable x z - observable y z‖ ≤ η) →
           ∀ z, ‖(descended x).observable z - (descended y).observable z‖ ≤ η) ∧
         ∀ entropy : ℝ → ℝ,
           (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ, (n : ℝ) ≤ entropy η ∧
             ∃ rep : Fin n → {x : X → ℤ // x ∈ integerBox N},
               ∀ x ∈ integerBox N, ∃ i, ∀ y,
                 ‖observable x y - observable (rep i).val y‖ ≤ η) →
           ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ, (n : ℝ) ≤ entropy η ∧
             ∃ rep : Fin n → {x : X → ℤ // x ∈ integerBox N},
               ∀ x ∈ integerBox N, ∃ i, ∀ y,
                 ‖(descended x).observable y - (descended (rep i).val).observable y‖ ≤ η) := by
  classical
  obtain ⟨hker, dQ, hdQ, Q, hQF, hQL, hQ, hprojection, hdescended⟩ :=
    prep.exists_native_descended_quotient FmarkNative.basis pBudget hs hpBudget hD
      hFmark.1 hmark hqBudget
  have hdegree : 1 ≤ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s :=
    (by omega : 1 ≤ 2).trans
      (RationalFilteredNilmanifold.positiveKernelNativeDescentExponent_ge_two s)
  have hinflate : pBudget ≤
      (pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s :=
    le_power_budget hpBudget hdegree
  have hnonneg : 0 ≤
      (pBudget + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s :=
    hpBudget.trans hinflate
  have hinduced := D.quotientInducedMark_native_logHeight FmarkNative
    prep.nativeQuotientIdeal Q φ hker hnonneg (hD.mono D hinflate) hQ hprojection
    (fun i j => (hmark i j).trans hinflate)
  exact ⟨hker, dQ, hdQ, Q, hQF, hQL, hQ, hprojection, hinduced, hdescended⟩

end AllocatedExternalCandidateProblem.PositiveKernelPreparation
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace CommonKeepPositiveKernelPreparation
variable {P} {p : ℝ} {e : ℕ} (front : P.CommonKeepPositiveKernelPreparation p e)

theorem exists_sourceProfile_spatialNativeFamily
    (source : A.DegreeSourceProfile s p e)
    (hp : 0 ≤ p) (hcost0 : 0 ≤ cost) (hcost : cost ≤ p)
    (hD : D.GeometryComplexityLE p)
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hmass : Real.exp (-p) ≤ massThreshold) :
    let q := positiveKernelPreparationParameter (2 * p)
    let binLog := positiveKernelPreparationBinLog (2 * p) e
    let commonBudget := max source.front.nativeBudget 3
    let Qmodel := max commonBudget (2 * source.front.u + 4 * source.front.pModel + 20)
    let coefficientLog := Qmodel + 2
    let termLog := 2 * Qmodel + 2 * source.front.u + 4 * source.front.pModel + 34
    ∃ (retained : Finset A.Path), retained ⊆ front.prep.selected.retained ∧
      0 < A.law.mass retained ∧
      Real.exp (-(p * (binLog + termLog))) * (A.law.mass front.prep.selected.retained / 2) ≤
        A.law.mass retained ∧
      Real.exp (-(2 * p + q + p * (binLog + termLog) + 2)) ≤ A.law.mass retained ∧
      ∃ F : AllocatedExternalCandidateSpatialNativeFamily A E A.Path
          (KernelProjectionPresentPivot front.prep.selected.code) D Fmark φ marked front.keep cost
          source.front.familyParameter q commonBudget (q + binLog + coefficientLog + 4)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩,
        F.sourceChart = front.problem.precenterChart front.prep.positive_mass ∧
        (∀ a, HEq (F.sourceCandidate a) (front.problem.precenterCandidate front.prep.positive_mass a)) ∧
        F.η = (fun k => front.prep.early.eta
          (kernelProjectionSelectedPivot front.prep.selected.code k)) ∧
        (∀ a ∈ retained, ∀ k,
          Real.exp (-(q + binLog + coefficientLog + 4)) ≤ ‖F.correlation a k‖) ∧
        (∀ a ∈ retained, (F.sourceChart a).path = a) ∧
        (∀ a, (F.sourceChart a).centerLift = P.centerLift) ∧
        (∀ a ∈ retained, Real.exp (-q) ≤ (F.sourceCandidate a).score
          (fun x => (front.prep.selected.tests x).observable) weight) := by
  intro q binLog commonBudget Qmodel coefficientLog termLog
  let : Nonempty (Fin front.prep.binCount) := Fin.pos_iff_nonempty.mp front.prep.binCount_pos
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have hp2 : 0 ≤ 2 * p := by positivity
  have hq : 0 ≤ q := positiveKernelPreparationParameter_nonneg hp2
  have hbin : 0 ≤ binLog := positiveKernelPreparationBinLog_nonneg hp2 e
  have hcard : (Fintype.card (Fin front.prep.binCount) : ℝ) ≤ Real.exp binLog := by
    simpa only [Fintype.card_fin] using front.prep.binCard
  have hdim : (finrank ℚ ↥(D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap) : ℝ) ≤ p := by
    have h := Submodule.finrank_le (D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap)
    rw [finrank_eq_card_basis D.basis, Fintype.card_fin] at h
    exact (Nat.cast_le.mpr h).trans hD.1
  have hweight' : ∀ x ∈ integerBox N, ‖weight x‖ ≤ Real.exp (2 * p + 3) := by
    intro x _
    exact (hweight x).trans (Real.exp_le_exp.mpr (by linarith only [hp]))
  have hmassSource : Real.exp (-(2 * p)) ≤ A.law.mass front.problem.productive := by
    calc
      _ = Real.exp (-p) * Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ massThreshold * Real.exp (-p) := mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)
      _ ≤ _ := front.problem.mass
  have hmarkov : (q + binLog) + (q + q + binLog + 4) + (2 * p + q) + 2 ≤ source.front.u := by
    convert source.front.markov_precision using 1
    dsimp only [q, binLog, positiveKernelMarkovPrecisionParameter]
    ring
  have budget := source.front.familyBudget hp
  obtain ⟨retained, hsub, hpos', hmass', hmassAll, F, hFC, hFcandidate, hFeta, hcorr,
      hpath, hcenter, hscore⟩ :=
    front.prep.selected.exists_localFixedCenter_spatialNativeFamily
      front.prep.representative front.prep.net source.front.narrow source.front.u_nonneg
      source.front.model_nonneg source.front.input_model source.front.native_nonneg
      source.front.slice_nonneg source.front.test_nontrivial source.front.slice_log
      source.front.marginal_one source.front.marginal_bound source.front.projection_precision
      source.front.detection source.front.physical_excess hq hbin hcard hdim hweight'
      hcost0 (hcost.trans source.front.input_slice) source.front.projection_test hmassSource
      hmarkov le_rfl front.keep front.problem_keep source.polynomial_degree
      source.trim_le_one source.width_le_one source.chartConstant source.chartConstant_nonneg
      source.chart_bound source.chart_small budget.hpFamily (hcost.trans budget.cost)
      budget.projection budget.period budget.variation (budget.keepCard front.keep)
  refine ⟨retained, hsub, hpos', hmass', ?_, F, hFC, hFcandidate, hFeta, hcorr, hpath, hcenter, hscore⟩
  calc
    _ = Real.exp (-(q + p * (binLog + termLog) + 2)) * Real.exp (-(2 * p)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(q + p * (binLog + termLog) + 2)) * A.law.mass front.problem.productive :=
      mul_le_mul_of_nonneg_left hmassSource (Real.exp_nonneg _)
    _ ≤ _ := hmassAll

end CommonKeepPositiveKernelPreparation
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

theorem exists_primitive_sourceProfile_front
    {p : ℝ} {e : ℕ} (source : A.DegreeSourceProfile s p e)
    (hp : 0 ≤ p) (hcost0 : 0 ≤ cost) (hcost : cost ≤ p)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hD : D.GeometryComplexityLE p)
    (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hmass : Real.exp (-p) ≤ massThreshold)
    (hscore : Real.exp (-p) ≤ scoreThreshold)
    (hnet : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((p + Real.log (1 / accuracy) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (centers i).val y‖ ≤ accuracy) :
    ∃ front : P.CommonKeepPositiveKernelPreparation p e,
    let q := positiveKernelPreparationParameter (2 * p)
    let binLog := positiveKernelPreparationBinLog (2 * p) e
    let commonBudget := max source.front.nativeBudget 3
    let Qmodel := max commonBudget (2 * source.front.u + 4 * source.front.pModel + 20)
    let coefficientLog := Qmodel + 2
    let termLog := 2 * Qmodel + 2 * source.front.u + 4 * source.front.pModel + 34
    ∃ (retained : Finset A.Path), retained ⊆ front.prep.selected.retained ∧
      0 < A.law.mass retained ∧
      Real.exp (-(p * (binLog + termLog))) * (A.law.mass front.prep.selected.retained / 2) ≤
        A.law.mass retained ∧
      Real.exp (-(2 * p + q + p * (binLog + termLog) + 2)) ≤ A.law.mass retained ∧
      ∃ F : AllocatedExternalCandidateSpatialNativeFamily A E A.Path
          (KernelProjectionPresentPivot front.prep.selected.code) D Fmark φ marked front.keep cost
          source.front.familyParameter q commonBudget (q + binLog + coefficientLog + 4)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩,
        F.sourceChart = front.problem.precenterChart front.prep.positive_mass ∧
        (∀ a, HEq (F.sourceCandidate a) (front.problem.precenterCandidate front.prep.positive_mass a)) ∧
        F.η = (fun k => front.prep.early.eta
          (kernelProjectionSelectedPivot front.prep.selected.code k)) ∧
        (∀ a ∈ retained, ∀ k,
          Real.exp (-(q + binLog + coefficientLog + 4)) ≤ ‖F.correlation a k‖) ∧
        (∀ a ∈ retained, (F.sourceChart a).path = a) ∧
        (∀ a, (F.sourceChart a).centerLift = P.centerLift) ∧
        (∀ a ∈ retained, Real.exp (-q) ≤ (F.sourceCandidate a).score
          (fun x => (front.prep.selected.tests x).observable) weight) := by
  obtain ⟨front⟩ := P.exists_commonKeepPositiveKernelPreparation p e hp hvariables hD
    ℓ hℓ hLip hpositive hweight hmass hscore source.front.narrow hnet
  exact ⟨front, front.exists_sourceProfile_spatialNativeFamily source hp hcost0 hcost
    hD hweight hmass⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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
    {f : ℕ} (FmarkNative : RationalFilteredNilmanifold M t f) {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked observable weight
      cost massThreshold scoreThreshold)

structure PrimitiveFrontQuotientData {p : ℝ} {e : ℕ}
    (source : A.DegreeSourceProfile s p e) where
  front : P.CommonKeepPositiveKernelPreparation p e
  retained : Finset A.Path
  retained_subset : retained ⊆ front.prep.selected.retained
  mass_pos : 0 < A.law.mass retained
  mass : Real.exp (-source.front.familyParameter) ≤ A.law.mass retained
  family_nonneg : 0 ≤ source.front.familyParameter
  source_geometry : D.GeometryComplexityLE source.front.familyParameter
  mark_geometry : FmarkNative.GeometryComplexityLE source.front.familyParameter
  mark_height : ∀ i j, rationalLogHeight
    (FmarkNative.basis.repr (φ (D.basis j)) i) ≤ source.front.familyParameter
  pivot_card : (Fintype.card (KernelProjectionPresentPivot front.prep.selected.code) : ℝ) ≤
    source.front.familyParameter
  rawFamily : AllocatedExternalCandidateSpatialNativeFamily A E A.Path
    (KernelProjectionPresentPivot front.prep.selected.code) D FmarkNative.filtration φ marked
    front.keep cost source.front.familyParameter (positiveKernelPreparationParameter (2 * p))
    (max source.front.nativeBudget 3) source.front.frontCorrelationLoss
    (Real.exp (max source.front.nativeBudget 3)) (Real.exp (max source.front.nativeBudget 3))
    ⟨Real.exp (max source.front.nativeBudget 3), Real.exp_nonneg _⟩
  sourceChart_eq : rawFamily.sourceChart = front.problem.precenterChart front.prep.positive_mass
  sourceCandidate_heq : ∀ a, HEq (rawFamily.sourceCandidate a)
    (front.problem.precenterCandidate front.prep.positive_mass a)
  frequencies_eq : rawFamily.η = (fun k => front.prep.early.eta
    (kernelProjectionSelectedPivot front.prep.selected.code k))
  correlation : ∀ a ∈ retained, ∀ k,
    Real.exp (-source.front.frontCorrelationLoss) ≤ ‖rawFamily.correlation a k‖
  path_eq : ∀ a ∈ retained, (rawFamily.sourceChart a).path = a
  center_eq : ∀ a, (rawFamily.sourceChart a).centerLift = P.centerLift
  score : ∀ a ∈ retained, Real.exp (-positiveKernelPreparationParameter (2 * p)) ≤
    (rawFamily.sourceCandidate a).score (fun x => (front.prep.selected.tests x).observable) weight
  ideal_killed : ∀ x ∈ front.prep.nativeQuotientIdeal, φ x = 0
  quotientDimension : ℕ
  quotientDimension_le : quotientDimension ≤ d
  quotient : RationalFilteredNilmanifold (L ⧸ front.prep.nativeQuotientIdeal) s quotientDimension
  quotient_filtration : quotient.filtration = D.filtration.quotientLie
    front.prep.nativeQuotientIdeal front.prep.nativeQuotientIdeal_terminal
  quotient_lattice : quotient.lattice = D.lattice.map (D.filtration.quotientStepHom
    front.prep.nativeQuotientIdeal front.prep.nativeQuotientIdeal_terminal)
  quotient_geometry : quotient.GeometryComplexityLE
    ((source.front.familyParameter + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s)
  quotient_projection : ∀ i j, rationalLogHeight (quotient.basis.repr
    (lieQuotientMap front.prep.nativeQuotientIdeal (D.basis j)) i) ≤
      (source.front.familyParameter + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s
  quotient_mark : ∀ i j, rationalLogHeight (FmarkNative.basis.repr
    (quotientInducedMark front.prep.nativeQuotientIdeal φ ideal_killed (quotient.basis j)) i) ≤
      quotientInducedMarkHeightBudget ((source.front.familyParameter + 2) ^
        RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s)
  descent :
    letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ front.prep.nativeQuotientIdeal))
    letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ front.prep.nativeQuotientIdeal)) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    letI := realification_moduleTopology_t2 quotient.basis
    ∃ descended : (X → ℤ) → quotient.Niltest (fullTaggedVariableWeight (X := X) J),
      (∀ x, (descended x).UnitIntervalValued) ∧
      (∀ x y, ‖(descended x).observable y‖ ≤ 1) ∧
      (∀ x, (descended x).ComplexityLE
        ((source.front.familyParameter + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s)) ∧
      (∀ x, letI := quotient.metricSpace;
        LipschitzWith
          ⟨Real.exp ((source.front.familyParameter + 2) ^ RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s),
            Real.exp_nonneg _⟩ (descended x).observable) ∧
      (∀ x (g : D.RealGroup), (descended x).observable (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := quotient.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap front.prep.nativeQuotientIdeal) g)) =
          (front.prep.selected.tests x).observable (QuotientGroup.mk g)) ∧
      (∀ x y η, (∀ z, ‖observable x z - observable y z‖ ≤ η) →
        ∀ z, ‖(descended x).observable z - (descended y).observable z‖ ≤ η) ∧
      ∀ entropy : ℝ → ℝ,
        (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ count : ℕ, (count : ℝ) ≤ entropy η ∧
          ∃ rep : Fin count → integerBox N,
            ∀ x ∈ integerBox N, ∃ i, ∀ y,
              ‖observable x y - observable (rep i).val y‖ ≤ η) →
        ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ count : ℕ, (count : ℝ) ≤ entropy η ∧
          ∃ rep : Fin count → integerBox N,
            ∀ x ∈ integerBox N, ∃ i, ∀ y,
              ‖(descended x).observable y - (descended (rep i).val).observable y‖ ≤ η

namespace PrimitiveFrontQuotientData

variable {FmarkNative P} {p : ℝ} {e : ℕ} {source : A.DegreeSourceProfile s p e}
    (data : P.PrimitiveFrontQuotientData FmarkNative source)

noncomputable def family := data.rawFamily.withFrequencies
  (fun k => data.front.prep.early.eta
    (kernelProjectionSelectedPivot data.front.prep.selected.code k)) data.frequencies_eq

@[simp] theorem family_eta : data.family.η =
    (fun k => data.front.prep.early.eta
      (kernelProjectionSelectedPivot data.front.prep.selected.code k)) := rfl

@[simp] theorem family_sourceChart : data.family.sourceChart = data.rawFamily.sourceChart := rfl

@[simp] theorem family_sourceCandidate : data.family.sourceCandidate = data.rawFamily.sourceCandidate := rfl

@[simp] theorem family_correlation (a : A.Path)
    (k : KernelProjectionPresentPivot data.front.prep.selected.code) :
    data.family.correlation a k = data.rawFamily.correlation a k := rfl

theorem family_ideal :
    D.filtration.pivotAnnihilatorIdeal φ data.family.η
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList =
        data.front.prep.nativeQuotientIdeal := rfl

end PrimitiveFrontQuotientData

theorem exists_primitiveFrontQuotientData
    {p : ℝ} {e : ℕ} (source : A.DegreeSourceProfile s p e)
    (hs : 1 ≤ s) (hp : 0 ≤ p) (hcost0 : 0 ≤ cost) (hcost : cost ≤ p)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hD : D.GeometryComplexityLE p) (hFmark : FmarkNative.GeometryComplexityLE p)
    (hmark : ∀ i j, rationalLogHeight (FmarkNative.basis.repr (φ (D.basis j)) i) ≤ p)
    (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p)
    (hLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p)
    (hmass : Real.exp (-p) ≤ massThreshold)
    (hscore : Real.exp (-p) ≤ scoreThreshold)
    (hnet : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((p + Real.log (1 / accuracy) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (centers i).val y‖ ≤ accuracy) :
    Nonempty (P.PrimitiveFrontQuotientData FmarkNative source) := by
  classical
  obtain ⟨front, retained, hretained, hpos, _, hmassRaw, F,
    hchart, hcand, heta, hcorr, hpath, hcenter, hscore⟩ :=
    P.exists_primitive_sourceProfile_front source hp hcost0 hcost hvariables hD
      ℓ hℓ hLip hpositive hweight hmass hscore hnet
  have budget := source.front.familyBudget hp
  have hD' := hD.mono D budget.cost
  have hFmark' := hFmark.mono FmarkNative budget.cost
  have hmark' := fun i j => (hmark i j).trans budget.cost
  obtain ⟨hker, dQ, hdQ, Q, hQF, hQL, hQ, hprojection, hinduced, hdescended⟩ :=
    front.prep.exists_native_marked_descended_quotient FmarkNative source.front.familyParameter
      hs budget.hpFamily hD' hFmark' hmark' budget.projection
  have hpivot : (Fintype.card (KernelProjectionPresentPivot front.prep.selected.code) : ℝ) ≤
      source.front.familyParameter := by
    let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
    have hdim := Submodule.finrank_le (D.filtration.layer s ⊓ LinearMap.ker φ.toLinearMap)
    rw [finrank_eq_card_basis D.basis, Fintype.card_fin] at hdim
    exact (Nat.cast_le.mpr ((kernelProjectionPresentPivot_card_le front.prep.selected.code).trans hdim)).trans hD'.1
  exact ⟨{
    front := front
    retained := retained
    retained_subset := hretained
    mass_pos := hpos
    mass := (source.front.exp_neg_familyParameter_le_rawMassLoss hp).trans hmassRaw
    family_nonneg := budget.hpFamily
    source_geometry := hD'
    mark_geometry := hFmark'
    mark_height := hmark'
    pivot_card := hpivot
    rawFamily := F
    sourceChart_eq := hchart
    sourceCandidate_heq := hcand
    frequencies_eq := heta
    correlation := hcorr
    path_eq := hpath
    center_eq := hcenter
    score := hscore
    ideal_killed := hker
    quotientDimension := dQ
    quotientDimension_le := hdQ
    quotient := Q
    quotient_filtration := hQF
    quotient_lattice := hQL
    quotient_geometry := hQ
    quotient_projection := hprojection
    quotient_mark := hinduced
    descent := hdescended }⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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
    {f : ℕ} (FmarkNative : RationalFilteredNilmanifold M t f) {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked observable weight
      cost massThreshold scoreThreshold)

namespace PrimitiveFrontQuotientData

variable {FmarkNative P} {p : ℝ} {e : ℕ} {source : A.DegreeSourceProfile s p e}
    (data : P.PrimitiveFrontQuotientData FmarkNative source)

noncomputable def factorFamily (hp : 0 ≤ p) :=
  data.family.withBudget source.front.factorBudget
    (source.front.factorGeometryBudget hp).factor_input

@[simp] theorem factorFamily_eta (hp : 0 ≤ p) : (data.factorFamily hp).η =
    (fun k => data.front.prep.early.eta
      (kernelProjectionSelectedPivot data.front.prep.selected.code k)) := rfl

@[simp] theorem factorFamily_sourceChart (hp : 0 ≤ p) :
    (data.factorFamily hp).sourceChart = data.rawFamily.sourceChart := rfl

@[simp] theorem factorFamily_sourceCandidate (hp : 0 ≤ p) :
    (data.factorFamily hp).sourceCandidate = data.rawFamily.sourceCandidate := rfl

@[simp] theorem factorFamily_native (hp : 0 ≤ p) :
    (data.factorFamily hp).native = data.rawFamily.native := rfl

@[simp] theorem factorFamily_correlation (hp : 0 ≤ p) (a : A.Path)
    (k : KernelProjectionPresentPivot data.front.prep.selected.code) :
    (data.factorFamily hp).correlation a k = data.rawFamily.correlation a k := rfl

theorem factorFamily_sourceChart_eq (hp : 0 ≤ p) :
    (data.factorFamily hp).sourceChart = data.front.problem.precenterChart data.front.prep.positive_mass :=
  data.sourceChart_eq

theorem factorFamily_sourceCandidate_heq (hp : 0 ≤ p) (a : A.Path) :
    HEq ((data.factorFamily hp).sourceCandidate a)
      (data.front.problem.precenterCandidate data.front.prep.positive_mass a) :=
  data.sourceCandidate_heq a

theorem factorFamily_correlation_bound (hp : 0 ≤ p) :
    ∀ a ∈ data.retained, ∀ k, Real.exp (-source.front.frontCorrelationLoss) ≤
      ‖(data.factorFamily hp).correlation a k‖ := data.correlation

theorem factorFamily_path_eq (hp : 0 ≤ p) :
    ∀ a ∈ data.retained, ((data.factorFamily hp).sourceChart a).path = a := data.path_eq

theorem factorFamily_center_eq (hp : 0 ≤ p) :
    ∀ a, ((data.factorFamily hp).sourceChart a).centerLift = P.centerLift := data.center_eq

theorem factorFamily_score (hp : 0 ≤ p) :
    ∀ a ∈ data.retained, Real.exp (-positiveKernelPreparationParameter (2 * p)) ≤
      ((data.factorFamily hp).sourceCandidate a).score
        (fun x => (data.front.prep.selected.tests x).observable) weight := data.score

theorem frozen_side (a : A.Path) (i : {i // ¬data.front.keep i}) :
    (A.sides i.val : ℝ) ≤ Real.exp cost := by
  have hkeep : (data.front.problem.precenterChart data.front.prep.positive_mass a).keep =
      data.front.keep := data.front.problem.precenterChart_keep
        data.front.prep.positive_mass data.front.keep data.front.problem_keep a
  exact data.front.problem.precenterChart_frozen data.front.prep.positive_mass a
    ⟨i.val, by rw [hkeep]; exact i.property⟩

include data in

theorem source_geometry_bound (hp : 0 ≤ p) : D.GeometryComplexityLE source.front.geometryBudget :=
  data.source_geometry.mono D (source.front.factorGeometryBudget hp).geometry_input

include data in
theorem mark_geometry_bound (hp : 0 ≤ p) :
    FmarkNative.GeometryComplexityLE source.front.geometryBudget :=
  data.mark_geometry.mono FmarkNative (source.front.factorGeometryBudget hp).geometry_input

include data in
theorem mark_height_bound (hp : 0 ≤ p) (i j) : rationalLogHeight
    (FmarkNative.basis.repr (φ (D.basis j)) i) ≤ source.front.geometryBudget :=
  (data.mark_height i j).trans (source.front.factorGeometryBudget hp).geometry_input

include data in
theorem native_geometry_bound (hp : 0 ≤ p) :
    max source.front.nativeBudget 3 ≤ source.front.geometryBudget :=
  data.rawFamily.hnative.trans (source.front.factorGeometryBudget hp).geometry_input

theorem pivot_card_bound (hp : 0 ≤ p) :
    (Fintype.card (KernelProjectionPresentPivot data.front.prep.selected.code) : ℝ) ≤
      source.front.geometryBudget :=
  data.pivot_card.trans (source.front.factorGeometryBudget hp).geometry_input

theorem quotient_geometry_bound (hp : 0 ≤ p) :
    data.quotient.GeometryComplexityLE source.front.geometryBudget :=
  data.quotient_geometry.mono data.quotient (source.front.factorGeometryBudget hp).geometry_descent

theorem quotient_projection_bound (hp : 0 ≤ p) (i j) :
    rationalLogHeight (data.quotient.basis.repr
      (lieQuotientMap data.front.prep.nativeQuotientIdeal (D.basis j)) i) ≤ source.front.geometryBudget :=
  (data.quotient_projection i j).trans (source.front.factorGeometryBudget hp).geometry_descent

theorem factorFamily_quotient_filtration (hp : 0 ≤ p) :
    data.quotient.filtration = D.filtration.pivotQuotientFiltration φ (data.factorFamily hp).η
      (Finset.univ : Finset (KernelProjectionPresentPivot data.front.prep.selected.code)).toList :=
  data.quotient_filtration

end PrimitiveFrontQuotientData
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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
    {f : ℕ} {FmarkNative : RationalFilteredNilmanifold M t f} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem.PrimitiveFrontQuotientData

variable {cost massThreshold scoreThreshold p : ℝ} {e : ℕ}
    {P : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked
      observable weight cost massThreshold scoreThreshold}
    {source : A.DegreeSourceProfile s p e}
    (data : P.PrimitiveFrontQuotientData FmarkNative source)

section QuotientTopology

variable [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))]
    [T2Space (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))]

structure DescendedFamily where
  tests : (X → ℤ) → data.quotient.Niltest (fullTaggedVariableWeight (X := X) J)
  unit : ∀ x, (tests x).UnitIntervalValued
  norm1 : ∀ x y, ‖(tests x).observable y‖ ≤ 1
  complexity : ∀ x, (tests x).ComplexityLE
    ((source.front.familyParameter + 2) ^
      RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s)
  lipschitz : ∀ x, letI := data.quotient.metricSpace
    LipschitzWith
      ⟨Real.exp ((source.front.familyParameter + 2) ^
        RationalFilteredNilmanifold.positiveKernelNativeDescentExponent s), Real.exp_nonneg _⟩
      (tests x).observable
  recovery : ∀ x (g : D.RealGroup), (tests x).observable (QuotientGroup.mk
    (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := data.quotient.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap data.front.prep.nativeQuotientIdeal) g)) =
      (data.front.prep.selected.tests x).observable (QuotientGroup.mk g)
  contract_original : ∀ x y η, (∀ z, ‖observable x z - observable y z‖ ≤ η) →
    ∀ z, ‖(tests x).observable z - (tests y).observable z‖ ≤ η
  member_nets : ∀ entropy : ℝ → ℝ,
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ count : ℕ, (count : ℝ) ≤ entropy η ∧
      ∃ rep : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (rep i).val y‖ ≤ η) →
    ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ count : ℕ, (count : ℝ) ≤ entropy η ∧
      ∃ rep : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖(tests x).observable y - (tests (rep i).val).observable y‖ ≤ η

end QuotientTopology

theorem exists_descendedFamily :
    letI := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))
    letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal)) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    letI := realification_moduleTopology_t2 data.quotient.basis
    Nonempty data.DescendedFamily := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (L ⧸ data.front.prep.nativeQuotientIdeal)) :=
    realification_moduleTopology_t2 data.quotient.basis
  obtain ⟨tests, hunit, hnorm, hcomplexity, hLip, hrecovery, hcontract, hnets⟩ := data.descent
  exact ⟨{
    tests := tests
    unit := hunit
    norm1 := hnorm
    complexity := hcomplexity
    lipschitz := hLip
    recovery := hrecovery
    contract_original := hcontract
    member_nets := hnets }⟩

end AllocatedExternalCandidateProblem.PrimitiveFrontQuotientData
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PreparedFiniteNestedSourceProjectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def preparedFiniteForwardFrontProjectionPrecision (u p native : ℝ) : ℝ :=
  u + 2 * p + max (max native 3) (2 * u + 4 * p + 20) + 32

theorem preparedFiniteForwardFrontProjectionPrecision_nonneg
    {u p native : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) :
    0 ≤ preparedFiniteForwardFrontProjectionPrecision u p native := by
  have hmax : 2 * u + 4 * p + 20 ≤ max (max native 3) (2 * u + 4 * p + 20) :=
    le_max_right _ _
  unfold preparedFiniteForwardFrontProjectionPrecision
  linarith only [hu, hp, hmax]

theorem exists_preparedFiniteForwardFrontProjectionPrecision_budget (Cnative : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {t u p native : ℝ}, 0 ≤ t →
      u ∈ Set.Icc 0 t → p ∈ Set.Icc 0 t →
      native ∈ Set.Icc 0 ((t + Cnative) ^ Cnative) →
      preparedFiniteForwardFrontProjectionPrecision u p native ∈ Set.Icc 0 ((t + C) ^ C) := by
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C Cnative) ^ Cnative +
    9 * Polynomial.X + 55
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro t u p native ht hu hp hn
  let v : ℝ := (t + Cnative) ^ Cnative
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hcommon : max native 3 ≤ v + 3 :=
    max_le (by linarith only [hn.2]) (by linarith only [hv])
  have hmax : max (max native 3) (2 * u + 4 * p + 20) ≤ v + 6 * t + 23 :=
    max_le (by linarith only [hcommon, ht]) (by linarith only [hu.2, hp.2, hv])
  have hbudget : v + 9 * t + 55 ≤ (t + C) ^ C := by
    simpa [Q, v, Polynomial.eval₂_pow] using hpoly t ht
  refine ⟨preparedFiniteForwardFrontProjectionPrecision_nonneg hu.1 hp.1, ?_⟩
  unfold preparedFiniteForwardFrontProjectionPrecision
  linarith only [hmax, hu.2, hp.2, hbudget]

theorem exists_preparedFiniteForwardFrontProjection_budget (Cnative : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
      {x gainLog stageLog native : ℝ}, 0 ≤ x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      let u := preparedFiniteForwardModelPrecision A stageCountConstant n x gainLog stageLog
      let p := preparedFiniteForwardWork A stageCountConstant n x
      let t := preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant n false
        x gainLog stageLog + p
      native ∈ Set.Icc 0 ((t + Cnative) ^ Cnative) →
      preparedFiniteForwardFrontProjectionPrecision u p native ∈ Set.Icc 0 ((t + C) ^ C) := by
  obtain ⟨C, hC, hbound⟩ := exists_preparedFiniteForwardFrontProjectionPrecision_budget Cnative
  refine ⟨C, hC, ?_⟩
  intro A Cdirect stageCountConstant n x gainLog stageLog native hx hg hs u p t hn
  have hprecision := preparedFiniteForward_model_precision_bounds A stageCountConstant n hx hg hs
  have hu : 0 ≤ u := hprecision.1
  have hp : 0 ≤ p := preparedFiniteForwardWork_nonneg A stageCountConstant n hx
  have htEq : t = u + 3 * p + 1 := by
    dsimp only [t]
    rw [preparedFiniteForwardPairedSourcePrecision_model]
    have heq : preparedFiniteForwardSourcePrecision A stageCountConstant n x gainLog stageLog =
        u + 2 * p + 1 := hprecision.2.2.1
    rw [heq]
    ring
  have ht : 0 ≤ t := by linarith only [htEq, hu, hp]
  exact hbound ht ⟨hu, by linarith only [htEq, hp]⟩
    ⟨hp, by linarith only [htEq, hu, hp]⟩ hn

noncomputable def preparedFiniteForwardFrontProjectionExponent (Cnative : ℕ) : ℕ :=
  Classical.choose (exists_preparedFiniteForwardFrontProjection_budget Cnative)

theorem preparedFiniteForwardFrontProjectionExponent_two_le (Cnative : ℕ) :
    2 ≤ preparedFiniteForwardFrontProjectionExponent Cnative :=
  (Classical.choose_spec (exists_preparedFiniteForwardFrontProjection_budget Cnative)).1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def preparedFiniteScheduleLocalDegreeRequired
    {Stage : Type*} [Fintype Stage] (m : ℕ) (degree : Stage → ℕ)
    (Pmaster : Stage → ℝ) (Plate E extraRequired : ℝ) : ℝ :=
  let r := fun k => preparedModularGeneralDetectorResources
    (preparedModularGeneralDetectorConstants m (degree k)) (degree k + 1) (Pmaster k) Plate
  let modelRequired := fun k => max (r k).required
    ((max (r k).Pproj E + preparedCenteredMarginalExponent m) ^
      preparedCenteredMarginalExponent m)
  max (∑ k, max 0 (modelRequired k)) extraRequired

theorem exists_preparedFiniteScheduleRequiredRank_power_budget
    (m cutoff stageCount inputPower : ℕ) :
    ∃ requiredPower : ℕ, 2 ≤ requiredPower ∧
      ∀ {Stage : Type*} [Fintype Stage] (degree : Stage → ℕ),
      (∀ k, degree k ≤ cutoff) → Fintype.card Stage ≤ stageCount →
      ∀ {p : ℝ}, 2 ≤ p → ∀ (Pmaster : Stage → ℝ) (Plate E extraRequired : ℝ),
      (∀ k, 0 ≤ Pmaster k) → (∀ k, Pmaster k ≤ Plate) →
      Plate ≤ (p + 2) ^ inputPower → E ≤ (p + 2) ^ inputPower →
      extraRequired ≤ (p + 2) ^ inputPower →
      preparedFiniteScheduleLocalDegreeRequired m degree Pmaster Plate E extraRequired ≤
        (p + 2) ^ requiredPower ∧
      1 ≤ preparedRoundedRank p requiredPower ∧
      Real.exp (preparedFiniteScheduleLocalDegreeRequired m degree Pmaster Plate E extraRequired) ≤
        (preparedRoundedRank p requiredPower : ℝ) ∧
      (preparedRoundedRank p requiredPower : ℝ) ≤
        Real.exp ((p + 2) ^ (requiredPower + 1)) := by
  obtain ⟨C, _, hresources⟩ := exists_preparedModularGeneral_cutoff_resource_budget m cutoff
  let A := preparedCenteredMarginalExponent m
  let U : Polynomial ℕ := (Polynomial.X + 2) ^ inputPower
  let B : Polynomial ℕ := (2 * U + Polynomial.C C) ^ C
  let V : Polynomial ℕ := B + (B + U + Polynomial.C A) ^ A
  let envelope : Polynomial ℕ := Polynomial.C stageCount * V + U
  obtain ⟨requiredPower, hpower, henvelope⟩ := exists_natPolynomial_fixed_power_budget envelope
  refine ⟨requiredPower, hpower, ?_⟩
  intro Stage _ degree hdegree hcard p hp Pmaster Plate E extraRequired
    hMaster hMasterLate hPlate hE hextra
  let u := (p + 2) ^ inputPower
  let b := (2 * u + C) ^ C
  let v := b + (b + u + A) ^ A
  let r := fun k => preparedModularGeneralDetectorResources
    (preparedModularGeneralDetectorConstants m (degree k)) (degree k + 1) (Pmaster k) Plate
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hmarg0 : 0 ≤ (b + u + A) ^ A := by positivity
  have hv : 0 ≤ v := add_nonneg hb hmarg0
  have hmodel (k : Stage) : max 0
      (max (r k).required ((max (r k).Pproj E + A) ^ A)) ≤ v := by
    have hres := hresources (hMaster k) (hMasterLate k) (degree k) (hdegree k)
    have hlate0 := (hMaster k).trans (hMasterLate k)
    have hresbound : (Pmaster k + Plate + C) ^ C ≤ b := by
      apply pow_le_pow_left₀
        (add_nonneg (add_nonneg (hMaster k) hlate0) (Nat.cast_nonneg C))
      change Pmaster k + Plate + C ≤ 2 * u + C
      have hmaster := (hMasterLate k).trans hPlate
      linarith only [hmaster, hPlate]
    have hrequired : (r k).required ≤ b := hres.required.2.trans hresbound
    have hproj : (r k).Pproj ≤ b := hres.Pproj.2.trans hresbound
    have hmarg : (max (r k).Pproj E + A) ^ A ≤ (b + u + A) ^ A := by
      apply pow_le_pow_left₀
        (add_nonneg (hres.Pproj.1.trans (le_max_left _ _)) (Nat.cast_nonneg A))
      apply add_le_add _ le_rfl
      exact max_le (hproj.trans (le_add_of_nonneg_right hu))
        (hE.trans (le_add_of_nonneg_left hb))
    apply max_le hv
    exact max_le (hrequired.trans (le_add_of_nonneg_right hmarg0))
      (hmarg.trans (le_add_of_nonneg_left hb))
  have hsum : (∑ k : Stage, max 0
      (max (r k).required ((max (r k).Pproj E + A) ^ A))) ≤ (stageCount : ℝ) * v := by
    calc
      _ ≤ ∑ _k : Stage, v := Finset.sum_le_sum (fun k _ => hmodel k)
      _ = (Fintype.card Stage : ℝ) * v := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hv
  have hbound : preparedFiniteScheduleLocalDegreeRequired
      m degree Pmaster Plate E extraRequired ≤ (p + 2) ^ requiredPower := by
    have htotal : (stageCount : ℝ) * v + u ≤ (p + 2) ^ requiredPower := by
      simpa [envelope, V, B, U, v, b, u, Polynomial.eval₂_pow] using
        henvelope p (by linarith : 0 ≤ p)
    apply le_trans (b := (stageCount : ℝ) * v + u) _ htotal
    change max (∑ k : Stage, max 0
      (max (r k).required ((max (r k).Pproj E + A) ^ A))) extraRequired ≤ _
    exact max_le (hsum.trans (le_add_of_nonneg_right hu))
      (hextra.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hv)))
  exact ⟨hbound, preparedRoundedRank_one_le p requiredPower,
    preparedRoundedRank_exp_requirement hbound, preparedRoundedRank_le_exp hp requiredPower⟩

theorem exists_preparedFiniteScheduleUniformRequiredRank_power_budget
    (s cutoff stageCount inputPower : ℕ) :
    ∃ requiredPower : ℕ, 2 ≤ requiredPower ∧
      ∀ m : ℕ, m ≤ s →
      ∀ {Stage : Type*} [Fintype Stage] (degree : Stage → ℕ),
      (∀ k, degree k ≤ cutoff) → Fintype.card Stage ≤ stageCount →
      ∀ {p : ℝ}, 2 ≤ p → ∀ (Pmaster : Stage → ℝ) (Plate E extraRequired : ℝ),
      (∀ k, 0 ≤ Pmaster k) → (∀ k, Pmaster k ≤ Plate) →
      Plate ≤ (p + 2) ^ inputPower → E ≤ (p + 2) ^ inputPower →
      extraRequired ≤ (p + 2) ^ inputPower →
      preparedFiniteScheduleLocalDegreeRequired m degree Pmaster Plate E extraRequired ≤
        (p + 2) ^ requiredPower ∧
      1 ≤ preparedRoundedRank p requiredPower ∧
      Real.exp (preparedFiniteScheduleLocalDegreeRequired m degree Pmaster Plate E extraRequired) ≤
        (preparedRoundedRank p requiredPower : ℝ) ∧
      (preparedRoundedRank p requiredPower : ℝ) ≤
        Real.exp ((p + 2) ^ (requiredPower + 1)) := by
  let exponent (m : ℕ) :=
    (exists_preparedFiniteScheduleRequiredRank_power_budget m cutoff stageCount inputPower).choose
  let requiredPower := 2 + ∑ j ∈ Finset.range (s + 1), exponent j
  refine ⟨requiredPower, by dsimp only [requiredPower]; omega, ?_⟩
  intro m hm Stage _ degree hdegree hcard p hp Pmaster Plate E extraRequired
    hMaster hMasterLate hPlate hE hextra
  have hexponent : exponent m ≤ requiredPower := by
    have hsum : exponent m ≤ ∑ j ∈ Finset.range (s + 1), exponent j :=
      Finset.single_le_sum (f := exponent) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    dsimp only [requiredPower]
    omega
  have hlocal := ((exists_preparedFiniteScheduleRequiredRank_power_budget
    m cutoff stageCount inputPower).choose_spec.2 degree hdegree hcard hp
      Pmaster Plate E extraRequired hMaster hMasterLate hPlate hE hextra).1
  change preparedFiniteScheduleLocalDegreeRequired m degree Pmaster Plate E extraRequired ≤
    (p + 2) ^ exponent m at hlocal
  have hbound : preparedFiniteScheduleLocalDegreeRequired
      m degree Pmaster Plate E extraRequired ≤ (p + 2) ^ requiredPower :=
    hlocal.trans (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) hexponent)
  exact ⟨hbound, preparedRoundedRank_one_le p requiredPower,
    preparedRoundedRank_exp_requirement hbound, preparedRoundedRank_le_exp hp requiredPower⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def preparedConditionalExcessRequired (m : ℕ) (Plate E : ℝ) : ℝ :=
  (max (4 * (Plate + 8) ^ 2) E + allocatedExternalConditionalExcessExponent m) ^
    allocatedExternalConditionalExcessExponent m

theorem preparedConditionalExcessRequired_le_preparedFiniteScheduleLocalDegreeRequired
    {Stage : Type*} [Fintype Stage] (m : ℕ) (degree : Stage → ℕ)
    (Pmaster : Stage → ℝ) (Plate E : ℝ) :
    preparedConditionalExcessRequired m Plate E ≤
      preparedFiniteScheduleLocalDegreeRequired m degree Pmaster Plate E
        (preparedConditionalExcessRequired m Plate E) := by
  exact le_max_right _ _

theorem preparedFiniteScheduleConditionalExcess_exp_le
    {Stage : Type*} [Fintype Stage] (m : ℕ) (degree : Stage → ℕ)
    (Pmaster : Stage → ℝ) (Plate E : ℝ) {bound : ℝ}
    (hbound : Real.exp (preparedFiniteScheduleLocalDegreeRequired
      m degree Pmaster Plate E (preparedConditionalExcessRequired m Plate E)) ≤ bound) :
    Real.exp ((max (4 * (Plate + 8) ^ 2) E +
      allocatedExternalConditionalExcessExponent m) ^
        allocatedExternalConditionalExcessExponent m) ≤ bound := by
  exact (Real.exp_le_exp.mpr
    (preparedConditionalExcessRequired_le_preparedFiniteScheduleLocalDegreeRequired
      m degree Pmaster Plate E)).trans hbound

theorem preparedFiniteScheduleConditionalExcess_size_rank
    {Stage X : Type*} [Fintype Stage] (m : ℕ) (degree : Stage → ℕ)
    (Pmaster : Stage → ℝ) (Plate E : ℝ) (N : X → ℕ) (rank : ℝ)
    (hsize : ∀ x, Real.exp (preparedFiniteScheduleLocalDegreeRequired
      m degree Pmaster Plate E (preparedConditionalExcessRequired m Plate E)) ≤ (N x : ℝ))
    (hRank : Real.exp (preparedFiniteScheduleLocalDegreeRequired
      m degree Pmaster Plate E (preparedConditionalExcessRequired m Plate E)) ≤ rank) :
    (∀ x, Real.exp ((max (4 * (Plate + 8) ^ 2) E +
      allocatedExternalConditionalExcessExponent m) ^
        allocatedExternalConditionalExcessExponent m) ≤ (N x : ℝ)) ∧
    Real.exp ((max (4 * (Plate + 8) ^ 2) E +
      allocatedExternalConditionalExcessExponent m) ^
        allocatedExternalConditionalExcessExponent m) ≤ rank := by
  exact ⟨fun x => preparedFiniteScheduleConditionalExcess_exp_le
    m degree Pmaster Plate E (hsize x),
    preparedFiniteScheduleConditionalExcess_exp_le m degree Pmaster Plate E hRank⟩

theorem exists_preparedFiniteScheduleConditionalExcess_power_budget (m inputPower : ℕ) :
    ∃ extraPower : ℕ, 2 ≤ extraPower ∧
      ∀ {p Plate E : ℝ}, 2 ≤ p → 0 ≤ Plate →
      Plate ≤ (p + 2) ^ inputPower → E ≤ (p + 2) ^ inputPower →
      preparedConditionalExcessRequired m Plate E ≤ (p + 2) ^ extraPower := by
  let A := allocatedExternalConditionalExcessExponent m
  let U : Polynomial ℕ := (Polynomial.X + 2) ^ inputPower
  let Q : Polynomial ℕ := (4 * (U + 8) ^ 2 + U + Polynomial.C A) ^ A
  obtain ⟨extraPower, hpower, hQ⟩ := exists_natPolynomial_fixed_power_budget Q
  refine ⟨extraPower, hpower, ?_⟩
  intro p Plate E hp hPlate0 hPlate hE
  let u := (p + 2) ^ inputPower
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hproj : 4 * (Plate + 8) ^ 2 ≤ 4 * (u + 8) ^ 2 := by
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ Plate + 8)
        (add_le_add hPlate le_rfl) 2) (by norm_num)
  have hmax : max (4 * (Plate + 8) ^ 2) E ≤ 4 * (u + 8) ^ 2 + u := by
    exact max_le (hproj.trans (le_add_of_nonneg_right hu))
      (hE.trans (le_add_of_nonneg_left (by positivity)))
  have hbound : preparedConditionalExcessRequired m Plate E ≤
      (4 * (u + 8) ^ 2 + u + A) ^ A := by
    apply pow_le_pow_left₀
      (add_nonneg ((by positivity : 0 ≤ 4 * (Plate + 8) ^ 2).trans
        (le_max_left _ _)) (Nat.cast_nonneg A))
    exact add_le_add hmax le_rfl
  apply hbound.trans
  simpa [Q, U, u, Polynomial.eval₂_pow] using hQ p (by linarith : 0 ≤ p)

theorem exists_preparedFiniteScheduleUniformConditionalExcess_power_budget
    (s inputPower : ℕ) :
    ∃ extraPower : ℕ, 2 ≤ extraPower ∧
      ∀ m : ℕ, m ≤ s →
      ∀ {p Plate E : ℝ}, 2 ≤ p → 0 ≤ Plate →
      Plate ≤ (p + 2) ^ inputPower → E ≤ (p + 2) ^ inputPower →
      preparedConditionalExcessRequired m Plate E ≤ (p + 2) ^ extraPower := by
  let exponent (m : ℕ) :=
    (exists_preparedFiniteScheduleConditionalExcess_power_budget m inputPower).choose
  let extraPower := 2 + ∑ j ∈ Finset.range (s + 1), exponent j
  refine ⟨extraPower, by dsimp only [extraPower]; omega, ?_⟩
  intro m hm p Plate E hp hPlate0 hPlate hE
  have hexponent : exponent m ≤ extraPower := by
    have hsum : exponent m ≤ ∑ j ∈ Finset.range (s + 1), exponent j :=
      Finset.single_le_sum (f := exponent) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    dsimp only [extraPower]
    omega
  have hlocal := (exists_preparedFiniteScheduleConditionalExcess_power_budget
    m inputPower).choose_spec.2 hp hPlate0 hPlate hE
  change preparedConditionalExcessRequired m Plate E ≤ (p + 2) ^ exponent m at hlocal
  exact hlocal.trans (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) hexponent)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def preparedNestedFrontProjectionEnvelope
    {K : Type*} [Fintype K] (A : ℕ) (constants : ℕ → ℕ)
    (innerDepth : ℕ) (outer inner : K → ℕ) (native : K → ℝ)
    (x gainLog stageLog endpoint : ℝ) : ℝ :=
  endpoint + 1 + ∑ k, preparedFiniteForwardFrontProjectionPrecision
    (preparedFiniteForwardModelPrecision A constants (inner k)
      (candidateNestedForwardSeed A constants innerDepth (outer k) x) gainLog stageLog)
    (preparedFiniteForwardWork A constants (inner k)
      (candidateNestedForwardSeed A constants innerDepth (outer k) x)) (native k)

theorem exists_preparedNestedFrontProjectionEnvelope_budget
    (A Cdirect Cnative : ℕ) (constants : ℕ → ℕ)
    (innerDepth outerDepth cardBound inputPower maxLayers : ℕ) (hA : 2 ≤ A) :
    ∃ projectionPower requiredPower : ℕ, 2 ≤ projectionPower ∧ 2 ≤ requiredPower ∧
      ∀ {K : Type*} [Fintype K] (outer inner : K → ℕ) (native : K → ℝ),
      Fintype.card K ≤ cardBound → (∀ k, outer k ≤ outerDepth) →
      (∀ k, inner k ≤ innerDepth) →
      ∀ {x gainLog stageLog endpoint Plate : ℝ}, 2 ≤ x →
      gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x →
      endpoint ∈ Set.Icc 0 ((x + 2) ^ inputPower) →
      Plate ∈ Set.Icc 0 ((x + 2) ^ inputPower) →
      (∀ k, native k ∈ Set.Icc 0
        ((preparedFiniteForwardPairedSourcePrecision A Cdirect constants (inner k) false
          (candidateNestedForwardSeed A constants innerDepth (outer k) x) gainLog stageLog +
          preparedFiniteForwardWork A constants (inner k)
            (candidateNestedForwardSeed A constants innerDepth (outer k) x) + Cnative) ^ Cnative)) →
      let E := preparedNestedFrontProjectionEnvelope A constants innerDepth
        outer inner native x gainLog stageLog endpoint
      E ∈ Set.Icc 0 ((x + 2) ^ projectionPower) ∧ endpoint ≤ E ∧
      (∀ k, preparedFiniteForwardFrontProjectionPrecision
        (preparedFiniteForwardModelPrecision A constants (inner k)
          (candidateNestedForwardSeed A constants innerDepth (outer k) x) gainLog stageLog)
        (preparedFiniteForwardWork A constants (inner k)
          (candidateNestedForwardSeed A constants innerDepth (outer k) x)) (native k) ≤ E) ∧
      ∀ m ≤ maxLayers,
        preparedConditionalExcessRequired m Plate E ≤ (x + 2) ^ requiredPower := by
  obtain ⟨D, _, hlocal⟩ := exists_candidateNestedForwardLocal_budget
    A Cdirect constants innerDepth outerDepth hA
  obtain ⟨C, _, hfront⟩ := exists_preparedFiniteForwardFrontProjection_budget Cnative
  let B : Polynomial ℕ := (Polynomial.X + 2) ^ D
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ inputPower + 1 +
    Polynomial.C cardBound * (2 * B + Polynomial.C C) ^ C
  obtain ⟨projectionPower, hpPower, hQ⟩ := exists_natPolynomial_fixed_power_budget Q
  obtain ⟨requiredPower, hrPower, hrequired⟩ :=
    exists_preparedFiniteScheduleUniformConditionalExcess_power_budget
      maxLayers (max inputPower projectionPower)
  refine ⟨projectionPower, requiredPower, hpPower, hrPower, ?_⟩
  intro K _ outer inner native hcard houter hinner x gainLog stageLog endpoint Plate
    hx hg hs hend hPlate hn E
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 2).trans hx
  let bound : ℝ := (x + 2) ^ D
  have hb0 : 0 ≤ bound := by dsimp only [bound]; positivity
  let entry := fun k => preparedFiniteForwardFrontProjectionPrecision
    (preparedFiniteForwardModelPrecision A constants (inner k)
      (candidateNestedForwardSeed A constants innerDepth (outer k) x) gainLog stageLog)
    (preparedFiniteForwardWork A constants (inner k)
      (candidateNestedForwardSeed A constants innerDepth (outer k) x)) (native k)
  have hentry : ∀ k, entry k ∈ Set.Icc 0 ((2 * bound + C) ^ C) := by
    intro k
    let seed := candidateNestedForwardSeed A constants innerDepth (outer k) x
    have hseed : 0 ≤ seed := candidateNestedForwardSeed_nonneg A constants innerDepth (outer k) hx0
    have hxs : x ≤ seed := le_candidateNestedForwardSeed A constants innerDepth (outer k) hA hx0
    have hloc := hlocal hx0 hg hs (outer k) (houter k) (inner k) (hinner k)
    have hf := hfront A Cdirect constants (inner k) hseed
      ⟨hg.1, hg.2.trans hxs⟩ ⟨hs.1, hs.2.trans hxs⟩ (hn k)
    refine ⟨hf.1, hf.2.trans ?_⟩
    have hsource := hloc.2.2.2.2.2 false
    have hwork := hloc.2.2.1
    apply pow_le_pow_left₀
      (add_nonneg (add_nonneg hsource.1 hwork.1) (Nat.cast_nonneg C))
    dsimp only [bound] at hsource hwork ⊢
    linarith only [hsource.2, hwork.2]
  have hsum0 : 0 ≤ ∑ k, entry k := Finset.sum_nonneg (fun k _ => (hentry k).1)
  have hE0 : 0 ≤ E := by
    change 0 ≤ endpoint + 1 + ∑ k, entry k
    linarith only [hend.1, hsum0]
  have hsum : ∑ k, entry k ≤ (cardBound : ℝ) * (2 * bound + C) ^ C := by
    calc
      ∑ k, entry k ≤ ∑ _k : K, (2 * bound + C) ^ C :=
        Finset.sum_le_sum (fun k _ => (hentry k).2)
      _ = (Fintype.card K : ℝ) * (2 * bound + C) ^ C := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  have hE : E ≤ (x + 2) ^ projectionPower := by
    have htotal : (x + 2) ^ inputPower + 1 +
        (cardBound : ℝ) * (2 * bound + C) ^ C ≤ (x + 2) ^ projectionPower := by
      simpa [Q, B, bound, Polynomial.eval₂_pow] using hQ x hx0
    change endpoint + 1 + ∑ k, entry k ≤ _
    linarith only [hend.2, hsum, htotal]
  refine ⟨⟨hE0, hE⟩, ?_, ?_, ?_⟩
  · change endpoint ≤ endpoint + 1 + ∑ k, entry k
    linarith only [hsum0]
  · intro k
    have hk : entry k ≤ ∑ j, entry j :=
      Finset.single_le_sum (fun j _ => (hentry j).1) (Finset.mem_univ k)
    change entry k ≤ endpoint + 1 + ∑ j, entry j
    linarith only [hk, hend.1]
  · intro m hm
    exact hrequired m hm hx hPlate.1
      (hPlate.2.trans (pow_le_pow_right₀ (by linarith : 1 ≤ x + 2) (Nat.le_max_left _ _)))
      (hE.trans (pow_le_pow_right₀ (by linarith : 1 ≤ x + 2) (Nat.le_max_right _ _)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedFiniteNestedSourceProjectionPrecision
    {outerDepth innerDepth cutoff : ℕ} (m : ℕ) (G : Type) [Fintype G]
    (count nX A Cdirect : ℕ) (constants : ℕ → ℕ)
    (Bstruct pnum Qstride gainLog stageLog Plate endpoint : ℝ) : ℝ :=
  preparedNestedFrontProjectionEnvelope A constants innerDepth
    (fun k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff => k.1.val)
    (fun k : PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff => k.2.1.val)
    (preparedFiniteNestedSourceNative m G count nX (preparedFiniteForwardDetectorPolynomial cutoff)
      A Cdirect constants Bstruct pnum Qstride gainLog stageLog Plate)
    Bstruct gainLog stageLog endpoint

theorem exists_preparedFiniteNestedSourceProjection_budget
    (m cutoff A Cdirect outerDepth innerDepth inputPower : ℕ)
    (constants : ℕ → ℕ)
    (hA : 2 ≤ A) (hcutoff : cutoff ≤ m) :
    ∃ projectionPower requiredPower : ℕ, 2 ≤ projectionPower ∧ 2 ≤ requiredPower ∧
    ∀ (G : Type) [Fintype G] (count nX : ℕ)
      {Bstruct pnum Qstride gainLog stageLog Plate endpoint : ℝ},
      2 ≤ Bstruct → pnum ∈ Set.Icc 0 Bstruct → Qstride ∈ Set.Icc 0 Bstruct →
      gainLog ∈ Set.Icc 0 Bstruct → stageLog ∈ Set.Icc 0 Bstruct →
      (count : ℝ) ≤ Bstruct → (nX : ℝ) ≤ Bstruct → (Fintype.card G : ℝ) ≤ Bstruct →
      endpoint ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      Plate ∈ Set.Icc 0 ((Bstruct + 2) ^ inputPower) →
      let E := preparedFiniteNestedSourceProjectionPrecision
        (outerDepth := outerDepth) (innerDepth := innerDepth) (cutoff := cutoff)
        m G count nX A Cdirect constants Bstruct pnum Qstride gainLog stageLog Plate endpoint
      E ∈ Set.Icc 0 ((Bstruct + 2) ^ projectionPower) ∧ endpoint ≤ E ∧
        preparedConditionalExcessRequired m Plate E ≤ (Bstruct + 2) ^ requiredPower := by
  let K := PreparedFiniteNestedForwardAllDegreeSlot outerDepth innerDepth cutoff
  let Cnative := preparedFiniteNestedSourceNativeExponent m cutoff Cdirect
  obtain ⟨Cp, Cr, hCp, hCr, hbudget⟩ := exists_preparedNestedFrontProjectionEnvelope_budget
    A Cdirect Cnative constants innerDepth outerDepth (Fintype.card K) inputPower m hA
  refine ⟨Cp, Cr, hCp, hCr, ?_⟩
  intro G _ count nX Bstruct pnum Qstride gainLog stageLog Plate endpoint
    hB hnum hstride hg hs hcount hnX hG hend hPlate E
  let native : K → ℝ := preparedFiniteNestedSourceNative m G count nX
    (preparedFiniteForwardDetectorPolynomial cutoff) A Cdirect constants
    Bstruct pnum Qstride gainLog stageLog Plate
  have hnative (k : K) := preparedFiniteNestedSourceNative_budget m G count nX A Cdirect constants
    hcutoff hA ((by norm_num : (0 : ℝ) ≤ 2).trans hB) hnum hstride hg hs hcount hnX hG Plate k
  have h := hbudget (fun k : K => k.1.val) (fun k : K => k.2.1.val) native le_rfl
    (fun k => Nat.le_of_lt_succ k.1.isLt) (fun k => Nat.le_of_lt_succ k.2.1.isLt)
    hB hg hs hend hPlate (fun k => by
      simpa only [native, Cnative, preparedFiniteNestedForwardAllDegreeStage,
        preparedFiniteNestedForwardAllDegreeSeed, preparedFiniteNestedForwardAllDegreeOuter,
        preparedFiniteForwardPairedSourcePrecision_model] using hnative k)
  exact ⟨h.1, h.2.1, h.2.2.2 m le_rfl⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedOrdinaryLongPhysicalTerminalConclusion
noncomputable section
namespace OAI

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

set_option maxHeartbeats 1800000 in
theorem exists_early_forward_terminal_of_native_common_factors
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
  exact P.exists_early_forward_terminal_of_common_fast_generators keep bD ω hD bF ν hF hφ W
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
    fastGenerators hfastSpan hfastHeight hgeneratorCount hθ hOriginal hτ hξ hσone Cgeo hCgeo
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
theorem exists_native_common_affine_physical_terminal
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
      (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hs : 0 < s) (hmass : 0 < massThreshold)
    (separation : ℝ)
    (hseparation : certifiedAffineLongSideBound
      (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ separation) :
    let pFull := allocatedCandidateTerminalFullInput s m Cprimitive x
      (preparedFiniteForwardWork scheduleExponent countConstants s x)
      (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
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
    let pAffine := preparedFiniteForwardCumulative scheduleExponent countConstants s x
    let budget := preparedFiniteForwardWork scheduleExponent countConstants s x
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card (Fin qDim) * m)) ∧
      (∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ) ∧
      Nonempty (P.AffinePhysicalTerminalData bF ν hF hφ W (eQ.baseChange ℝ) lift
        pAffine budget pAffine pFull 4 history separation) := by
  classical
  intro pFull
  obtain ⟨qDim, hdim, eQ, lift, hfast, hsection, hterminal⟩ :=
    P.exists_early_forward_terminal_of_native_common_factors keep bD ω hD bF ν hF hφ W
      v hv hW pGeometry Rrank Hbr hpGeometry hιGeometry hκGeometry hγGeometry hsamplerGeometry
      hvGeometry scheduleExponent x gainLog stageLog hx hgain hstage Cprimitive Csource
      sourceNative pTest α hSourceNonneg hSourceBound hBaseExponent hphaseExponent hCprimitive
      hGeometryBase hHbr hTagsBase hmEarly hblocksEarly hHbrBase hcost HMap l qNative hHMap hl
      hHMapGeometry hlExp hqNative hentries hbracket hOriginal hτ hξ hσone Cgeo hCgeo hchart hsmall
      hpoly hkept hfrozen hTest hα hdirect hN hRrank hrank
  refine ⟨qDim, hdim, eQ, lift, hfast, hsection, ?_⟩
  intro hηBase hblocks hXEarly hJEarly hNEarly T pAffine budget
  obtain ⟨history, hmem, hcontrol, hcertificate, hterminalFast⟩ := hterminal
  have hA : 1 ≤ scheduleExponent :=
    (by omega : 1 ≤ 2).trans
      ((allocatedCandidateStageBaseExponent_bounds s m Cprimitive).1.trans hBaseExponent)
  have hxcum := le_preparedFiniteForwardCumulative scheduleExponent countConstants s hx hA hs
  have hcum : 0 ≤ pAffine := hx.trans hxcum
  have hwork : 0 ≤ budget := preparedFiniteForwardWork_nonneg scheduleExponent countConstants s hx
  have hfull := allocatedCandidateTerminalFullInput_bounds s m Cprimitive hx hwork hcum
  have hxFull : x ≤ pFull := hfull.2.2.1
  have hpFull : 0 ≤ pFull := hfull.1
  have hGeometryFull : pGeometry ≤ pFull :=
    ((allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.2.trans hGeometryBase).trans hxFull
  have hvarsX : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x :=
    hsamplerGeometry.trans ((allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.2.trans hGeometryBase)
  have hdenFull := allocatedCandidateTerminalFullInput_denominator_bound s m Cprimitive hx hwork hcum
  have hmassFull := allocatedCandidateTerminalFullInput_mass_bound s m Cprimitive
    (Fintype.card (X ⊕ (Σ j, J j))) (Fintype.card (LayerSamplerVariables G I n B))
    hx hwork hcum hTagsBase hvarsX
  refine ⟨history, hmem, hcontrol, hcertificate, hterminalFast, ?_⟩
  exact P.exists_affinePhysicalTerminalData bF ν hF hφ W (eQ.baseChange ℝ) lift
    pAffine budget pAffine history hfast hcontrol hcertificate hcum
    (hJEarly.trans hxcum) (hblocks.trans hxcum) hpoly hτ hξ hσone
    Cgeo hCgeo hchart (fun j => (hsmall j).trans (by norm_num)) hmass Hbr 4 pFull
    hHbr hpFull (hκGeometry.trans hGeometryFull) (hTagsBase.trans hxFull)
    (hHbrBase.trans (Real.exp_le_exp.mpr hxFull)) hdenFull hbracket
    (hsamplerGeometry.trans hGeometryFull) hmassFull separation hseparation

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open Module Submodule VectorPolynomial
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] realPolynomialSymbolHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer

variable {m s : ℕ} {X M κ : Type} [Fintype X] [Fintype κ]
    [LieRing M] [LieAlgebra ℚ M]
    (Fmark : NilpotentLieFiltration M s)
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (fast : LieSubalgebra ℚ Fmark.AssociatedGraded)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (scheduleExponent : ℕ) (x : ℝ)
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)

local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates
  (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

def NativeCommonTerminal : Prop :=
  ∃ (qDim : ℕ) (_hdim : qDim ≤ Fintype.card κ)
    (eQ : Basis (Fin qDim) ℚ (Fmark.AssociatedGraded ⧸ fast.toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ fast.toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded),
  BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν fast.toSubmodule ∧
  Function.RightInverse lift fast.toSubmodule.mkQ ∧
  ∃ (hx : 0 ≤ x)
    (hXEarly : (Fintype.card X : ℝ) ≤ x) (hmEarly : (m : ℝ) ≤ x)
    (hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x)
    (hηBase : (Fintype.card (Fin qDim) : ℝ) ≤ x)
    (hblocks : ((s * (Fintype.card (Fin qDim) * m) : ℕ) : ℝ) ≤ x)
    (hNEarly : ∀ i, 1 ≤ N i),
  let T := CertifiedFullChartFiniteHistory.earlyForwardBranchTree
    Fmark bF ν hF J fast.toSubmodule (eQ.baseChange ℝ) lift Z U poly N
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
        (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈ fast.toSubmodule.baseChange ℝ

theorem NativeCommonTerminal.of_history
    (qDim : ℕ) (hdim : qDim ≤ Fintype.card κ)
    (eQ : Basis (Fin qDim) ℚ (Fmark.AssociatedGraded ⧸ fast.toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ fast.toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
    (hfast : BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν fast.toSubmodule)
    (hsection : Function.RightInverse lift fast.toSubmodule.mkQ)
    (hx : 0 ≤ x)
    (hXEarly : (Fintype.card X : ℝ) ≤ x) (hmEarly : (m : ℝ) ≤ x)
    (hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x)
    (hηBase : (Fintype.card (Fin qDim) : ℝ) ≤ x)
    (hblocks : ((s * (Fintype.card (Fin qDim) * m) : ℕ) : ℝ) ≤ x)
    (hNEarly : ∀ i, 1 ≤ N i)
    (hterminal :
      let T := CertifiedFullChartFiniteHistory.earlyForwardBranchTree
        Fmark bF ν hF J fast.toSubmodule (eQ.baseChange ℝ) lift Z U poly N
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
            (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈ fast.toSubmodule.baseChange ℝ) :
    Fmark.NativeCommonTerminal bF ν hF J fast marked U poly N scheduleExponent x hm := by
  exact ⟨qDim, hdim, eQ, lift, hfast, hsection, hx, hXEarly, hmEarly, hJEarly,
    hηBase, hblocks, hNEarly, hterminal⟩

theorem NativeCommonTerminal.of_native_common_terminal
    (pGeometry : ℝ) (hpGeometry : 0 ≤ pGeometry)
    (hκGeometry : (Fintype.card κ : ℝ) ≤ pGeometry)
    (hGeometryBase : allocatedCandidateCommonFastBudget s pGeometry ≤ x)
    (hx : 0 ≤ x)
    (hTagsBase : (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ x)
    (hmEarly : (m : ℝ) ≤ x)
    (hblocksEarly : ((s * (Fintype.card κ * m) : ℕ) : ℝ) ≤ x)
    (hN : ∀ i, Real.exp (preparedFiniteForwardCumulative scheduleExponent
      countConstants s x) ≤ (N i : ℝ))
    (hterminal :
      ∃ (qDim : ℕ) (hdim : qDim ≤ Fintype.card κ)
        (eQ : Basis (Fin qDim) ℚ (Fmark.AssociatedGraded ⧸ fast.toSubmodule))
        (lift : (Fmark.AssociatedGraded ⧸ fast.toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded),
      BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν fast.toSubmodule ∧
      Function.RightInverse lift fast.toSubmodule.mkQ ∧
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
        Fmark bF ν hF J fast.toSubmodule (eQ.baseChange ℝ) lift Z U poly N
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
            (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈ fast.toSubmodule.baseChange ℝ) :
    Fmark.NativeCommonTerminal bF ν hF J fast marked U poly N scheduleExponent x hm := by
  obtain ⟨qDim, hdim, eQ, lift, hfast, hsection, hterminal⟩ := hterminal
  have hηBase : (Fintype.card (Fin qDim) : ℝ) ≤ x := by
    simpa only [Fintype.card_fin] using (Nat.cast_le.mpr hdim).trans (hκGeometry.trans
      ((allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.2.trans hGeometryBase))
  have hblocks : ((s * (Fintype.card (Fin qDim) * m) : ℕ) : ℝ) ≤ x := by
    simpa only [Fintype.card_fin] using
      (Nat.cast_le.mpr (Nat.mul_le_mul_left s (Nat.mul_le_mul_right m hdim))).trans hblocksEarly
  have hXEarly : (Fintype.card X : ℝ) ≤ x := by
    have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
      simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hsum
  have hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
    have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
      simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsum
  have hNEarly : ∀ i, 1 ≤ N i := by
    intro i
    have hpos : 0 < N i := by
      exact_mod_cast ((Real.exp_pos _).trans_le (hN i))
    exact Nat.succ_le_iff.mpr hpos
  exact ⟨qDim, hdim, eQ, lift, hfast, hsection, hx, hXEarly, hmEarly, hJEarly,
    hηBase, hblocks, hNEarly, hterminal⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] realPolynomialSymbolHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree
  polynomialOrbitCoordinates realGradedSymbolPolynomial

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
    {κ : Type} [Fintype κ]
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (scheduleExponent Cprimitive : ℕ) (x separation : ℝ)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates
  (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

def NativeCommonPhysicalTerminal : Prop :=
  let pFull := allocatedCandidateTerminalFullInput s m Cprimitive x
    (preparedFiniteForwardWork scheduleExponent countConstants s x)
    (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
  ∃ (qDim : ℕ) (_hdim : qDim ≤ Fintype.card κ)
    (eQ : Basis (Fin qDim) ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
    (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded),
  BasisGradedSubmodule (Fmark.associatedGradedBasis bF ν hF) ν (fast).toSubmodule ∧
  Function.RightInverse lift (fast).toSubmodule.mkQ ∧
  ∃ (hx : 0 ≤ x)
    (hXEarly : (Fintype.card X : ℝ) ≤ x) (hmEarly : (m : ℝ) ≤ x)
    (hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x)
    (hηBase : (Fintype.card (Fin qDim) : ℝ) ≤ x)
    (hblocks : ((s * (Fintype.card (Fin qDim) * m) : ℕ) : ℝ) ≤ x)
    (hNEarly : ∀ i, 1 ≤ N i),
  let T := CertifiedFullChartFiniteHistory.earlyForwardBranchTree
    Fmark bF ν hF J (fast).toSubmodule (eQ.baseChange ℝ) lift Z U poly N
    s scheduleExponent x hx hXEarly hmEarly hJEarly hηBase hblocks
    (fun j ex _ => hm j ex) hNEarly
  let pAffine := preparedFiniteForwardCumulative scheduleExponent countConstants s x
  let budget := preparedFiniteForwardWork scheduleExponent countConstants s x
  ∃ history ∈ T.level s,
    FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
      (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
    RationalTaggedConstraintCertificate J Set.univ history.K
      (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
      (s * (Fintype.card (Fin qDim) * m)) ∧
    (∀ point ∈ history.K,
      eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
        (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈ (fast).toSubmodule.baseChange ℝ) ∧
    Nonempty (P.AffinePhysicalTerminalData bF ν hF hφ W (eQ.baseChange ℝ) lift
      pAffine budget pAffine pFull 4 history separation)

theorem NativeCommonPhysicalTerminal.to_terminal
    (h : P.NativeCommonPhysicalTerminal bF ν hF hφ W scheduleExponent Cprimitive x separation) :
    Fmark.NativeCommonTerminal bF ν hF J fast marked U poly N scheduleExponent x hm := by
  obtain ⟨qDim, hdim, eQ, lift, hfast, hsection, hx, hXEarly, hmEarly, hJEarly,
    hηBase, hblocks, hNEarly, history, hmem, hcontrol, hcertificate, hpointwise, _⟩ := h
  exact ⟨qDim, hdim, eQ, lift, hfast, hsection, hx, hXEarly, hmEarly, hJEarly,
    hηBase, hblocks, hNEarly, history, hmem, hcontrol, hcertificate, hpointwise⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] realPolynomialSymbolHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree
  polynomialOrbitCoordinates realGradedSymbolPolynomial

noncomputable abbrev nativePhysicalTerminalAffineBudget (s scheduleExponent : ℕ) (x : ℝ) : ℝ :=
  preparedFiniteForwardCumulative scheduleExponent
    (fun n => fullChartStageCountConstant (n + 1) 254) s x

noncomputable abbrev nativePhysicalTerminalWorkBudget (s scheduleExponent : ℕ) (x : ℝ) : ℝ :=
  preparedFiniteForwardWork scheduleExponent
    (fun n => fullChartStageCountConstant (n + 1) 254) s x

noncomputable abbrev nativePhysicalTerminalFullBudget
    (s m Cprimitive scheduleExponent : ℕ) (x : ℝ) : ℝ :=
  allocatedCandidateTerminalFullInput s m Cprimitive x
    (nativePhysicalTerminalWorkBudget s scheduleExponent x)
    (nativePhysicalTerminalAffineBudget s scheduleExponent x)

theorem nativePhysicalTerminalBudgets_nonneg
    (s m Cprimitive scheduleExponent : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ nativePhysicalTerminalAffineBudget s scheduleExponent x ∧
    0 ≤ nativePhysicalTerminalWorkBudget s scheduleExponent x ∧
    0 ≤ nativePhysicalTerminalFullBudget s m Cprimitive scheduleExponent x := by
  have hcum := (preparedFiniteForward_prefix_bounds scheduleExponent
    (fun n => fullChartStageCountConstant (n + 1) 254) s hx).1.1
  have hwork := preparedFiniteForwardWork_nonneg scheduleExponent
    (fun n => fullChartStageCountConstant (n + 1) 254) s hx
  exact ⟨hcum, hwork,
    (allocatedCandidateTerminalFullInput_bounds s m Cprimitive hx hwork hcum).1⟩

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
    {κ : Type} [Fintype κ]
    (bF : Basis κ ℚ M) (ν : κ → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (bF '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ Fmark.layer j)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (scheduleExponent Cprimitive : ℕ) (x separation : ℝ)

local notation "fast" => W.map (D.filtration.associatedGradedMap Fmark φ hφ)
local notation "gmark" => Fmark.realification.polynomialOrbitCoordinates
  (fullTaggedVariableWeight J) marked
local notation "Z" => Fmark.realPolynomialSymbolHom bF ν hF (fullTaggedVariableWeight J) gmark
local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

variable {P bF ν hF hφ W scheduleExponent Cprimitive x separation}

theorem NativeCommonPhysicalTerminal.exists_physicalData
    (hterminal : P.NativeCommonPhysicalTerminal bF ν hF hφ W
      scheduleExponent Cprimitive x separation) :
    0 ≤ nativePhysicalTerminalFullBudget s m Cprimitive scheduleExponent x ∧
    ∃ (qDim : ℕ)
      (eQ : Basis (Fin qDim) ℚ (Fmark.AssociatedGraded ⧸ (fast).toSubmodule))
      (lift : (Fmark.AssociatedGraded ⧸ (fast).toSubmodule) →ₗ[ℚ] Fmark.AssociatedGraded)
      (history : CertifiedFullChartFiniteHistory Fmark bF ν hF J (fast).toSubmodule
        (eQ.baseChange ℝ) lift Z Set.univ U poly N
        (nativePhysicalTerminalAffineBudget s scheduleExponent x) s),
      Nonempty (P.AffinePhysicalTerminalData bF ν hF hφ W (eQ.baseChange ℝ) lift
        (nativePhysicalTerminalAffineBudget s scheduleExponent x)
        (nativePhysicalTerminalWorkBudget s scheduleExponent x)
        (nativePhysicalTerminalAffineBudget s scheduleExponent x)
        (nativePhysicalTerminalFullBudget s m Cprimitive scheduleExponent x)
        4 history separation) := by
  obtain ⟨qDim, _hdim, eQ, lift, _hfast, _hsection, hx, _hXEarly, _hmEarly, _hJEarly,
    _hηBase, _hblocks, _hNEarly, history, _hmem, _hcontrol, _hcertificate, _hpointwise, hdata⟩ :=
      hterminal
  exact ⟨(nativePhysicalTerminalBudgets_nonneg s m Cprimitive scheduleExponent hx).2.2,
    qDim, eQ, lift, history, hdata⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators

attribute [local irreducible] realPolynomialSymbolHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree
  polynomialOrbitCoordinates realGradedSymbolPolynomial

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
    {s d f : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M s} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (Mmodel : RationalFilteredNilmanifold M s f)
    (ω : Fin d → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ ω i}))
    (ν : Fin f → ℕ)
    (hF : ∀ j, Fmark.layer j = span ℚ (Mmodel.basis '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ z ∈ D.filtration.layer j, φ z ∈ Fmark.layer j)

structure OrdinaryLongPhysicalTerminalData
    (p0 : ℝ) (nGenerators : ℕ)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (scheduleExponent Cprimitive : ℕ) (x separation : ℝ) where
  model_filtration : Mmodel.filtration = Fmark
  nonnegative : 0 ≤ p0
  source_geometry : D.GeometryComplexityLE p0
  marked_geometry : Mmodel.GeometryComplexityLE p0
  marked_basis_height : ∀ i j,
    rationalLogHeight (Mmodel.basis.repr (Mmodel.basis i) j) ≤ p0
  mark_height : ∀ i j, rationalLogHeight (Mmodel.basis.repr (φ (D.basis j)) i) ≤ p0
  generator_count : (nGenerators : ℝ) ≤ p0
  variable_count : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p0
  cost_bound : cost ≤ p0
  short : ∀ i, ¬initialLong i → (A.sides i : ℝ) ≤ Real.exp p0
  W : LieSubalgebra ℚ D.filtration.AssociatedGraded
  generators : Fin nGenerators → D.filtration.AssociatedGraded
  span : Submodule.span ℚ (Set.range generators) = W.toSubmodule
  graded : BasisGradedSubmodule
    (D.filtration.associatedGradedBasis D.basis ω hD) ω W.toSubmodule
  generator_height : ∀ a i, rationalLogHeight
    ((D.filtration.associatedGradedBasis D.basis ω hD).repr (generators a) i) ≤ p0
  q : ℝ
  q_bound : q ≤ p0
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_bound : (denominator : ℝ) ≤ Real.exp p0
  zero_factors : ∀ z : P.productive,
    D.filtration.HasCommonRefilteredOrbitFactors D.basis ω hD
      (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q denominator W
      (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
        (fun _ : {i // initialLong i} => 1)
        ((P.chart z).axisPolynomial initialLong (fun _ => 0))
        ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
        (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1)
          (P.candidate z).orbit))
  top_kernel : ∀ z ∈ D.filtration.gradedRefiltrationLayer W s, φ z = 0 → z = 0
  surjective : ∀ j, ∀ y ∈ Fmark.layer j,
    ∃ z ∈ D.filtration.layer j, φ z = y
  terminal : P.NativeCommonPhysicalTerminal Mmodel.basis ν hF hφ W
    scheduleExponent Cprimitive x separation

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  symbolPointwiseSubalgebra realificationLieSubalgebra PolynomialRationalGrid PolynomialSlowBound
  HasCommonRefilteredOrbitFactors polynomialOrbitCoordinates associatedGradedMap realPolynomialGroupMap
  AllocatedExternalCandidateProblem.Refinement.problem
  realSymbolHomogeneousPullbackHom CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree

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
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark.filtration φ marked
      observable weight cost massThreshold scoreThreshold)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (c : Basis (Fin nMarkedBasis) ℚ M)
    (ν : Fin nMarkedBasis → ℕ)
    (hF : ∀ j, Fmark.filtration.layer j = span ℚ (c '' {i | j ≤ ν i}))
    (scheduleExponent Cprimitive : ℕ) (x p0 : ℝ)

local notation "fullBudget" => nativePhysicalTerminalFullBudget
  (s + 1) m Cprimitive scheduleExponent x
local notation "affineBudget" => nativePhysicalTerminalAffineBudget (s + 1) scheduleExponent x
local notation "workBudget" => nativePhysicalTerminalWorkBudget (s + 1) scheduleExponent x
local notation "separation" => Real.exp (candidatePrimitiveFreezingCutoff s 1
  (allocatedAffineCanonicalBudget s p0 fullBudget))

set_option maxHeartbeats 950000 in
theorem conclusion_of_nativeCommonPhysicalTerminal_degreeRule
    {γ : Type} [Fintype γ]
    (hp0 : 0 ≤ p0)
    (hDgeo : D.GeometryComplexityLE p0) (hFgeo : Fmark.GeometryComplexityLE p0)
    (hcForward : ∀ i j, rationalLogHeight (Fmark.basis.repr (c i) j) ≤ p0)
    (hMap : ∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p0)
    (ω : Fin d → ℕ)
    (hD : ∀ j, D.filtration.layer j = span ℚ (D.basis '' {i | j ≤ ω i}))
    (v : γ → D.filtration.AssociatedGraded)
    (hW : BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis ω hD) ω W.toSubmodule)
    (hvspan : span ℚ (Set.range v) = W.toSubmodule)
    (hγ : (Fintype.card γ : ℝ) ≤ p0)
    (hvHeight : ∀ j i, rationalLogHeight
      ((D.filtration.associatedGradedBasis D.basis ω hD).repr (v j) i) ≤ p0)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p0)
    (q : ℝ) (l : ℕ) (hq0 : q ≤ p0) (hl : 0 < l) (hlBound : (l : ℝ) ≤ Real.exp p0)
    (hcost0 : cost ≤ p0)
    (initialLong : LayerSamplerVariables G I n B → Prop)
    (hshort : ∀ i, ¬initialLong i → (A.sides i : ℝ) ≤ Real.exp p0)
    (hzero : ∀ z : P.productive,
      D.filtration.HasCommonRefilteredOrbitFactors D.basis ω hD
        (fun i : {i // initialLong i} => (A.sides i.val : ℝ)) q l W
        (D.filtration.weightedAdaptedRealChartHom (fun _ : (P.chart z).Variables => 1)
          (fun _ : {i // initialLong i} => 1) ((P.chart z).axisPolynomial initialLong (fun _ => 0))
          ((P.chart z).axisPolynomial_support initialLong (fun _ => 0))
          (D.filtration.realification.polynomialOrbitCoordinates (fun _ => 1) (P.candidate z).orbit)))
    (hσ1 : ∀ j, σ j ≤ 1)
    (Hchart : Fin m → ℝ) (hHchart : ∀ j, 0 ≤ Hchart j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Hchart j * ‖v‖)
    (hsmall : ∀ j, Hchart j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hweight : ∀ x, ‖weight x‖ ≤ Real.exp p0)
    (hscore : Real.exp (-p0) ≤ scoreThreshold)
    (hmass : Real.exp (-p0) ≤
      Real.exp (-((2 * certifiedAffineCenterBudget affineBudget + 3) ^ 3)) * massThreshold)
    (hsurj : ∀ j, ∀ y ∈ Fmark.filtration.layer j, ∃ x ∈ D.filtration.layer j, φ x = y)
    (hξ1 : ξ ≤ 1) (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p0)
    (hLip : ∀ x, letI := D.metricSpace; LipschitzWith ℓ (observable x))
    (hpositive : ∀ x y, (observable x y).im = 0 ∧
      0 ≤ (observable x y).re ∧ (observable x y).re ≤ 1)
    (hmark : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis i)) j) ≤ p0)
    (htop : ∀ x : L, x ∈ D.filtration.gradedRefiltrationLayer W (s + 1) → φ x = 0 → x = 0)
    {e : ℕ}
    (hnet : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((p0 + Real.log (1 / accuracy) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ x ∈ integerBox N, ∃ i, ∀ y,
          ‖observable x y - observable (centers i).val y‖ ≤ accuracy)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := E) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      (finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
        (allocatedAffineCanonicalBudget s p0 fullBudget)) outputCost)
    (houtput : finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
      (allocatedAffineCanonicalBudget s p0 fullBudget) ≤ outputCost)
    (hterminal : P.NativeCommonPhysicalTerminal c ν hF hφ W
      scheduleExponent Cprimitive x separation) :
    Nonempty (P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  obtain ⟨hpFull, qDim, eQ, lift, history, ⟨data⟩⟩ := hterminal.exists_physicalData
  obtain ⟨out⟩ := P.conclusion_of_affinePhysicalTerminal_bounds_degreeRule
    Fmark φ hφ W c ν hF (eQ.baseChange ℝ) lift
    affineBudget workBudget affineBudget fullBudget separation history data
    p0 hp0 hpFull hDgeo hFgeo hcForward hMap ω hD v hW hvspan hγ hvHeight hvariables
    q l hq0 hl hlBound hcost0 initialLong hshort hzero rfl hσ1 Hchart hHchart hchart hsmall
    hpoly hweight hscore hmass hsurj hξ1 ℓ hℓ hLip hpositive hmark htop hnet outputCost lowerIH
  have hcost : candidateSideCutoffCost separation ≤ outputCost :=
    (allocatedAffineCanonical_cutoffCost_le_recursive s hp0 hpFull).trans houtput
  exact ⟨by simpa only [max_eq_left hcost] using out⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct BigOperators NNReal

attribute [local irreducible] realPolynomialSymbolHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree
  polynomialOrbitCoordinates realGradedSymbolPolynomial weightedAdaptedRealChartHom
  HasCommonRefilteredOrbitFactors associatedGradedMap

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {Rad σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag Rad σ}
    {hb : ∀ j, Submodule.span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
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
    {s d f : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s + 1) d}
    {Fmark : NilpotentLieFiltration M (s + 1)} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := Deck) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (Mmodel : RationalFilteredNilmanifold M (s + 1) f)
    (ω : Fin d → ℕ)
    (hD : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (ν : Fin f → ℕ)
    (hF : ∀ j, Fmark.layer j = Submodule.span ℚ (Mmodel.basis '' {i | j ≤ ν i}))
    (hφ : ∀ j, ∀ z ∈ D.filtration.layer j, φ z ∈ Fmark.layer j)

variable {P Mmodel ω hD ν hF hφ}
    {p0 x separation : ℝ} {nGenerators scheduleExponent Cprimitive : ℕ}
    {initialLong : LayerSamplerVariables G I n B → Prop}

local notation "fullBudget" => nativePhysicalTerminalFullBudget
  (s + 1) m Cprimitive scheduleExponent x
local notation "affineBudget" => nativePhysicalTerminalAffineBudget (s + 1) scheduleExponent x
local notation "backendBudget" => allocatedAffineCanonicalBudget s p0 fullBudget
local notation "recursiveBudget" => finiteFreezingRecursiveParameter
  (candidatePrimitivePhysicalBudgetExponent s 1) backendBudget

include hD hF in

theorem OrdinaryLongPhysicalTerminalData.conclusion_of_bounds
    (packet : P.OrdinaryLongPhysicalTerminalData Mmodel ω hD ν hF hφ p0 nGenerators
      initialLong scheduleExponent Cprimitive x separation)
    (hseparation : separation = Real.exp (candidatePrimitiveFreezingCutoff s 1 backendBudget))
    (hσ1 : ∀ j, σ j ≤ 1)
    (Hchart : Fin m → ℝ) (hHchart : ∀ j, 0 ≤ Hchart j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm v‖ ≤ Hchart j * ‖v‖)
    (hsmall : ∀ j, Hchart j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hweight : ∀ y, ‖weight y‖ ≤ Real.exp p0)
    (hscore : Real.exp (-p0) ≤ scoreThreshold)
    (hmass : Real.exp (-p0) ≤
      Real.exp (-((2 * certifiedAffineCenterBudget affineBudget + 3) ^ 3)) * massThreshold)
    (hξ1 : ξ ≤ 1) (ℓ : ℝ≥0) (hℓ : (ℓ : ℝ) ≤ Real.exp p0)
    (hLip : ∀ y, letI := D.metricSpace; LipschitzWith ℓ (observable y))
    (hpositive : ∀ y z, (observable y z).im = 0 ∧
      0 ≤ (observable y z).re ∧ (observable y z).re ≤ 1)
    {e : ℕ}
    (hnet : ∀ accuracy : ℝ, 0 < accuracy → accuracy ≤ 1 → ∃ count : ℕ,
      (count : ℝ) ≤ Real.exp ((p0 + Real.log (1 / accuracy) + e) ^ e) ∧
      ∃ centers : Fin count → integerBox N,
        ∀ y ∈ integerBox N, ∃ i, ∀ z,
          ‖observable y z - observable (centers i).val z‖ ≤ accuracy)
    (outputCost : ℝ)
    (lowerIH : A.DegreeGlobalizationAt (E := Deck) weight s
      (RationalFilteredNilmanifold.refilteredQuotientNetExponent.{0, 0, 0} s 1 e + 2)
      recursiveBudget outputCost)
    (houtput : recursiveBudget ≤ outputCost) :
    Nonempty (P.Conclusion outputCost (Real.exp (-outputCost)) (Real.exp (-outputCost))) := by
  have hD' := hD
  have hF' := hF
  have hmodel := packet.model_filtration
  cases hmodel
  exact P.conclusion_of_nativeCommonPhysicalTerminal_degreeRule Mmodel φ hφ packet.W
    Mmodel.basis ν hF' scheduleExponent Cprimitive x p0
    packet.nonnegative packet.source_geometry packet.marked_geometry packet.marked_basis_height
    packet.mark_height ω hD' packet.generators packet.graded packet.span
    (by simpa only [Fintype.card_fin] using packet.generator_count)
    packet.generator_height packet.variable_count packet.q packet.denominator packet.q_bound
    packet.denominator_pos packet.denominator_bound packet.cost_bound initialLong packet.short
    packet.zero_factors hσ1 Hchart hHchart hchart hsmall hpoly hweight hscore hmass
    packet.surjective hξ1 ℓ hℓ hLip hpositive (fun i j => packet.mark_height j i)
    packet.top_kernel hnet outputCost lowerIH houtput
    (by simpa only [hseparation] using packet.terminal)

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCandidateZeroRestrictedNativeCommonPhysicalTerminal
noncomputable section
namespace OAI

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
theorem exists_zero_restricted_native_common_affine_physical_terminal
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
      (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hs : 0 < s) (hmass : 0 < massThreshold)
    (separation : ℝ)
    (hseparation : certifiedAffineLongSideBound
      (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ separation) :
    let pFull := allocatedCandidateTerminalFullInput s m Cprimitive x
      (preparedFiniteForwardWork scheduleExponent countConstants s x)
      (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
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
    let pAffine := preparedFiniteForwardCumulative scheduleExponent countConstants s x
    let budget := preparedFiniteForwardWork scheduleExponent countConstants s x
    ∃ history ∈ T.level s,
      FullChartControlledFactors Fmark bF ν hF J poly N history.outer.1 history.outer.2
        (preparedFiniteForwardWork scheduleExponent countConstants s x) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K
        (preparedFiniteForwardCumulative scheduleExponent countConstants s x)
        (s * (Fintype.card (Fin qDim) * m)) ∧
      (∀ point ∈ history.K,
        eval₂ point (Fmark.realGradedSymbolPolynomial bF ν hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈
            (fast).toSubmodule.baseChange ℝ) ∧
      Nonempty (P.AffinePhysicalTerminalData bF ν hF hφ W (eQ.baseChange ℝ) lift
        pAffine budget pAffine pFull 4 history separation) := by
  classical
  intro pFull
  obtain ⟨qDim, hdim, eQ, lift, hfast, hsection, hterminal⟩ :=
    P.exists_early_forward_terminal_of_zero_restricted_native_common_factors keep bD ω hD bF ν hF hφ W
      v hv hW pGeometry Rrank Hbr hpGeometry hιGeometry hκGeometry hγGeometry hsamplerGeometry
      hvGeometry scheduleExponent x gainLog stageLog hx hgain hstage Cprimitive Csource
      sourceNative pTest α hSourceNonneg hSourceBound hBaseExponent hphaseExponent hCprimitive
      hGeometryBase hHbr hTagsBase hmEarly hblocksEarly hHbrBase hcost HMap l qNative hHMap hl
      hHMapGeometry hlExp hqNative hentries hbracket initialLong hstageLong hOriginal hτ hξ hσone Cgeo hCgeo hchart hsmall
      hpoly hkept hfrozen hTest hα hdirect hN hRrank hrank
  refine ⟨qDim, hdim, eQ, lift, hfast, hsection, ?_⟩
  intro hηBase hblocks hXEarly hJEarly hNEarly T pAffine budget
  obtain ⟨history, hmem, hcontrol, hcertificate, hterminalFast⟩ := hterminal
  have hA : 1 ≤ scheduleExponent :=
    (by omega : 1 ≤ 2).trans
      ((allocatedCandidateStageBaseExponent_bounds s m Cprimitive).1.trans hBaseExponent)
  have hxcum := le_preparedFiniteForwardCumulative scheduleExponent countConstants s hx hA hs
  have hcum : 0 ≤ pAffine := hx.trans hxcum
  have hwork : 0 ≤ budget := preparedFiniteForwardWork_nonneg scheduleExponent countConstants s hx
  have hfull := allocatedCandidateTerminalFullInput_bounds s m Cprimitive hx hwork hcum
  have hxFull : x ≤ pFull := hfull.2.2.1
  have hpFull : 0 ≤ pFull := hfull.1
  have hGeometryFull : pGeometry ≤ pFull :=
    ((allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.2.trans hGeometryBase).trans hxFull
  have hvarsX : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ x :=
    hsamplerGeometry.trans ((allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.2.trans hGeometryBase)
  have hdenFull := allocatedCandidateTerminalFullInput_denominator_bound s m Cprimitive hx hwork hcum
  have hmassFull := allocatedCandidateTerminalFullInput_mass_bound s m Cprimitive
    (Fintype.card (X ⊕ (Σ j, J j))) (Fintype.card (LayerSamplerVariables G I n B))
    hx hwork hcum hTagsBase hvarsX
  refine ⟨history, hmem, hcontrol, hcertificate, hterminalFast, ?_⟩
  exact P.exists_affinePhysicalTerminalData bF ν hF hφ W (eQ.baseChange ℝ) lift
    pAffine budget pAffine history hfast hcontrol hcertificate hcum
    (hJEarly.trans hxcum) (hblocks.trans hxcum) hpoly hτ hξ hσone
    Cgeo hCgeo hchart (fun j => (hsmall j).trans (by norm_num)) hmass Hbr 4 pFull
    hHbr hpFull (hκGeometry.trans hGeometryFull) (hTagsBase.trans hxFull)
    (hHbrBase.trans (Real.exp_le_exp.mpr hxFull)) hdenFull hbracket
    (hsamplerGeometry.trans hGeometryFull) hmassFull separation hseparation

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedPrimitiveFrontInitialLong
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

theorem allocatedCandidate_initialLong_excluded_bound
    {K : Type*} (side : K → ℝ) (oldKeep : K → Prop)
    {cost initialShortLog : ℝ}
    (hshort : ∀ i, ¬oldKeep i → side i ≤ Real.exp cost) :
    ∀ i, ¬(oldKeep i ∧ Real.exp initialShortLog ≤ side i) →
      side i ≤ Real.exp (max cost initialShortLog) := by
  intro i hi
  by_cases hold : oldKeep i
  · have hside : ¬Real.exp initialShortLog ≤ side i := fun hs => hi ⟨hold, hs⟩
    exact (lt_of_not_ge hside).le.trans
      (Real.exp_le_exp.mpr (le_max_right cost initialShortLog))
  · exact (hshort i hold).trans
      (Real.exp_le_exp.mpr (le_max_left cost initialShortLog))

theorem allocatedCandidate_retainedMass_pos {massLog retainedLoss massH : ℝ}
    (hmass : Real.exp (-massLog) ≤ massH) :
    0 < Real.exp (-retainedLoss) * massH :=
  mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le hmass)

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

namespace AllocatedExternalCandidateSampler.InnerSourceProfile

variable {degree : ℕ} (source : A.InnerSourceProfile degree)

noncomputable abbrev stageKeep (r : ℕ) (i : LayerSamplerVariables G I n B) : Prop :=
  Real.exp (allocatedCandidateStageSlice degree m source.Cprimitive
    (preparedFiniteForwardParameter source.scheduleExponent
      AllocatedExternalCandidateSampler.degreeSourceCountConstants r source.x)) ≤
    (A.sides i : ℝ)

theorem stageKeep_kept :
    ∀ r i, source.stageKeep r i →
      Real.exp (allocatedCandidateStageSlice degree m source.Cprimitive
        (preparedFiniteForwardParameter source.scheduleExponent
          AllocatedExternalCandidateSampler.degreeSourceCountConstants r source.x)) ≤
        (A.sides i : ℝ) :=
  fun _ _ h => h

theorem stageKeep_frozen :
    ∀ r i, ¬source.stageKeep r i →
      (A.sides i : ℝ) ≤
        Real.exp (allocatedCandidateStageSlice degree m source.Cprimitive
          (preparedFiniteForwardParameter source.scheduleExponent
            AllocatedExternalCandidateSampler.degreeSourceCountConstants r source.x)) := by
  intro r i hi
  exact (lt_of_not_ge hi).le

theorem stageKeep_subset_initialLong
    (initialLong : LayerSamplerVariables G I n B → Prop) {initialShortCost : ℝ}
    (hshortCost : initialShortCost ≤ (source.x + source.Cprimitive) ^ source.Cprimitive)
    (hshort : ∀ i, ¬initialLong i → (A.sides i : ℝ) ≤ Real.exp initialShortCost) :
    ∀ r i, source.stageKeep r i → initialLong i := by
  intro r
  exact allocatedCandidateStage_keep_subset_initialLong
    (fun i => (A.sides i : ℝ)) initialLong (source.stageKeep r)
    degree m source.Cprimitive source.scheduleExponent r source.x_nonneg
    hshortCost hshort (source.stageKeep_kept r)

theorem detectionLoss_le_retainedMass {massLog retainedLoss massH : ℝ}
    (hmass : Real.exp (-massLog) ≤ massH)
    (hbudget : retainedLoss + massLog ≤ source.gainLog) :
    ∀ r < degree, source.detectionLoss r ≤
      (9 / 10 : ℝ) * (Real.exp (-retainedLoss) * massH) := by
  have hexp : Real.exp (-source.gainLog) ≤ Real.exp (-retainedLoss) * massH := by
    calc
      _ ≤ Real.exp (-(retainedLoss + massLog)) :=
        Real.exp_le_exp.mpr (neg_le_neg hbudget)
      _ = Real.exp (-retainedLoss) * Real.exp (-massLog) := by
        rw [neg_add, Real.exp_add]
      _ ≤ Real.exp (-retainedLoss) * massH :=
        mul_le_mul_of_nonneg_left hmass (Real.exp_nonneg _)
  have hpos := allocatedCandidate_retainedMass_pos (retainedLoss := retainedLoss) hmass
  intro r hr
  have hloss := source.loss_bound r hr
  linarith only [hloss, hexp, hpos]

theorem detectionLoss_le_spatialNativeMass
    {Pivot : Type*} [Fintype Pivot] {qVertical qCommon massLog massH : ℝ}
    (hmass : Real.exp (-massLog) ≤ massH)
    (hbudget : verticalDecompositionBudget qVertical * (Fintype.card Pivot : ℝ) +
      ((qCommon + 2) ^ 5 + qCommon) + massLog ≤ source.gainLog) :
    ∀ r < degree, source.detectionLoss r ≤
      (9 / 10 : ℝ) * (Real.exp (-(verticalDecompositionBudget qVertical *
        (Fintype.card Pivot : ℝ) + ((qCommon + 2) ^ 5 + qCommon))) * massH) :=
  source.detectionLoss_le_retainedMass hmass hbudget

theorem markHeight_bounds {markBudget : ℝ} (hmark : 0 ≤ markBudget)
    (hmarkInput : markBudget + 1 ≤ source.x) :
    1 ≤ ⌈Real.exp markBudget⌉₊ ∧
      (⌈Real.exp markBudget⌉₊ : ℝ) ≤ Real.exp source.x :=
  ⟨one_le_ceil_exp _,
    (ceil_exp_le_exp_add_one hmark).trans (Real.exp_le_exp.mpr hmarkInput)⟩

end AllocatedExternalCandidateSampler.InnerSourceProfile
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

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
    {f : ℕ} (FmarkNative : RationalFilteredNilmanifold M t f) {φ : L →ₗ⁅ℚ⁆ M}
    {marked : FmarkNative.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem
variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D FmarkNative.filtration φ marked observable weight
      cost massThreshold scoreThreshold)

namespace PrimitiveFrontQuotientData

variable {FmarkNative P} {p : ℝ} {e : ℕ} {source : A.DegreeSourceProfile s p e}
    (data : P.PrimitiveFrontQuotientData FmarkNative source)

theorem retained_nonempty : data.retained.Nonempty := by
  by_contra h
  have hzero : A.law.mass data.retained = 0 := by
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [FiniteProbabilityWeights.mass]
  linarith only [data.mass_pos, hzero]

theorem initialLong_nonempty [Nonempty G] {initialShort : ℝ}
    (hcost : cost < source.inner.x) (hshort : initialShort ≤ source.inner.x)
    (hscale : Real.exp source.inner.x ≤ (S.value : ℝ)) :
    Nonempty {i : LayerSamplerVariables G I n B //
      data.front.keep i ∧ Real.exp initialShort ≤ (A.sides i : ℝ)} := by
  obtain ⟨a, _⟩ := data.retained_nonempty
  let i : LayerSamplerVariables G I n B := .inl (Classical.choice inferInstance)
  have hside : Real.exp source.inner.x ≤ (A.sides i : ℝ) := hscale
  have hkeep : data.front.keep i := by
    by_contra hi
    exact (not_lt_of_ge (data.frozen_side a ⟨i, hi⟩))
      ((Real.exp_lt_exp.mpr hcost).trans_le hside)
  exact ⟨⟨i, hkeep, (Real.exp_le_exp.mpr hshort).trans hside⟩⟩

theorem initialLong_excluded_bound (initialShort : ℝ) :
    ∀ i, ¬(data.front.keep i ∧ Real.exp initialShort ≤ (A.sides i : ℝ)) →
      (A.sides i : ℝ) ≤ Real.exp (max cost initialShort) := by
  obtain ⟨a, _⟩ := data.retained_nonempty
  exact allocatedCandidate_initialLong_excluded_bound (fun i => (A.sides i : ℝ))
    data.front.keep (fun i hi => data.frozen_side a ⟨i, hi⟩)

theorem initialLong_excluded_bound_of_cost_le {initialShort : ℝ}
    (hcost : cost ≤ initialShort) :
    ∀ i, ¬(data.front.keep i ∧ Real.exp initialShort ≤ (A.sides i : ℝ)) →
      (A.sides i : ℝ) ≤ Real.exp initialShort := by
  simpa only [max_eq_right hcost] using data.initialLong_excluded_bound initialShort

end PrimitiveFrontQuotientData
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteNestedAnchorRequiredPower
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedFiniteScheduleAnchorGoodRequired
    (m : ℕ) (Pmaster Plate E B0 Pgood Pprod : ℝ) : ℝ :=
  max
    (max
      (preparedModularGeneralDetectorResources
        (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate).required
      ((max
        (preparedModularGeneralDetectorResources
          (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate).Pproj E +
        preparedCenteredMarginalExponent m) ^ preparedCenteredMarginalExponent m))
    (max (preparedCenteredShortForecastGoodRequired m B0 Pgood)
      ((Pprod + preparedModularGeneralProductivityExponent m) ^
        preparedModularGeneralProductivityExponent m))

theorem preparedFiniteScheduleAnchorGoodRequired_eq
    (m : ℕ) (Pmaster Plate E B0 Pgood Pprod : ℝ) :
    preparedFiniteScheduleAnchorGoodRequired m Pmaster Plate E B0 Pgood Pprod =
      max
        (max
          (preparedModularGeneralDetectorResources
            (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate).required
          ((max
            (preparedModularGeneralDetectorResources
              (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate).Pproj E +
            preparedCenteredMarginalExponent m) ^ preparedCenteredMarginalExponent m))
        (max (preparedCenteredShortForecastGoodRequired m B0 Pgood)
          ((Pprod + preparedModularGeneralProductivityExponent m) ^
            preparedModularGeneralProductivityExponent m)) := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteScheduleAnchorGoodRequired_eq_shortForecast
    (q : ℕ) (Pmaster Plate Econditional Bcert Pgood Pwidth : ℝ) :
    preparedFiniteScheduleAnchorGoodRequired q Pmaster Plate Econditional Bcert Pgood Pwidth =
      preparedShortForecastProductiveRequired q Pmaster Plate Econditional Bcert Pgood Pwidth := rfl

theorem exists_preparedFiniteNestedAnchorRequired_power_budget (q inputPower : ℕ) :
    ∃ outputPower : ℕ, 2 ≤ outputPower ∧ ∀ {B : ℝ}, 2 ≤ B →
      ∀ (M nX : ℕ) {pRadius Pscale Pseed Qw gainLog Vlog Pmaster Plate Econditional : ℝ},
      (M : ℝ) ≤ (B + 2) ^ inputPower →
      (nX : ℝ) ≤ (B + 2) ^ inputPower →
      pRadius ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Pscale ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Pseed ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Qw ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      gainLog ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Vlog ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Econditional ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      0 ≤ Pmaster → Pmaster ≤ Plate → Plate ≤ (B + 2) ^ inputPower →
      let baseB0 := preparedUniformDegreeProductiveCertificateBudget
        M nX pRadius Pscale Pseed Qw (gainLog + 8) Vlog
      let Pwidth := 4 * (Plate + 8) ^ 2
      let Bcert := preparedForecastGoodCertificateBudget baseB0 B Pwidth gainLog Vlog
      let Pgood := preparedForecastGoodAnalyticBudget (preparedCenteredShortForecastSpatialExponent q)
        baseB0 B Pwidth gainLog Vlog
      preparedFiniteScheduleAnchorGoodRequired q Pmaster Plate Econditional Bcert Pgood Pwidth ≤
        (B + 2) ^ outputPower := by
  let envelope : Polynomial ℕ := Polynomial.X + 9 + 8 * (Polynomial.X + 2) ^ inputPower
  obtain ⟨inflatedPower, _, hEnvelope⟩ := exists_natPolynomial_fixed_power_budget envelope
  obtain ⟨outputPower, houtputPower, hRequired⟩ :=
    exists_preparedShortForecastConstructedRequired_power_budget q inflatedPower
  refine ⟨outputPower, houtputPower, ?_⟩
  intro B hB M nX pRadius Pscale Pseed Qw gainLog Vlog Pmaster Plate Econditional
    hM hnX hRadius hScale hSeed hQw hGain hV hE hMaster hLate hPlate
    baseB0 Pwidth Bcert Pgood
  let inputBound := (B + 2) ^ inputPower
  have hB0 : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 2).trans hB
  have hInput0 : 0 ≤ inputBound := pow_nonneg (by linarith only [hB0]) _
  have hEnvelopeReal : B + 9 + 8 * inputBound ≤ (B + 2) ^ inflatedPower := by
    simpa [envelope, inputBound, Polynomial.eval₂_pow] using hEnvelope B hB0
  have hInflated : inputBound ≤ (B + 2) ^ inflatedPower :=
    (by linarith only [hB0, hInput0] : inputBound ≤ B + 9 + 8 * inputBound).trans
      hEnvelopeReal
  have hChart : B ≤ (B + 2) ^ inflatedPower :=
    (by linarith only [hInput0] : B ≤ B + 9 + 8 * inputBound).trans hEnvelopeReal
  have hBase0 : 0 ≤ baseB0 := by
    dsimp only [baseB0, preparedUniformDegreeProductiveCertificateBudget]
    have := hRadius.1
    have := hScale.1
    have := hSeed.1
    have := hQw.1
    have := hGain.1
    have := hV.1
    positivity
  have hBase : baseB0 ≤ (B + 2) ^ inflatedPower := by
    apply le_trans _ hEnvelopeReal
    dsimp only [baseB0, preparedUniformDegreeProductiveCertificateBudget]
    change 1 + (M : ℝ) + nX + pRadius + Pscale + Pseed + Qw + (gainLog + 8) + Vlog ≤
      B + 9 + 8 * inputBound
    linarith only [hB0, hM, hnX, hRadius.2, hScale.2, hSeed.2, hQw.2, hGain.2, hV.2]
  exact hRequired B hB Pmaster Plate Econditional baseB0 B gainLog Vlog
    hMaster hLate (hPlate.trans hInflated)
    ⟨hE.1, hE.2.trans hInflated⟩ ⟨hBase0, hBase⟩ ⟨hB0, hChart⟩
    ⟨hGain.1, hGain.2.trans hInflated⟩ ⟨hV.1, hV.2.trans hInflated⟩

set_option maxHeartbeats 950000 in
theorem exists_preparedFiniteNestedAnchorScalars_power_budget (q inputPower : ℕ) :
    ∃ outputPower : ℕ, 2 ≤ outputPower ∧ ∀ {B : ℝ}, 2 ≤ B →
      ∀ (M nX : ℕ) {pRadius Pscale Pseed Qw gainLog Vlog Pmaster Plate Econditional : ℝ},
      (M : ℝ) ≤ (B + 2) ^ inputPower →
      (nX : ℝ) ≤ (B + 2) ^ inputPower →
      pRadius ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Pscale ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Pseed ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Qw ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      gainLog ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Vlog ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      Econditional ∈ Set.Icc 0 ((B + 2) ^ inputPower) →
      0 ≤ Pmaster → Pmaster ≤ Plate → Plate ≤ (B + 2) ^ inputPower →
      let baseB0 := preparedUniformDegreeProductiveCertificateBudget
        M nX pRadius Pscale Pseed Qw (gainLog + 8) Vlog
      let Pwidth := 4 * (Plate + 8) ^ 2
      let Bcert := preparedForecastGoodCertificateBudget baseB0 B Pwidth gainLog Vlog
      let Pgood := preparedForecastGoodAnalyticBudget (preparedCenteredShortForecastSpatialExponent q)
        baseB0 B Pwidth gainLog Vlog
      baseB0 ∈ Set.Icc 0 ((B + 2) ^ outputPower) ∧
      Pwidth ∈ Set.Icc 0 ((B + 2) ^ outputPower) ∧
      Bcert ∈ Set.Icc 0 ((B + 2) ^ outputPower) ∧
      Pgood ∈ Set.Icc 0 ((B + 2) ^ outputPower) ∧
      preparedFiniteScheduleAnchorGoodRequired q Pmaster Plate Econditional Bcert Pgood Pwidth ≤
        (B + 2) ^ outputPower := by
  obtain ⟨goodPower, _, hGood⟩ :=
    exists_preparedForecastGoodBudgets_bound (preparedCenteredShortForecastSpatialExponent q)
  let U : Polynomial ℕ := (Polynomial.X + 2) ^ inputPower
  let T : Polynomial ℕ := Polynomial.X + 9 + 8 * U + 4 * (U + 8) ^ 2
  let envelope : Polynomial ℕ := T + (T + Polynomial.C goodPower) ^ goodPower
  obtain ⟨scalarPower, hscalarPower, hEnvelope⟩ := exists_natPolynomial_fixed_power_budget envelope
  obtain ⟨anchorPower, _, hAnchor⟩ := exists_preparedFiniteNestedAnchorRequired_power_budget q inputPower
  refine ⟨max scalarPower anchorPower, hscalarPower.trans (le_max_left _ _), ?_⟩
  intro B hB M nX pRadius Pscale Pseed Qw gainLog Vlog Pmaster Plate Econditional
    hM hnX hRadius hScale hSeed hQw hGain hV hE hMaster hLate hPlate
    baseB0 Pwidth Bcert Pgood
  let inputBound := (B + 2) ^ inputPower
  let commonBound := B + 9 + 8 * inputBound + 4 * (inputBound + 8) ^ 2
  have hB0 : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 2).trans hB
  have hInput0 : 0 ≤ inputBound := pow_nonneg (by linarith only [hB0]) _
  have hSquare0 : 0 ≤ 4 * (inputBound + 8) ^ 2 := by positivity
  have hInputCommon : inputBound ≤ commonBound := by
    dsimp only [commonBound]
    linarith only [hB0, hInput0, hSquare0]
  have hCommon0 : 0 ≤ commonBound := hInput0.trans hInputCommon
  have hChartCommon : B ≤ commonBound := by
    dsimp only [commonBound]
    linarith only [hInput0, hSquare0]
  have hBase0 : 0 ≤ baseB0 := by
    dsimp only [baseB0, preparedUniformDegreeProductiveCertificateBudget]
    have := hRadius.1
    have := hScale.1
    have := hSeed.1
    have := hQw.1
    have := hGain.1
    have := hV.1
    positivity
  have hBaseCommon : baseB0 ≤ commonBound := by
    dsimp only [baseB0, preparedUniformDegreeProductiveCertificateBudget, commonBound]
    linarith only [hB0, hSquare0, hM, hnX, hRadius.2, hScale.2, hSeed.2,
      hQw.2, hGain.2, hV.2]
  have hWidth0 : 0 ≤ Pwidth := by dsimp only [Pwidth]; positivity
  have hPlate0 : 0 ≤ Plate := hMaster.trans hLate
  have hWidthCommon : Pwidth ≤ commonBound := by
    have hWidthUpper : Pwidth ≤ 4 * (inputBound + 8) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [hPlate0]) (add_le_add hPlate le_rfl) 2)
        (by norm_num)
    apply hWidthUpper.trans
    dsimp only [commonBound]
    linarith only [hB0, hInput0]
  have hGoodBounds := hGood hCommon0 ⟨hBase0, hBaseCommon⟩ ⟨hB0, hChartCommon⟩
    ⟨hWidth0, hWidthCommon⟩ ⟨hGain.1, hGain.2.trans hInputCommon⟩
    ⟨hV.1, hV.2.trans hInputCommon⟩
  have hEnvelopeReal : commonBound + (commonBound + goodPower) ^ goodPower ≤
      (B + 2) ^ scalarPower := by
    simpa [envelope, T, U, commonBound, inputBound, Polynomial.eval₂_pow] using hEnvelope B hB0
  have hGoodPower0 : 0 ≤ (commonBound + goodPower) ^ goodPower := by positivity
  have hCommonBound : commonBound ≤ (B + 2) ^ scalarPower :=
    (le_add_of_nonneg_right hGoodPower0).trans hEnvelopeReal
  have hGoodPowerBound : (commonBound + goodPower) ^ goodPower ≤ (B + 2) ^ scalarPower :=
    (le_add_of_nonneg_left hCommon0).trans hEnvelopeReal
  have hScalarFinal : (B + 2) ^ scalarPower ≤ (B + 2) ^ max scalarPower anchorPower :=
    pow_le_pow_right₀ (by linarith only [hB]) (le_max_left _ _)
  have hAnchorFinal : (B + 2) ^ anchorPower ≤ (B + 2) ^ max scalarPower anchorPower :=
    pow_le_pow_right₀ (by linarith only [hB]) (le_max_right _ _)
  refine ⟨⟨hBase0, hBaseCommon.trans (hCommonBound.trans hScalarFinal)⟩,
    ⟨hWidth0, hWidthCommon.trans (hCommonBound.trans hScalarFinal)⟩,
    ⟨hGoodBounds.1.1, hGoodBounds.1.2.trans (hGoodPowerBound.trans hScalarFinal)⟩,
    ⟨hGoodBounds.2.1, hGoodBounds.2.2.trans (hGoodPowerBound.trans hScalarFinal)⟩, ?_⟩
  exact (hAnchor hB M nX hM hnX hRadius hScale hSeed hQw hGain hV hE hMaster hLate hPlate).trans
    hAnchorFinal

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateSpatialNativeOrdinaryTerminal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit
  weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree realGradedSymbolPolynomial

noncomputable section

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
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

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type} {Pivot : Type} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Fmark φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

    (keepLong : LayerSamplerVariables G I n B → Prop)
    (H : Finset A.Path)
    (sourceCenter : ∀ j, U j)
    (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
    (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
    (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (scoreThreshold : ℝ)
    (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)

variable {α : Type} [Fintype α]
    (e : Basis α ℚ (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))
    (ω : α → ℕ)
    (hF : ∀ k, (optionProduct D (fun j => (F.native j).model)).filtration.layer k =
      Submodule.span ℚ (e '' {i | k ≤ ω i}))
    (js : List Pivot)
    {dQ : ℕ}
    (Q : RationalFilteredNilmanifold (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) s dQ)
    (hQ : Q.filtration = D.filtration.pivotQuotientFiltration φ F.η js)
    (hker : ∀ x ∈ D.filtration.pivotAnnihilatorIdeal φ F.η js, φ x = 0)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) g)) =
        observable x (QuotientGroup.mk g))
    (adapted : (optionProduct Q (fun j => (F.native j).model)).AdaptedModelData)

local notation "countConstants" => (fun n => fullChartStageCountConstant (n + 1) 254)

def ActualAdaptedPivotQuotientLongPhysicalTerminal
    {κ : Type} [Fintype κ]
    (bMark : Basis κ ℚ (∀ i : Option Pivot, optionLieSpace LM (fun j => (F.native j).L) i))
    (ν : κ → ℕ)
    (hMark : ∀ k, (NilpotentLieFiltration.pi (optionFiltrations Fmark (fun j => ((fun j => (F.native j).model) j).filtration))).layer k = Submodule.span ℚ (bMark '' {i | k ≤ ν i}))
    (hmarkΦ : ∀ k, ∀ z ∈ (adapted.model.filtration).layer k, (optionMarkedLieMap (L := fun j => (F.native j).L) (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker)) z ∈ (NilpotentLieFiltration.pi (optionFiltrations Fmark (fun j => ((fun j => (F.native j).model) j).filtration))).layer k)
    (scheduleExponent Cprimitive : ℕ) (x separation qVertical qCommon pProj : ℝ) : Prop :=
  ∃ (retained : Finset A.Path) (hsub : retained ⊆ H)
    (hmass : Real.exp (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
      ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass H ≤ A.law.mass retained),
    0 < A.law.mass retained ∧
    ∃ (theta : ∀ j, (F.native j).L →ₗ[ℚ] ℚ)
      (W : LieSubalgebra ℚ (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
      (v : Fin (Fintype.card α) →
        (optionProduct D (fun j => (F.native j).model)).filtration.AssociatedGraded)
      (den : ℕ),
      Submodule.span ℚ (Set.range v) = W.toSubmodule ∧
      BasisGradedSubmodule
        ((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis e ω hF)
        ω W.toSubmodule ∧
      (∀ i k, rationalLogHeight
        (((optionProduct D (fun j => (F.native j).model)).filtration.associatedGradedBasis
          e ω hF).repr (v i) k) ≤ qCommon) ∧
      (∀ j x, x ∈ (optionProduct D (fun j => (F.native j).model)).filtration.realGradedRefiltrationLayer W s →
        realifyFunctional ((pairFrequency (F.η j) (theta j)).comp
          (optionPairProjection j).toLinearMap) x = 0) ∧
      0 < den ∧ (den : ℝ) ≤ Real.exp qCommon ∧
      let source := F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
        scoreThreshold hscore retained hsub hmass
      let target := (source.withKeep keep (fun _ => rfl)).adaptedOptionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ hker descended hrecovery adapted
      let F₀ := (optionProduct D (fun j => (F.native j).model)).filtration
      let FQ := adapted.model.filtration
      let ψ := optionMarkedLieMap (L := fun j => (F.native j).L)
        (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js))
      let hψ := D.optionQuotientMap_mem_layer
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ (fun j => (F.native j).model)
      let V := W.map (F₀.associatedGradedMap FQ ψ hψ)
      let vQ := F₀.gradedImageSpanningFamily FQ ψ hψ v
      ∃ denQ : ℕ, 0 < denQ ∧ (denQ : ℝ) ≤ Real.exp ((pProj + 2) ^ 4) ∧ den ∣ denQ ∧
        Submodule.span ℚ (Set.range vQ) = V.toSubmodule ∧
        BasisGradedSubmodule
          (FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers)
          adapted.weight V.toSubmodule ∧
        (∀ a i, rationalLogHeight
          ((FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers).repr
            (vQ a) i) ≤ (pProj + 2) ^ 4) ∧
        (∀ z : target.productive,
          FQ.HasCommonRefilteredOrbitFactors adapted.model.basis adapted.weight adapted.model_layers
            (fun i : {i // keepLong i} => (A.sides i.val : ℝ)) ((pProj + 2) ^ 3 + qCommon) denQ V
            (FQ.weightedAdaptedRealChartHom
              (fun _ : {i // keep i} => 1) (fun _ : {i // keepLong i} => 1)
              ((target.chart z).axisPolynomial keepLong (fun _ => 0))
              ((target.chart z).axisPolynomial_support keepLong (fun _ => 0))
              (FQ.realification.polynomialOrbitCoordinates (fun _ => 1)
                (target.candidate z).orbit))) ∧
        (∀ x ∈ FQ.gradedRefiltrationLayer V s,
          optionMarkedLieMap (L := fun j => (F.native j).L)
            (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker) x = 0 →
          x = 0) ∧
        (∀ (Gmark : NilpotentLieFiltration
            (∀ i : Option Pivot, optionLieSpace LM (fun j => (F.native j).L) i) s)
          (hmarked : ∀ k, ∀ x ∈ FQ.layer k,
            optionMarkedLieMap (L := fun j => (F.native j).L)
              (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker) x ∈
                Gmark.layer k),
          ∀ a ∈ V,
            basisGradeProjection
              (FQ.associatedGradedBasis adapted.model.basis adapted.weight adapted.model_layers)
              adapted.weight s a = a →
            FQ.associatedGradedMap Gmark
              (optionMarkedLieMap (L := fun j => (F.native j).L)
                (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker))
              hmarked a = 0 → a = 0) ∧
        target.NativeCommonPhysicalTerminal bMark ν hMark hmarkΦ V
          scheduleExponent Cprimitive x separation

set_option maxHeartbeats 950000 in
theorem ActualAdaptedPivotQuotientLongFactors.exists_affine_physical_terminal
    {qVertical qCommon pProj : ℝ}
    (hproduced : F.ActualAdaptedPivotQuotientLongFactors keepLong H sourceCenter hpath hcenter hfrozen
      observable weight scoreThreshold hscore e ω hF js Q hQ hker descended hrecovery adapted
      qVertical qCommon pProj)
    (stageKeep : ℕ → LayerSamplerVariables G I n B → Prop)
    (hstageLong : ∀ r < s, ∀ i, stageKeep r i → keepLong i)
    {κ : Type} [Fintype κ]
    (bMark : Basis κ ℚ (∀ i : Option Pivot, optionLieSpace LM (fun j => (F.native j).L) i))
    (ν : κ → ℕ)
    (hMark : ∀ k, (NilpotentLieFiltration.pi (optionFiltrations Fmark (fun j => ((fun j => (F.native j).model) j).filtration))).layer k = Submodule.span ℚ (bMark '' {i | k ≤ ν i}))
    (hmarkΦ : ∀ k, ∀ z ∈ (adapted.model.filtration).layer k, (optionMarkedLieMap (L := fun j => (F.native j).L) (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker)) z ∈ (NilpotentLieFiltration.pi (optionFiltrations Fmark (fun j => ((fun j => (F.native j).model) j).filtration))).layer k)
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) adapted.weight)]
    [Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1) ν)]
    [∀ r, Fintype (SymbolBasisIndex
      (fun _ : {i : LayerSamplerVariables G I n B // stageKeep r i} => 1) adapted.weight)]
    [∀ r, Fintype (SymbolBasisIndex
      (fun _ : {i : LayerSamplerVariables G I n B // stageKeep r i} => 1) ν)]
    [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
    (pGeometry Rrank : ℝ) (Hbr : ℕ)
    (hpGeometry : 0 ≤ pGeometry)
    (hSourceGeometry : (finrank ℚ (∀ i : Option Pivot,
      optionLieSpace (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (fun j => (F.native j).L) i) : ℝ) ≤ pGeometry)
    (hMarkedGeometry : (Fintype.card κ : ℝ) ≤ pGeometry)
    (hGeneratorGeometry : (Fintype.card α : ℝ) ≤ pGeometry)
    (hSamplerGeometry : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pGeometry)
    (hQuotientGeometry : (pProj + 2) ^ 4 ≤ pGeometry)
    (scheduleExponent : ℕ) (x gainLog stageLog : ℝ)
    (hx : 0 ≤ x) (hgain : gainLog ∈ Set.Icc 0 x) (hstage : stageLog ∈ Set.Icc 0 x)
    (Cprimitive Csource : ℕ) (sourceNative pTest detectionLoss : ℕ → ℝ)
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
    (HMap : ℕ) (hHMap : 1 ≤ HMap)
    (hHMapGeometry : (HMap : ℝ) ≤ Real.exp pGeometry)
    (hNativeBase : (pProj + 2) ^ 3 + qCommon ≤ (x + Cprimitive) ^ Cprimitive)
    (hentries : ∀ i j, RationalHeightLE (bMark.repr ((optionMarkedLieMap (L := fun j => (F.native j).L) (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker)) (adapted.model.basis j)) i) HMap)
    (hbracket : ∀ i j z, RationalHeightLE (bMark.repr ⁅bMark i, bMark j⁆ z) Hbr)
    (hkept : ∀ r, ∀ i, stageKeep r i → Real.exp (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x)) ≤ (A.sides i : ℝ))
    (hfrozenStage : ∀ r, ∀ i, ¬stageKeep r i → (A.sides i : ℝ) ≤ Real.exp
      (allocatedCandidateStageSlice s m Cprimitive
        (preparedFiniteForwardParameter scheduleExponent countConstants r x)))
    (hTest : ∀ r < s, OrdinaryPolynomialPhase.budget r ≤ pTest r)
    (hDetectionLoss : ∀ r < s, detectionLoss r ≤ (9 / 10 : ℝ) *
      (Real.exp (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
        ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass H))
    (hdirect : ∀ r < s, A.NativeDetection r (allocatedCandidateStageSlice s m Cprimitive
      (preparedFiniteForwardParameter scheduleExponent countConstants r x))
      (pTest r) (sourceNative r) (detectionLoss r))
    (hN : ∀ i, Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ (N i : ℝ))
    (hRrank : Real.exp (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hs : 0 < s) (separation : ℝ)
    (hseparation : certifiedAffineLongSideBound
      (preparedFiniteForwardCumulative scheduleExponent countConstants s x) ≤ separation) :
    F.ActualAdaptedPivotQuotientLongPhysicalTerminal keepLong H sourceCenter hpath hcenter hfrozen
      observable weight scoreThreshold hscore e ω hF js Q hQ hker descended hrecovery adapted
      bMark ν hMark hmarkΦ scheduleExponent Cprimitive x separation qVertical qCommon pProj := by
  classical
  obtain ⟨retained, hsub, hmass, hpos, theta, W, v, den, hv, hW, hvH, hzero,
    hden, hdenBound, denQ, hdenQ, hdenQBound, hdiv, hvQ, hWQ, hvQH, hfactorQ,
    htop, hgradedTop⟩ := hproduced
  let source := F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
    scoreThreshold hscore retained hsub hmass
  let target := (source.withKeep keep (fun _ => rfl)).adaptedOptionQuotient
    (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit) (D.filtration.pivotAnnihilatorIdeal φ F.η js)
    (by rw [D.filtration.terminal]; exact bot_le) Q hQ hker descended hrecovery adapted
  let V := W.map (((optionProduct D (fun j => (F.native j).model)).filtration).associatedGradedMap (adapted.model.filtration) (optionMarkedLieMap (L := fun j => (F.native j).L) (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js))) (D.optionQuotientMap_mem_layer (D.filtration.pivotAnnihilatorIdeal φ F.η js) (by rw [D.filtration.terminal]; exact bot_le) Q hQ (fun j => (F.native j).model)))
  let vQ := ((optionProduct D (fun j => (F.native j).model)).filtration).gradedImageSpanningFamily (adapted.model.filtration) (optionMarkedLieMap (L := fun j => (F.native j).L) (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js))) (D.optionQuotientMap_mem_layer (D.filtration.pivotAnnihilatorIdeal φ F.η js) (by rw [D.filtration.terminal]; exact bot_le) Q hQ (fun j => (F.native j).model)) v
  have hpGeometryX : pGeometry ≤ x :=
    (allocatedCandidateCommonFastBudget_bounds s hpGeometry).2.2.trans hGeometryBase
  have hprimitive : x ≤ (x + Cprimitive) ^ Cprimitive := by
    have hC : (1 : ℝ) ≤ Cprimitive := by exact_mod_cast hCprimitive
    have hbase : 1 ≤ x + Cprimitive := by linarith
    exact (le_add_of_nonneg_right (Nat.cast_nonneg Cprimitive)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hbase hCprimitive)
  have hdenQBase : (denQ : ℝ) ≤ Real.exp ((x + Cprimitive) ^ Cprimitive) :=
    hdenQBound.trans (Real.exp_le_exp.mpr
      ((hQuotientGeometry.trans hpGeometryX).trans hprimitive))
  have hOriginal (z : target.productive) :
      (adapted.model.filtration).HasCommonRefilteredOrbitFactors adapted.model.basis adapted.weight adapted.model_layers
        (fun i : {i : LayerSamplerVariables G I n B // keepLong i} => (A.sides i.val : ℝ))
        ((pProj + 2) ^ 3 + qCommon) denQ V
        ((adapted.model.filtration).weightedAdaptedRealChartHom
          (fun _ : (target.chart z).Variables => 1)
          (fun _ : {i : LayerSamplerVariables G I n B // keepLong i} => 1)
          ((target.chart z).axisPolynomial keepLong (fun _ => 0))
          ((target.chart z).axisPolynomial_support keepLong (fun _ => 0))
          ((adapted.model.filtration).realification.polynomialOrbitCoordinates
            (fun _ => 1) (target.candidate z).orbit)) :=
    hfactorQ z
  have hselectedMass : 0 < Real.exp
      (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
        ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass H := by
    apply mul_pos (Real.exp_pos _)
    apply hpos.trans_le
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => A.law.nonneg a)
  have ht := target.exists_zero_restricted_native_common_affine_physical_terminal stageKeep
    adapted.model.basis adapted.weight adapted.model_layers bMark ν hMark hmarkΦ V
    vQ hvQ hWQ pGeometry Rrank Hbr hpGeometry
    (by simpa only [Fintype.card_fin] using hSourceGeometry) hMarkedGeometry
    (by simpa only [Fintype.card_fin] using hGeneratorGeometry) hSamplerGeometry
    (fun a i => (hvQH a i).trans hQuotientGeometry)
    scheduleExponent x gainLog stageLog hx hgain hstage Cprimitive Csource
    sourceNative pTest detectionLoss hSourceNonneg hSourceBound hBaseExponent hphaseExponent
    hCprimitive hGeometryBase hHbr hTagsBase hmEarly hblocksEarly hHbrBase hcost
    HMap denQ ((pProj + 2) ^ 3 + qCommon) hHMap hdenQ hHMapGeometry hdenQBase
    hNativeBase hentries hbracket keepLong hstageLong hOriginal F.hτ1 F.hξ F.hσ1 F.Cgeo F.hCgeo F.hchart F.hsmall
    F.hpoly hkept hfrozenStage hTest hDetectionLoss hdirect hN hRrank hrank
    hs hselectedMass separation hseparation
  obtain ⟨qDim, hdim, eQ, lift, hfast, hsection, hterminal⟩ := ht
  refine ⟨retained, hsub, hmass, hpos, theta, W, v, den, hv, hW, hvH, hzero,
    hden, hdenBound, denQ, hdenQ, hdenQBound, hdiv, hvQ, hWQ, hvQH, hfactorQ,
    htop, hgradedTop, ?_⟩
  have hηBase : (Fintype.card (Fin qDim) : ℝ) ≤ x := by
    simpa only [Fintype.card_fin] using
      (Nat.cast_le.mpr hdim).trans (hMarkedGeometry.trans hpGeometryX)
  have hblocks : ((s * (Fintype.card (Fin qDim) * m) : ℕ) : ℝ) ≤ x := by
    simpa only [Fintype.card_fin] using
      (Nat.cast_le.mpr (Nat.mul_le_mul_left s (Nat.mul_le_mul_right m hdim))).trans hblocksEarly
  have hXEarly : (Fintype.card X : ℝ) ≤ x := by
    have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
      simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hsum
  have hJEarly : (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
    have hsum : (Fintype.card X : ℝ) + (Fintype.card (Σ j, J j) : ℝ) ≤ x := by
      simpa only [Fintype.card_sum, Nat.cast_add] using hTagsBase
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsum
  have hNEarly : ∀ i, 1 ≤ N i := by
    intro i
    have hpositive : 0 < N i := by exact_mod_cast ((Real.exp_pos _).trans_le (hN i))
    exact Nat.succ_le_iff.mpr hpositive
  refine ⟨qDim, hdim, eQ, lift, hfast, hsection, hx, hXEarly, hmEarly, hJEarly,
    hηBase, hblocks, hNEarly, ?_⟩
  dsimp only at hterminal ⊢
  exact hterminal

end AllocatedExternalCandidateSpatialNativeFamily

end

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit
  weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree realGradedSymbolPolynomial

noncomputable section

set_option maxHeartbeats 1800000 in
theorem exists_allocatedExternalCandidateSpatialNativeFamily_actual_physical_terminal
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ Cgeometry C Cbasis K T : ℕ, 2 ≤ Cgeometry ∧ 2 ≤ C ∧ 2 ≤ Cbasis ∧ 2 ≤ K ∧ 2 ≤ T ∧
    ∀ {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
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

    {Deck : Fin m → Type} {Pivot : Type} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {dMark : ℕ} {Mmark : RationalFilteredNilmanifold LM s dMark} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Mmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Mmark.filtration φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip),
    ∀ {qVertical : ℝ}, pNative ≤ qVertical → pLocal + r + 1 ≤ qVertical →
      verticalDecompositionBudget qVertical ≤ p →
      r + verticalDecompositionBudget qVertical + 2 ≤ p →
    ∀ (H : Finset A.Path), 0 < A.law.mass H →
      (∀ a ∈ H, ∀ j, Real.exp (-r) ≤ ‖F.correlation a j‖) →
    ∀ (pGeometry : ℝ), 2 ≤ pGeometry → D.GeometryComplexityLE pGeometry →
      Mmark.GeometryComplexityLE pGeometry →
      ∀ (hφ : ∀ k, ∀ z ∈ D.filtration.layer k, φ z ∈ Mmark.filtration.layer k),
      (∀ i j, rationalLogHeight (Mmark.basis.repr (φ (D.basis j)) i) ≤ pGeometry) →
      pNative ≤ pGeometry → (Fintype.card Pivot : ℝ) ≤ pGeometry →
    ∀ (js : List Pivot) {dQ : ℕ}
      (Q : RationalFilteredNilmanifold
        (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) s dQ)
      (hQ : Q.filtration = D.filtration.pivotQuotientFiltration φ F.η js)
      (hker : ∀ x ∈ D.filtration.pivotAnnihilatorIdeal φ F.η js, φ x = 0),
      Q.GeometryComplexityLE pGeometry →
      (∀ i j, rationalLogHeight
        (Q.basis.repr (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)
          (D.basis j)) i) ≤ pGeometry) →
      let pGeo := (pGeometry + 2) ^ 2
      let jointGeo := (pGeometry + 3) ^ 2
      let adaptedBudget := (jointGeo + 2) ^ Cgeometry
      let bnd := adaptedBudget + (pGeo + 3) ^ 5 + pGeo + jointGeo + pGeometry + p + 2
      let localCost := allocatedFrozenTaggedPairBudget s C Cbasis pGeo p
      let jointCost := allocatedFrozenTaggedFamilyInputBudget bnd localCost
      let P := jointCost + (jointCost + K) ^ K
      let initialShortLog := max ((p + 2 + C) ^ C + 7 * p + 22) ((P + 2) ^ T)
      let keepLong := fun i => keep i ∧ Real.exp initialShortLog ≤ (A.sides i : ℝ)
    ∀ [Nonempty {i // keepLong i}],
      let qCommon := (P + 2) ^ T + (((P + 2) ^ 2 + 2) ^ 63 + 1) + P + 1
      let pProj := max qCommon 0 + adaptedBudget + 1
      let markInput := nativeOptionFixedSourceQuotientMarkInput pGeometry
      let markBudget := (markInput + 2) ^ nativeOptionFixedSourceMarkExponent.{0, 0}
      let pTerminal := (pProj + 2) ^ 4 + markInput + markBudget + jointGeo +
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2
    ∀ (source : A.InnerSourceProfile s)
      (_hFastInput : allocatedCandidateCommonFastBudget s pTerminal ≤ source.x)
      (_hblocks : (s : ℝ) * (markInput * m) ≤ source.x)
      (_hShortInput : max cost initialShortLog ≤ (source.x + source.Cprimitive) ^ source.Cprimitive)
      (_hNativeInput : (pProj + 2) ^ 3 + qCommon ≤
        (source.x + source.Cprimitive) ^ source.Cprimitive)
      (massLog : ℝ) (hmass : Real.exp (-massLog) ≤ A.law.mass H)
      (_hMassInput : verticalDecompositionBudget qVertical * (Fintype.card Pivot : ℝ) +
        ((qCommon + 2) ^ 5 + qCommon) + massLog ≤ source.gainLog)
      (separation : ℝ)
      (_hseparation : certifiedAffineLongSideBound
        (preparedFiniteForwardCumulative source.scheduleExponent
          AllocatedExternalCandidateSampler.degreeSourceCountConstants s source.x) ≤ separation)
      [∀ r, TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
      [∀ r, IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
      [∀ r, ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
      [∀ r, T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
      (sourceCenter : ∀ j, U j)
      (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
      (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
      (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
      (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
      (scoreThreshold : ℝ)
      (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)
      (descended : (X → ℤ) → Q.Space → ℂ)
      (hrecovery : ∀ x (g : D.RealGroup),
        descended x (QuotientGroup.mk
          (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := Q.filtration.lowerCentralSeries_eq_bot)
            (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) g)) =
          observable x (QuotientGroup.mk g)),
      ∃ geometry : (optionProduct D (fun j => (F.native j).model)).AdaptedMapGeometryData
          (optionProduct Q (fun j => (F.native j).model))
          (optionMarkedLieMap (L := fun j => (F.native j).L)
            (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)))
          jointGeo adaptedBudget,
      ∃ markGeometry : (optionProduct Q (fun j => (F.native j).model)).FixedSourceAdaptedMarkGeometryData
          (optionProduct Mmark (fun j => (F.native j).model)) geometry.target
          (optionMarkedLieMap (L := fun j => (F.native j).L)
            (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker))
          markInput markBudget,
      let hmarkΦ := D.nativeOptionFixedSourceQuotientMark_mem_layer Mmark
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ
        (fun j => (F.native j).model) φ hker hφ geometry.target
      let hMark : ∀ k, (NilpotentLieFiltration.pi (optionFiltrations Mmark.filtration
          (fun j => (F.native j).model.filtration))).layer k =
          Submodule.span ℚ (markGeometry.target.basis '' {i | k ≤ markGeometry.target.weight i}) := by
        intro k
        exact Mmark.optionAdaptedModel_layers (fun j => (F.native j).model) markGeometry.target k
      F.ActualAdaptedPivotQuotientLongPhysicalTerminal keepLong H sourceCenter hpath hcenter hfrozen
        observable weight scoreThreshold hscore geometry.source.basis geometry.source.weight
        geometry.source.layers js Q hQ hker descended hrecovery geometry.target
        markGeometry.target.basis markGeometry.target.weight hMark hmarkΦ
        source.scheduleExponent source.Cprimitive source.x separation qVertical qCommon pProj := by
  obtain ⟨Cgeometry, C, Cbasis, K, T, hCgeometry, hC, hCbasis, hK, hT, hfactor⟩ :=
    exists_allocatedExternalCandidateSpatialNativeFamily_native_long_geometry_factors s hs
  refine ⟨Cgeometry, C, Cbasis, K, T, hCgeometry, hC, hCbasis, hK, hT, ?_⟩
  intro m G X _ _ I J _ _ n B _ U b R σ S hb o hR hσ N poly hm τ ξ stride cells center
    _ A Deck Pivot _ LG LM _ _ _ _ _ _ _ _ d₀ D dMark Mmark φ marked
    keep cost p pLocal pNative r periodCap coverCap Lip F
    qVertical hpq hprecision hfrequency hbudget H hH hcorr
    pGeometry hpGeometry hD hMmark hφ hmark hpNative hPivot js dQ Q hQ hker hQGeometry hmap
    pGeo jointGeo adaptedBudget bnd localCost jointCost P initialShortLog keepLong _ qCommon pProj
    markInput markBudget pTerminal source hFastInput hblocks hShortInput hNativeInput
    massLog hmass hMassInput separation hseparation _ _ _ _
    sourceCenter hpath hcenter hfrozen observable weight scoreThreshold hscore descended hrecovery
  classical
  have hpGeometry0 : 0 ≤ pGeometry := (by norm_num : (0 : ℝ) ≤ 2).trans hpGeometry
  have hlong (i : {i // keepLong i}) :
      Real.exp ((p + 2 + C) ^ C + 7 * p + 22) ≤ (A.sides i.val : ℝ) :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans i.property.2
  have hcommonLong (i : {i // keepLong i}) :
      Real.exp ((P + 2) ^ T) ≤ (A.sides i.val : ℝ) :=
    (Real.exp_le_exp.mpr (le_max_right _ _)).trans i.property.2
  obtain ⟨geometry, hproduced⟩ := hfactor F hpq hprecision hfrequency hbudget H hH hcorr
    pGeometry hpGeometry hD hpNative hPivot js Q hQ hker hQGeometry hmap
    keepLong (fun _ hi => hi.1) hlong hcommonLong sourceCenter hpath hcenter hfrozen
    observable weight scoreThreshold hscore descended hrecovery
  have hAtoms (j : Pivot) : (F.native j).model.GeometryComplexityLE pGeometry :=
    (F.native j).complexity.1.mono (F.native j).model hpNative
  obtain ⟨markGeometry, hmarkFiltration, hmarked⟩ :=
    D.exists_nativeOptionFixedSourceQuotientMarkGeometry Mmark
      (D.filtration.pivotAnnihilatorIdeal φ F.η js)
      (by rw [D.filtration.terminal]; exact bot_le) Q hQ
      (fun j => (F.native j).model) φ hker hφ geometry.target
      hpGeometry0 hD hMmark hQGeometry hAtoms hPivot hmap hmark geometry.target_forward
  refine ⟨geometry, markGeometry, ?_⟩
  intro hmarkΦ hMark
  let stageKeep := source.stageKeep
  let Hbr := ⌈Real.exp markBudget⌉₊
  have hMarkInput0 : 0 ≤ markInput :=
    (nativeOptionFixedSourceQuotientMarkInput_bounds hpGeometry0).1
  have hMarkBudget0 : 0 ≤ markBudget := by dsimp only [markBudget]; positivity
  have hJoint0 : 0 ≤ jointGeo := by dsimp only [jointGeo]; positivity
  have hProj0 : 0 ≤ (pProj + 2) ^ 4 := by positivity
  have hSampler0 : (0 : ℝ) ≤ Fintype.card (LayerSamplerVariables G I n B) := Nat.cast_nonneg _
  have hTerminal0 : 0 ≤ pTerminal := by
    dsimp only [pTerminal]
    linarith only [hProj0, hMarkInput0, hMarkBudget0, hJoint0, hSampler0]
  have hJointTerminal : jointGeo ≤ pTerminal := by
    dsimp only [pTerminal]
    linarith only [hProj0, hMarkInput0, hMarkBudget0, hSampler0]
  have hMarkInputTerminal : markInput ≤ pTerminal := by
    dsimp only [pTerminal]
    linarith only [hProj0, hMarkBudget0, hJoint0, hSampler0]
  have hMarkBudgetTerminal : markBudget + 1 ≤ pTerminal := by
    dsimp only [pTerminal]
    linarith only [hProj0, hMarkInput0, hJoint0, hSampler0]
  have hProjTerminal : (pProj + 2) ^ 4 ≤ pTerminal := by
    dsimp only [pTerminal]
    linarith only [hMarkInput0, hMarkBudget0, hJoint0, hSampler0]
  have hSamplerTerminal : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pTerminal := by
    dsimp only [pTerminal]
    linarith only [hProj0, hMarkInput0, hMarkBudget0, hJoint0]
  have hTerminalX : pTerminal ≤ source.x :=
    (allocatedCandidateCommonFastBudget_bounds s hTerminal0).2.2.trans hFastInput
  have hHbr := source.markHeight_bounds hMarkBudget0 (hMarkBudgetTerminal.trans hTerminalX)
  have hHnonempty : H.Nonempty := by
    by_contra he
    have hzero : A.law.mass H = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp [FiniteProbabilityWeights.mass]
    linarith only [hH, hzero]
  obtain ⟨a, ha⟩ := hHnonempty
  have hshort : ∀ i, ¬keepLong i →
      (A.sides i : ℝ) ≤ Real.exp (max cost initialShortLog) :=
    allocatedCandidate_initialLong_excluded_bound (fun i => (A.sides i : ℝ)) keep
      (fun i hi => hfrozen a ha ⟨i, hi⟩)
  have hstageLong := source.stageKeep_subset_initialLong keepLong hShortInput hshort
  have hcost : cost ≤ (source.x + source.Cprimitive) ^ source.Cprimitive :=
    (le_max_left _ _).trans hShortInput
  let : Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1)
      geometry.target.weight) := symbolBasisIndexFintype _ _ s (fun _ => Nat.zero_lt_one)
        (geometry.target.model.filtration.adaptedBasis_weight_le_step
          geometry.target.model.basis geometry.target.weight geometry.target.model_layers)
  let : Fintype (SymbolBasisIndex (fun _ : LayerSamplerVariables G I n B => 1)
      markGeometry.target.weight) := symbolBasisIndexFintype _ _ s (fun _ => Nat.zero_lt_one)
        (markGeometry.target.model.filtration.adaptedBasis_weight_le_step
          markGeometry.target.model.basis markGeometry.target.weight markGeometry.target.model_layers)
  let (r : ℕ) : Fintype (SymbolBasisIndex (fun _ : {i // stageKeep r i} => 1)
      geometry.target.weight) := symbolBasisIndexFintype _ _ s (fun _ => Nat.zero_lt_one)
        (geometry.target.model.filtration.adaptedBasis_weight_le_step
          geometry.target.model.basis geometry.target.weight geometry.target.model_layers)
  let (r : ℕ) : Fintype (SymbolBasisIndex (fun _ : {i // stageKeep r i} => 1)
      markGeometry.target.weight) := symbolBasisIndexFintype _ _ s (fun _ => Nat.zero_lt_one)
        (markGeometry.target.model.filtration.adaptedBasis_weight_le_step
          markGeometry.target.model.basis markGeometry.target.weight markGeometry.target.model_layers)
  have hblocksActual : ((s * (Fintype.card (Fin (finrank ℚ
      (∀ i : Option Pivot, optionLieSpace LM (fun j => (F.native j).L) i))) * m) : ℕ) : ℝ) ≤
      source.x := by
    simpa only [Fintype.card_fin, Nat.cast_mul] using
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right markGeometry.target_dimension (Nat.cast_nonneg m))
        (Nat.cast_nonneg s)).trans hblocks
  exact AllocatedExternalCandidateSpatialNativeFamily.ActualAdaptedPivotQuotientLongFactors.exists_affine_physical_terminal
    F keepLong H sourceCenter hpath hcenter hfrozen
    observable weight scoreThreshold hscore geometry.source.basis geometry.source.weight
    geometry.source.layers js Q hQ hker descended hrecovery geometry.target hproduced
    stageKeep (fun r _ => hstageLong r)
    markGeometry.target.basis markGeometry.target.weight hMark hmarkΦ
    pTerminal source.rankThreshold Hbr hTerminal0
    (geometry.target_dimension.trans hJointTerminal)
    (by simpa only [Fintype.card_fin] using markGeometry.target_dimension.trans hMarkInputTerminal)
    (by simpa only [Fintype.card_fin] using geometry.source_dimension.trans hJointTerminal)
    hSamplerTerminal hProjTerminal
    source.scheduleExponent source.x source.gainLog source.stageLog source.x_nonneg
    source.gain_range source.stage_range source.Cprimitive source.Csource
    source.sourceNative source.pTest source.detectionLoss source.source_nonneg source.source_bound
    source.base_exponent source.phase_exponent source.primitive_pos hFastInput hHbr.1
    source.tags_input source.layers_input hblocksActual hHbr.2 hcost
    markGeometry.entries_height (Nat.one_le_of_lt markGeometry.entries_height_pos)
    (markGeometry.entries_bound.trans (Real.exp_le_exp.mpr
      ((le_add_of_nonneg_right zero_le_one).trans hMarkBudgetTerminal)))
    hNativeInput markGeometry.entries
    (fun i j k => rationalHeightLE_ceil_exp (markGeometry.target_structure i j k))
    source.stageKeep_kept source.stageKeep_frozen source.test_floor
    (source.detectionLoss_le_spatialNativeMass (Pivot := Pivot) hmass hMassInput)
    source.detection source.size_floor source.rank_floor source.sampling_rank hs
    separation hseparation

end
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

attribute [local irreducible] polynomialOrbitRealChart piRealOrbit
  weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom realSymbolGradeEvaluation
  CertifiedFullChartFiniteHistory.outer
  CertifiedFullChartFiniteHistory.earlyForwardBranchTree realGradedSymbolPolynomial

noncomputable section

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

namespace AllocatedExternalCandidateSpatialNativeFamily

variable {Deck : Fin m → Type} {Pivot : Type} [Fintype Pivot]
    {LG LM : Type}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [TopologicalSpace (ℝ ⊗[ℚ] LG)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] LG)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] LG)] [T2Space (ℝ ⊗[ℚ] LG)]
    {s d₀ : ℕ} {D : RationalFilteredNilmanifold LG s d₀}
    {dMark : ℕ} {Mmark : RationalFilteredNilmanifold LM s dMark} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Mmark.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {keep : LayerSamplerVariables G I n B → Prop}
    {cost p pLocal pNative r periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (F : AllocatedExternalCandidateSpatialNativeFamily A Deck A.Path Pivot D Mmark.filtration φ marked
      keep cost p pLocal pNative r periodCap coverCap Lip)

    (keepLong : LayerSamplerVariables G I n B → Prop)
    (H : Finset A.Path)
    (sourceCenter : ∀ j, U j)
    (hpath : ∀ a ∈ H, (F.sourceChart a).path = a)
    (hcenter : ∀ a ∈ H, (F.sourceChart a).centerLift = sourceCenter)
    (hfrozen : ∀ a ∈ H, ∀ i : {i // ¬keep i}, (A.sides i.val : ℝ) ≤ Real.exp cost)
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    (scoreThreshold : ℝ)
    (hscore : ∀ a ∈ H, scoreThreshold ≤ (F.sourceCandidate a).score observable weight)

variable (js : List Pivot) {dQ : ℕ}
    (Q : RationalFilteredNilmanifold
      (LG ⧸ D.filtration.pivotAnnihilatorIdeal φ F.η js) s dQ)
    (hQ : Q.filtration = D.filtration.pivotQuotientFiltration φ F.η js)
    (hker : ∀ z ∈ D.filtration.pivotAnnihilatorIdeal φ F.η js, φ z = 0)
    (descended : (X → ℤ) → Q.Space → ℂ)
    (hrecovery : ∀ x (g : D.RealGroup),
      descended x (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot)
          (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js)) g)) =
        observable x (QuotientGroup.mk g))
    {jointGeo adaptedBudget markInput markBudget : ℝ}
    (geometry : (optionProduct D (fun j => (F.native j).model)).AdaptedMapGeometryData
      (optionProduct Q (fun j => (F.native j).model))
      (optionMarkedLieMap (L := fun j => (F.native j).L)
        (lieQuotientMap (D.filtration.pivotAnnihilatorIdeal φ F.η js))) jointGeo adaptedBudget)
    (markGeometry : (optionProduct Q (fun j => (F.native j).model)).FixedSourceAdaptedMarkGeometryData
      (optionProduct Mmark (fun j => (F.native j).model)) geometry.target
      (optionMarkedLieMap (L := fun j => (F.native j).L)
        (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker))
      markInput markBudget)

theorem ordinaryData_of_actualAdaptedPivotQuotientLongPhysicalTerminal
    (hφ : ∀ k, ∀ z ∈ D.filtration.layer k, φ z ∈ Mmark.filtration.layer k)
    (hsurj : ∀ k, ∀ y ∈ Mmark.filtration.layer k,
      ∃ z ∈ D.filtration.layer k, φ z = y)
    {scheduleExponent Cprimitive : ℕ} {x separation qVertical qCommon pProj p0 : ℝ}
    (hp0 : 0 ≤ p0) (hgeometry : adaptedBudget ≤ p0) (hmark : markBudget ≤ p0)
    (hgenerator : jointGeo ≤ p0)
    (hvariables : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p0)
    (hprojection : (pProj + 2) ^ 4 ≤ p0)
    (hfactor : (pProj + 2) ^ 3 + qCommon ≤ p0)
    (hcost : cost ≤ p0)
    (hshort : ∀ i, ¬keepLong i → (A.sides i : ℝ) ≤ Real.exp p0) :
    let hmarkΦ := D.nativeOptionFixedSourceQuotientMark_mem_layer Mmark
      (D.filtration.pivotAnnihilatorIdeal φ F.η js)
      (by rw [D.filtration.terminal]; exact bot_le) Q hQ
      (fun j => (F.native j).model) φ hker hφ geometry.target
    F.ActualAdaptedPivotQuotientLongPhysicalTerminal keepLong H sourceCenter hpath hcenter hfrozen
      observable weight scoreThreshold hscore geometry.source.basis geometry.source.weight
      geometry.source.layers js Q hQ hker descended hrecovery geometry.target
      markGeometry.target.basis markGeometry.target.weight
      (Mmark.optionAdaptedModel_layers (fun j => (F.native j).model) markGeometry.target) hmarkΦ
      scheduleExponent Cprimitive x separation qVertical qCommon pProj →
    ∃ (retained : Finset A.Path) (hsub : retained ⊆ H)
      (hmass : Real.exp (-(verticalDecompositionBudget qVertical * Fintype.card Pivot +
        ((qCommon + 2) ^ 5 + qCommon))) * A.law.mass H ≤ A.law.mass retained),
      0 < A.law.mass retained ∧
      let source := F.actualSourceProblemOn H sourceCenter hpath hcenter hfrozen observable weight
        scoreThreshold hscore retained hsub hmass
      let target := (source.withKeep keep (fun _ => rfl)).adaptedOptionQuotient
        (fun j => (F.native j).model) (fun j => ((F.native j).test.fullTaggedSpatial J).orbit)
        (D.filtration.pivotAnnihilatorIdeal φ F.η js)
        (by rw [D.filtration.terminal]; exact bot_le) Q hQ hker descended hrecovery geometry.target
      Nonempty (AllocatedExternalCandidateProblem.OrdinaryLongPhysicalTerminalData
        (D := geometry.target.model)
        (Fmark := NilpotentLieFiltration.pi
          (optionFiltrations Mmark.filtration (fun j => (F.native j).model.filtration)))
        (φ := optionMarkedLieMap (L := fun j => (F.native j).L)
          (quotientInducedMark (D.filtration.pivotAnnihilatorIdeal φ F.η js) φ hker))
        target markGeometry.target.model
        geometry.target.weight geometry.target.model_layers
        markGeometry.target.weight
        (Mmark.optionAdaptedModel_layers (fun j => (F.native j).model) markGeometry.target) hmarkΦ p0
        (Fintype.card (Fin (finrank ℚ
          (∀ i : Option Pivot, optionLieSpace LG (fun j => (F.native j).L) i))))
        keepLong scheduleExponent Cprimitive x separation) := by
  intro hmarkΦ hproduced
  obtain ⟨retained, hsub, hmass, hpos, theta, W, v, den, hv, hW, hvH, hzero,
    hden, hdenBound, denQ, hdenQ, hdenQBound, hdiv, hvQ, hWQ, hvQH, hfactorQ,
    htop, hgradedTop, hterminal⟩ := hproduced
  obtain ⟨hsourceGeo, hmarkedGeo, hforward, hentries, hnativeEntries, hcount, _, _⟩ :=
    geometry.ordinaryResetGeometry markGeometry hp0 hgeometry hmark hgenerator
  refine ⟨retained, hsub, hmass, hpos, ?_⟩
  refine ⟨{
    model_filtration := by
      change NilpotentLieFiltration.pi
        (fun i => (optionFactors Mmark (fun j => (F.native j).model) i).filtration) = _
      congr 1
      funext i
      cases i <;> rfl
    nonnegative := hp0
    source_geometry := hsourceGeo
    marked_geometry := hmarkedGeo
    marked_basis_height := ?_
    mark_height := hnativeEntries
    generator_count := ?_
    variable_count := hvariables
    cost_bound := hcost
    short := hshort
    W := _
    generators := _
    span := hvQ
    graded := hWQ
    generator_height := fun a i => (hvQH a i).trans hprojection
    q := (pProj + 2) ^ 3 + qCommon
    q_bound := hfactor
    denominator := denQ
    denominator_pos := hdenQ
    denominator_bound := hdenQBound.trans (Real.exp_le_exp.mpr hprojection)
    zero_factors := hfactorQ
    top_kernel := htop
    surjective := ?_
    terminal := hterminal
  }⟩
  · intro i j
    exact hforward j i
  · exact hcount
  · exact D.nativeOptionFixedSourceQuotientMark_layer_surjective Mmark
      (D.filtration.pivotAnnihilatorIdeal φ F.η js)
      (by rw [D.filtration.terminal]; exact bot_le) Q hQ
      (fun j => (F.native j).model) φ hker geometry.target hsurj

end AllocatedExternalCandidateSpatialNativeFamily
end
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFiniteNestedEndpointRequirement
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem le_preparedConditionalExcessRequired (m : ℕ) (Plate E : ℝ) :
    E ≤ preparedConditionalExcessRequired m Plate E := by
  let C := allocatedExternalConditionalExcessExponent m
  have hC : 2 ≤ C := (allocatedExternalConditionalExcessExponent_spec m).1
  have hCReal : (2 : ℝ) ≤ C := Nat.cast_le.mpr hC
  have hbase : 1 ≤ max (4 * (Plate + 8) ^ 2) E + C := by
    have hzero : (0 : ℝ) ≤ max (4 * (Plate + 8) ^ 2) E :=
      (by positivity : (0 : ℝ) ≤ 4 * (Plate + 8) ^ 2).trans (le_max_left _ _)
    linarith only [hzero, hCReal]
  calc
    E ≤ max (4 * (Plate + 8) ^ 2) E + C :=
      (le_max_right _ _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    _ = (max (4 * (Plate + 8) ^ 2) E + C) ^ 1 := (pow_one _).symm
    _ ≤ (max (4 * (Plate + 8) ^ 2) E + C) ^ C :=
      pow_le_pow_right₀ hbase (by omega)

theorem preparedNestedFrontProjectionEnvelope_endpoint_le
    {K : Type*} [Fintype K]
    (A : ℕ) (constants : ℕ → ℕ) (innerDepth : ℕ)
    (outer inner : K → ℕ) (native : K → ℝ)
    {x gainLog stageLog : ℝ} (endpoint : ℝ)
    (hA : 2 ≤ A) (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x) :
    endpoint ≤ preparedNestedFrontProjectionEnvelope A constants innerDepth
      outer inner native x gainLog stageLog endpoint := by
  have hsum : 0 ≤ ∑ k : K, preparedFiniteForwardFrontProjectionPrecision
      (preparedFiniteForwardModelPrecision A constants (inner k)
        (candidateNestedForwardSeed A constants innerDepth (outer k) x) gainLog stageLog)
      (preparedFiniteForwardWork A constants (inner k)
        (candidateNestedForwardSeed A constants innerDepth (outer k) x)) (native k) := by
    apply Finset.sum_nonneg
    intro k _
    have hseed := le_candidateNestedForwardSeed A constants innerDepth (outer k) hA hx
    have hseed0 := candidateNestedForwardSeed_nonneg A constants innerDepth (outer k) hx
    exact preparedFiniteForwardFrontProjectionPrecision_nonneg
      (preparedFiniteForward_model_precision_bounds A constants (inner k) hseed0
        ⟨hg.1, hg.2.trans hseed⟩ ⟨hs.1, hs.2.trans hseed⟩).1
      (preparedFiniteForwardWork_nonneg A constants (inner k) hseed0)
  unfold preparedNestedFrontProjectionEnvelope
  linarith only [hsum]

theorem preparedFiniteNestedSourceRequired_endpoint_le
    {Slot : Type*} [Fintype Slot]
    (m A : ℕ) (constants : ℕ → ℕ) (innerDepth outerDepth cutoff : ℕ)
    (x anchorRequired Plate E : ℝ) (detectorRequired : Slot → ℝ)
    {endpoint : ℝ} (hendpoint : endpoint ≤ E) :
    endpoint ≤ preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorRequired (preparedConditionalExcessRequired m Plate E) detectorRequired :=
  hendpoint.trans ((le_preparedConditionalExcessRequired m Plate E).trans
    (conditionalRequired_le_preparedFiniteNestedSourceRequired A constants innerDepth outerDepth cutoff
      x anchorRequired (preparedConditionalExcessRequired m Plate E) detectorRequired))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedExternalCandidateSourcePhysicalBudgetBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module
open scoped TensorProduct

noncomputable def candidateSourceBackendPolynomial (s : ℕ) : Polynomial ℕ :=
  (allocatedAffineCanonicalBackendPolynomial s).comp ((Polynomial.X + 4) ^ 10)

theorem candidateSourceBackendPolynomial_eval (s : ℕ) (pFull : ℝ) :
    (candidateSourceBackendPolynomial s).eval₂ (Nat.castRingHom ℝ) pFull =
      (allocatedAffineCanonicalBackendPolynomial s).eval₂ (Nat.castRingHom ℝ)
        (candidatePhysicalOrdinaryBudget pFull) := by
  simp only [candidateSourceBackendPolynomial, Polynomial.eval₂_comp,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat, candidatePhysicalOrdinaryBudget]

theorem candidateSourceBackendPolynomial_bounds (s : ℕ) {pFull : ℝ} (hp : 0 ≤ pFull) :
    AllocatedAffineCanonicalBackendBounds s (candidatePhysicalOrdinaryBudget pFull) pFull
      ((candidateSourceBackendPolynomial s).eval₂ (Nat.castRingHom ℝ) pFull) := by
  rw [candidateSourceBackendPolynomial_eval]
  have hb := candidatePhysicalOrdinaryBudget_bounds hp
  exact allocatedAffineCanonicalBackendPolynomial_bounds s hb.1 hp le_rfl hb.2.1

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSampler.InnerSourceProfile
variable {s : ℕ} (source : A.InnerSourceProfile (s + 1))

noncomputable def physicalBudget : ℝ :=
  nativePhysicalTerminalFullBudget (s + 1) m source.Cprimitive source.scheduleExponent source.x

noncomputable def ordinaryBudget : ℝ := candidatePhysicalOrdinaryBudget source.physicalBudget

noncomputable def recursiveParameter : ℝ :=
  finiteFreezingRecursiveParameter (candidatePrimitivePhysicalBudgetExponent s 1)
    (allocatedAffineCanonicalBudget s source.ordinaryBudget source.physicalBudget)

noncomputable def separation : ℝ :=
  Real.exp (candidatePrimitiveFreezingCutoff s 1
    (allocatedAffineCanonicalBudget s source.ordinaryBudget source.physicalBudget))

theorem physicalBudget_nonneg : 0 ≤ source.physicalBudget :=
  (nativePhysicalTerminalBudgets_nonneg (s + 1) m source.Cprimitive source.scheduleExponent
    source.x_nonneg).2.2

theorem ordinaryBudget_nonneg : 0 ≤ source.ordinaryBudget :=
  (candidatePhysicalOrdinaryBudget_bounds source.physicalBudget_nonneg).1

theorem recursiveParameter_nonneg : 0 ≤ source.recursiveParameter := by
  have h := (allocatedAffineCanonicalBudget_bounds s source.ordinaryBudget_nonneg
    source.physicalBudget_nonneg).nonnegative
  unfold recursiveParameter finiteFreezingRecursiveParameter
  positivity

theorem physicalBudget_le_recursiveParameter : source.physicalBudget ≤ source.recursiveParameter := by
  have hb := candidatePhysicalOrdinaryBudget_bounds source.physicalBudget_nonneg
  have hc := allocatedAffineCanonicalBudget_bounds s hb.1 source.physicalBudget_nonneg
  change AllocatedAffineCanonicalBudgetBounds s source.ordinaryBudget source.physicalBudget at hc
  have hi := candidatePrimitivePhysical_input_budget s 1 hc.nonnegative
  have hpower : 0 ≤ (allocatedAffineCanonicalBudget s source.ordinaryBudget source.physicalBudget +
      candidatePrimitivePhysicalBudgetExponent s 1) ^ candidatePrimitivePhysicalBudgetExponent s 1 := by
    exact pow_nonneg (add_nonneg hc.nonnegative (Nat.cast_nonneg _)) _
  apply hc.full.trans
  unfold recursiveParameter finiteFreezingRecursiveParameter
  linarith only [hi, hpower]

theorem input_le_physicalBudget : source.x ≤ source.physicalBudget := by
  have h := nativePhysicalTerminalBudgets_nonneg (s + 1) m source.Cprimitive
    source.scheduleExponent source.x_nonneg
  exact (allocatedCandidateTerminalFullInput_bounds (s + 1) m source.Cprimitive
    source.x_nonneg h.2.1 h.1).2.2.1

theorem input_le_recursiveParameter : source.x ≤ source.recursiveParameter :=
  source.input_le_physicalBudget.trans source.physicalBudget_le_recursiveParameter

theorem recursiveParameter_polynomial : source.recursiveParameter ≤
    (candidateSourceBackendPolynomial s).eval₂ (Nat.castRingHom ℝ) source.physicalBudget :=
  (candidateSourceBackendPolynomial_bounds s source.physicalBudget_nonneg).recursive

theorem affine_floor :
    certifiedAffineLongSideBound
      (nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x) ≤
      source.separation := by
  have h := nativePhysicalTerminalBudgets_nonneg (s + 1) m source.Cprimitive
    source.scheduleExponent source.x_nonneg
  have hcenter := (allocatedCandidateTerminalFullInput_bounds (s + 1) m source.Cprimitive
    source.x_nonneg h.2.1 h.1).2.2.2.2.2.2.1
  exact candidatePhysicalOrdinaryBudget_separation s source.physicalBudget_nonneg h.1 hcenter

end AllocatedExternalCandidateSampler.InnerSourceProfile
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module
open scoped TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalCandidateSampler.InnerSourceProfile
variable {s : ℕ} (source : A.InnerSourceProfile (s + 1))

theorem physicalBudget_bounds :
    0 ≤ source.physicalBudget ∧
      (source.x + source.Cprimitive) ^ source.Cprimitive ≤ source.physicalBudget ∧
      source.x ≤ source.physicalBudget ∧
      nativePhysicalTerminalWorkBudget (s + 1) source.scheduleExponent source.x ≤
        source.physicalBudget ∧
      ((s + 1 : ℕ) : ℝ) ≤ source.physicalBudget ∧
      (m : ℝ) ≤ source.physicalBudget ∧
      certifiedAffineCenterBudget
        (nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x) ≤
        source.physicalBudget ∧
      nativePhysicalTerminalWorkBudget (s + 1) source.scheduleExponent source.x +
        (s + 1 : ℕ) * m * certifiedAffineCenterBudget
          (nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x) ≤
        source.physicalBudget := by
  have h := nativePhysicalTerminalBudgets_nonneg (s + 1) m source.Cprimitive
    source.scheduleExponent source.x_nonneg
  exact allocatedCandidateTerminalFullInput_bounds (s + 1) m source.Cprimitive
    source.x_nonneg h.2.1 h.1

theorem physicalBudget_ge_primitive :
    (source.x + source.Cprimitive) ^ source.Cprimitive ≤ source.physicalBudget :=
  source.physicalBudget_bounds.2.1

theorem affineCenter_le_physicalBudget :
    certifiedAffineCenterBudget
      (nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x) ≤
      source.physicalBudget :=
  source.physicalBudget_bounds.2.2.2.2.2.2.1

theorem affineBudget_le_physicalBudget :
    nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x ≤
      source.physicalBudget := by
  have h := nativePhysicalTerminalBudgets_nonneg (s + 1) m source.Cprimitive
    source.scheduleExponent source.x_nonneg
  exact (certifiedAffineCenterBudget_primitive_bounds h.1).1.trans
    source.affineCenter_le_physicalBudget

theorem affineMassLog_le_ordinaryBudget :
    (2 * certifiedAffineCenterBudget
      (nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x) + 3) ^ 3 +
      source.physicalBudget ≤ source.ordinaryBudget := by
  have hAffine := (nativePhysicalTerminalBudgets_nonneg (s + 1) m source.Cprimitive
    source.scheduleExponent source.x_nonneg).1
  have hcenter0 := hAffine.trans (certifiedAffineCenterBudget_primitive_bounds hAffine).1
  have hcenter := source.affineCenter_le_physicalBudget
  have hpow :
      (2 * certifiedAffineCenterBudget
        (nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x) + 3) ^ 3 ≤
        (2 * source.physicalBudget + 3) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hcenter]) 3
  have hsum :
      (2 * certifiedAffineCenterBudget
        (nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x) + 3) ^ 3 +
        source.physicalBudget ≤ (2 * source.physicalBudget + 3) ^ 3 + source.physicalBudget := by
    linarith only [hpow]
  exact hsum.trans (candidatePhysicalOrdinaryBudget_bounds source.physicalBudget_nonneg).2.2.1

theorem factorMass_lower {familyP factorLoss massH : ℝ}
    (hmass : Real.exp (-familyP) ≤ massH)
    (hloss : factorLoss + familyP ≤ source.gainLog) :
    Real.exp (-source.physicalBudget) ≤ Real.exp (-factorLoss) * massH := by
  have hbudget : factorLoss + familyP ≤ source.physicalBudget :=
    (hloss.trans source.gain_range.2).trans source.input_le_physicalBudget
  calc
    _ ≤ Real.exp (-factorLoss) * Real.exp (-familyP) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hbudget]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Real.exp_nonneg _)

theorem affineMass_lower {mass : ℝ}
    (hmass : Real.exp (-source.physicalBudget) ≤ mass) :
    Real.exp (-source.ordinaryBudget) ≤
      Real.exp (-((2 * certifiedAffineCenterBudget
        (nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x) + 3) ^ 3)) *
        mass := by
  have h := nativePhysicalTerminalBudgets_nonneg (s + 1) m source.Cprimitive
    source.scheduleExponent source.x_nonneg
  exact candidatePhysicalOrdinaryBudget_mass source.physicalBudget_nonneg h.1
    source.affineCenter_le_physicalBudget hmass

theorem affineFactorMass_lower {familyP factorLoss massH : ℝ}
    (hmass : Real.exp (-familyP) ≤ massH)
    (hloss : factorLoss + familyP ≤ source.gainLog) :
    Real.exp (-source.ordinaryBudget) ≤
      Real.exp (-((2 * certifiedAffineCenterBudget
        (nativePhysicalTerminalAffineBudget (s + 1) source.scheduleExponent source.x) + 3) ^ 3)) *
        (Real.exp (-factorLoss) * massH) :=
  source.affineMass_lower (source.factorMass_lower hmass hloss)

end AllocatedExternalCandidateSampler.InnerSourceProfile
end Erdos3.VectorPolynomial

end

end OAI
end

