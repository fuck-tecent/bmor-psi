import Conjectures.Erdos.ProgressionsPort.G0190
import Conjectures.Erdos.ProgressionsPort.G0191

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProductivePaddedRelativeInitialization
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule BooleanCubeKernel
open scoped BigOperators TensorProduct Classical

variable {m q s D E : ℕ} {X G : Type} [Fintype X] [Fintype G] [Nonempty G]
variable (L : RankPreparationFamily X (Fin D) m) (hmq : m ≤ q)
variable {I Deck : Fin q → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (Deck j)]
variable {n : Fin q → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ ((L.pad q j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin q → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "Vars" => LayerSamplerVariables G I n B

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

include hmq in
omit [∀ j, Fintype (Deck j)] in
theorem exists_relative_child_of_allocated_padded_recovery
    {A : PolynomialPatch X s (D + E)} (F : A.LowestLayerModel m)
    (ip : Fin D → MvPolynomial X ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial X ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L.pad q j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (L.pad q j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin q → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (c : ∀ j, U j) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n))
          (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := Vars) I n)
    (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ)
    (hread : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
      (fun j => (L.pad q j).poly) hm c z.1.val z.2.val sample read)
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain)
    (hgain1 : gain ≤ 1)
    (herr : ∀ x ∈ integerBox N, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    {p Pearly : ℝ} (hp0 : 0 ≤ p)
    (hDlog : (D : ℝ) ≤ Real.exp p) (hqlog : (q : ℝ) ≤ Real.exp p)
    (hLlog : (A.kernel.lip : ℝ) ≤ Real.exp p)
    (hNlog : ∀ j, (Fintype.card (L.pad q j).Coord : ℝ) ≤ Real.exp p)
    (hClog : ∀ j, C j ≤ Real.exp p) (hgainlog : Real.exp (-p) ≤ gain)
    (hδearly : δ ≤ Real.exp (-(3 * p + 130)))
    (hPearly : 6 * p + 35 ≤ Pearly)
    (hearly : ∀ C' : Fin q → ℝ, (∀ j, 0 ≤ C' j) →
      (∀ j, C' j ≤ Real.exp Pearly) →
      ∀ j, C' j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {n₀ stage d₀ : ℕ} {discount : ℝ} {cutoff cost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount cutoff cost)
    {pchild a Λ : ℝ} (hp2 : 2 ≤ p) (hpchild : p+2 ≤ pchild)
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hDim : (Fintype.card Vars : ℝ) ≤ pchild)
    (H : ℕ) (hH : H ≤ S.value) (hHcut : Real.exp (cutoff pchild) ≤ H)
    (hDpos : 0 < D) (hrest : ∀ i : Fin E, m < A.weight (i.natAdd D))
    (hA : relativePatchComplexity A ≤ pchild)
    (hstage : relativePatchDistinctWeights A ≤ stage+1)
    (f : (Vars → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox sides, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox sides ∧ f x ≠ 0} (s+2))
    (hscore : gain / 2 ≤ 𝔼 u : integerBox sides, (f u.val-a) * A.value
      (fun x => (jointIntegerPhysicalSite u.val (z.1.val,z.2.val) x : ℝ))) :
    ∃ fixed : {k : Vars // ¬H ≤ sides k} → ℤ,
      (∀ k, 0 ≤ fixed k ∧ fixed k < sides k) ∧
      RelativePatchSliceConclusion s
        (fun k : {k : Vars // H ≤ sides k} => sides k)
        (fun x => f (finiteSplitPoint (fun k : Vars => H ≤ sides k) x fixed))
        ((1-discount) ^ (stage+1) * Λ) (d₀+s*E) (cost pchild) := by
  have ha0 : 0 ≤ a := (Real.exp_pos _).le.trans ha
  have ha1 : a ≤ 1 := haΛ.trans hΛ
  have hunit : ∀ u : integerBox sides, |f u.val-a| ≤ 1 := by
    intro u
    have hu := hf u.val u.property
    exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨tail, hLip, hweight, htailScore⟩ :=
    F.exists_freeze_allocated_padded_parameter_box_of_early_bounds L hmq B U b hb o S hR hσ
      ip hip c₀ err hprepare hm hp hσ1 C hC hchart c N hN hτ hτhalf hξ1 hsize z
      sample read hread hδ hgain hgain1 herr hp0 hDlog hqlog hLlog hNlog hClog
      hgainlog hδearly hPearly hearly (fun u => f u.val-a) hunit
      (by simpa only [integerAffineMap_jointIntegerFrame] using hscore)
  have hchildComplex : relativePatchComplexity tail ≤ pchild :=
    (relativePatchComplexity_tail_le A tail hLip).trans hA
  have hchildStage : relativePatchDistinctWeights tail ≤ stage :=
    relativePatchDistinctWeights_tail_le A tail hDpos F.weights hrest hweight hstage
  have hchildScore : Real.exp (-pchild) ≤ relativePatchBoxScore sides f a tail := by
    apply (relativeFrozenPatch_child_score_budget hgainlog hpchild).trans
    have hsum := Finset.sum_subtype (F := inferInstanceAs (Fintype (integerBox sides)))
      (integerBox sides) (fun _ => Iff.rfl)
      (fun x => (f x-a) * tail.value (fun k => (x k : ℝ)))
    simpa only [relativePatchBoxScore, Finset.expect_eq_sum_div_card,
      Finset.card_univ, Fintype.card_coe, ← hsum] using htailScore
  exact exists_allocatedSampler_relative_induction B U b S ih hp2 (by linarith)
    ha haΛ hΛ habsolute hDim H hH hHcut f hf hfree tail hchildComplex hchildStage hchildScore

end Erdos3.PolynomialPatch.LowestLayerModel

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule BooleanCubeKernel
open scoped BigOperators TensorProduct Classical

variable {m q s D E nX : ℕ} {G : Type} [Fintype G] [Nonempty G]
variable (L : RankPreparationFamily (Fin nX) (Fin D) m) (hmq : m ≤ q)
variable {I Deck : Fin q → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (Deck j)]
variable {n : Fin q → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ ((L.pad q j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin q → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "Vars" => LayerSamplerVariables G I n B

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

attribute [local irreducible] integerBox

include hmq in
omit [∀ j, Fintype (Deck j)] in
theorem exists_relative_child_of_allocated_fin_padded_recovery
    {A : PolynomialPatch (Fin nX) s (D + E)} (F : A.LowestLayerModel m)
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L.pad q j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (L.pad q j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin q → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (c : ∀ j, U j) (N : (Fin nX) → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n))
          (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := Vars) I n)
    (read : AllocatedActualCoefficientIndex G (Fin nX) I Deck n B → ℤ)
    (hread : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
      (fun j => (L.pad q j).poly) hm c z.1.val z.2.val sample read)
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain)
    (hgain1 : gain ≤ 1)
    (herr : ∀ x ∈ integerBox N, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    {p Pearly : ℝ} (hp0 : 0 ≤ p)
    (hDlog : (D : ℝ) ≤ Real.exp p) (hqlog : (q : ℝ) ≤ Real.exp p)
    (hLlog : (A.kernel.lip : ℝ) ≤ Real.exp p)
    (hNlog : ∀ j, (Fintype.card (L.pad q j).Coord : ℝ) ≤ Real.exp p)
    (hClog : ∀ j, C j ≤ Real.exp p) (hgainlog : Real.exp (-p) ≤ gain)
    (hδearly : δ ≤ Real.exp (-(3 * p + 130)))
    (hPearly : 6 * p + 35 ≤ Pearly)
    (hearly : ∀ C' : Fin q → ℝ, (∀ j, 0 ≤ C' j) →
      (∀ j, C' j ≤ Real.exp Pearly) →
      ∀ j, C' j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {n₀ stage d₀ : ℕ} {discount : ℝ} {cutoff cost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount cutoff cost)
    {pchild a Λ : ℝ} (hp2 : 2 ≤ p) (hpchild : p+2 ≤ pchild)
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hDim : (Fintype.card Vars : ℝ) ≤ pchild)
    (H : ℕ) (hH : H ≤ S.value) (hHcut : Real.exp (cutoff pchild) ≤ H)
    (hDpos : 0 < D) (hrest : ∀ i : Fin E, m < A.weight (i.natAdd D))
    (hA : relativePatchComplexity A ≤ pchild)
    (hstage : relativePatchDistinctWeights A ≤ stage+1)
    (f : (Vars → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox sides, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox sides ∧ f x ≠ 0} (s+2))
    (hscore : gain / 2 ≤ 𝔼 u : integerBox sides, (f u.val-a) * A.value
      (fun x => (jointIntegerPhysicalSite u.val (z.1.val,z.2.val) x : ℝ))) :
    ∃ fixed : {k : Vars // ¬H ≤ sides k} → ℤ,
      (∀ k, 0 ≤ fixed k ∧ fixed k < sides k) ∧
      RelativePatchSliceConclusion s
        (fun k : {k : Vars // H ≤ sides k} => sides k)
        (fun x => f (finiteSplitPoint (fun k : Vars => H ≤ sides k) x fixed))
        ((1-discount) ^ (stage+1) * Λ) (d₀+s*E) (cost pchild) := by
  exact F.exists_relative_child_of_allocated_padded_recovery
    (X := Fin nX) (G := G) (m := m) (q := q) (s := s) (D := D) (E := E)
    (A := A) (I := I) (Deck := Deck) (n := n) (R := R) (σ := σ) L hmq B U b hb o S hR hσ
    ip hip c₀ err hprepare hm hp hσ1 C hC hchart c N hN hτ hτhalf hξ1 hsize
    ⟨⟨z.1.val, by simpa only [trimmedIntegerBox, Finset.mem_image, mem_integerBox]
      using z.1.property⟩, z.2⟩
    sample read hread hδ hgain hgain1
    (fun x hx i => herr x (by simpa only [mem_integerBox] using hx) i) hp0 hDlog hqlog hLlog hNlog hClog
    hgainlog hδearly hPearly hearly ih hp2 hpchild ha haΛ hΛ habsolute hDim
    H hH hHcut hDpos hrest hA hstage f hf hfree hscore

end Erdos3.PolynomialPatch.LowestLayerModel

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule BooleanCubeKernel
open scoped BigOperators TensorProduct Classical

variable {m q s D E nX : ℕ} {G : Type} [Fintype G] [Nonempty G]
variable (L : RankPreparationFamily (Fin nX) (Fin D) m) (hmq : m ≤ q)
variable {I Deck : Fin q → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (Deck j)]
variable {n : Fin q → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ ((L.pad q j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin q → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "Vars" => LayerSamplerVariables G I n B

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

attribute [local irreducible] RankPreparationFamily.pad integerBox

include hmq in
omit [∀ j, Fintype (Deck j)] in
theorem exists_relative_child_of_productive_padded_recovery
    {A : PolynomialPatch (Fin nX) s (D + E)} (F : A.LowestLayerModel m)
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L.pad q j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (L.pad q j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin q → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (c : ∀ j, U j) (N : (Fin nX) → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n))
          (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := Vars) I n)
    (read : AllocatedActualCoefficientIndex G (Fin nX) I Deck n B → ℤ)
    (hread : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
      (fun j => (L.pad q j).poly) hm c z.1.val z.2.val sample read)
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain)
    (hgain1 : gain ≤ 1)
    (herr : ∀ x ∈ integerBox N, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    {p Pearly : ℝ} (hp0 : 0 ≤ p)
    (hDlog : (D : ℝ) ≤ Real.exp p) (hqlog : (q : ℝ) ≤ Real.exp p)
    (hLlog : (A.kernel.lip : ℝ) ≤ Real.exp p)
    (hNlog : ∀ j, (Fintype.card (L.pad q j).Coord : ℝ) ≤ Real.exp p)
    (hClog : ∀ j, C j ≤ Real.exp p) (hgainlog : Real.exp (-p) ≤ gain)
    (hδearly : δ ≤ Real.exp (-(3 * p + 130)))
    (hPearly : 6 * p + 35 ≤ Pearly)
    (hearly : ∀ C' : Fin q → ℝ, (∀ j, 0 ≤ C' j) →
      (∀ j, C' j ≤ Real.exp Pearly) →
      ∀ j, C' j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {n₀ stage d₀ : ℕ} {discount : ℝ} {cutoff cost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount cutoff cost)
    {pchild a Λ : ℝ} (hp2 : 2 ≤ p) (hpchild : p+2 ≤ pchild)
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hDim : (Fintype.card Vars : ℝ) ≤ pchild)
    (H : ℕ) (hH : H ≤ S.value) (hHcut : Real.exp (cutoff pchild) ≤ H)
    (hDpos : 0 < D) (hrest : ∀ i : Fin E, m < A.weight (i.natAdd D))
    (hA : relativePatchComplexity A ≤ pchild)
    (hstage : relativePatchDistinctWeights A ≤ stage+1)
    (f : (Fin nX → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s+2))
    (hproductive : AllocatedPathProductivity B U b S N
      (narrowTrimmedSpatialWidths (G := G)
        (J := PrincipalTupleIndex B (layerSamplerDegree I n))
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N)
      (trimmedIntegerBox N (spatialTrimMargin τ N))
      (relativePatchSourceTest N f a A) gain z) :
    ∃ fixed : {k : Vars // ¬H ≤ sides k} → ℤ,
      (∀ k, 0 ≤ fixed k ∧ fixed k < sides k) ∧
      RelativePatchSliceConclusion s
        (fun k : {k : Vars // H ≤ sides k} => sides k)
        (fun x => f (jointIntegerPhysicalSite
          (finiteSplitPoint (fun k : Vars => H ≤ sides k) x fixed) (z.1.val,z.2.val)))
        ((1-discount) ^ (stage+1) * Λ) (d₀+s*E) (cost pchild) := by
  refine F.exists_relative_child_of_allocated_padded_recovery
    (X := Fin nX) (G := G) (m := m) (q := q) (s := s) (D := D) (E := E)
    (A := A) (I := I) (Deck := Deck) (n := n) (R := R) (σ := σ) L hmq B U b hb o S hR hσ
    ip hip c₀ err hprepare hm hp hσ1 C hC hchart c N hN hτ hτhalf hξ1 hsize
    ⟨⟨z.1.val, by
      simpa only [trimmedIntegerBox, Finset.mem_image, mem_integerBox] using z.1.property⟩, z.2⟩
    sample read hread hδ hgain hgain1
    (fun x hx i => herr x (by simpa only [mem_integerBox] using hx) i) hp0 hDlog hqlog hLlog hNlog hClog
    hgainlog hδearly hPearly hearly ih hp2 hpchild ha haΛ hΛ habsolute hDim
    H hH hHcut hDpos hrest hA hstage
    (fun u => f (jointIntegerPhysicalSite u (z.1.val,z.2.val))) ?_ ?_ ?_
  · exact hproductive.pullback_mem_Icc (I := I) (n := n) (B := B)
      (J := fun j => (L.pad q j).Coord) (U := U) (b := b) (S := S) hf
  · exact hproductive.pullback_apFree (I := I) (n := n) (B := B)
      (J := fun j => (L.pad q j).Coord) (U := U) (b := b) (S := S)
      (by omega : 2 ≤ s + 2) hfree
  · exact hproductive.relativePatch_child_score (I := I) (n := n) (B := B)
      (J := fun j => (L.pad q j).Coord) (U := U) (b := b) (S := S)

end Erdos3.PolynomialPatch.LowestLayerModel

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators TensorProduct Classical

variable {m q s D E nX : ℕ} {G : Type} [Fintype G] [Nonempty G]
variable (L : RankPreparationFamily (Fin nX) (Fin D) m) (hmq : m ≤ q)
variable {I Deck : Fin q → Type} [∀ j, Fintype (I j)]
variable {n : Fin q → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ ((L.pad q j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin q → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
local notation "Vars" => LayerSamplerVariables G I n B
local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

attribute [local irreducible] integerBox

include hmq in

theorem returned_fibers_of_productive_padded_relative_induction
    {oldPatch : PolynomialPatch (Fin nX) s (D + E)} (F : oldPatch.LowestLayerModel m)
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L.pad q j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (L.pad q j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin q → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (N : Fin nX → ℕ) {τ ξ : ℝ} (hτhalf : τ ≤ 1 / 2) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (stride : Fin nX → ℕ)
    (cells : Finset (ColumnResiduePattern (Option Vars) (Fin nX) stride))
    (center : CoefficientTorus (K := Vars) U)
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N
      (fun j => (L.pad q j).poly) hm τ ξ stride cells center)
    (centerLift : ∀ j, U j)
    (productive : Finset A.Path)
    (sample : productive → CoefficientSamplerArrays (K := Vars) I n)
    (read : productive → AllocatedActualCoefficientIndex G (Fin nX) I Deck n B → ℤ)
    (hread : ∀ z : productive,
      AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
        (fun j => (L.pad q j).poly) hm centerLift z.val.1.val z.val.2.val (sample z) (read z))
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain) (hgain1 : gain ≤ 1)
    (herr : ∀ x ∈ integerBox N, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    {p Pearly : ℝ} (hp0 : 0 ≤ p)
    (hDlog : (D : ℝ) ≤ Real.exp p) (hqlog : (q : ℝ) ≤ Real.exp p)
    (hLlog : (oldPatch.kernel.lip : ℝ) ≤ Real.exp p)
    (hNlog : ∀ j, (Fintype.card (L.pad q j).Coord : ℝ) ≤ Real.exp p)
    (hClog : ∀ j, C j ≤ Real.exp p) (hgainlog : Real.exp (-p) ≤ gain)
    (hδearly : δ ≤ Real.exp (-(3 * p + 130)))
    (hPearly : 6 * p + 35 ≤ Pearly)
    (hearly : ∀ C' : Fin q → ℝ, (∀ j, 0 ≤ C' j) →
      (∀ j, C' j ≤ Real.exp Pearly) →
      ∀ j, C' j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {n₀ stage d₀ : ℕ} {discount : ℝ} {cutoff childCost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount cutoff childCost)
    {pchild a Λ : ℝ} (hp2 : 2 ≤ p) (hpchild : p + 2 ≤ pchild)
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hDim : (Fintype.card Vars : ℝ) ≤ pchild)
    (H : ℕ) (hH : H ≤ S.value) (hHcut : Real.exp (cutoff pchild) ≤ H)
    (hDpos : 0 < D) (hrest : ∀ i : Fin E, m < oldPatch.weight (i.natAdd D))
    (hA : relativePatchComplexity oldPatch ≤ pchild)
    (hstage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hproductive : ∀ z : productive,
      AllocatedPathProductivity B U b S N A.widths A.bases
        (relativePatchSourceTest N f a oldPatch) gain z.val)
 :
    ∀ z ∈ productive, ∃ (fixed : {k : Vars // ¬H ≤ A.sides k} → ℤ),
      (∀ k, 0 ≤ fixed k ∧ fixed k < (A.sides k.val : ℤ)) ∧
      RelativePatchSliceConclusion s (fun k : {k : Vars // H ≤ A.sides k} => A.sides k.val)
        (fun u => f (jointIntegerPhysicalSite
          (finiteSplitPoint (fun k : Vars => H ≤ A.sides k) u fixed) (z.1.val,z.2.val)))
        ((1 - discount) ^ (stage + 1) * Λ) (d₀ + s * E) (childCost pchild) := by
  intro z hz
  let z' : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n))
          (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1 :=
    ⟨⟨z.1.val, by
      simpa only [trimmedIntegerBox, Finset.mem_image, mem_integerBox] using z.1.property⟩,
      ⟨z.2.val, by
      simpa only [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_eq]
        using z.2.property⟩⟩
  have hprod : AllocatedPathProductivity B U b S N
      (narrowTrimmedSpatialWidths (G := G)
        (J := PrincipalTupleIndex B (layerSamplerDegree I n))
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N)
      (trimmedIntegerBox N (spatialTrimMargin τ N))
      (relativePatchSourceTest N f a oldPatch) gain z' := by
    exact hproductive ⟨z,hz⟩
  exact F.exists_relative_child_of_productive_padded_recovery
    (m := m) (q := q) (s := s) (D := D) (E := E) (G := G)
    (I := I) (Deck := Deck) (n := n) (R := R) (σ := σ) (A := oldPatch)
    (τ := τ) (ξ := ξ) (δ := δ) (gain := gain) (p := p) (Pearly := Pearly)
    (n₀ := n₀) (stage := stage) (d₀ := d₀) (discount := discount)
    (cutoff := cutoff) (cost := childCost) (pchild := pchild) (a := a) (Λ := Λ)
    L hmq B U b hb o S hR hσ
    ip hip c₀ err hprepare hm hp hσ1 C hC hchart centerLift N A.size_pos A.trim_pos
    hτhalf hξ1 hsize
    z' (sample ⟨z,hz⟩) (read ⟨z,hz⟩) (hread ⟨z,hz⟩)
    hδ hgain hgain1 herr hp0 hDlog hqlog hLlog hNlog hClog hgainlog hδearly hPearly hearly
    ih hp2 hpchild ha haΛ hΛ habsolute hDim H hH hHcut hDpos hrest hA hstage
    f hf hfree hprod

end Erdos3.PolynomialPatch.LowestLayerModel

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators TensorProduct Classical

variable {m q s D E nX : ℕ} {G : Type} [Fintype G] [Nonempty G]
variable (L : RankPreparationFamily (Fin nX) (Fin D) m) (hmq : m ≤ q)
variable {I Deck : Fin q → Type} [∀ j, Fintype (I j)]
variable {n : Fin q → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ ((L.pad q j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin q → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (L.pad q j).Coord) (euclideanSubspace (U j)))]
local notation "Vars" => LayerSamplerVariables G I n B
local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)

include hmq in

theorem exists_normalizedProblem_of_productive_padded_relative_induction
    {oldPatch : PolynomialPatch (Fin nX) s (D + E)} (F : oldPatch.LowestLayerModel m)
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L.pad q j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (L.pad q j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin q → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (N : Fin nX → ℕ) {τ ξ : ℝ} (hτhalf : τ ≤ 1 / 2) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (stride : Fin nX → ℕ)
    (cells : Finset (ColumnResiduePattern (Option Vars) (Fin nX) stride))
    (center : CoefficientTorus (K := Vars) U)
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N
      (fun j => (L.pad q j).poly) hm τ ξ stride cells center)
    (centerLift : ∀ j, U j)
    (hcenter : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun a => centerLift a.1))))
    (productive : Finset A.Path) (hmass : 0 < A.law.mass productive)
    (hsupported : ∀ z : productive, 0 < A.law.weight z.val)
    (sample : productive → CoefficientSamplerArrays (K := Vars) I n)
    (read : productive → AllocatedActualCoefficientIndex G (Fin nX) I Deck n B → ℤ)
    (hread : ∀ z : productive,
      AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ
        (fun j => (L.pad q j).poly) hm centerLift z.val.1.val z.val.2.val (sample z) (read z))
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain) (hgain1 : gain ≤ 1)
    (herr : ∀ x ∈ integerBox N, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    {p Pearly : ℝ} (hp0 : 0 ≤ p)
    (hDlog : (D : ℝ) ≤ Real.exp p) (hqlog : (q : ℝ) ≤ Real.exp p)
    (hLlog : (oldPatch.kernel.lip : ℝ) ≤ Real.exp p)
    (hNlog : ∀ j, (Fintype.card (L.pad q j).Coord : ℝ) ≤ Real.exp p)
    (hClog : ∀ j, C j ≤ Real.exp p) (hgainlog : Real.exp (-p) ≤ gain)
    (hδearly : δ ≤ Real.exp (-(3 * p + 130)))
    (hPearly : 6 * p + 35 ≤ Pearly)
    (hearly : ∀ C' : Fin q → ℝ, (∀ j, 0 ≤ C' j) →
      (∀ j, C' j ≤ Real.exp Pearly) →
      ∀ j, C' j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {n₀ stage d₀ : ℕ} {discount : ℝ} {cutoff childCost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount cutoff childCost)
    {pchild a Λ : ℝ} (hp2 : 2 ≤ p) (hpchild : p + 2 ≤ pchild)
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hDim : (Fintype.card Vars : ℝ) ≤ pchild)
    (H : ℕ) (hH : H ≤ S.value) (hHcut : Real.exp (cutoff pchild) ≤ H)
    (hDpos : 0 < D) (hrest : ∀ i : Fin E, m < oldPatch.weight (i.natAdd D))
    (hA : relativePatchComplexity oldPatch ≤ pchild)
    (hstage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hproductive : ∀ z : productive,
      AllocatedPathProductivity B U b S N A.widths A.bases
        (relativePatchSourceTest N f a oldPatch) gain z.val)
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hchildCost : 0 ≤ childCost pchild) (initialCost : ℝ)
    (hCost : childCost pchild ≤ initialCost) (hHcost : (H : ℝ) ≤ Real.exp initialCost) :
    let normalizationPower := (exists_relative_finite_returned_fiber_normalization.{0,0} s).choose
    let Qnorm := childCost pchild + (Fintype.card Vars : ℝ) + 2
    let Dnorm := min (d₀ + s * E) ⌊childCost pchild⌋₊
    let normalizedBudget := (Qnorm + 2) ^ normalizationPower
    let retainedMass := (A.law.mass productive / ((Dnorm + 1) * (s + 1) ^ Dnorm : ℕ)) *
      Real.exp (-normalizedBudget)
    ∃ (d : ℕ) (patch : PolynomialPatch Vars s d),
      d ≤ Dnorm ∧ d ≤ d₀ + s * E ∧
      (patch.kernel.lip : ℝ) ≤ Real.exp normalizedBudget ∧
      (∀ i, realPolynomialMass (patch.form.center i) ≤ normalizedBudget) ∧
      let := polynomialShearIndexFintype patch.weight (fun i => patch.weight_pos i)
      ∃ P : AllocatedExternalCandidateProblem (E := Deck) A
        (polynomialShearNilmanifold patch.weight s patch.weight_le)
        (RationalTorus.trivialFiltration s) 0 1
        (fun _ y => (patch.shearObservable y : ℂ))
        (fun x => ((f x - (1 - discount) ^ (stage + 1) * Λ : ℝ) : ℂ))
        initialCost retainedMass (Real.exp (-normalizedBudget)),
        P.productive ⊆ productive ∧ P.centerLift = centerLift ∧
          ∀ z, (P.chart z).keep = fun k => H ≤ A.sides k := by
  classical
  have htarget := recursive_discount_target_mem_Icc hdiscount
    ⟨(Real.exp_pos (-p)).le.trans (ha.trans haΛ), hΛ⟩ stage
  have hreturned := F.returned_fibers_of_productive_padded_relative_induction
    (I := I) (Deck := Deck) (n := n) L hmq B U b hb o S hR hσ ip hip c₀ err hprepare hm hp hσ1 C hC hchart
    N hτhalf hξ1 hsize stride cells center A centerLift productive
    sample read hread hδ hgain hgain1 herr hp0 hDlog hqlog hLlog hNlog hClog hgainlog
    hδearly hPearly hearly ih hp2 hpchild ha haΛ hΛ habsolute hDim H hH hHcut hDpos
    hrest hA hstage f hf hfree hproductive
  have hdec : (fun k : Vars => H.decLe (A.sides k)) =
      (fun k : Vars => Classical.propDecidable (H ≤ A.sides k)) := Subsingleton.elim _ _
  rw [hdec] at hreturned
  exact exists_allocatedFixedCenterNormalizedShearProblem (A := A) (E := Deck)
    s (fun k => H ≤ A.sides k) centerLift hcenter productive hmass hsupported
    sample read hread (childCost pchild) initialCost hchildCost hCost
    (fun i => (Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge i.property))).trans hHcost)
    (d₀ + s * E) f ((1 - discount) ^ (stage + 1) * Λ) htarget (fun x hx => hf x (by simpa only [mem_integerBox] using hx)) hξ1 hreturned

end Erdos3.PolynomialPatch.LowestLayerModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedZeroLayerCommonSideInitializationUniform
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical NNReal

theorem exists_unconditioned_commonSide_fixed_patch_family (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ (n₀ : ℕ) {K X : Type*}
      [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
      (P : Fin n₀ → ℕ) [∀ k, NeZero (P k)] (e : K ≃ Fin n₀)
    (S : ℕ), 0 < S → ∀ (_i : X) {p a Λ σ extra : ℝ},
      0 ≤ p → 0 ≤ a → Λ ∈ Set.Icc (0 : ℝ) 1 → 0 < σ → σ ≤ 1 →
      0 ≤ extra → (∀ j, P j ≤ S) →
      (∀ j, (S : ℝ) ≤ Real.exp extra * (P j : ℝ)) →
      ∀ (d₀ : ℕ), RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
      (∀ j, (P j).Prime) → Function.Injective P →
      (∀ j k, P j ≤ 2 ^ (n₀ + 1) * P k) →
      (∀ j, Real.exp p ≤ (P j : ℝ)) →
      ∀ (N : X → ℕ),
        (∀ j, unconditionedSpatialWidthCutoff ((Fintype.card K : ℝ) * S)
          (unconditionedSpatialTrimFraction (Fintype.card X) σ)
          (unconditionedCollisionWidth P σ) ≤ (N j : ℝ)) →
      ∀ (f : (X → ℤ) → ℝ), (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
        IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
        a + σ ≤ (𝔼 x ∈ integerBox N, f x) →
      let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
      let W := trimmedSpatialWidths (K := K) ((Fintype.card K : ℝ) * S) τ N
      let R := spatialTrimMargin τ N
      let q := p + extra + (Fintype.card K : ℝ) + 2
      let D := min d₀ ⌊p + extra⌋₊
      ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
        (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
      let law := selectedJointReference (trimmedIntegerBox N R)
        (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
      ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
        σ / 4 ≤ law.mass productive ∧
        (∀ z ∈ productive, Function.Injective (fun u : ∀ j, ZMod (P j) =>
          jointIntegerPhysicalSite (fun k => residueBoxIntegerPoint P u (e k))
            (z.1.val,z.2.val))) ∧
        (∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1,
          ∀ x ∈ integerBox (fun _ : K => S),
          jointIntegerPhysicalSite x (z.1.val,z.2.val) ∈ integerBox N) ∧
      ∃ (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots K d w)
        (localForm : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          PolynomialSlots K d w)
        (localLaw : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          FiniteProbabilityWeights (integerBox (fun _ : K => S)))
        (retained : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1)),
        d ≤ d₀ ∧ d ≤ D ∧ (∀ j, 1 ≤ w j) ∧ (∀ j, w j ≤ s) ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((q + 2) ^ E) ∧
        (∀ j, realPolynomialMass (B.center j) ≤ (q + 2) ^ E) ∧
        retained ⊆ productive ∧
        (law.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        ((σ / 4) / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        (∀ z ∈ retained, ∃ r, 0 < r ∧
          ∃ (slice : ResidueBoxSlice (fun _ : K => S) r)
            (hlen : ∀ j, 0 < slice.length j),
            (∀ j, Real.exp (-(p + extra)) * (S : ℝ) ≤ (slice.length j : ℝ)) ∧
            localLaw z = slice.fullSliceLaw hlen) ∧
        ∀ z ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw z).mean
          (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
            (B.shearTransformedSlots hw
              ((localForm z).loweringAt (fun j => (x.val j : ℝ)))).patchValue Ψ) := by
  obtain ⟨E, hE, hfixed⟩ := exists_relative_finite_returned_slice_normalization s
  refine ⟨E, hE, ?_⟩
  intro n₀ K X _ _ _ _ P _ e S hS i p a Λ σ extra hp ha hΛ hσ hσ1 hextra
    hPS hratio d₀ habsolute hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean
  let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
  let W := trimmedSpatialWidths (K := K) ((Fintype.card K : ℝ) * S) τ N
  let R := spatialTrimMargin τ N
  let q := p + extra + (Fintype.card K : ℝ) + 2
  let D := min d₀ ⌊p + extra⌋₊
  have hBP : unconditionedResidueSiteBound P ≤ (Fintype.card K : ℝ) * S := by
    exact unconditionedResidueSiteBound_le_commonSide P e S hPS
  obtain ⟨hW, hR, hZ, productive, hmass, hinj, hreturn, _⟩ :=
    exists_unconditioned_rootBudget_absolute_family_equiv s n₀ P e
      ((Fintype.card K : ℝ) * S) hBP i ha hσ hσ1 d₀ habsolute
      hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean
  let law := selectedJointReference (trimmedIntegerBox N R)
    (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
  have hprod : 0 < law.mass productive := (div_pos hσ (by norm_num)).trans_le hmass
  have hnonempty : productive.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty, lt_self_iff_false] at hprod
  obtain ⟨z₀, _⟩ := hnonempty
  let : Nonempty (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) := ⟨z₀⟩
  have hτ : 0 ≤ τ :=
    (unconditionedSpatialTrimFraction_bounds (Fintype.card X) hσ hσ1).1.le
  have hinside (z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1)
      (x : K → ℤ) (hx : x ∈ integerBox (fun _ : K => S)) :
      jointIntegerPhysicalSite x (z.1.val,z.2.val) ∈ integerBox N := by
    exact unconditionedCommonSide_site_mem S hτ N hR z x hx
  have hbound (z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1)
      (x : K → ℤ) (hx : x ∈ integerBox (fun _ : K => S)) :
      f (jointIntegerPhysicalSite x (z.1.val,z.2.val)) ∈ Set.Icc (0 : ℝ) 1 :=
    hf _ (hinside z x hx)
  have hreturned (z) (hz : z ∈ productive) :
      RelativePatchSliceConclusion s (fun _ : K => S)
        (fun x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val))) Λ d₀ (p + extra) := by
    have hprimeReturn : RelativePatchSliceConclusion s
        (coordinateReindexedSides e (fun k => P (e k)))
        (coordinateReindexedFunction e
          (fun x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val)))) Λ d₀ p := by
      have he : coordinateReindexedSides e (fun k => P (e k)) = P := by
        funext j
        exact congrArg P (e.apply_symm_apply j)
      rw [he]
      exact hreturn z hz
    apply (hprimeReturn.coordinateReturn e).enlargeBox (fun k => hPS (e k))
      (fun k => ?_) hextra
    calc
      Real.exp (-extra) * (S : ℝ) ≤
          Real.exp (-extra) * (Real.exp extra * (P (e k) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hratio (e k)) (Real.exp_nonneg _)
      _ = (P (e k) : ℝ) := by rw [← mul_assoc, ← Real.exp_add]; simp
  obtain ⟨localLaw, d, w, hw, Ψ, B, localForm, retained, hd, hd₀, hpos, hws, hΨ, hB,
      hsub, hretained, hcertificate, hlocal⟩ :=
    hfixed law productive hprod (fun _ : K => S) (fun _ => hS) (p + extra)
      (add_nonneg hp hextra) Λ hΛ d₀
      (fun z x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val))) hbound hreturned
  refine ⟨hW, hR, hZ, productive, hmass, hinj, hinside, d, w, hw, Ψ, B,
    localForm, localLaw, retained, hd₀, hd, hpos, hws, hΨ, hB, hsub,
    hretained, ?_, hcertificate, hlocal⟩
  have hle := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hmass
      (by positivity : (0 : ℝ) ≤ ((D + 1) * (s + 1) ^ D : ℕ)))
    (Real.exp_nonneg (-((q + 2) ^ E)))
  exact hle.trans hretained

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

private structure ScalarCommonBoxSource {K X : Type} [Fintype K] [Fintype X]
    [DecidableEq K] (s d₀ D : ℕ) (N : X → ℕ) (τ : ℝ) (sides : K → ℕ)
    (W : Option K × X → ℝ) (f : (X → ℤ) → ℝ) (Λ cost budget mass : ℝ) where
  width_pos : ∀ z, 0 < W z
  proper : ∀ x, 2 * spatialTrimMargin τ N x < N x
  smooth_pos : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z
  rank : ℕ
  patch : PolynomialPatch K s rank
  rank_le : rank ≤ d₀
  rank_le_early : rank ≤ D
  lip_le : (patch.kernel.lip : ℝ) ≤ Real.exp budget
  center_le : ∀ j, realPolynomialMass (patch.form.center j) ≤ budget
  localForm : (trimmedIntegerBox N (spatialTrimMargin τ N) ×
    rectangularWeightIndices 0 W 1) → PolynomialSlots K rank patch.weight
  localLaw : (trimmedIntegerBox N (spatialTrimMargin τ N) ×
    rectangularWeightIndices 0 W 1) → FiniteProbabilityWeights (integerBox sides)
  retained : Finset (trimmedIntegerBox N (spatialTrimMargin τ N) ×
    rectangularWeightIndices 0 W 1)
  mass_le : mass ≤ (selectedJointReference (trimmedIntegerBox N (spatialTrimMargin τ N))
    (trimmedIntegerBox_nonempty N _ proper) (fun _ : X => 1) {0} W width_pos smooth_pos).mass retained
  slice : ∀ z ∈ retained,
    RelativeReturnedFiberLaw (fun _ : K => True) sides cost (localLaw z)
  score : ∀ z ∈ retained, Real.exp (-budget) ≤ (localLaw z).mean
    (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
      (patch.form.shearTransformedSlots patch.weight_mono
        ((localForm z).loweringAt (fun j => (x.val j : ℝ)))).patchValue patch.kernel)

variable {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin 0 → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin 0 → ℝ}
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

local notation "Vars" => LayerSamplerVariables G I n B

theorem exists_allocatedZeroLayer_commonSide_initialization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (S : LayerSamplerScale (G := G) B U b R σ)
      (n₀ : ℕ) (_eG : G ≃ Fin n₀)
      (P : Fin n₀ → ℕ) [∀ j, NeZero (P j)] (_i : X)
      {p a Λ surplus extra : ℝ},
      0 ≤ p → 0 ≤ a → Λ ∈ Set.Icc (0 : ℝ) 1 →
      0 < surplus → surplus ≤ 1 → 0 ≤ extra →
      (∀ j, P j ≤ S.value) →
      (∀ j, (S.value : ℝ) ≤ Real.exp extra * (P j : ℝ)) →
      ∀ (d₀ : ℕ), RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
      (∀ j, (P j).Prime) → Function.Injective P →
      (∀ j k, P j ≤ 2 ^ (n₀ + 1) * P k) →
      (∀ j, Real.exp p ≤ (P j : ℝ)) →
      ∀ (N : X → ℕ),
      (∀ x, unconditionedSpatialWidthCutoff
        ((Fintype.card Vars : ℝ) * S.value)
        (unconditionedSpatialTrimFraction (Fintype.card X) surplus)
        (unconditionedCollisionWidth P surplus) ≤ (N x : ℝ)) →
      ∀ (f : (X → ℤ) → ℝ),
      (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
      a + surplus ≤ (𝔼 x ∈ integerBox N, f x) →
      let τ := unconditionedSpatialTrimFraction (Fintype.card X) surplus
      let q := p + extra + (Fintype.card Vars : ℝ) + 2
      let D := min d₀ ⌊p + extra⌋₊
      let mass := ((surplus / 4) / ((D + 1) * (s + 1) ^ D : ℕ)) *
        Real.exp (-((q + 2) ^ C))
      ∃ (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
          N poly hm τ 1 (fun _ => 1) {0} 0)
        (d : ℕ) (patch : PolynomialPatch Vars s d),
        d ≤ d₀ ∧ d ≤ D ∧
        (patch.kernel.lip : ℝ) ≤ Real.exp ((q + 2) ^ C) ∧
        (∀ j, realPolynomialMass (patch.form.center j) ≤ (q + 2) ^ C) ∧
        letI := polynomialShearIndexFintype patch.weight patch.weight_pos
        ∃ Q : AllocatedExternalCandidateProblem (E := E) A
          (polynomialShearNilmanifold patch.weight s patch.weight_le)
          (RationalTorus.trivialFiltration s) 0 1
          (fun _ y => (patch.shearObservable y : ℂ))
          (fun x => ((f x - Λ : ℝ) : ℂ))
          (p + extra) mass (Real.exp (-((q + 2) ^ C))),
          Q.centerLift = allocatedZeroLayerCenterLift U ∧
          ∀ z, (Q.chart z).keep = fun _ => True := by
  obtain ⟨C, hC, hsource⟩ := exists_unconditioned_commonSide_fixed_patch_family s
  refine ⟨C, hC, ?_⟩
  intro S n₀ eG P _ i p a Λ surplus extra hp ha hΛ hsurplus hsurplus1 hextra
    hPS hratio d₀ habsolute hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean
    τ q D mass
  let e := (zeroLayerVariablesEquiv B).trans eG
  have hfamily := hsource n₀ P e S.value S.positive i hp ha hΛ hsurplus hsurplus1
    hextra hPS hratio d₀ habsolute hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean
  obtain ⟨hW, hproper, hZ, productive, _hmass, _hinjective, _hinside,
    d, w, hw, Ψ, form, localForm, localLaw, retained, hd₀, hdD, hpos, hws,
    hΨ, hform, _hsub, _hmassRelative, hretained, hslice, hscore⟩ := hfamily
  let patch : PolynomialPatch Vars s d := ⟨w, hpos, hws, hw, form, Ψ⟩
  have hslice0 : ∀ z ∈ retained, RelativeReturnedFiberLaw (fun _ : Vars => True)
      (fun _ : Vars => S.value) (p + extra) (localLaw z) := by
    intro z hz
    obtain ⟨r, hr, slice, hlen, hdense, hlawSlice⟩ := hslice z hz
    rw [hlawSlice]
    exact slice.fullSliceLaw_returnedFiberLaw hr hlen hdense
  let data : ScalarCommonBoxSource s d₀ D N τ (fun _ : Vars => S.value)
      (trimmedSpatialWidths (K := Vars) ((Fintype.card Vars : ℝ) * S.value) τ N)
      f Λ (p + extra) ((q + 2) ^ C) mass :=
    ⟨hW, hproper, hZ, d, patch, hd₀, hdD, hΨ, hform, localForm, localLaw,
      retained, hretained, hslice0, hscore⟩
  have hwidth : allocatedExternalCandidateWidths B U b S N τ 1 =
      trimmedSpatialWidths (K := Vars) ((Fintype.card Vars : ℝ) * S.value) τ N := by
    rw [allocatedExternalCandidateWidths_zero_layers, zeroLayerVariables_card]
  have actualData : ScalarCommonBoxSource s d₀ D N τ
      (allocatedExternalCandidateSides B U b S)
      (allocatedExternalCandidateWidths B U b S N τ 1)
      f Λ (p + extra) ((q + 2) ^ C) mass := by
    rw [allocatedExternalCandidateSides_zero_layers_fun, hwidth]
    exact data
  have hNpos (x : X) : 0 < N x := by have hx := actualData.proper x; omega
  have hτ : 0 < τ :=
    (unconditionedSpatialTrimFraction_bounds (Fintype.card X) hsurplus hsurplus1).1
  let A := allocatedExternalCandidateSampler_zero_layers B U b S hb o hR hσ poly hm
    0 N τ 1 (fun _ => 1) {0} hNpos hτ (by norm_num) (fun _ => by norm_num)
    (trimmedIntegerBox_nonempty N _ actualData.proper) actualData.smooth_pos
  let := polynomialShearIndexFintype actualData.patch.weight actualData.patch.weight_pos
  have hlaw : A.law = selectedJointReference
      (trimmedIntegerBox N (spatialTrimMargin τ N))
      (trimmedIntegerBox_nonempty N _ actualData.proper) (fun _ : X => 1) {0}
      (allocatedExternalCandidateWidths B U b S N τ 1)
      actualData.width_pos actualData.smooth_pos :=
    A.law_zero_layers
  have hmassA : mass ≤ A.law.mass actualData.retained := by
    rw [hlaw]
    exact actualData.mass_le
  have hsliceA := actualData.slice
  have hdec : (fun _ : Vars => instDecidableTrue) =
      (fun _ : Vars => Classical.propDecidable True) := Subsingleton.elim _ _
  rw [hdec] at hsliceA
  obtain ⟨Q, _, _, hcenter, hkeep⟩ :=
    exists_allocatedZeroLayerNormalizedShearProblem (E := E) A (fun _ => True) actualData.retained
      hmassA (fun j => (j.property trivial).elim) actualData.patch actualData.localForm
      actualData.localLaw hsliceA f Λ actualData.score
  exact ⟨A, actualData.rank, actualData.patch, actualData.rank_le,
    actualData.rank_le_early, actualData.lip_le, actualData.center_le, Q, hcenter, hkeep⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

private structure UniformScalarCommonBoxSource {K X : Type} [Fintype K] [Fintype X]
    [DecidableEq K] (s d₀ D : ℕ) (N : X → ℕ) (τ : ℝ) (sides : K → ℕ)
    (W : Option K × X → ℝ) (f : (X → ℤ) → ℝ) (Λ cost budget mass : ℝ) where
  width_pos : ∀ z, 0 < W z
  proper : ∀ x, 2 * spatialTrimMargin τ N x < N x
  smooth_pos : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z
  rank : ℕ
  patch : PolynomialPatch K s rank
  rank_le : rank ≤ d₀
  rank_le_early : rank ≤ D
  lip_le : (patch.kernel.lip : ℝ) ≤ Real.exp budget
  center_le : ∀ j, realPolynomialMass (patch.form.center j) ≤ budget
  localForm : (trimmedIntegerBox N (spatialTrimMargin τ N) ×
    rectangularWeightIndices 0 W 1) → PolynomialSlots K rank patch.weight
  localLaw : (trimmedIntegerBox N (spatialTrimMargin τ N) ×
    rectangularWeightIndices 0 W 1) → FiniteProbabilityWeights (integerBox sides)
  retained : Finset (trimmedIntegerBox N (spatialTrimMargin τ N) ×
    rectangularWeightIndices 0 W 1)
  mass_le : mass ≤ (selectedJointReference (trimmedIntegerBox N (spatialTrimMargin τ N))
    (trimmedIntegerBox_nonempty N _ proper) (fun _ : X => 1) {0} W width_pos smooth_pos).mass retained
  slice : ∀ z ∈ retained,
    RelativeReturnedFiberLaw (fun _ : K => True) sides cost (localLaw z)
  score : ∀ z ∈ retained, Real.exp (-budget) ≤ (localLaw z).mean
    (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
      (patch.form.shearTransformedSlots patch.weight_mono
        ((localForm z).loweringAt (fun j => (x.val j : ℝ)))).patchValue patch.kernel)

theorem exists_allocatedZeroLayer_commonSide_initialization_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin 0 → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin 0 → ℝ}
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))],
    ∀ (S : LayerSamplerScale (G := G) B U b R σ)
      (n₀ : ℕ) (_eG : G ≃ Fin n₀)
      (P : Fin n₀ → ℕ) [∀ j, NeZero (P j)] (_i : X)
      {p a Λ surplus extra : ℝ},
      0 ≤ p → 0 ≤ a → Λ ∈ Set.Icc (0 : ℝ) 1 →
      0 < surplus → surplus ≤ 1 → 0 ≤ extra →
      (∀ j, P j ≤ S.value) →
      (∀ j, (S.value : ℝ) ≤ Real.exp extra * (P j : ℝ)) →
      ∀ (d₀ : ℕ), RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
      (∀ j, (P j).Prime) → Function.Injective P →
      (∀ j k, P j ≤ 2 ^ (n₀ + 1) * P k) →
      (∀ j, Real.exp p ≤ (P j : ℝ)) →
      ∀ (N : X → ℕ),
      (∀ x, unconditionedSpatialWidthCutoff
        ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) * S.value)
        (unconditionedSpatialTrimFraction (Fintype.card X) surplus)
        (unconditionedCollisionWidth P surplus) ≤ (N x : ℝ)) →
      ∀ (f : (X → ℤ) → ℝ),
      (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
      a + surplus ≤ (𝔼 x ∈ integerBox N, f x) →
      let τ := unconditionedSpatialTrimFraction (Fintype.card X) surplus
      let q := p + extra + (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2
      let D := min d₀ ⌊p + extra⌋₊
      let mass := ((surplus / 4) / ((D + 1) * (s + 1) ^ D : ℕ)) *
        Real.exp (-((q + 2) ^ C))
      ∃ (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
          N poly hm τ 1 (fun _ => 1) {0} 0)
        (d : ℕ) (patch : PolynomialPatch (LayerSamplerVariables G I n B) s d),
        d ≤ d₀ ∧ d ≤ D ∧
        (patch.kernel.lip : ℝ) ≤ Real.exp ((q + 2) ^ C) ∧
        (∀ j, realPolynomialMass (patch.form.center j) ≤ (q + 2) ^ C) ∧
        letI := polynomialShearIndexFintype patch.weight patch.weight_pos
        ∃ Q : AllocatedExternalCandidateProblem (E := E) A
          (polynomialShearNilmanifold patch.weight s patch.weight_le)
          (RationalTorus.trivialFiltration s) 0 1
          (fun _ y => (patch.shearObservable y : ℂ))
          (fun x => ((f x - Λ : ℝ) : ℂ))
          (p + extra) mass (Real.exp (-((q + 2) ^ C))),
          Q.centerLift = allocatedZeroLayerCenterLift U ∧
          ∀ z, (Q.chart z).keep = fun _ => True := by
  obtain ⟨C, hC, hsource⟩ := exists_unconditioned_commonSide_fixed_patch_family s
  refine ⟨C, hC, ?_⟩
  intro G X _ _ I E J _ _ n B _ U b R σ hb o hR hσ poly hm _
    S n₀ eG P _ i p a Λ surplus extra hp ha hΛ hsurplus hsurplus1 hextra
    hPS hratio d₀ habsolute hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean
    τ q D mass
  let e := (zeroLayerVariablesEquiv B).trans eG
  have hfamily := hsource n₀ P e S.value S.positive i hp ha hΛ hsurplus hsurplus1
    hextra hPS hratio d₀ habsolute hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean
  obtain ⟨hW, hproper, hZ, productive, _hmass, _hinjective, _hinside,
    d, w, hw, Ψ, form, localForm, localLaw, retained, hd₀, hdD, hpos, hws,
    hΨ, hform, _hsub, _hmassRelative, hretained, hslice, hscore⟩ := hfamily
  let patch : PolynomialPatch (LayerSamplerVariables G I n B) s d := ⟨w, hpos, hws, hw, form, Ψ⟩
  have hslice0 : ∀ z ∈ retained, RelativeReturnedFiberLaw (fun _ : (LayerSamplerVariables G I n B) => True)
      (fun _ : (LayerSamplerVariables G I n B) => S.value) (p + extra) (localLaw z) := by
    intro z hz
    obtain ⟨r, hr, slice, hlen, hdense, hlawSlice⟩ := hslice z hz
    rw [hlawSlice]
    exact slice.fullSliceLaw_returnedFiberLaw hr hlen hdense
  let data : UniformScalarCommonBoxSource s d₀ D N τ (fun _ : (LayerSamplerVariables G I n B) => S.value)
      (trimmedSpatialWidths (K := (LayerSamplerVariables G I n B)) ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) * S.value) τ N)
      f Λ (p + extra) ((q + 2) ^ C) mass :=
    ⟨hW, hproper, hZ, d, patch, hd₀, hdD, hΨ, hform, localForm, localLaw,
      retained, hretained, hslice0, hscore⟩
  have hwidth : allocatedExternalCandidateWidths B U b S N τ 1 =
      trimmedSpatialWidths (K := (LayerSamplerVariables G I n B)) ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) * S.value) τ N := by
    rw [allocatedExternalCandidateWidths_zero_layers, zeroLayerVariables_card]
  have actualData : UniformScalarCommonBoxSource s d₀ D N τ
      (allocatedExternalCandidateSides B U b S)
      (allocatedExternalCandidateWidths B U b S N τ 1)
      f Λ (p + extra) ((q + 2) ^ C) mass := by
    rw [allocatedExternalCandidateSides_zero_layers_fun, hwidth]
    exact data
  have hNpos (x : X) : 0 < N x := by have hx := actualData.proper x; omega
  have hτ : 0 < τ :=
    (unconditionedSpatialTrimFraction_bounds (Fintype.card X) hsurplus hsurplus1).1
  let A := allocatedExternalCandidateSampler_zero_layers B U b S hb o hR hσ poly hm
    0 N τ 1 (fun _ => 1) {0} hNpos hτ (by norm_num) (fun _ => by norm_num)
    (trimmedIntegerBox_nonempty N _ actualData.proper) actualData.smooth_pos
  let := polynomialShearIndexFintype actualData.patch.weight actualData.patch.weight_pos
  have hlaw : A.law = selectedJointReference
      (trimmedIntegerBox N (spatialTrimMargin τ N))
      (trimmedIntegerBox_nonempty N _ actualData.proper) (fun _ : X => 1) {0}
      (allocatedExternalCandidateWidths B U b S N τ 1)
      actualData.width_pos actualData.smooth_pos :=
    A.law_zero_layers
  have hmassA : mass ≤ A.law.mass actualData.retained := by
    rw [hlaw]
    exact actualData.mass_le
  have hsliceA := actualData.slice
  have hdec : (fun _ : (LayerSamplerVariables G I n B) => instDecidableTrue) =
      (fun _ : (LayerSamplerVariables G I n B) => Classical.propDecidable True) := Subsingleton.elim _ _
  rw [hdec] at hsliceA
  obtain ⟨Q, _, _, hcenter, hkeep⟩ :=
    exists_allocatedZeroLayerNormalizedShearProblem (E := E) A (fun _ => True) actualData.retained
      hmassA (fun j => (j.property trivial).elim) actualData.patch actualData.localForm
      actualData.localLaw hsliceA f Λ actualData.score
  exact ⟨A, actualData.rank, actualData.patch, actualData.rank_le,
    actualData.rank_le_early, actualData.lip_le, actualData.center_le, Q, hcenter, hkeep⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.UnconditionedScalarScaleNiltestBase
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical NNReal TensorProduct
namespace BooleanCubeKernel

theorem exists_unconditioned_latePrime_niltest_base (s : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∃ H : ℕ, 2 ≤ H ∧
      ∀ (n₀ : ℕ) {X : Type*} [Fintype X] [DecidableEq X]
        (P : Fin n₀ → ℕ) [∀ k, NeZero (P k)] (_i : X)
        {p a Λ σ : ℝ}, 0 ≤ p → 0 ≤ a → Λ ∈ Set.Icc (0 : ℝ) 1 →
        0 < σ → σ ≤ 1 →
        ∀ (d₀ : ℕ), RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
        (∀ k, (P k).Prime) → Function.Injective P →
        (∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j) →
        (∀ k, Real.exp p ≤ (P k : ℝ)) →
        ∀ (N : X → ℕ),
          (∀ j, unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
            (unconditionedSpatialTrimFraction (Fintype.card X) σ)
            (unconditionedCollisionWidth P σ) ≤ (N j : ℝ)) →
        ∀ (f : (X → ℤ) → ℝ), (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
          IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
          a + σ ≤ (𝔼 x ∈ integerBox N, f x) →
      let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
      let W := trimmedSpatialWidths (K := Fin n₀) (unconditionedResidueSiteBound P) τ N
      let R := spatialTrimMargin τ N
      let q := p + (n₀ : ℝ) + 2
      let D := min d₀ ⌊p⌋₊
      ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
        (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
      let law := selectedJointReference (trimmedIntegerBox N R)
        (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
      ∃ (productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1)),
        σ / 4 ≤ law.mass productive ∧
        (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
          jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
        (∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1, ∀ u : ∀ k, ZMod (P k),
          jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N) ∧
      ∃ (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots (Fin n₀) d w)
        (localForm : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          PolynomialSlots (Fin n₀) d w)
        (localLaw : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          FiniteProbabilityWeights (integerBox P))
        (retained : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1))
        (hpos : ∀ j, 1 ≤ w j) (hs : ∀ j, w j ≤ s),
        d ≤ d₀ ∧ d ≤ D ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((q + 2) ^ E) ∧
        (∀ j, realPolynomialMass (B.center j) ≤ (q + 2) ^ E) ∧
        retained ⊆ productive ∧
        (law.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        ((σ / 4) / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        (∀ z ∈ retained, ∃ m, 0 < m ∧ ∃ (S : ResidueBoxSlice P m)
          (hlen : ∀ j, 0 < S.length j),
          (∀ j, Real.exp (-p) * (P j : ℝ) ≤ (S.length j : ℝ)) ∧
          localLaw z = S.fullSliceLaw hlen) ∧
        (∀ z ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw z).mean
          (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
            (B.shearTransformedSlots hw
              ((localForm z).loweringAt (fun j => (x.val j : ℝ)))).patchValue Ψ)) ∧
        (letI := polynomialShearIndexFintype w (fun i => hpos i)
         letI := moduleTopology ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)
         letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)
         letI := realification_moduleTopology_t2 (polynomialShearOrderedBasis w)
         ∃ (F : (polynomialShearNilmanifold w s hs).Space → ℂ)
           (tests : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
             (polynomialShearNilmanifold w s hs).Niltest (fun _ : Fin n₀ => 1)),
           (∀ z, (tests z).observable = F ∧ (tests z).UnitIntervalValued ∧
             (tests z).ComplexityLE (((q + 2) ^ E + 2) ^ H)) ∧
           (∀ z t, (tests z).eval t =
             ((B.shearTransformedSlots hw
               ((localForm z).loweringAt (fun i => (t i : ℝ)))).patchValue Ψ : ℂ)) ∧
           ∀ z ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw z).mean
             (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
               ((tests z).eval x.val).re)) := by
  obtain ⟨E, hE, hbase⟩ := exists_unconditioned_arbitrary_fixed_patch_family s
  obtain ⟨H, hH, hconvert⟩ := exists_fixed_local_patch_ordinary_niltest_family s
  refine ⟨E, hE, H, hH, ?_⟩
  intro n₀ X _ _ P _ i p a Λ σ hp ha hΛ hσ hσ1 d₀ habsolute
    hprime hinj hcompare hcutoff N hN f hf hfree hmean
  obtain ⟨hW, hR, hZ, productive, hprod, hinjective, hinside,
    d, w, hw, Ψ, B, localForm, localLaw, retained, hd₀, hdD, hpos, hs,
    hΨ, hB, hretained, hmass, hmass', hslice, hcorrelation⟩ :=
    hbase n₀ P i hp ha hΛ hσ hσ1 d₀ habsolute hprime hinj hcompare hcutoff
      N hN f hf hfree hmean
  refine ⟨hW, hR, hZ, productive, hprod, hinjective, hinside,
    d, w, hw, Ψ, B, localForm, localLaw, retained, hpos, hs, hd₀, hdD,
    hΨ, hB, hretained, hmass, hmass', hslice, hcorrelation, ?_⟩
  let := polynomialShearIndexFintype w (fun i => hpos i)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)
  let := realification_moduleTopology_t2 (polynomialShearOrderedBasis w)
  let q := p + (n₀ : ℝ) + 2
  have hd : (d : ℝ) ≤ p :=
    (Nat.cast_le.mpr (hdD.trans (Nat.min_le_right _ _))).trans (Nat.floor_le hp)
  have hq : 1 ≤ q + 2 := by
    dsimp [q]
    linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hpq : p ≤ (q + 2) ^ E := by
    have hself : q + 2 ≤ (q + 2) ^ E := le_self_pow₀ hq (by omega)
    dsimp [q] at hself
    linarith [Nat.cast_nonneg (α := ℝ) n₀]
  obtain ⟨F, tests, htests, heval⟩ :=
    hconvert Ψ B localForm hw hpos hs ((q + 2) ^ E)
      (by positivity) (hd.trans hpq) hB hΨ
  refine ⟨F, tests, htests, heval, ?_⟩
  intro z hz
  simpa only [heval, Complex.ofReal_re] using hcorrelation z hz

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical NNReal TensorProduct
namespace BooleanCubeKernel

theorem exists_unconditioned_chosenLatePrime_niltest_base (s n₀ : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ E : ℕ, 2 ≤ E ∧ ∃ H : ℕ, 2 ≤ H ∧
      ∀ {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
        {p t a Λ : ℝ}, 2 ≤ p → p ≤ t → Real.exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
        ∀ (d₀ : ℕ), RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
        (Fintype.card X : ℝ) ≤ p → ∀ (N : X → ℕ),
        (∀ j, Real.exp ((t + 2) ^ C) ≤ (N j : ℝ)) →
        ∀ (f : (X → ℤ) → ℝ), (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
        IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
        ∀ (A : PolynomialPatch X s 0), Real.exp (-p) ≤ relativePatchBoxScore N f a A →
      ∃ (P : Fin n₀ → ℕ) (hprime : ∀ k, (P k).Prime),
        Function.Injective P ∧ (∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j) ∧
        (∀ k, Real.exp t ≤ (P k : ℝ) ∧ (P k : ℝ) ≤ Real.exp (t + (n₀ : ℝ) + 2)) ∧
      let : ∀ k, NeZero (P k) := fun k => ⟨(hprime k).ne_zero⟩
      let σ := Real.exp (-p)
      let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
      let W := trimmedSpatialWidths (K := Fin n₀) (unconditionedResidueSiteBound P) τ N
      let R := spatialTrimMargin τ N
      let q := p + (n₀ : ℝ) + 2
      let D := min d₀ ⌊p⌋₊
      ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
        (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
      let law := selectedJointReference (trimmedIntegerBox N R)
        (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
      ∃ (productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1)),
        σ / 4 ≤ law.mass productive ∧
        (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
          jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
        (∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1, ∀ u : ∀ k, ZMod (P k),
          jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N) ∧
      ∃ (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots (Fin n₀) d w)
        (localForm : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          PolynomialSlots (Fin n₀) d w)
        (localLaw : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          FiniteProbabilityWeights (integerBox P))
        (retained : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1))
        (hpos : ∀ j, 1 ≤ w j) (hs : ∀ j, w j ≤ s),
        d ≤ d₀ ∧ d ≤ D ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((q + 2) ^ E) ∧
        (∀ j, realPolynomialMass (B.center j) ≤ (q + 2) ^ E) ∧
        retained ⊆ productive ∧
        (law.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        ((σ / 4) / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        (∀ z ∈ retained, ∃ m, 0 < m ∧ ∃ (S : ResidueBoxSlice P m)
          (hlen : ∀ j, 0 < S.length j),
          (∀ j, Real.exp (-p) * (P j : ℝ) ≤ (S.length j : ℝ)) ∧
          localLaw z = S.fullSliceLaw hlen) ∧
        (∀ z ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw z).mean
          (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
            (B.shearTransformedSlots hw
              ((localForm z).loweringAt (fun j => (x.val j : ℝ)))).patchValue Ψ)) ∧
        (letI := polynomialShearIndexFintype w (fun i => hpos i)
         letI := moduleTopology ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)
         letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)
         letI := realification_moduleTopology_t2 (polynomialShearOrderedBasis w)
         ∃ (F : (polynomialShearNilmanifold w s hs).Space → ℂ)
           (tests : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
             (polynomialShearNilmanifold w s hs).Niltest (fun _ : Fin n₀ => 1)),
           (∀ z, (tests z).observable = F ∧ (tests z).UnitIntervalValued ∧
             (tests z).ComplexityLE (((q + 2) ^ E + 2) ^ H)) ∧
           (∀ z t, (tests z).eval t =
             ((B.shearTransformedSlots hw
               ((localForm z).loweringAt (fun i => (t i : ℝ)))).patchValue Ψ : ℂ)) ∧
           ∀ z ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw z).mean
             (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
               ((tests z).eval x.val).re)) := by
  obtain ⟨C, hC, hchoose⟩ := exists_unconditioned_late_prime_side_budget n₀
  obtain ⟨E, hE, H, hH, hfamily⟩ := exists_unconditioned_latePrime_niltest_base s
  refine ⟨C, hC, E, hE, H, hH, ?_⟩
  intro X _ _ _ p t a Λ hp hpt ha haΛ hΛ d₀ habsolute hX N hN f hf hfree A hscore
  obtain ⟨P, hprime, hinj, hcompare, hrange, hcutoff, hwidth⟩ := hchoose p t hp hpt
  let : ∀ k, NeZero (P k) := fun k => ⟨(hprime k).ne_zero⟩
  have hNpos (i : X) : 0 < N i := by
    exact_mod_cast (Real.exp_pos ((t + 2) ^ C)).trans_le (hN i)
  have hbox : (integerBox N).Nonempty := by
    refine ⟨fun _ => 0, (mem_integerBox N _).mpr ?_⟩
    intro i
    exact ⟨le_refl _, by exact_mod_cast hNpos i⟩
  have hmean : a + Real.exp (-p) ≤ 𝔼 x ∈ integerBox N, f x :=
    zero_slot_score_mean_lower_bound A N hbox f (Real.exp_pos _) hscore
  have ha0 : 0 ≤ a := (Real.exp_pos (-p)).le.trans ha
  have hΛ0 : 0 ≤ Λ := ha0.trans haΛ
  have hσ1 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hspatial : ∀ j, unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
      (unconditionedSpatialTrimFraction (Fintype.card X) (Real.exp (-p)))
      (unconditionedCollisionWidth P (Real.exp (-p))) ≤ (N j : ℝ) :=
    fun j => (hwidth (Fintype.card X) hX).trans (hN j)
  refine ⟨P, hprime, hinj, hcompare, hrange, ?_⟩
  exact hfamily n₀ P (Classical.choice inferInstance) (by linarith) ha0 ⟨hΛ0, hΛ⟩
    (Real.exp_pos _) hσ1 d₀ habsolute hprime hinj hcompare hcutoff N hspatial f hf hfree hmean

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical NNReal TensorProduct

noncomputable def unconditionedScalarPrimeRatio (n : ℕ) : ℕ :=
  ⌈Real.exp ((n : ℝ) + 2)⌉₊ + 2

theorem unconditionedScalarPrimeRatio_two_le (n : ℕ) :
    2 ≤ unconditionedScalarPrimeRatio n := by
  unfold unconditionedScalarPrimeRatio
  omega

theorem unconditionedScalarPrimeRatio_exp_bound (n : ℕ) (t : ℝ) :
    Real.exp (t + (n : ℝ) + 2) ≤ (unconditionedScalarPrimeRatio n : ℝ) * Real.exp t := by
  have hratio : Real.exp ((n : ℝ) + 2) ≤ (unconditionedScalarPrimeRatio n : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp ((n : ℝ) + 2))
    unfold unconditionedScalarPrimeRatio
    push_cast
    linarith
  calc
    _ = Real.exp ((n : ℝ) + 2) * Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (Real.exp_nonneg t)

private theorem lateScalarScale_ge_input (n r e a c : ℕ)
    (he : 1 ≤ e) (ha : 2 ≤ a) (hc : 2 ≤ c) {p : ℝ} (hp : 2 ≤ p) :
    p ≤ (8 * (((r * n + 1 : ℕ) : ℝ)) * (((p + 2) ^ e + 2) ^ a + 1) + 2) ^ c := by
  have hb : p + 2 ≤ (p + 2) ^ e := le_self_pow₀ (by linarith) (by omega)
  have hs : (p + 2) ^ e + 2 ≤ ((p + 2) ^ e + 2) ^ a :=
    le_self_pow₀ (by linarith) (by omega)
  have hn : (1 : ℝ) ≤ ((r * n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (r * n)
  have ht : p ≤ 8 * (((r * n + 1 : ℕ) : ℝ)) * (((p + 2) ^ e + 2) ^ a + 1) := by
    nlinarith
  have hpw := le_self_pow₀ (by linarith : (1 : ℝ) ≤
    8 * (((r * n + 1 : ℕ) : ℝ)) * (((p + 2) ^ e + 2) ^ a + 1) + 2) (by omega : c ≠ 0)
  linarith

namespace BooleanCubeKernel

theorem exists_unconditioned_scalarScale_niltest_base (s n₀ : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∃ H : ℕ, 2 ≤ H ∧
    ∀ scalarE scalarC scalarF inputPower : ℕ,
      2 ≤ scalarE → 2 ≤ scalarC → 2 ≤ scalarF → 1 ≤ inputPower →
    ∃ U : ℕ, 2 ≤ U ∧
      ∀ {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
        {p a Λ : ℝ}, 2 ≤ p → Real.exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
        ∀ (d₀ : ℕ), RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
        (Fintype.card X : ℝ) ≤ p → ∀ (N : X → ℕ),
        (∀ j, Real.exp ((p + 2) ^ U) ≤ (N j : ℝ)) →
        ∀ (f : (X → ℤ) → ℝ), (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
        IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
        ∀ (A : PolynomialPatch X s 0), Real.exp (-p) ≤ relativePatchBoxScore N f a A →
      let b := (p + 2) ^ inputPower
      let scalarInput := (b + 2) ^ scalarE
      let ratio := unconditionedScalarPrimeRatio n₀
      let target := 8 * ((ratio * n₀ : ℕ) + 1 : ℝ) * (scalarInput + 1)
      let t := (target + 2) ^ scalarC
      (∀ j, Real.exp ((scalarInput + scalarF) ^ scalarF) ≤ (N j : ℝ)) ∧
      ∃ (P : Fin n₀ → ℕ) (hprime : ∀ k, (P k).Prime),
        Function.Injective P ∧ (∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j) ∧
        (∀ k, Real.exp t ≤ (P k : ℝ) ∧ (P k : ℝ) ≤ (ratio : ℝ) * Real.exp t) ∧
      let : ∀ k, NeZero (P k) := fun k => ⟨(hprime k).ne_zero⟩
      let σ := Real.exp (-p)
      let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
      let W := trimmedSpatialWidths (K := Fin n₀) (unconditionedResidueSiteBound P) τ N
      let R := spatialTrimMargin τ N
      let q := p + (n₀ : ℝ) + 2
      let D := min d₀ ⌊p⌋₊
      ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
        (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
      let law := selectedJointReference (trimmedIntegerBox N R)
        (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
      ∃ (productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1)),
        σ / 4 ≤ law.mass productive ∧
        (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
          jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
        (∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1, ∀ u : ∀ k, ZMod (P k),
          jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N) ∧
      ∃ (d : ℕ) (w : Fin d → ℕ) (hw : Monotone w) (Ψ : PatchKernel d)
        (B : PolynomialSlots (Fin n₀) d w)
        (localForm : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          PolynomialSlots (Fin n₀) d w)
        (localLaw : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
          FiniteProbabilityWeights (integerBox P))
        (retained : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1))
        (hpos : ∀ j, 1 ≤ w j) (hs : ∀ j, w j ≤ s),
        d ≤ d₀ ∧ d ≤ D ∧
        (Ψ.lip : ℝ) ≤ Real.exp ((q + 2) ^ E) ∧
        (∀ j, realPolynomialMass (B.center j) ≤ (q + 2) ^ E) ∧
        retained ⊆ productive ∧
        (law.mass productive / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        ((σ / 4) / ((D + 1) * (s + 1) ^ D : ℕ)) *
          Real.exp (-((q + 2) ^ E)) ≤ law.mass retained ∧
        (∀ z ∈ retained, ∃ m, 0 < m ∧ ∃ (S : ResidueBoxSlice P m)
          (hlen : ∀ j, 0 < S.length j),
          (∀ j, Real.exp (-p) * (P j : ℝ) ≤ (S.length j : ℝ)) ∧
          localLaw z = S.fullSliceLaw hlen) ∧
        (∀ z ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw z).mean
          (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
            (B.shearTransformedSlots hw
              ((localForm z).loweringAt (fun j => (x.val j : ℝ)))).patchValue Ψ)) ∧
        (letI := polynomialShearIndexFintype w (fun i => hpos i)
         letI := moduleTopology ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)
         letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra w ℚ)
         letI := realification_moduleTopology_t2 (polynomialShearOrderedBasis w)
         ∃ (F : (polynomialShearNilmanifold w s hs).Space → ℂ)
           (tests : (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1) →
             (polynomialShearNilmanifold w s hs).Niltest (fun _ : Fin n₀ => 1)),
           (∀ z, (tests z).observable = F ∧ (tests z).UnitIntervalValued ∧
             (tests z).ComplexityLE (((q + 2) ^ E + 2) ^ H)) ∧
           (∀ z t, (tests z).eval t =
             ((B.shearTransformedSlots hw
               ((localForm z).loweringAt (fun i => (t i : ℝ)))).patchValue Ψ : ℂ)) ∧
           ∀ z ∈ retained, Real.exp (-((q + 2) ^ E)) ≤ (localLaw z).mean
             (fun x => (f (jointIntegerPhysicalSite x.val (z.1.val,z.2.val)) - Λ) *
               ((tests z).eval x.val).re)) := by
  obtain ⟨baseC, _, E, hE, H, hH, hbase⟩ := exists_unconditioned_chosenLatePrime_niltest_base s n₀
  refine ⟨E, hE, H, hH, ?_⟩
  intro scalarE scalarC scalarF inputPower hscalarE hscalarC _hscalarF hinputPower
  obtain ⟨U, hU, hcutoff⟩ := exists_scalarLatePrimeCutoff_composite_power_budget
    n₀ (unconditionedScalarPrimeRatio n₀) scalarE scalarC scalarF baseC inputPower
  refine ⟨U, hU, ?_⟩
  intro X _ _ _ p a Λ hp ha haΛ hΛ d₀ habsolute hX N hN f hf hfree A hscore
    b scalarInput ratio target t
  obtain ⟨hscalarN, hbaseN⟩ := hcutoff p hp
  have hpt : p ≤ t := by
    simpa only [t, target, ratio, scalarInput, b, Nat.cast_add, Nat.cast_one] using
      lateScalarScale_ge_input n₀ (unconditionedScalarPrimeRatio n₀) inputPower scalarE scalarC
        hinputPower hscalarE hscalarC hp
  obtain ⟨P, hprime, hinj, hcompare, hrange, hfamily⟩ :=
    hbase hp hpt ha haΛ hΛ d₀ habsolute hX N
      (fun j => (Real.exp_le_exp.mpr hbaseN).trans (hN j)) f hf hfree A hscore
  refine ⟨fun j => (Real.exp_le_exp.mpr hscalarN).trans (hN j),
    P, hprime, hinj, hcompare, ?_, hfamily⟩
  intro k
  exact ⟨(hrange k).1, (hrange k).2.trans (unconditionedScalarPrimeRatio_exp_bound n₀ t)⟩

end BooleanCubeKernel
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedReadyPaddedRelativeInitialization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def PreparedCenteredProductiveGoodCenterReadyConclusion
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (_μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    (Ready : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → Prop) : Prop :=
    ∃ (c : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → ∀ j, U j), Measurable c ∧
      (∀ center, coefficientConstantCenter U center =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray U (fun s => c center s.1)))) ∧
    ∃ (sample : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) →
          CoefficientSamplerArrays (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))
      (read : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) → AllocatedActualCoefficientIndex (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fin nX) (PreparedSamplerContinuous prep) E (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℤ),
      (∀ center a, AllocatedCenteredRecoveredSampleReadAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U bW b hb o S hR hσ poly hm (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) (modularInitialRankStrength m (nX + m * M) : ℝ) center (c center) a (sample center a) (read center a)) ∧
      ∀ (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime),
        letI : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
        ∀ (depth : ℕ → ℕ), (∀ p ∈ primes, p ^ depth p ≤ Q) →
        ∃ (center : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) (F : Finset (bases × rectangularWeightIndices 0 width 1)),
          Ready center ∧ gain / 16 < (law center).mass F ∧
          ∀ z ∈ F, 0 < (law center).weight z ∧
            AllocatedPathProductivity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N width bases test gain z ∧
            (∃ c₀ : ∀ j, U j, coefficientConstantCenter U center =
              -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
                (constantCoefficientArray U (fun s => c₀ s.1))) ∧
              allocatedAffineDensity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o hR hσ S poly hm c₀
                (fun k v => (jointIntegerFrame (z.1.val,z.2.val) k v : ℝ)) ≠ 0) ∧
            AllocatedCenteredFramedRecoveredSampleAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o S hR hσ poly hm
              (c center) z.1.val z.2.val (sample center z.1.val z.2.val) (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val)) ∧
            (∏ p ∈ primes, p ^ largestTestedBadDepth depth (allocatedActualPrimeBad (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) primes (modularInitialRankStrength m (nX + m * M) : ℝ)) p (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val))) ≤ (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * quantitativeBadPrimeRadius (gainLog + 8)) ∧
            ∀ t : Fin 2, spatialMatrixBlockThreshold nX (jointSpatialError gainLog) / 2 <
              |Matrix.det (fun i j : Fin nX =>
                spatialMatrixNormalizedEntries e width z.2.val (t,j,i))|

theorem preparedCenteredProductiveGoodCenter_with_ready
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    (Ready : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → Prop)
    (hselected : PreparedCenteredProductiveGoodCenterConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test)
    (hReady : ∀ center, Ready center) :
    PreparedCenteredProductiveGoodCenterReadyConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test Ready := by
  unfold PreparedCenteredProductiveGoodCenterConclusion at hselected
  unfold PreparedCenteredProductiveGoodCenterReadyConclusion
  obtain ⟨c, hc, hcenter, sample, read, hread, hfinite⟩ := hselected
  refine ⟨c, hc, hcenter, sample, read, hread, ?_⟩
  intro primes hprime depth hdepth
  obtain ⟨center, F, hmass, hF⟩ := hfinite primes hprime depth hdepth
  exact ⟨center, F, hReady center, hmass, hF⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def PreparedCenteredProductiveGoodCenterEnhancedConclusion
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (_μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    (Ready : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → Prop)
    (Extra : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U →
      (∀ j, U j) → Finset (bases × rectangularWeightIndices 0 width 1) → Prop) : Prop :=
    ∃ (c : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → ∀ j, U j), Measurable c ∧
      (∀ center, coefficientConstantCenter U center =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray U (fun s => c center s.1)))) ∧
    ∃ (sample : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) →
          CoefficientSamplerArrays (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))
      (read : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → (Fin nX → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) → AllocatedActualCoefficientIndex (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fin nX) (PreparedSamplerContinuous prep) E (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℤ),
      (∀ center a, AllocatedCenteredRecoveredSampleReadAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U bW b hb o S hR hσ poly hm (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) (modularInitialRankStrength m (nX + m * M) : ℝ) center (c center) a (sample center a) (read center a)) ∧
      ∀ (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime),
        letI : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
        ∀ (depth : ℕ → ℕ), (∀ p ∈ primes, p ^ depth p ≤ Q) →
        ∃ (center : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) (F : Finset (bases × rectangularWeightIndices 0 width 1)),
          Ready center ∧ gain / 16 < (law center).mass F ∧
          (∀ z ∈ F, 0 < (law center).weight z ∧
            AllocatedPathProductivity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S N width bases test gain z ∧
            (∃ c₀ : ∀ j, U j, coefficientConstantCenter U center =
              -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
                (constantCoefficientArray U (fun s => c₀ s.1))) ∧
              allocatedAffineDensity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o hR hσ S poly hm c₀
                (fun k v => (jointIntegerFrame (z.1.val,z.2.val) k v : ℝ)) ≠ 0) ∧
            AllocatedCenteredFramedRecoveredSampleAt (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o S hR hσ poly hm
              (c center) z.1.val z.2.val (sample center z.1.val z.2.val) (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val)) ∧
            (∏ p ∈ primes, p ^ largestTestedBadDepth depth (allocatedActualPrimeBad (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedShortAxis (I := PreparedSamplerContinuous prep) U b S.value)) primes (modularInitialRankStrength m (nX + m * M) : ℝ)) p (allocatedJointFrameRead z.1.val (read center z.1.val z.2.val))) ≤ (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * quantitativeBadPrimeRadius (gainLog + 8)) ∧
            ∀ t : Fin 2, spatialMatrixBlockThreshold nX (jointSpatialError gainLog) / 2 <
              |Matrix.det (fun i j : Fin nX =>
                spatialMatrixNormalizedEntries e width z.2.val (t,j,i))|) ∧
          Extra center (c center) F

theorem PreparedCenteredProductiveGoodCenterEnhancedConclusion.toReady
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    (Ready : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → Prop)
    (Extra : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U →
      (∀ j, U j) → Finset (bases × rectangularWeightIndices 0 width 1) → Prop)
    (h : PreparedCenteredProductiveGoodCenterEnhancedConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test Ready Extra) :
    PreparedCenteredProductiveGoodCenterReadyConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test Ready := by
  obtain ⟨c, hc, hcenter, sample, read, hread, hfinite⟩ := h
  refine ⟨c, hc, hcenter, sample, read, hread, ?_⟩
  intro primes hprime depth hdepth
  obtain ⟨center, F, hReady, hmass, hF, _hExtra⟩ := hfinite primes hprime depth hdepth
  exact ⟨center, F, hReady, hmass, hF⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem preparedCenteredProductiveGoodCenterReady_mono
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j : Fin m => RankPreparationLayer.Coord (prep j)) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    {E : Fin m → Type} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
    (stride : Fin nX → ℕ)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ))
    (gainLog gain : ℝ) (Q : ℕ)
    (e : Fin 2 × Fin nX ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (law : (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U) → FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1))
    (N : Fin nX → ℕ) (test : (Fin nX → ℝ) → ℝ)
    (Ready Ready' : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U → Prop)
    (hselected : PreparedCenteredProductiveGoodCenterReadyConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test Ready)
    (hReady : ∀ center, Ready center → Ready' center) :
    PreparedCenteredProductiveGoodCenterReadyConclusion (m := m) (nX := nX) (M := M)
      prep U b S bW hb o hR hσ μ poly hm stride width bases gainLog gain Q e law N test Ready' := by
  unfold PreparedCenteredProductiveGoodCenterReadyConclusion at hselected
  unfold PreparedCenteredProductiveGoodCenterReadyConclusion
  obtain ⟨c, hc, hcenter, sample, read, hread, hfinite⟩ := hselected
  refine ⟨c, hc, hcenter, sample, read, hread, ?_⟩
  intro primes hprime depth hdepth
  obtain ⟨center, F, hready, hmass, hF⟩ := hfinite primes hprime depth hdepth
  exact ⟨center, F, hReady center hready, hmass, hF⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.PolynomialPatch.LowestLayerModel
open VectorPolynomial Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators TensorProduct Classical

variable {m q s D E nX Mslot : ℕ}
variable (L : RankPreparationFamily (Fin nX) (Fin D) m) (hmq : m ≤ q)
variable {Deck : Fin q → Type} [∀ j, Fintype (Deck j)]
variable (U : ∀ j, Submodule ℝ ((L.pad q j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin ((preparedSamplerTransverse (L.pad q)) j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous (L.pad q)) j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin q → ℝ} (S : LayerSamplerScale (G := (EnlargedPreparedCommonKernel q (modularInitialBlockCount q (nX + q * Mslot)))) (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot))) U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (L.pad q j).Coord) (euclideanSubspace (U j)))]

variable (bW : ∀ j, Basis (Deck j) ℤ
  (latticeSection (standardEuclideanLattice (L.pad q j).Coord) (euclideanSubspace (U j))))
variable [MeasurableSpace (CoefficientTorus (K := (LayerSamplerVariables (EnlargedPreparedCommonKernel q (modularInitialBlockCount q (nX + q * Mslot))) (PreparedSamplerContinuous (L.pad q)) (preparedSamplerTransverse (L.pad q)) (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot))))) U)]
variable (μ : Measure (CoefficientTorus (K := (LayerSamplerVariables (EnlargedPreparedCommonKernel q (modularInitialBlockCount q (nX + q * Mslot))) (PreparedSamplerContinuous (L.pad q)) (preparedSamplerTransverse (L.pad q)) (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot))))) U))

include hmq in

theorem exists_normalizedProblem_of_preparedReady_relative_induction
    {oldPatch : PolynomialPatch (Fin nX) s (D + E)} (F : oldPatch.LowestLayerModel m)
    (ip : Fin D → MvPolynomial (Fin nX) ℤ) (hip : ∀ i, (ip i).totalDegree ≤ m)
    (c₀ : Fin D → ℝ) (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ))
    (hprepare : VectorPolynomial.ofCoordinates (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
      L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c₀) + err)
    (hm : ∀ j d, coefficients (L.pad q j).poly d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (L.pad q j).poly)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin q → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (N : Fin nX → ℕ) {τ ξ : ℝ} (hτhalf : τ ≤ 1 / 2) (hξ1 : ξ ≤ 1)
    (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (stride : Fin nX → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel q (modularInitialBlockCount q (nX + q * Mslot))) (PreparedSamplerContinuous (L.pad q)) (preparedSamplerTransverse (L.pad q)) (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot))))) (Fin nX) stride))
    (Acandidate : AllocatedExternalCandidateSamplerFamily (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot))) U b S hb o hR hσ N
      (fun j => (L.pad q j).poly) hm τ ξ stride cells)
    {δ gain : ℝ} (hδ : 0 ≤ δ) (hgain : 0 < gain) (hgain1 : gain ≤ 1)
    (herr : ∀ x ∈ integerBox N, ∀ i, |eval (fun z => (x z : ℝ)) err i| ≤ δ)
    {p Pearly : ℝ} (hp0 : 0 ≤ p)
    (hDlog : (D : ℝ) ≤ Real.exp p) (hqlog : (q : ℝ) ≤ Real.exp p)
    (hLlog : (oldPatch.kernel.lip : ℝ) ≤ Real.exp p)
    (hNlog : ∀ j, (Fintype.card (L.pad q j).Coord : ℝ) ≤ Real.exp p)
    (hClog : ∀ j, C j ≤ Real.exp p) (hgainlog : Real.exp (-p) ≤ gain)
    (hδearly : δ ≤ Real.exp (-(3 * p + 130)))
    (hPearly : 6 * p + 35 ≤ Pearly)
    (hearly : ∀ C' : Fin q → ℝ, (∀ j, 0 ≤ C' j) →
      (∀ j, C' j ≤ Real.exp Pearly) →
      ∀ j, C' j * ((Fintype.card ((PreparedSamplerContinuous (L.pad q)) j) : ℝ) + 1) * R j ≤ 1 / 4)
    {n₀ stage d₀ : ℕ} {discount : ℝ} {cutoff childCost : ℝ → ℝ}
    (ih : RelativePatchInductionRule s n₀ stage discount cutoff childCost)
    {pchild a Λ : ℝ} (hp2 : 2 ≤ p) (hpchild : p + 2 ≤ pchild)
    (ha : Real.exp (-p) ≤ a) (haΛ : a ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hDim : (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel q (modularInitialBlockCount q (nX + q * Mslot))) (PreparedSamplerContinuous (L.pad q)) (preparedSamplerTransverse (L.pad q)) (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot)))) : ℝ) ≤ pchild)
    (H : ℕ) (hH : H ≤ S.value) (hHcut : Real.exp (cutoff pchild) ≤ H)
    (hDpos : 0 < D) (hrest : ∀ i : Fin E, m < oldPatch.weight (i.natAdd D))
    (hA : relativePatchComplexity oldPatch ≤ pchild)
    (hstage : relativePatchDistinctWeights oldPatch ≤ stage + 1)
    (f : (Fin nX → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hchildCost : 0 ≤ childCost pchild) (initialCost : ℝ)
    (hCost : childCost pchild ≤ initialCost) (hHcost : (H : ℝ) ≤ Real.exp initialCost)
    (gainLog : ℝ) (Qgood : ℕ) (eReady : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel q (modularInitialBlockCount q (nX + q * Mslot))))
    (Ready : CoefficientTorus (K := (LayerSamplerVariables (EnlargedPreparedCommonKernel q (modularInitialBlockCount q (nX + q * Mslot))) (PreparedSamplerContinuous (L.pad q)) (preparedSamplerTransverse (L.pad q)) (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot))))) U → Prop)
    (hready : PreparedCenteredProductiveGoodCenterReadyConclusion
      (m := q) (nX := nX) (M := Mslot) (L.pad q) U b S bW hb o hR hσ μ
      (fun j => (L.pad q j).poly) hm stride
      (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot))) U b S N τ ξ) (Acandidate 0).bases
      gainLog gain Qgood eReady Acandidate.law N (relativePatchSourceTest N f a oldPatch) Ready) :
    PreparedCenteredProductiveGoodCenterEnhancedConclusion
      (m := q) (nX := nX) (M := Mslot) (L.pad q) U b S bW hb o hR hσ μ
      (fun j => (L.pad q j).poly) hm stride
      (allocatedExternalCandidateWidths (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot))) U b S N τ ξ) (Acandidate 0).bases
      gainLog gain Qgood eReady Acandidate.law N (relativePatchSourceTest N f a oldPatch) Ready
      (fun center centerLift productive =>
        AllocatedNormalizedCandidateConclusion (E := Deck) (A := Acandidate center)
          s (fun k => H ≤ (Acandidate center).sides k) centerLift productive
          (childCost pchild) initialCost (d₀ + s * E) f ((1 - discount) ^ (stage + 1) * Λ)) := by
  classical
  let : Nonempty (EnlargedPreparedCommonKernel q (modularInitialBlockCount q (nX + q * Mslot))) := ⟨enlargedPreparedCommonCanonicalSelection q
    (modularInitialBlockCount q (nX + q * Mslot)) 0 (Nat.zero_le q) 0⟩
  unfold PreparedCenteredProductiveGoodCenterReadyConclusion at hready
  unfold PreparedCenteredProductiveGoodCenterEnhancedConclusion
  obtain ⟨c, hc, hcenter, sample, read, hglobal, hfinite⟩ := hready
  refine ⟨c, hc, hcenter, sample, read, hglobal, ?_⟩
  intro primes hprime
  let : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
  intro depth hdepth
  obtain ⟨center, productive, hReady, hmass, hF⟩ := hfinite primes hprime depth hdepth
  refine ⟨center, productive, hReady, hmass, hF, ?_⟩
  have hmasspos : 0 < (Acandidate center).law.mass productive :=
    lt_trans (div_pos hgain (by norm_num)) hmass
  have hdecG : instDecidableEqFin
      ((q + 1) * (q + 3) + (q + 1) * modularInitialBlockCount q (nX + q * Mslot)) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have hinit := F.exists_normalizedProblem_of_productive_padded_relative_induction
    (m := m) (q := q) (s := s) (D := D) (E := E) (nX := nX) (Deck := Deck)
    (R := R) (σ := σ) (τ := τ) (ξ := ξ) (δ := δ) (gain := gain)
    (p := p) (Pearly := Pearly) (n₀ := n₀) (stage := stage) (d₀ := d₀)
    (discount := discount) (cutoff := cutoff) (childCost := childCost)
    (pchild := pchild) (a := a) (Λ := Λ)
    L hmq (EnlargedPreparedCommonSamplerBlock (L.pad q) (modularInitialBlockCount q (nX + q * Mslot))) U b hb o S hR hσ ip hip c₀ err hprepare hm hp hσ1 C hC hchart
    N hτhalf hξ1 hsize stride cells center (Acandidate center)
    (c center) (hcenter center) productive hmasspos
    (fun z => (hF z.val z.property).1)
    (fun z => sample center z.val.1.val z.val.2.val)
    (fun z => allocatedJointFrameRead z.val.1.val (read center z.val.1.val z.val.2.val))
    (fun z => (hF z.val z.property).2.2.2.1)
    hδ hgain hgain1 herr hp0 hDlog hqlog hLlog hNlog hClog hgainlog hδearly hPearly hearly
    ih hp2 hpchild ha haΛ hΛ habsolute hDim H hH hHcut hDpos hrest hA hstage f hf hfree
    (fun z => by
      have hz := (hF z.val z.property).2.1
      rw [hdecG] at hz
      exact hz) hdiscount hchildCost initialCost hCost hHcost
  exact hinit

end Erdos3.PolynomialPatch.LowestLayerModel

end

end OAI
end

