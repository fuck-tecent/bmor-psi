import Conjectures.Erdos.ProgressionsPort.G0139
import Conjectures.Erdos.ProgressionsPort.G0140

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedNormalizedIdealCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ) [NeZero d] (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "O" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridAxes" => {a // grid a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

attribute [local instance 2000] fullGridCoverAxisDecidableEq

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} →
  ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

theorem exists_allocated_normalized_clipped_full_grid_cover
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a : gridAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a).1 (ig a).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ finiteRowChartRadius (rowSets j).card (Fintype.card (I j)) (C j) (T j)) :
    ∃ g : (∀ a, (e a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card gridAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      (∀ k s (u : ∀ j, euclideanSubspace (U j)) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w j))) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        g k s (fun a => ((((u a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) =
          allocatedFullGridSiteFactor (G := G) B U b (R := R) e ig k s
            (fun a => ((w (ig a).1).2 (ig a).2 : ZMod ((e a).period (k a))))
            (allocatedFullMixedSiteValue (R := R) U b w) / 2) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
          {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ),
        (∀ v, f v ≠ 0 → ∀ a : {a // ¬grid a}, ∀ t : O a.val.1,
          |v ⟨a, t⟩| ≤ T a.val.1 * R a.val.1) →
        ∀ {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            allocatedClippedFullGridSiteProfile B U b S rowSets d T hR hσ x hb o bW q y₀ hcell f e
                (physicalCubeRowSample U d rows p hm v) =
              allocatedClippedFullGridGlobalPrefactor B U b S rowSets d T x hb o bW q y₀ f
                (physicalCubeRowSample U d rows p hm v) *
                ∑ k, coverSiteCoefficient e k * ∏ s,
                  g k s (fun a => (((eval (fun z => (physicalCubeVertexValue v s z : ℝ))
                    (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) := by
  obtain ⟨g, hg, hc, hsite, hv⟩ := exists_allocated_normalized_cover_site_expansion (G := G)
    (A := gridAxes) (S := Finset (Fin dim)) B U b e ig hR he Q hQ
    o Cforward hforward K hK hb bW
  refine ⟨g, hg, hc, hsite, ?_⟩
  intro x f hf X p hp hm v
  by_cases hy : physicalCubeRowSample U d rows p hm v ∈ chart '' region
  · obtain ⟨z, hz, hzy⟩ := hy
    rw [← hzy, allocatedClippedFullGridGlobalPrefactor_apply B U b S rowSets d T x hb o bW q y₀ f z,
      allocatedClippedFullGridSiteProfile_mixed B U b S rowSets d T hR hσ x hb o bW q y₀ hcell f e z hz]
    by_cases hzero : allocatedClippedFullGridPrefactor B U b S rowSets d T x hb o bW q y₀ f z = 0
    · rw [hzero, zero_mul, zero_mul]
    · have hs := allocatedClippedFullGridPrefactor_sites_quarter B U b S rowSets d T hR x hb o bW q y₀ f
        hT hf C hC hchart
        (fun j => finiteRowChartRadius_budget _ _ (hC j) (hT j) (hR j).le (hsmall j)) z hz hzero
      have hmatch := physicalRowChart_base_matching U o b hb bW d p hp hm v z hzy
      have hval := hv
        (fun s => physicalEuclideanSitePoint U p hm (fun z => (physicalCubeVertexValue v s z : ℝ)))
        (fun s j => mixedArrayRegroup (I j) (Fin (n j)) Unit
          ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) hmatch
        (fun s j i => (hs s j (Set.mem_univ j) () (Set.mem_univ ())).1 i)
      apply congrArg (fun a : ℂ =>
        allocatedClippedFullGridPrefactor B U b S rowSets d T x hb o bW q y₀ f z * a)
      rw [allocatedFullGridSiteApproximation_mixed B U b S rowSets d e z]
      simpa only [allocatedGridNaturalScale, physicalEuclideanSitePoint_apply,
        mixedArrayRegroup_apply] using hval.symm
  · rw [allocatedClippedFullGridSiteProfile_zero B U b S rowSets d T hR hσ x hb o bW q y₀ hcell f e _ hy,
      allocatedClippedFullGridGlobalPrefactor_zero B U b S rowSets d T x hb o bW q y₀ f _ hy,
      zero_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ) [NeZero d] (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "O" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridAxes" => {a // grid a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} →
  ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

theorem exists_allocated_normalized_full_grid_ideal_cover
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a : gridAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a).1 (ig a).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets C j) :
    ∃ g : (∀ a, (e a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card gridAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      (∀ k s (u : ∀ j, euclideanSubspace (U j)) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w j))) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        g k s (fun a => ((((u a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) =
          allocatedFullGridSiteFactor (G := G) B U b (R := R) e ig k s
            (fun a => ((w (ig a).1).2 (ig a).2 : ZMod ((e a).period (k a))))
            (allocatedFullMixedSiteValue (R := R) U b w) / 2) ∧
      ∀ (δ : ℝ≥0), 0 < δ → δ ≤ 1 →
        ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
          {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            allocatedClippedFullGridSiteProfile B U b S rowSets d (allocatedIdealCoverSupport (G := G) B rowSets)
                hR hσ x hb o bW q y₀ hcell
                (allocatedPhysicalLongIdeal B U b hR S rowSets δ) e
                (physicalCubeRowSample U d rows p hm v) =
              allocatedClippedFullGridGlobalPrefactor B U b S rowSets d (allocatedIdealCoverSupport (G := G) B rowSets)
                x hb o bW q y₀
                (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
                (physicalCubeRowSample U d rows p hm v) *
                ∑ k, coverSiteCoefficient e k * ∏ s,
                  g k s (fun a => (((eval (fun z => (physicalCubeVertexValue v s z : ℝ))
                    (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) := by
  obtain ⟨g, hg, hc, hsite, hv⟩ := exists_allocated_normalized_clipped_full_grid_cover B U b hR hσ S
    d q y₀ hcell hb o bW e he Q hQ Cforward hforward K hK
    (allocatedIdealCoverSupport (G := G) B rowSets) (allocatedIdealCoverSupport_nonneg (G := G) B rowSets)
    C hC hchart hsmall
  refine ⟨g, hg, hc, hsite, ?_⟩
  intro δ hδ hδ1 x X p hp hm v
  exact hv x (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
    (allocatedPhysicalLongIdeal_cover_support B U b hR S rowSets δ hδ hδ1) p hp hm v

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedNormalizedProductCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ) [NeZero d] (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "O" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridAxes" => {a // grid a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

attribute [local instance 2000] fullGridCoverAxisDecidableEq

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} →
  ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

theorem exists_allocated_normalized_product_full_grid_cover
    {Nt V Cc Hs : gridAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L (Hs a))
    (Q : ℝ≥0) (hQ : ∀ a : gridAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a).1 (ig a).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (r : ℝ≥0) (hr : 0 < r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) *
      (Fintype.card (Finset (Fin dim)) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)))) ≤ 1 / 4) :
    ∃ g : (∀ a, (e a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card gridAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      (∀ k s (u : ∀ j, euclideanSubspace (U j)) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w j))) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        g k s (fun a => ((((u a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) =
          allocatedFullGridSiteFactor (G := G) B U b (R := R) e ig k s
            (fun a => ((w (ig a).1).2 (ig a).2 : ZMod ((e a).period (k a))))
            (allocatedFullMixedSiteValue (R := R) U b w) / 2) ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
          {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
        {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            allocatedProductFullGridProfile B U b S rowSets d r hr x hb o bW q y₀ f hR hσ hcell e
                (physicalCubeRowSample U d rows p hm v) =
              allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f
                (physicalCubeRowSample U d rows p hm v) *
                ∑ k, coverSiteCoefficient e k * ∏ s,
                  g k s (fun a => (((eval (fun z => (physicalCubeVertexValue v s z : ℝ))
                    (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) := by
  obtain ⟨g, hg, hc, hsite, hv⟩ := exists_allocated_normalized_cover_site_expansion (G := G)
    (A := gridAxes) (S := Finset (Fin dim)) B U b e ig hR he Q hQ
    o Cforward hforward K hK hb bW
  refine ⟨g, hg, hc, hsite, ?_⟩
  intro x f X p hp hm v
  by_cases hy : physicalCubeRowSample U d rows p hm v ∈ chart '' region
  · obtain ⟨z, hz, hzy⟩ := hy
    rw [← hzy, allocatedProductFullGridProfile_mixed B U b S rowSets d r hr x hb o bW q y₀ f
      hR hσ hcell e z hz]
    by_cases hzero : allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f (chart z) = 0
    · rw [hzero, zero_mul, zero_mul]
    · have hcut : allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr (chart z) ≠ 0 :=
        (mul_ne_zero_iff.mp hzero).1
      have hs := allocatedProductSiteCutoff_sites_quarter B U b S rowSets o hb bW d r hr hR
        C hC hchart hbudget z hz hcut
      have hmatch := physicalRowChart_base_matching U o b hb bW d p hp hm v z hzy
      have hval := hv
        (fun s => physicalEuclideanSitePoint U p hm (fun z => (physicalCubeVertexValue v s z : ℝ)))
        (fun s j => mixedArrayRegroup (I j) (Fin (n j)) Unit
          ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) hmatch
        (fun s j i => (hs s j (Set.mem_univ j) () (Set.mem_univ ())).1 i)
      apply congrArg (fun a : ℂ =>
        allocatedProductFullGridPrefactor B U b S rowSets d r hr x hb o bW q y₀ f (chart z) * a)
      rw [allocatedFullGridSiteApproximation_mixed B U b S rowSets d e z]
      simpa only [allocatedGridNaturalScale, physicalEuclideanSitePoint_apply,
        mixedArrayRegroup_apply] using hval.symm
  · rw [allocatedProductFullGridProfile_zero B U b S rowSets d r hr x hb o bW q y₀ f hR hσ hcell e _ hy,
      allocatedProductFullGridPrefactor_zero B U b S rowSets d r hr x hb o bW q y₀ f _ hy, zero_mul]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedSupportedSlicedFullGridSite
noncomputable section
namespace OAI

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

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "denom" => inactiveDenominator gamma
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "torusA" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "torusI" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

include hq in
theorem exists_allocatedSupportedSliced_mixed_grid_site_expansion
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
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ1 : σ j ≤ 1) :
    let d := rows.card
    let ta := (layerTailDegree m + 1) * d
    let ti := degree * d
    let Va := ((torusA : ℝ) / (2 * gamma)) / δ ^ degree
    let Vi := (torusI : ℝ) * cost / δ ^ degree
    let Wa := (torusA : ℝ) ^ d / δ ^ ta
    let Wi := ((torusI : ℝ) * cost) ^ d / δ ^ ti
    let ζa := positiveModerateRetainedBias j.val d ta P Va Wa ε
    let ζi := uniformBlockRetainedBias j.val d ti P Vi Wi ε
    let fa := Real.toNNReal (positiveRetainedFrequencyBound j.val d P Va ζa)
    let fi := Real.toNNReal (uniformScaledRetainedFrequencyBound j.val d P Vi ζi)
    let ca := positiveModerateSpectrumCardBudget j.val d ta P Va Wa 1 + 1
    let ci := uniformSpectrumAbsoluteCap j.val d ti P Vi Wi
    let Kmax := allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i T
    let R0 := (d : ℝ) *
      ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) * R j)
    ∀ {Q : ℝ}, 0 ≤ Q → R0 + 1 / 4 ≤ Real.exp Q →
      (ε / (ca + 1))⁻¹ ≤ Real.exp Q → (ε / (ci + 1))⁻¹ ≤ Real.exp Q →
      ((CircleFourier.characterLipConstant * (d * fa) + 4) * (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q →
      ((CircleFourier.characterLipConstant * (d * fi) + 4) * (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q →
      (Kmax : ℝ) ^ d ≤ Real.exp Q →
      ((d * (2 * (Kmax : ℝ≥0) ^ 2) * (Kmax : ℝ≥0) ^ d) * (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q →
      ε⁻¹ ≤ Real.exp Q →
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        (max 1 (max (positiveModerateSpectrumCardBudget j.val d ta P Va Wa ε)
          (uniformSpectrumSizeConstant j.val d ti P Vi Wi /
            ε ^ max (majorArcSpectrumExponent j.val d) (majorArcLengthExponent j.val * ti))) *
          Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
        (max 1 (max (positiveRetainedDenominatorBound j.val d ta P Va Wa ζa)
          (uniformScaledRetainedDenominatorBound j.val d ti P Vi Wi ζi)))
        (max 1 (max ca ci) * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (R0 + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ 2 * ε := by
  intro d ta ti Va Vi Wa Wi ζa ζi fa fi ca ci Kmax R0 Q hQ hRQ hεa hεi hfa hfi hKQ hKLQ hεQ
  rcases allocatedSlicedGrid_cases B U basis S j i H hgrid hδ hdense
      ((Fintype.card α + 1) * q) T hQT with hsmall | ⟨hsize, hcases⟩
  · obtain ⟨e, he, herr⟩ := exists_allocatedSupportedSliced_bounded_grid_site_expansion
      B U basis hR hσ S q r H step c hH hsubset hcell j i hσ1 hgrid rows hsmall hε hQ hRQ hKQ hKLQ hεQ
    refine ⟨e, he.mono ?_ (le_max_left _ _) ?_ le_rfl le_rfl, ?_⟩
    · exact le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_left _ _)
    · exact le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_left _ _)
    · intro x y hy
      exact (herr x y hy).trans (by linarith)
  · rcases hcases with ⟨ha, hlength⟩ | ⟨hi, hl, hlength⟩
    · let M := torusA * height
      have hM : 0 < M := Nat.mul_pos (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
      let : NeZero M := ⟨hM.ne'⟩
      obtain ⟨e, he, herr⟩ := exists_allocatedSupportedSliced_grid_site_expansion
        B U basis hR hσ S q hq r H step c hH hsubset hcell j i ha hsize hgrid hδ hlength hstep
        A hA P hcP hsP hstride (M := M) rfl rows hrows hBa hε hε1 hσ1 hε hQ hRQ hεa hfa
      refine ⟨e, he.mono ?_ ?_ ?_ le_rfl le_rfl, ?_⟩
      · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_nonneg _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_nonneg _)
      · intro x y hy
        simpa only [two_mul] using herr x y hy
    · let M := torusI * height
      have hM : 0 < M := Nat.mul_pos (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
      let : NeZero M := ⟨hM.ne'⟩
      obtain ⟨e, he, herr⟩ := exists_allocatedSupportedSliced_inactive_grid_site_expansion
        B U basis hR hσ S q hq r H step c hH hsubset hcell j i hsize hgrid hi hl hδ hlength hstep
        A hA P hP hsP hstride (M := M) rfl rows hrows hBi hε hε1 hσ1 hε hQ hRQ hεi hfi
      refine ⟨e, he.mono ?_ ?_ ?_ le_rfl le_rfl, ?_⟩
      · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_nonneg _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
      · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_nonneg _)
      · intro x y hy
        simpa only [two_mul] using herr x y hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3
open scoped NNReal

def slicedGridSiteLog {A : Type*} [Semiring A]
    (n d ta ti : ℕ) (D p E : A) : A :=
  positiveRetainedComplexityLog n d ta p p p E +
  uniformSpectrumCardLog n d ti p p p E + uniformRetainedFrequencyLog n d ti p p p E +
  uniformRetainedDenominatorLog n d ti p p p E +
  positiveSpectrumCardLog n d ta p p p 0 + uniformSpectrumSizeLog n d ti p p p +
  (D + 2) * p + E + 2 * D + 20

theorem slicedGridSiteLog_bounds (n d ta ti : ℕ) {D p E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E) :
    let Q := slicedGridSiteLog n d ta ti D p E
    0 ≤ Q ∧ p ≤ Q ∧ E ≤ Q ∧
      positiveRetainedComplexityLog n d ta p p p E + 2 * D + 13 ≤ Q ∧
      uniformSpectrumCardLog n d ti p p p E ≤ Q ∧
      uniformRetainedFrequencyLog n d ti p p p E + 2 * D + 13 ≤ Q ∧
      uniformRetainedDenominatorLog n d ti p p p E ≤ Q ∧
      positiveSpectrumCardLog n d ta p p p 0 + 2 + E ≤ Q ∧
      uniformSpectrumSizeLog n d ti p p p + 2 + E ≤ Q ∧
      D * p ≤ Q ∧ 2 * D + (D + 2) * p + 1 ≤ Q := by
  have ha := (positiveRetainedComplexityLog_bounds n d ta hp hp hp hE).1
  obtain ⟨_, hc, hf, ht⟩ := uniformRetainedLogs_nonneg n d ti hp hp hp hE
  have hca := (positiveRetainedLogs_nonneg n d ta hp hp hp (le_refl (0 : ℝ))).2.1
  have hci := (uniformSpectrumLogs_nonneg n d ti hp hp hp).2.2
  have hDp := mul_nonneg hD hp
  dsimp only
  unfold slicedGridSiteLog
  constructor; · positivity
  constructor; · nlinarith
  constructor; · nlinarith
  constructor; · nlinarith
  constructor; · nlinarith
  constructor; · nlinarith
  constructor; · nlinarith
  constructor; · nlinarith
  constructor; · nlinarith
  constructor <;> nlinarith

theorem boundedGridResources_exp_bound (c d K : ℕ) {D p : ℝ}
    (_hD : 0 ≤ D) (hp : 0 ≤ p) (hc : (c : ℝ) ≤ D) (hd : (d : ℝ) ≤ D)
    (hK : (K : ℝ) ≤ Real.exp p) :
    (K : ℝ) ^ d ≤ Real.exp (D * p) ∧
    (((d * (2 * (K : ℝ≥0) ^ 2) * (K : ℝ≥0) ^ d) * (2 : ℝ≥0) ^ c : ℝ≥0) : ℝ) ≤
      Real.exp (2 * D + (D + 2) * p + 1) := by
  have hKd := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg K) hK hp d hd
  have hK2 := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg K) hK hp 2 le_rfl
  have ht : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have htc : (2 : ℝ) ^ c ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) ht (by norm_num) c hc
  have hdr : (d : ℝ) ≤ Real.exp D := hd.trans (by linarith [Real.add_one_le_exp D])
  have hprod := mul_le_mul
    (mul_le_mul (mul_le_mul hdr (mul_le_mul ht hK2 (by positivity) (Real.exp_nonneg _))
      (by positivity) (by positivity)) hKd (by positivity) (by positivity))
    htc (by positivity) (by positivity)
  simp only [← Real.exp_add] at hprod
  refine ⟨hKd, ?_⟩
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat]
  exact hprod.trans_eq (by congr 1; ring)

theorem slicedGridSite_numerics (c n d ta ti K : ℕ) {D p E U Va Vi Wa Wi ε R0 : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hc : (c : ℝ) ≤ D) (hd : (d : ℝ) ≤ D)
    (hU : 1 ≤ U) (hVa : 0 ≤ Va) (hVi : 0 ≤ Vi) (hWa : 0 ≤ Wa) (hWi : 0 ≤ Wi)
    (hUp : U ≤ Real.exp p) (hVap : Va ≤ Real.exp p) (hVip : Vi ≤ Real.exp p)
    (hWap : Wa ≤ Real.exp p) (hWip : Wi ≤ Real.exp p)
    (hKp : (K : ℝ) ≤ Real.exp p) (hRp : R0 + 1 / 4 ≤ Real.exp p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεE : ε⁻¹ ≤ Real.exp E) :
    let Q := slicedGridSiteLog n d ta ti D p E
    let ζa := positiveModerateRetainedBias n d ta U Va Wa ε
    let ζi := uniformBlockRetainedBias n d ti U Vi Wi ε
    let ca := positiveModerateSpectrumCardBudget n d ta U Va Wa 1 + 1
    let ci := uniformSpectrumAbsoluteCap n d ti U Vi Wi
    0 ≤ Q ∧ R0 + 1 / 4 ≤ Real.exp Q ∧
      (ε / (ca + 1))⁻¹ ≤ Real.exp Q ∧ (ε / (ci + 1))⁻¹ ≤ Real.exp Q ∧
      (((CircleFourier.characterLipConstant * (d * Real.toNNReal (positiveRetainedFrequencyBound n d U Va ζa)) + 4) *
        (2 : ℝ≥0) ^ c : ℝ≥0) : ℝ) ≤ Real.exp Q ∧
      (((CircleFourier.characterLipConstant * (d * Real.toNNReal (uniformScaledRetainedFrequencyBound n d U Vi ζi)) + 4) *
        (2 : ℝ≥0) ^ c : ℝ≥0) : ℝ) ≤ Real.exp Q ∧
      (K : ℝ) ^ d ≤ Real.exp Q ∧
      (((d * (2 * (K : ℝ≥0) ^ 2) * (K : ℝ≥0) ^ d) * (2 : ℝ≥0) ^ c : ℝ≥0) : ℝ) ≤ Real.exp Q ∧
      ε⁻¹ ≤ Real.exp Q ∧
      max 1 (max (positiveModerateSpectrumCardBudget n d ta U Va Wa ε)
        (uniformSpectrumSizeConstant n d ti U Vi Wi /
          ε ^ max (majorArcSpectrumExponent n d) (majorArcLengthExponent n * ti))) ≤ Real.exp Q ∧
      max 1 (max (positiveRetainedDenominatorBound n d ta U Va Wa ζa)
        (uniformScaledRetainedDenominatorBound n d ti U Vi Wi ζi)) ≤ Real.exp Q ∧
      max 1 (max ca ci) ≤ Real.exp Q := by
  intro Q ζa ζi ca ci
  obtain ⟨hQ, hpQ, hEQ, haQ, hsQ, hfQ, htQ, hcaQ, hciQ, hKQ, hKLQ⟩ :=
    slicedGridSiteLog_bounds n d ta ti hD hp hE
  obtain ⟨ha, haf, hat⟩ := positiveRetainedComplexity_exp_bounds n d ta hU hVa hWa hε
    hp hp hp hE hUp hVap hWap hεE
  have hi := uniformSpectrumCardBound_exp_bound n d ti hU hVi hWi hε hp hp hp hE hUp hVip hWip hεE
  obtain ⟨hif, hit⟩ := uniformScaledRetained_exp_bounds n d ti hU hVi hWi hε hε1
    hp hp hp hE hUp hVip hWip hεE
  have ha0 := positiveModerateSpectrumCardBudget_exp_bound n d ta hU hVa hWa zero_lt_one
    hp hp hp (le_refl (0 : ℝ)) hUp hVap hWap (by norm_num)
  have hi0 := uniformSpectrumAbsoluteCap_exp_bound n d ti hU hVi hWi hp hp hp hUp hVip hWip
  have halog := (positiveRetainedLogs_nonneg n d ta hp hp hp (le_refl (0 : ℝ))).2.1
  have hilog := (uniformSpectrumLogs_nonneg n d ti hp hp hp).2.2
  have hca : ca + 1 ≤ Real.exp (positiveSpectrumCardLog n d ta p p p 0 + 2) := by
    have h1 := one_add_le_exp_succ halog ha0
    have h2 := one_add_le_exp_succ (by linarith : 0 ≤ positiveSpectrumCardLog n d ta p p p 0 + 1) h1
    dsimp [ca]
    convert h2 using 1 <;> ring_nf
  have hci : ci + 1 ≤ Real.exp (uniformSpectrumSizeLog n d ti p p p + 2) := by
    have h1 := one_add_le_exp_succ (by linarith : 0 ≤ uniformSpectrumSizeLog n d ti p p p + 1) hi0
    dsimp [ci]
    convert h1 using 1 <;> ring_nf
  have hfrac {C b : ℝ} (hb : C + 1 ≤ Real.exp b) (hbQ : b + E ≤ Q) :
      (ε / (C + 1))⁻¹ ≤ Real.exp Q := by
    rw [inv_div, div_eq_mul_inv]
    exact ((mul_le_mul hb hεE (inv_nonneg.mpr hε.le) (Real.exp_nonneg _)).trans_eq
      (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr hbQ)
  have halogE := (positiveRetainedComplexityLog_bounds n d ta hp hp hp hE).1
  have hiflog := (uniformRetainedLogs_nonneg n d ti hp hp hp hE).2.2.1
  have hLa := siteCharacterLipschitz_exp_bound c d hD halogE hc hd haf
  have hLi := siteCharacterLipschitz_exp_bound c d hD hiflog hc hd hif
  obtain ⟨hK, hKL⟩ := boundedGridResources_exp_bound c d K hD hp hc hd hKp
  have haQ' : positiveRetainedComplexityLog n d ta p p p E ≤ Q := by linarith
  have hcaQ' : positiveSpectrumCardLog n d ta p p p 0 + 2 ≤ Q := by linarith
  have hciQ' : uniformSpectrumSizeLog n d ti p p p + 2 ≤ Q := by linarith
  have h1 : (1 : ℝ) ≤ Real.exp Q := Real.one_le_exp_iff.mpr hQ
  refine ⟨hQ, hRp.trans (Real.exp_le_exp.mpr hpQ), hfrac hca hcaQ, hfrac hci hciQ,
    hLa.trans (Real.exp_le_exp.mpr haQ), hLi.trans (Real.exp_le_exp.mpr hfQ),
    hK.trans (Real.exp_le_exp.mpr hKQ), hKL.trans (Real.exp_le_exp.mpr hKLQ),
    hεE.trans (Real.exp_le_exp.mpr hEQ), ?_, ?_, ?_⟩
  · exact max_le h1 (max_le (ha.trans (Real.exp_le_exp.mpr haQ')) (hi.trans (Real.exp_le_exp.mpr hsQ)))
  · exact max_le h1 (max_le (hat.trans (Real.exp_le_exp.mpr haQ')) (hit.trans (Real.exp_le_exp.mpr htQ)))
  · exact max_le h1 (max_le ((le_add_of_nonneg_right zero_le_one).trans
      (hca.trans (Real.exp_le_exp.mpr hcaQ'))) ((le_add_of_nonneg_right zero_le_one).trans
      (hci.trans (Real.exp_le_exp.mpr hciQ'))))

theorem slicedGridPointCap_exp_bound (c n d ta ti K : ℕ) {D p U Va Vi Wa Wi : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hc : (c : ℝ) ≤ D) (hd : (d : ℝ) ≤ D)
    (hU : 1 ≤ U) (hVa : 0 ≤ Va) (hVi : 0 ≤ Vi) (hWa : 0 ≤ Wa) (hWi : 0 ≤ Wi)
    (hUp : U ≤ Real.exp p) (hVap : Va ≤ Real.exp p) (hVip : Vi ≤ Real.exp p)
    (hWap : Wa ≤ Real.exp p) (hWip : Wi ≤ Real.exp p) (hKp : (K : ℝ) ≤ Real.exp p) :
    max 1 (max ((K : ℝ) ^ d) (max (positiveModerateSpectrumCardBudget n d ta U Va Wa 1 + 1)
      (uniformSpectrumAbsoluteCap n d ti U Vi Wi))) ≤ Real.exp (slicedGridSiteLog n d ta ti D p 0) := by
  have hRp : (0 : ℝ) + 1 / 4 ≤ Real.exp p := by
    have := Real.one_le_exp_iff.mpr hp
    linarith
  obtain ⟨hQ, _, _, _, _, _, hK, _, _, _, _, hcap⟩ :=
    slicedGridSite_numerics c n d ta ti K hD hp (le_refl (0 : ℝ)) hc hd hU hVa hVi hWa hWi
      hUp hVap hVip hWap hWip hKp hRp zero_lt_one le_rfl (by norm_num : (1 : ℝ)⁻¹ ≤ Real.exp 0)
  exact max_le (Real.one_le_exp_iff.mpr hQ) (max_le hK ((le_max_right _ _).trans hcap))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (R : Fin m → ℝ) (j : Fin m) (i : Fin (n j))
variable (α : Type*) [Fintype α] (d T : ℕ)
local notation "degree" => Fin.val j + 1

theorem allocatedSlicedGridPointCap_geometry_exp_bound {δ D v w t P p₀ : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) (hp₀ : 0 ≤ p₀)
    (hδ : 0 < δ) (hR : 0 < R j)
    (hq : (Fintype.card α : ℝ) ≤ D) (hdegree : ((degree : ℕ) : ℝ) ≤ D) (hd : (d : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hb : (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ D)
    (hRv : R j ≤ Real.exp v) (hRi : (R j)⁻¹ ≤ Real.exp v)
    (hδw : δ⁻¹ ≤ Real.exp w) (hT : (T : ℝ) ≤ Real.exp t)
    (hcoeff : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) ≤ Real.exp v)
    (hP : 1 ≤ P) (hPp₀ : P ≤ Real.exp p₀) :
    allocatedSlicedGridPointCap (G := G) (α := α) B (R := R) j i δ P T d ≤
      Real.exp (slicedGridSiteLog j.val d ((layerTailDegree m + 1) * d) (degree * d)
        D (slicedGridGeometryLog D v w t + p₀) 0) := by
  let p := slicedGridGeometryLog D v w t + p₀
  have hg : 0 ≤ slicedGridGeometryLog D v w t := by unfold slicedGridGeometryLog; positivity
  have hp : 0 ≤ p := add_nonneg hg hp₀
  have hgp : Real.exp (slicedGridGeometryLog D v w t) ≤ Real.exp p :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right hp₀)
  have hPp : P ≤ Real.exp p := hPp₀.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hg))
  obtain ⟨hVa, hVi, hWa, hWi, hK, _⟩ := allocatedSlicedGrid_geometry_bounds
    B R j i (Fintype.card α) d T hD hv hw ht hδ hR hq hdegree hd htail hb hRv hRi hδw hT hcoeff
  have hγ := principalProfileSize_pos hR (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
  exact slicedGridPointCap_exp_bound (Fintype.card α) j.val d ((layerTailDegree m + 1) * d) (degree * d)
    (allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i T) hD hp hq hd hP
    (by positivity) (by positivity) (by positivity) (by positivity) hPp
    (hVa.trans hgp) (hVi.trans hgp) (hWa.trans hgp) (hWi.trans hgp) (hK.trans hgp)

theorem allocatedSlicedGridNaturalPointCap_geometry_exp_bound {δ D v w t P p₀ : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) (hp₀ : 0 ≤ p₀)
    (hδ : 0 < δ) (hR : 0 < R j)
    (hq : (Fintype.card α : ℝ) ≤ D) (hdegree : ((degree : ℕ) : ℝ) ≤ D) (hd : (d : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hb : (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ D)
    (hRv : R j ≤ Real.exp v) (hRi : (R j)⁻¹ ≤ Real.exp v)
    (hδw : δ⁻¹ ≤ Real.exp w) (hT : (T : ℝ) ≤ Real.exp t)
    (hcoeff : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) ≤ Real.exp v)
    (hP : 1 ≤ P) (hPp₀ : P ≤ Real.exp p₀) :
    (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)) + 1) ^ d *
    allocatedSlicedGridPointCap (G := G) (α := α) B (R := R) j i δ P T d ≤
      Real.exp (slicedGridSiteLog j.val d ((layerTailDegree m + 1) * d) (degree * d)
        D (slicedGridGeometryLog D v w t + p₀) 0 + D * (v + 1)) := by
  have hcap := allocatedSlicedGridPointCap_geometry_exp_bound B R j i α d T
    hD hv hw ht hp₀ hδ hR hq hdegree hd htail hb hRv hRi hδw hT hcoeff hP hPp₀
  have hγ := principalProfileSize_pos hR (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
  have hslots : ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ D := by
    simpa only [layerIntegerPrincipalSlots_card] using hb
  have hγv := (principalProfileSize_exp_bounds _ hR hslots hRv hRi).1
  have hadd : principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)) + 1 ≤ Real.exp (v + 1) := by
    simpa only [add_comm 1 (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))] using one_add_le_exp_succ hv hγv
  have hpow := pow_le_exp_mul_of_le_exp (by positivity) hadd (by positivity) d hd
  have hmul := mul_le_mul hpow hcap
    (le_trans zero_le_one (le_max_left _ _)) (Real.exp_nonneg _)
  exact hmul.trans_eq (by rw [← Real.exp_add]; congr 1; ring)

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

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "denom" => inactiveDenominator gamma
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "torusA" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "torusI" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

include hq in
theorem exists_allocatedSupportedSliced_budgeted_grid_site_expansion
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
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ1 : σ j ≤ 1) :
    let d := rows.card
    let ta := (layerTailDegree m + 1) * d
    let ti := degree * d
    let Va := ((torusA : ℝ) / (2 * gamma)) / δ ^ degree
    let Vi := (torusI : ℝ) * cost / δ ^ degree
    let Wa := (torusA : ℝ) ^ d / δ ^ ta
    let Wi := ((torusI : ℝ) * cost) ^ d / δ ^ ti
    let ζa := positiveModerateRetainedBias j.val d ta P Va Wa ε
    let ζi := uniformBlockRetainedBias j.val d ti P Vi Wi ε
    let _fa := Real.toNNReal (positiveRetainedFrequencyBound j.val d P Va ζa)
    let _fi := Real.toNNReal (uniformScaledRetainedFrequencyBound j.val d P Vi ζi)
    let _ca := positiveModerateSpectrumCardBudget j.val d ta P Va Wa 1 + 1
    let _ci := uniformSpectrumAbsoluteCap j.val d ti P Vi Wi
    let Kmax := allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i T
    let R0 := (d : ℝ) *
      ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) * R j)
    ∀ {D p E : ℝ}, 0 ≤ D → 0 ≤ p → 0 ≤ E →
      (Fintype.card α : ℝ) ≤ D → (d : ℝ) ≤ D →
      P ≤ Real.exp p → Va ≤ Real.exp p → Vi ≤ Real.exp p →
      Wa ≤ Real.exp p → Wi ≤ Real.exp p →
      (Kmax : ℝ) ≤ Real.exp p → R0 + 1 / 4 ≤ Real.exp p → ε⁻¹ ≤ Real.exp E →
    let Q := slicedGridSiteLog j.val d ta ti D p E
    let O := siteExponentialOutputLog (Fintype.card (Finset α)) Q
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (R0 + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ 2 * ε := by
  intro d ta ti Va Vi Wa Wi ζa ζi fa fi ca ci Kmax R0 D p E hD hp hE hc hd hPp hVap hVip hWap hWip hKp hRp hεE Q O
  have hgamma : 0 < gamma := principalProfileSize_pos (hR j) _
  have hVa : 0 ≤ Va := by dsimp [Va]; positivity
  have hVi : 0 ≤ Vi := by dsimp [Vi]; positivity
  have hWa : 0 ≤ Wa := by dsimp [Wa]; positivity
  have hWi : 0 ≤ Wi := by dsimp [Wi]; positivity
  obtain ⟨hQ, hRQ, hεa, hεi, hfa, hfi, hKQ, hKLQ, hεQ, hsizeQ, hperiodQ, hcapQ⟩ :=
    slicedGridSite_numerics (Fintype.card α) j.val d ta ti Kmax hD hp hE hc hd hP hVa hVi hWa hWi
      hPp hVap hVip hWap hWip hKp hRp hε hε1 hεE
  obtain ⟨e, he, herr⟩ := exists_allocatedSupportedSliced_mixed_grid_site_expansion
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i hgrid hδ hdense T hQT hstep A hA P hP hcP hsP hstride
    rows hrows hBa hBi hε hε1 hσ1 hQ hRQ hεa hεi hfa hfi hKQ hKLQ hεQ
  obtain ⟨hT, hperiod, hcap, hLip, _⟩ := siteExponentialOutput_bounds
    (Fintype.card (Finset α)) (Fintype.card (Finset α)) le_rfl hQ hsizeQ hperiodQ hcapQ
  refine ⟨e, he.mono hT hperiod hcap ?_ le_rfl, herr⟩
  exact_mod_cast hLip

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

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "denom" => inactiveDenominator gamma
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "torusA" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "torusI" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

include hq in
theorem exists_allocatedSupportedSliced_geometry_grid_site_expansion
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
    {D v w t p₀ E ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) (hp₀ : 0 ≤ p₀) (hE : 0 ≤ E)
    (hcube : (Fintype.card α : ℝ) ≤ D) (hdegree : ((degree : ℕ) : ℝ) ≤ D)
    (hrowsD : (rows.card : ℝ) ≤ D) (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hblocks : (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ D)
    (hRv : R j ≤ Real.exp v) (hRi : (R j)⁻¹ ≤ Real.exp v)
    (hδw : δ⁻¹ ≤ Real.exp w) (hT : (T : ℝ) ≤ Real.exp t)
    (hcoeff : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) ≤ Real.exp v)
    (hPp₀ : P ≤ Real.exp p₀)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεE : ε⁻¹ ≤ Real.exp E) (hσ1 : σ j ≤ 1) :
    let p := slicedGridGeometryLog D v w t + p₀
    let Q := slicedGridSiteLog j.val rows.card ((layerTailDegree m + 1) * rows.card)
      (degree * rows.card) D p E
    let O := siteExponentialOutputLog (Fintype.card (Finset α)) Q
    let R0 := (rows.card : ℝ) *
      ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) * R j)
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (R0 + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ 2 * ε := by
  intro p Q O R0
  have hg : 0 ≤ slicedGridGeometryLog D v w t := by
    unfold slicedGridGeometryLog
    positivity
  have hp : 0 ≤ p := add_nonneg hg hp₀
  have hgp : Real.exp (slicedGridGeometryLog D v w t) ≤ Real.exp p :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right hp₀)
  have hPp : P ≤ Real.exp p := hPp₀.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hg))
  obtain ⟨hVa, hVi, hWa, hWi, hK, hR0⟩ := allocatedSlicedGrid_geometry_bounds
    B R j i (Fintype.card α) rows.card T hD hv hw ht hδ (hR j)
    hcube hdegree hrowsD htail hblocks hRv hRi hδw hT hcoeff
  exact exists_allocatedSupportedSliced_budgeted_grid_site_expansion
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i hgrid hδ hdense T hQT hstep
    A hA P hP hcP hsP hstride rows hrows hBa hBi hε hε1 hσ1
    hD hp hE hcube hrowsD hPp (hVa.trans hgp) (hVi.trans hgp)
    (hWa.trans hgp) (hWi.trans hgp) (hK.trans hgp) (hR0.trans hgp) hεE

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

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "denom" => inactiveDenominator gamma
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "torusA" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "torusI" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

include hq in
theorem exists_allocatedSupportedSliced_natural_grid_site_expansion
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
    {D v w t p₀ E ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) (hp₀ : 0 ≤ p₀) (hE : 0 ≤ E)
    (hcube : (Fintype.card α : ℝ) ≤ D) (hdegree : ((degree : ℕ) : ℝ) ≤ D)
    (hrowsD : (rows.card : ℝ) ≤ D) (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hblocks : (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ D)
    (hRv : R j ≤ Real.exp v) (hRi : (R j)⁻¹ ≤ Real.exp v)
    (hδw : δ⁻¹ ≤ Real.exp w) (hT : (T : ℝ) ≤ Real.exp t)
    (hcoeff : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) ≤ Real.exp v)
    (hPp₀ : P ≤ Real.exp p₀)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεE : ε⁻¹ ≤ Real.exp E) (hσ1 : σ j ≤ 1) :
    let p := slicedGridGeometryLog D v w t + p₀
    let E' := E + D * (v + 1) + 1
    let Q := slicedGridSiteLog j.val rows.card ((layerTailDegree m + 1) * rows.card)
      (degree * rows.card) D p E'
    let O := siteExponentialOutputLog (Fintype.card (Finset α)) Q + (D + 1) * (v + 1)
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (slicedGridGeometryLog D v w t + (D + v + 8))) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((allocatedPrincipalGridScale (G := G) B U basis (R := R) j i : ℝ) ^ rows.card *
          (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) -
          e.integerEval (allocatedPrincipalGridScale (G := G) B U basis (R := R) j i) y‖ ≤ ε := by
  intro p E' Q O
  have hγ : 0 < gamma := principalProfileSize_pos (hR j) _
  have hslots : ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ D := by
    simpa only [layerIntegerPrincipalSlots_card] using hblocks
  obtain ⟨hγv, hγg⟩ := principalProfileSize_exp_bounds _ (hR j) hslots hRv hRi
  let ζ := ε / (2 * (gamma + 1) ^ rows.card)
  obtain ⟨hζ, hζ1, hζE, herrScale⟩ := ScalarSiteExpansion.ceilScaleAccuracy_bounds rows.card
    hγ hε hε1 hD hv hrowsD hγv hεE
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  obtain ⟨e, he, herr⟩ := exists_allocatedSupportedSliced_geometry_grid_site_expansion
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i hgrid hδ hdense T hQT hstep
    A hA P hP hcP hsP hstride rows hrows hBa hBi hD hv hw ht hp₀ hE'
    hcube hdegree hrowsD htail hblocks hRv hRi hδw hT hcoeff hPp₀ hζ hζ1 hζE hσ1
  have hgeometry := allocatedSlicedGrid_geometry_bounds B R j i (Fintype.card α) rows.card T
    hD hv hw ht hδ (hR j) hcube hdegree hrowsD htail hblocks hRv hRi hδw hT hcoeff
  have hR0 := hgeometry.2.2.2.2.2
  have hR0pos : 0 ≤ (rows.card : ℝ) *
      ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) * R j) + 1 / 4 := by
    have hRj := hR j
    positivity
  refine ⟨e.atCeilScale height rows.card gamma, ?_, ?_⟩
  · exact ScalarSiteExpansion.atCeilScale_exp_bounds e height rows.card (basisAxisScale_pos (basis j) i)
      hγ hD hv hR0pos hrowsD hγv hγg hR0 he
  · intro x y hy
    have hb := ScalarSiteExpansion.atCeilScale_integer_error e height rows.card
      (basisAxisScale_pos (basis j) i) hγ y
      (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
        (fun t => booleanCoefficient y t)).toReal (by positivity : 0 ≤ 2 * ζ) (herr x y hy)
    exact hb.trans_eq herrScale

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
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell grid
local notation "height" => (fun a : gridAxes => basisAxisScale (b (Sigma.fst (ig a))) (Sigma.snd (ig a)))

theorem exists_allocatedSupportedSliced_full_grid_site_expansion
    (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ t, δ * allocatedPrincipalSides B U b S t ≤ (H t : ℝ))
    (T : ℕ) (hQT : (((Fintype.card α + 1) * q : ℕ) : ℝ) / δ ≤ T)
    (hstep : ∀ t, 0 < step t)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ t, ((step t * q : ℕ) : ℝ) ≤ P)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hBa : ∀ j i, positiveModerateSpectrumBlockCount j.val (rowSets j).card
      ((layerTailDegree m + 1) * (rowSets j).card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : ∀ j i, uniformSpectrumBlockCount j.val (rowSets j).card
      ((j.val + 1) * (rowSets j).card) ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    {D v w t p₀ E ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) (hp₀ : 0 ≤ p₀) (hE : 0 ≤ E)
    (hcube : (Fintype.card α : ℝ) ≤ D) (hdegree : ∀ j : Fin m, ((j.val + 1 : ℕ) : ℝ) ≤ D)
    (hrowsD : ∀ j, ((rowSets j).card : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hblocks : ∀ j i, (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ D)
    (hRv : ∀ j, R j ≤ Real.exp v) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp v)
    (hδw : δ⁻¹ ≤ Real.exp w) (hT : (T : ℝ) ≤ Real.exp t)
    (hcoeff : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Real.exp v)
    (hPp₀ : P ≤ Real.exp p₀) (haxes : (Fintype.card gridAxes : ℝ) ≤ D)
    (hε : 0 < ε) (hεE : ε⁻¹ ≤ Real.exp E) (hσ1 : ∀ j, σ j ≤ 1) :
    let p := slicedGridGeometryLog D v w t + p₀
    let L := fun j : Fin m => fun e : ℝ => slicedGridSiteLog j.val (rowSets j).card
      ((layerTailDegree m + 1) * (rowSets j).card) ((j.val + 1) * (rowSets j).card) D p e
    let Cp := ∑ j, (L j 0 + D * (v + 1))
    let E' := uniformProductAccuracyLog D Cp E + D * (v + 1) + 1
    let Op := ∑ j, (siteExponentialOutputLog (Fintype.card (Finset α)) (L j E') + (D + 1) * (v + 1))
    ∃ e : gridAxes → ScalarSiteExpansion.{uα,uα} (Finset α),
      (∀ a, (e a).Bounds (Real.exp Op) (Real.exp Op) (Real.exp Op)
        ⟨Real.exp Op, Real.exp_nonneg _⟩ (Real.exp (slicedGridGeometryLog D v w t + (D + v + 8)))) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (z : AllocatedFrozenJetRows B U b S rowTypes),
        ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
          (allocatedSupportedSlicedFullGridDensity B U b hR hσ S rowSets H step c hH hsubset q r hcell x z : ℂ) -
          allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ ε := by
  intro p L Cp E' Op
  have hp : 0 ≤ p := by dsimp [p, slicedGridGeometryLog]; positivity
  have hL (j : Fin m) {e : ℝ} (he : 0 ≤ e) : 0 ≤ L j e :=
    (slicedGridSiteLog_bounds j.val (rowSets j).card _ _ hD hp he).1
  have hCp : 0 ≤ Cp := Finset.sum_nonneg (fun j _ => add_nonneg (hL j le_rfl) (by positivity))
  let C := Real.exp Cp
  let η := uniformProductAccuracy (Fintype.card gridAxes) C ε
  obtain ⟨hη, hη1, _⟩ := uniformProductAccuracy_spec (Fintype.card gridAxes) (Real.exp_nonneg Cp) hε
  have hηE := uniformProductAccuracy_inverse_exp_bound (Fintype.card gridAxes)
    (Real.exp_nonneg Cp) hε hD hCp hE haxes le_rfl hεE
  have hEt : 0 ≤ uniformProductAccuracyLog D Cp E := uniformProductAccuracyLog_nonneg hD hCp hE
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  have hbound (j : Fin m) : L j 0 + D * (v + 1) ≤ Cp :=
    Finset.single_le_sum (fun k _ => add_nonneg (hL k le_rfl) (by positivity)) (Finset.mem_univ j)
  have hcap (a : gridAxes) (x : G → IntegerScalarCubeBox α S.value) (z : rowSets (ig a).1 → ℤ) :
      ‖(((axisN a : ℝ) ^ (rowSets (ig a).1).card *
        (allocatedSupportedSlicedPhysicalGridPMF B U b hR hσ S q r H step c hH hsubset hcell
          (ig a).1 (ig a).2 (rowSets (ig a).1) x z).toReal : ℝ) : ℂ)‖ ≤ C := by
    have hc := allocatedSupportedSlicedPhysicalGridPMF_natural_norm_le B U b hR hσ S q hq r H step c hH hsubset hcell
      (ig a).1 (ig a).2 (allocatedGridIntegerAxis_grid B U b S a) hδ
      (fun b v => hdense _) T hQT (fun b v => hstep _) A hA P hP hcP hsP (fun b v => hstride _)
      (rowSets (ig a).1) (hrows (ig a).1) (hBa _ _) (hBi _ _) x z
    have hb := allocatedSlicedGridNaturalPointCap_geometry_exp_bound B R (ig a).1 (ig a).2 α
      (rowSets (ig a).1).card T hD hv hw ht hp₀ hδ (hR _) hcube (hdegree _) (hrowsD _)
      htail (hblocks _ _) (hRv _) (hRi _) hδw hT (hcoeff _) hP hPp₀
    exact hc.trans (hb.trans (Real.exp_le_exp.mpr (hbound _)))
  have hex (a : gridAxes) := exists_allocatedSupportedSliced_natural_grid_site_expansion
    B U b hR hσ S q hq r H step c hH hsubset hcell (ig a).1 (ig a).2
    (allocatedGridIntegerAxis_grid B U b S a) hδ (fun b v => hdense _) T hQT (fun b v => hstep _)
    A hA P hP hcP hsP (fun b v => hstride _) (rowSets (ig a).1) (hrows (ig a).1) (hBa _ _) (hBi _ _)
    hD hv hw ht hp₀ hEt hcube (hdegree _) (hrowsD _) htail (hblocks _ _) (hRv _) (hRi _)
    hδw hT (hcoeff _) hPp₀ hη hη1 hηE (hσ1 _)
  choose e he herr using hex
  refine ⟨e, ?_, ?_⟩
  · intro a
    have hO : siteExponentialOutputLog (Fintype.card (Finset α)) (L (ig a).1 E') + (D + 1) * (v + 1) ≤ Op :=
      Finset.single_le_sum (fun k _ => add_nonneg
        (siteExponentialOutputLog_nonneg _ (hL k hE')) (by positivity)) (Finset.mem_univ (ig a).1)
    have hb := Real.exp_le_exp.mpr hO
    exact (he a).mono hb hb hb (NNReal.coe_le_coe.mp hb) le_rfl
  · exact allocatedSupportedSlicedFullGridNaturalSite_error B U b hR hσ S rowSets H step c hH hsubset q r hcell
      e (Real.exp_nonneg Cp) hε hcap herr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveSlicedFixedScalarCapBudget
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
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

variable (Hchild : ℕ)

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
theorem exists_forecastInactive_sliced_fixed_zero_axis_budgeted_site
    (c0 : ℤ) (hc0 : (constantLaw) c0 ≠ 0)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hsmall : height ≤ S.value ^ degree)
    {δ : ℝ} (hδ : 0 < δ)
    (hreg : (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ ≤
        (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope Empty A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ}
    (hB : uniformSpectrumBlockCount j.val 1 degree ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ1 : σ j ≤ 1) :
    let V := (torus : ℝ) * cost / δ ^ degree
    let R0 := (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) * R j
    let K := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i (Nat.ceil ((q : ℝ) / δ)))
      (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
    ∀ {p E : ℝ}, 0 ≤ p → 0 ≤ E → P ≤ Real.exp p → V ≤ Real.exp p →
      (K : ℝ) ≤ Real.exp p → R0 + 1 / 4 ≤ Real.exp p → ε⁻¹ ≤ Real.exp E →
    let O := siteExponentialOutputLog 1 (slicedGridSiteLog j.val 1 degree degree 1 p E)
    ∃ e : ScalarSiteExpansion.{0,0} (Finset Empty),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (R0 + 1 / 4) ∧
      ∀ (z : ℤ),
        ‖(((height : ℝ) *
          (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i Finset.univ
            (fun _ => c0) (fun _ => z)).toReal : ℝ) : ℂ) - e.integerEval height (fun _ => z)‖ ≤ 2 * ε := by
  intro V R0 K p E hp hE hPp hVp hKp hRp hεE O
  have hV : 0 ≤ V := by dsimp [V]; positivity
  obtain ⟨hQ, hRQ, _, hεQ, _, hLQ, hKQ, hKLQ, herror, hsize, hperiod, hcap⟩ :=
    slicedGridSite_numerics 0 j.val 1 degree degree K (by norm_num : (0 : ℝ) ≤ 1)
      hp hE (by norm_num) (by norm_num) hP hV hV hV hV
      hPp hVp hVp hVp hVp hKp hRp hε hε1 hεE
  simp only [pow_one, Nat.cast_one, one_mul, pow_zero, mul_one] at hKQ hKLQ hLQ
  obtain ⟨e, he, herr⟩ := exists_forecastInactive_sliced_fixed_zero_axis_site_small_or_dense
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i Hchild c0 hc0 hgrid
    hsmall hδ hreg A hA P hP hsP hstride hB hε hε1 hσ1
    hQ hRQ hεQ hLQ hKQ hKLQ herror
  have hsize' := (le_max_right _ _).trans ((le_max_right _ _).trans hsize)
  have hperiod' := (le_max_right _ _).trans ((le_max_right _ _).trans hperiod)
  have hcap' := (le_max_right _ _).trans ((le_max_right _ _).trans hcap)
  obtain ⟨hT, hper, hC, hL, _⟩ := siteExponentialOutput_bounds 1 1 le_rfl hQ hsize' hperiod' hcap'
  have h1 := Real.one_le_exp_iff.mpr hQ
  obtain ⟨hT1, hper1, hC1, _, _⟩ := siteExponentialOutput_bounds 1 1 le_rfl hQ h1 h1 h1
  simp only [Nat.cast_one, one_mul] at hT hC hT1 hC1
  refine ⟨e, he.mono (max_le hT hT1) (max_le hper hper1) (max_le hC hC1) ?_ le_rfl, herr⟩
  exact_mod_cast hL

def slicedFixedZeroGeometryLog {A : Type*} [Semiring A]
    (D v w vq vchild : A) : A :=
  slicedGridGeometryLog D v w (vq + w + 1) +
    (2 * (D + v + 8) + D * (vchild + 1) + 4)

theorem slicedFixedZeroGeometryLog_nonneg {D v w vq vchild : ℝ}
    (hD : 0 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (hvq : 0 ≤ vq) (hvc : 0 ≤ vchild) :
    0 ≤ slicedFixedZeroGeometryLog D v w vq vchild := by
  unfold slicedFixedZeroGeometryLog slicedGridGeometryLog
  positivity

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in

theorem forecastInactive_sliced_fixed_zero_axis_geometry_bounds
    {δ D v w vq vchild : ℝ}
    (hD : 1 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (hvq : 0 ≤ vq) (hvc : 0 ≤ vchild)
    (hδ : 0 < δ) (hRj : 0 < R j)
    (hdegree : ((degree : ℕ) : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hb : (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ D)
    (hRv : R j ≤ Real.exp v) (hRi : (R j)⁻¹ ≤ Real.exp v)
    (hδw : δ⁻¹ ≤ Real.exp w) (hqv : (q : ℝ) ≤ Real.exp vq)
    (hchild : (Hchild : ℝ) ≤ Real.exp vchild)
    (hcoeff : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) ≤ Real.exp v) :
    let p := slicedFixedZeroGeometryLog D v w vq vchild
    ((torus : ℝ) * cost / δ ^ degree ≤ Real.exp p) ∧
    ((max (allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i (Nat.ceil ((q : ℝ) / δ)))
      (denom * 2 ^ degree * Hchild ^ degree + 2 * denom) : ℕ) : ℝ) ≤ Real.exp p ∧
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) *
      R j + 1 / 4 ≤ Real.exp p := by
  intro p
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  let T : ℕ := Nat.ceil ((q : ℝ) / δ)
  let p0 := slicedGridGeometryLog D v w (vq + w + 1)
  let g := D + v + 8
  let pf := 2 * g + D * (vchild + 1) + 4
  have hp0 : 0 ≤ p0 := by dsimp [p0, slicedGridGeometryLog]; positivity
  have hpf : 0 ≤ pf := by dsimp [pf, g]; positivity
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hp0p : p0 ≤ p := by change p0 ≤ p0 + pf; linarith
  have hpfp : pf ≤ p := by change pf ≤ p0 + pf; linarith
  have hfrac : (q : ℝ) / δ ≤ Real.exp (vq + w) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul hqv hδw (inv_nonneg.mpr hδ.le) (Real.exp_nonneg _)).trans_eq
      (Real.exp_add _ _).symm
  have hT : (T : ℝ) ≤ Real.exp (vq + w + 1) :=
    natCeil_le_exp_succ (by positivity) (by positivity) hfrac
  obtain ⟨_, hV, _, _, hK, hsupport⟩ := allocatedSlicedGrid_geometry_bounds
    B R j i 0 1 T hD0 hv hw (by positivity) hδ hRj (by simpa using hD0) hdegree (by simpa using hD) htail hb
    hRv hRi hδw hT hcoeff
  have hslots : ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ D := by
    simpa only [layerIntegerPrincipalSlots_card] using hb
  have hγinv := (principalProfileSize_exp_bounds _ hRj hslots hRv hRi).2
  have hden := inactiveDenominator_le_exp (principalProfileSize_pos hRj _) hg hγinv
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp2 : (2 : ℝ) ^ degree ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo (by norm_num) degree hdegree
  have hpchild := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg Hchild) hchild hvc degree hdegree
  have hfirst : (denom : ℝ) * 2 ^ degree * (Hchild : ℝ) ^ degree ≤
      Real.exp (g + 1 + D + D * vchild) := by
    have h := mul_le_mul (mul_le_mul hden hp2 (by positivity) (Real.exp_nonneg _))
      hpchild (by positivity) (by positivity)
    simpa only [← Real.exp_add] using h
  have hlast : (2 : ℝ) * denom ≤ Real.exp (g + 2) := by
    have h := mul_le_mul htwo hden (Nat.cast_nonneg _) (Real.exp_nonneg _)
    exact h.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  have hfixed : ((denom * 2 ^ degree * Hchild ^ degree + 2 * denom : ℕ) : ℝ) ≤ Real.exp pf := by
    have hsum := add_le_exp_add_one (by positivity) (by positivity) hfirst hlast
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hsum.trans_eq (by congr 1; dsimp [pf]; ring)
  refine ⟨hV.trans (Real.exp_le_exp.mpr hp0p), ?_, ?_⟩
  · rw [Nat.cast_max]
    exact max_le (hK.trans (Real.exp_le_exp.mpr hp0p)) (hfixed.trans (Real.exp_le_exp.mpr hpfp))
  · simp only [Nat.cast_zero, pow_zero, zero_add, one_pow, one_mul, mul_one, Nat.cast_one] at hsupport
    exact hsupport.trans (Real.exp_le_exp.mpr hp0p)

include hq in
theorem exists_forecastInactive_sliced_fixed_zero_axis_primitive_budgeted_site
    {D v w vq vchild p E : ℝ}
    (c0 : ℤ) (hc0 : (constantLaw) c0 ≠ 0)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hsmall : height ≤ S.value ^ degree)
    {δ : ℝ} (hδ : 0 < δ)
    (hreg : (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ ≤
        (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope Empty A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ}
    (hB : uniformSpectrumBlockCount j.val 1 degree ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ1 : σ j ≤ 1)
    (hD : 1 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (hvq : 0 ≤ vq) (hvc : 0 ≤ vchild)
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hPp : P ≤ Real.exp p) (hεE : ε⁻¹ ≤ Real.exp E)
    (hdegree : ((degree : ℕ) : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hb : (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ D)
    (hRv : R j ≤ Real.exp v) (hRi : (R j)⁻¹ ≤ Real.exp v)
    (hδw : δ⁻¹ ≤ Real.exp w) (hqv : (q : ℝ) ≤ Real.exp vq)
    (hchild : (Hchild : ℝ) ≤ Real.exp vchild)
    (hcoeff : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) ≤ Real.exp v) :
    let pAll := p + slicedFixedZeroGeometryLog D v w vq vchild
    let O := siteExponentialOutputLog 1 (slicedGridSiteLog j.val 1 degree degree 1 pAll E)
    let R0 := (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) * R j
    ∃ e : ScalarSiteExpansion.{0,0} (Finset Empty),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (R0 + 1 / 4) ∧
      ∀ (z : ℤ),
        ‖(((height : ℝ) *
          (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i Finset.univ
            (fun _ => c0) (fun _ => z)).toReal : ℝ) : ℂ) - e.integerEval height (fun _ => z)‖ ≤ 2 * ε := by
  intro pAll O R0
  obtain ⟨hV, hK, hRadius⟩ := forecastInactive_sliced_fixed_zero_axis_geometry_bounds
    (B := B) (R := R) (j := j) (i := i) (q := q) (Hchild := Hchild)
    hD hv hw hvq hvc hδ (hR j) hdegree htail hb hRv hRi hδw hqv hchild hcoeff
  have hg := slicedFixedZeroGeometryLog_nonneg (zero_le_one.trans hD) hv hw hvq hvc
  have hpAll : 0 ≤ pAll := add_nonneg hp hg
  have hpLe : p ≤ pAll := le_add_of_nonneg_right hg
  have hgLe : slicedFixedZeroGeometryLog D v w vq vchild ≤ pAll := le_add_of_nonneg_left hp
  exact exists_forecastInactive_sliced_fixed_zero_axis_budgeted_site
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i Hchild c0 hc0 hgrid
    hsmall hδ hreg A hA P hP hsP hstride hB hε hε1 hσ1 hpAll hE
    (hPp.trans (Real.exp_le_exp.mpr hpLe))
    (hV.trans (Real.exp_le_exp.mpr hgLe)) (hK.trans (Real.exp_le_exp.mpr hgLe))
    (hRadius.trans (Real.exp_le_exp.mpr hgLe)) hεE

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
theorem forecastInactive_sliced_fixed_zero_axis_norm_le_primitive_budget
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
    {D v w vq vchild p : ℝ}
    (hD : 1 ≤ D) (hv : 0 ≤ v) (hw : 0 ≤ w) (hvq : 0 ≤ vq) (hvc : 0 ≤ vchild)
    (hp : 0 ≤ p) (hPp : P ≤ Real.exp p)
    (hdegree : ((degree : ℕ) : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hb : (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ D)
    (hRv : R j ≤ Real.exp v) (hRi : (R j)⁻¹ ≤ Real.exp v)
    (hδw : δ⁻¹ ≤ Real.exp w) (hqv : (q : ℝ) ≤ Real.exp vq)
    (hchild : (Hchild : ℝ) ≤ Real.exp vchild)
    (hcoeff : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) ≤ Real.exp v)
    (c0 z : ℤ) :
    let pAll := p + slicedFixedZeroGeometryLog D v w vq vchild
    ‖(((height : ℝ) *
      (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i Finset.univ
        (fun _ => c0) (fun _ => z)).toReal : ℝ) : ℂ)‖ ≤
      Real.exp (slicedGridSiteLog j.val 1 degree degree 1 pAll 0) := by
  intro pAll
  let V := (torus : ℝ) * cost / δ ^ degree
  let K := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i (Nat.ceil ((q : ℝ) / δ)))
    (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
  obtain ⟨hV, hK, _⟩ := forecastInactive_sliced_fixed_zero_axis_geometry_bounds
    (B := B) (R := R) (j := j) (i := i) (q := q) (Hchild := Hchild)
    hD hv hw hvq hvc hδ (hR j) hdegree htail hb hRv hRi hδw hqv hchild hcoeff
  have hg := slicedFixedZeroGeometryLog_nonneg (zero_le_one.trans hD) hv hw hvq hvc
  have hpAll : 0 ≤ pAll := add_nonneg hp hg
  have hpLe : p ≤ pAll := le_add_of_nonneg_right hg
  have hgLe : slicedFixedZeroGeometryLog D v w vq vchild ≤ pAll := le_add_of_nonneg_left hp
  have hVP : V ≤ Real.exp pAll := hV.trans (Real.exp_le_exp.mpr hgLe)
  have hKP : (K : ℝ) ≤ Real.exp pAll := hK.trans (Real.exp_le_exp.mpr hgLe)
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hbudget := slicedGridPointCap_exp_bound 0 j.val 1 degree degree K
    (by norm_num : (0 : ℝ) ≤ 1) hpAll (by norm_num) (by norm_num)
    hP hV0 hV0 hV0 hV0 (hPp.trans (Real.exp_le_exp.mpr hpLe)) hVP hVP hVP hVP hKP
  simp only [pow_one] at hbudget
  have hkb := (le_max_left _ _).trans ((le_max_right _ _).trans hbudget)
  have hcb := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbudget))
  exact (forecastInactive_sliced_fixed_zero_axis_norm_le_small_or_dense
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i δ P Hchild hδ hreg hsmall hgrid
    A hA hP hsP hstride hB c0 z).trans (max_le hkb hcb)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveSlicedCappedContinuousSource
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
variable {A : Type*} [Fintype A]

noncomputable def forecastInactiveSlicedSiteNumerics
    (selected : A → Σ j : Fin m, Fin (n j)) (q Hchild : ℕ)
    (δ P Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0) : Prop :=
    let degree := fun a => (selected a).1.val + 1
    let denom := fun a => inactiveDenominator (principalProfileSize (R (selected a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
    let torus := fun a => blockTorusFactor (Fintype.card Empty) (degree a)
      (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
    let V := fun a => (torus a : ℝ) * ((denom a : ℝ) * 2 ^ degree a) / δ ^ degree a
    let cap := fun a => uniformSpectrumAbsoluteCap (selected a).1.val 1 (degree a) P (V a) (V a)
    let cutoff := fun a => max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
      (selected a).1 (selected a).2 (Nat.ceil ((q : ℝ) / δ)))
      (denom a * 2 ^ degree a * Hchild ^ degree a + 2 * denom a)
    let R0 := fun a => (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (degree a)) : ℝ) *
      R (selected a).1
    let ε := uniformProductAccuracy (Fintype.card A) Cactual δout / 2
    let ζ := fun a => uniformBlockRetainedBias (selected a).1.val 1 (degree a) P (V a) (V a) ε
    let freq := fun a => Real.toNNReal (uniformScaledRetainedFrequencyBound (selected a).1.val 1 P (V a) (ζ a))
    (∀ a, max (cutoff a : ℝ) (cap a) ≤ Cactual) ∧
    (∀ a, R0 a + 1 / 4 ≤ Real.exp Q) ∧
    (∀ a, (ε / (cap a + 1))⁻¹ ≤ Real.exp Q) ∧
    (∀ a, (CircleFourier.characterLipConstant * freq a + 4 : ℝ≥0) ≤ Real.exp Q) ∧
    (∀ a, (cutoff a : ℝ) ≤ Real.exp Q) ∧
    (∀ a, (2 * (cutoff a : ℝ≥0) ^ 2 * (cutoff a : ℝ≥0) : ℝ≥0) ≤ Real.exp Q) ∧
    ε⁻¹ ≤ Real.exp Q ∧
    (∀ a, max ((uniformSpectrumSizeConstant (selected a).1.val 1 (degree a) P (V a) (V a) /
      ε ^ max (majorArcSpectrumExponent (selected a).1.val 1)
        (majorArcLengthExponent (selected a).1.val * degree a)) * Real.exp (4 * Q + 8))
      (Real.exp (4 * Q + 8)) ≤ Nt) ∧
    (∀ a, max (uniformScaledRetainedDenominatorBound (selected a).1.val 1 (degree a) P
      (V a) (V a) (ζ a)) 1 ≤ Vt) ∧
    (∀ a, max (cap a * Real.exp (4 * Q + 8 + Q)) (Real.exp (4 * Q + 8 + Q)) ≤ Ct) ∧
    (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4 : ℝ≥0) ≤ Lt ∧
    (∀ a, R0 a + 1 / 4 ≤ Ht)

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
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable {A : Type*} [Fintype A]
attribute [local instance] ScalarSiteExpansion.termFinite

variable {Vact Out : Type*} [Fintype Vact] [DecidableEq Vact] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem exists_forecastInactive_sliced_retained_character_sites
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (poly : Out → MvPolynomial (Vact ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (Vact → ZMod N))
    (T : ℕ) (_hT : 0 < T)
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (coefficients : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hcoefficients : ∀ a d, coefficients a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)
    (hstride : ∀ a b v, ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * T : ℕ) : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCtNonneg : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q)
    (hnumerics : ∀ q : ℕ, 0 < q → q ≤ T →
      forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild
        δ P Cactual δout Q Nt Vt Ct Ht Lt) :
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let map := containedProgressionTupleMap B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hsubset
    let law := p.fiberLaw map
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val
          (progressionPrincipalResidue B (layerSamplerDegree I n) step c (orderOf χ.val) r.val)
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds Nt Vt Ct Lt Ht) ∧
      (∑ χ : Ch, ∑ t : Σ r : Pos χ, ∀ a, (e χ r a).Term,
        ‖forecastSiteMixtureCoefficient (e χ) (weight χ) t‖) ≤
        (T : ℝ) ^ (Fintype.card Out + 1) * Ct ^ Fintype.card A ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ) (outPoint : Out → ZMod N),
        ‖(∑ χ : Ch, ((∏ a, (height a : ℝ)) : ℂ) *
          law.complexMean (fun y => finiteImageCharacteristic pRat
            (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ.val *
            (if forecastInactiveFixedOutput B U basis S selected coefficients x y = (fun a _ => z a)
              then (1 : ℂ) else 0)) * star (χ.val outPoint)) -
          (∑ χ : Ch, (∑ r : Pos χ, weight χ r *
            siteFamilyEval (e χ r) (fun _ => z) (fun _ a => (z a : ℝ) / height a)) *
              star (χ.val outPoint))‖ ≤ (T : ℝ) ^ (Fintype.card Out + 1) * δout := by
  intro p map law Ch Pos height weight
  have horder (χ : Ch) : orderOf χ.val ≤ T := (Finset.mem_filter.mp χ.property).2
  have hn (χ : Ch) := hnumerics (orderOf χ.val) (isOfFinOrder_of_finite χ.val).orderOf_pos (horder χ)
  have hstride' (χ : Ch) (a : A) b v :
      ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * orderOf χ.val : ℕ) : ℝ) ≤ P :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (horder χ))).trans (hstride a b v)
  have heach (χ : Ch) := exists_forecastInactive_sliced_fixed_residue_site
    B U basis hR hσ S (orderOf χ.val) H step c hH hsubset selected hselected
    (forecastInactiveCharacterCoefficient poly N pRat χ.val)
    (forecastInactiveCharacterCoefficient_norm_le poly N pRat χ.val)
    δ P Hchild hδ hreg hsmall hgrid coefficients hcoefficients hσ1 L hL hP
    ((scalarCubePrimitiveEnvelope_mono Empty L (le_refl (1 : ℝ≥0))
      (le_refl (0 : ℝ≥0)) (horder χ)).trans hsP)
    (hstride' χ) hB Cactual δout Q Nt Vt Ct Ht Lt hCactual hCtNonneg hδout hQ
    ((hn χ).1) ((hn χ).2.1) ((hn χ).2.2.1) ((hn χ).2.2.2.1) ((hn χ).2.2.2.2.1) ((hn χ).2.2.2.2.2.1) ((hn χ).2.2.2.2.2.2.1) ((hn χ).2.2.2.2.2.2.2.1) ((hn χ).2.2.2.2.2.2.2.2.1) ((hn χ).2.2.2.2.2.2.2.2.2.1) ((hn χ).2.2.2.2.2.2.2.2.2.2.1) ((hn χ).2.2.2.2.2.2.2.2.2.2.2)
  choose e he hmass herr using heach
  have hcard : (Fintype.card Ch : ℝ) ≤ (T : ℝ) ^ (Fintype.card Out + 1) := by
    have hb := finiteCharacter_boundedOrder_card_le (integerResidueTuple (J := Out) N)
      (integerResidueTuple_surjective N) T
    have hnat : Fintype.card Ch ≤ T ^ (Fintype.card Out + 1) := by
      simpa only [Fintype.card_coe] using hb
    exact_mod_cast hnat
  refine ⟨e, he, ?_, ?_⟩
  · calc
      _ ≤ ∑ _χ : Ch, Ct ^ Fintype.card A := Finset.sum_le_sum (fun χ _ => hmass χ)
      _ = (Fintype.card Ch : ℝ) * Ct ^ Fintype.card A := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (pow_nonneg hCtNonneg _)
  · intro x z outPoint
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _χ : Ch, δout := by
        apply Finset.sum_le_sum
        intro χ _
        rw [← sub_mul, norm_mul, norm_star, AddChar.norm_apply, mul_one]
        simp_rw [forecastInactive_principal_characteristic_residue]
        exact herr χ x z
      _ = (Fintype.card Ch : ℝ) * δout := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hδout.le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

def slicedFixedUniformSiteLog (m : ℕ) (p E : ℝ) : ℝ :=
  p + E + 1 + ∑ j : Fin m, slicedGridSiteLog j.val 1 (j.val + 1) (j.val + 1) 1 p E

theorem slicedFixedUniformSiteLog_nonneg (m : ℕ) {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) :
    0 ≤ slicedFixedUniformSiteLog m p E := by
  unfold slicedFixedUniformSiteLog
  have hs : 0 ≤ ∑ j : Fin m, slicedGridSiteLog j.val 1 (j.val + 1) (j.val + 1) 1 p E :=
    Finset.sum_nonneg (fun j _ => (slicedGridSiteLog_bounds j.val 1 (j.val + 1) (j.val + 1)
      (by norm_num : (0 : ℝ) ≤ 1) hp hE).1)
  positivity

theorem slicedGridSiteLog_le_uniform {m : ℕ} (j : Fin m) {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) :
    slicedGridSiteLog j.val 1 (j.val + 1) (j.val + 1) 1 p E ≤ slicedFixedUniformSiteLog m p E := by
  have hs := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) =>
    (slicedGridSiteLog_bounds k.val 1 (k.val + 1) (k.val + 1)
      (by norm_num : (0 : ℝ) ≤ 1) hp hE).1) (Finset.mem_univ j)
  unfold slicedFixedUniformSiteLog
  linarith

def slicedFixedUniformAccuracyLog (m : ℕ) (D p E : ℝ) : ℝ :=
  uniformProductAccuracyLog D (slicedFixedUniformSiteLog m p 0) E + 1

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R : Fin m → ℝ} {A : Type*} [Fintype A]

theorem forecastInactiveSlicedSiteNumerics_of_uniform_envelope
    (selected : A → Σ j : Fin m, Fin (n j)) (q Hchild : ℕ)
    (δ P δout D p E : ℝ) (hδ : 0 < δ) (hP : 1 ≤ P) (hδout : 0 < δout)
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hcard : (Fintype.card A : ℝ) ≤ D) (hPp : P ≤ Real.exp p)
    (hδoutE : δout⁻¹ ≤ Real.exp E) :
    let degree := fun a => (selected a).1.val + 1
    let denom := fun a => inactiveDenominator (principalProfileSize (R (selected a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
    let torus := fun a => blockTorusFactor (Fintype.card Empty) (degree a)
      (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
    let V := fun a => (torus a : ℝ) * ((denom a : ℝ) * 2 ^ degree a) / δ ^ degree a
    let cutoff := fun a => max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
      (selected a).1 (selected a).2 (Nat.ceil ((q : ℝ) / δ)))
      (denom a * 2 ^ degree a * Hchild ^ degree a + 2 * denom a)
    let R0 := fun a => (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (degree a)) : ℝ) *
      R (selected a).1
    (∀ a, V a ≤ Real.exp p) → (∀ a, (cutoff a : ℝ) ≤ Real.exp p) →
    (∀ a, R0 a + 1 / 4 ≤ Real.exp p) →
    let Cactual := Real.exp (slicedFixedUniformSiteLog m p 0)
    let Eprod := slicedFixedUniformAccuracyLog m D p E
    let Q := slicedFixedUniformSiteLog m p Eprod
    let O := siteExponentialOutputLog 1 Q
    forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild δ P Cactual δout Q
      (Real.exp O) (Real.exp O) (Real.exp O) (Real.exp p) ⟨Real.exp O, Real.exp_nonneg _⟩ := by
  intro degree denom torus V cutoff R0 hVp hKp hRp Cactual Eprod Q O
  let cap a := uniformSpectrumAbsoluteCap (selected a).1.val 1 (degree a) P (V a) (V a)
  have hV (a : A) : 0 ≤ V a := by dsimp [V]; positivity
  have hcapLog : 0 ≤ slicedFixedUniformSiteLog m p 0 := slicedFixedUniformSiteLog_nonneg m hp le_rfl
  have hEprod : 0 ≤ Eprod := by
    dsimp [Eprod, slicedFixedUniformAccuracyLog]
    exact add_nonneg (uniformProductAccuracyLog_nonneg hD hcapLog hE) zero_le_one
  have hQ : 0 ≤ Q := slicedFixedUniformSiteLog_nonneg m hp hEprod
  have hactual (a : A) : max (cutoff a : ℝ) (cap a) ≤ Cactual := by
    have h := slicedGridPointCap_exp_bound 0 (selected a).1.val 1 (degree a) (degree a) (cutoff a)
      (by norm_num : (0 : ℝ) ≤ 1) hp (by norm_num) (by norm_num) hP (hV a) (hV a) (hV a) (hV a)
      hPp (hVp a) (hVp a) (hVp a) (hVp a) (hKp a)
    have hh : max (cutoff a : ℝ) (cap a) ≤ Real.exp
        (slicedGridSiteLog (selected a).1.val 1 (degree a) (degree a) 1 p 0) := by
      refine max_le ?_ ?_
      · simpa only [pow_one] using (le_max_left _ _).trans ((le_max_right _ _).trans h)
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h))
    exact hh.trans (Real.exp_le_exp.mpr (slicedGridSiteLog_le_uniform (selected a).1 hp le_rfl))
  let ε := uniformProductAccuracy (Fintype.card A) Cactual δout / 2
  obtain ⟨hτ, hτ1, _⟩ := uniformProductAccuracy_spec (Fintype.card A) (Real.exp_nonneg _) hδout
  have hε : 0 < ε := half_pos hτ
  have hε1 : ε ≤ 1 := by dsimp only [ε]; linarith
  have hεE : ε⁻¹ ≤ Real.exp Eprod := by
    have h := uniformProductAccuracy_inverse_exp_bound (Fintype.card A) (Real.exp_nonneg _) hδout
      hD hcapLog hE hcard (le_refl Cactual) hδoutE
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    dsimp only [ε]
    rw [inv_div, div_eq_mul_inv]
    exact (mul_le_mul htwo h (inv_nonneg.mpr hτ.le) (Real.exp_nonneg _)).trans_eq (by
      rw [← Real.exp_add]; congr 1; dsimp [Eprod, slicedFixedUniformAccuracyLog]; ring)
  have each (a : A) := slicedGridSite_numerics 0 (selected a).1.val 1 (degree a) (degree a) (cutoff a)
    (by norm_num : (0 : ℝ) ≤ 1) hp hEprod (by norm_num) (by norm_num) hP (hV a) (hV a) (hV a) (hV a)
    hPp (hVp a) (hVp a) (hVp a) (hVp a) (hKp a) (hRp a) hε hε1 hεE
  have hle (a : A) := Real.exp_le_exp.mpr (slicedGridSiteLog_le_uniform (selected a).1 hp hEprod)
  dsimp only [forecastInactiveSlicedSiteNumerics]
  refine ⟨hactual, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRp⟩
  · intro a; exact (each a).2.1.trans (hle a)
  · intro a; exact (each a).2.2.2.1.trans (hle a)
  · intro a
    simpa only [Nat.cast_one, one_mul, pow_zero, mul_one] using (each a).2.2.2.2.2.1.trans (hle a)
  · intro a; simpa only [pow_one] using (each a).2.2.2.2.2.2.1.trans (hle a)
  · intro a
    simpa only [Nat.cast_one, one_mul, pow_one, pow_zero, mul_one] using
      (each a).2.2.2.2.2.2.2.1.trans (hle a)
  · apply hεE.trans
    apply Real.exp_le_exp.mpr
    have hs : 0 ≤ ∑ j : Fin m, slicedGridSiteLog j.val 1 (j.val + 1) (j.val + 1) 1 p Eprod :=
      Finset.sum_nonneg (fun j _ => (slicedGridSiteLog_bounds j.val 1 (j.val + 1) (j.val + 1)
        (by norm_num : (0 : ℝ) ≤ 1) hp hEprod).1)
    dsimp [Q, slicedFixedUniformSiteLog]
    linarith
  · intro a
    have hb := (le_max_right _ _).trans ((le_max_right _ _).trans (each a).2.2.2.2.2.2.2.2.2.1)
    have h1 := Real.one_le_exp_iff.mpr hQ
    obtain ⟨hT, _, _, _, _⟩ := siteExponentialOutput_bounds 1 1 le_rfl hQ (hb.trans (hle a)) h1 h1
    obtain ⟨hT1, _, _, _, _⟩ := siteExponentialOutput_bounds 1 1 le_rfl hQ h1 h1 h1
    exact max_le (by simpa only [Nat.cast_one, one_mul] using hT)
      (by simpa only [Nat.cast_one, one_mul, one_mul] using hT1)
  · intro a
    have hb := (le_max_right _ _).trans ((le_max_right _ _).trans (each a).2.2.2.2.2.2.2.2.2.2.1)
    have h1 := Real.one_le_exp_iff.mpr hQ
    obtain ⟨_, hper, _, _, he⟩ := siteExponentialOutput_bounds 1 1 le_rfl hQ h1 (hb.trans (hle a)) h1
    exact max_le hper (h1.trans he)
  · intro a
    have hb := (le_max_right _ _).trans ((le_max_right _ _).trans (each a).2.2.2.2.2.2.2.2.2.2.2)
    have h1 := Real.one_le_exp_iff.mpr hQ
    obtain ⟨_, _, hc, _, _⟩ := siteExponentialOutput_bounds 1 1 le_rfl hQ h1 h1 (hb.trans (hle a))
    obtain ⟨_, _, hc1, _, _⟩ := siteExponentialOutput_bounds 1 1 le_rfl hQ h1 h1 h1
    exact max_le (by simpa only [Nat.cast_one, one_mul] using hc)
      (by simpa only [Nat.cast_one, one_mul, one_mul] using hc1)
  · have h1 := Real.one_le_exp_iff.mpr hQ
    have hL := (siteExponentialOutput_bounds 1 1 le_rfl hQ h1 h1 h1).2.2.2.1
    exact_mod_cast hL

theorem forecastInactiveSlicedSiteNumerics_of_primitive_uniform_budgets
    (selected : A → Σ j : Fin m, Fin (n j)) (T Hchild : ℕ)
    (δ P δout D p E v w vq vchild : ℝ)
    (hδ : 0 < δ) (hP : 1 ≤ P) (hδout : 0 < δout) (hD : 1 ≤ D)
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hvq : 0 ≤ vq) (hvc : 0 ≤ vchild)
    (hcard : (Fintype.card A : ℝ) ≤ D) (hPp : P ≤ Real.exp p)
    (hδoutE : δout⁻¹ ≤ Real.exp E) (hδw : δ⁻¹ ≤ Real.exp w)
    (hTv : (T : ℝ) ≤ Real.exp vq) (hchild : (Hchild : ℝ) ≤ Real.exp vchild)
    (hR : ∀ a, 0 < R (selected a).1)
    (hdegree : ∀ a, (((selected a).1.val + 1 : ℕ) : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hb : ∀ a, (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩) : ℝ) ≤ D)
    (hRv : ∀ a, R (selected a).1 ≤ Real.exp v)
    (hRi : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp v)
    (hcoeff : ∀ a, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1)) : ℝ) ≤ Real.exp v) :
    let pAll := p + slicedFixedZeroGeometryLog D v w vq vchild
    let Cactual := Real.exp (slicedFixedUniformSiteLog m pAll 0)
    let Eprod := slicedFixedUniformAccuracyLog m D pAll E
    let Q := slicedFixedUniformSiteLog m pAll Eprod
    let O := siteExponentialOutputLog 1 Q
    0 ≤ Q ∧ 0 ≤ O ∧ ∀ q : ℕ, 0 < q → q ≤ T →
      forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild δ P Cactual δout Q
        (Real.exp O) (Real.exp O) (Real.exp O) (Real.exp pAll) ⟨Real.exp O, Real.exp_nonneg _⟩ := by
  intro pAll Cactual Eprod Q O
  have hD0 := zero_le_one.trans hD
  have hg := slicedFixedZeroGeometryLog_nonneg hD0 hv hw hvq hvc
  have hpAll : 0 ≤ pAll := add_nonneg hp hg
  have hpLe : p ≤ pAll := le_add_of_nonneg_right hg
  have hgLe : slicedFixedZeroGeometryLog D v w vq vchild ≤ pAll := le_add_of_nonneg_left hp
  have hcapLog := slicedFixedUniformSiteLog_nonneg m hpAll (le_refl (0 : ℝ))
  have hEprod : 0 ≤ Eprod := by
    dsimp [Eprod, slicedFixedUniformAccuracyLog]
    exact add_nonneg (uniformProductAccuracyLog_nonneg hD0 hcapLog hE) zero_le_one
  have hQ := slicedFixedUniformSiteLog_nonneg m hpAll hEprod
  refine ⟨hQ, siteExponentialOutputLog_nonneg 1 hQ, ?_⟩
  intro q _ hqT
  have hqv : (q : ℝ) ≤ Real.exp vq := (Nat.cast_le.mpr hqT).trans hTv
  have hgeom (a : A) := forecastInactive_sliced_fixed_zero_axis_geometry_bounds
    (B := B) (R := R) (j := (selected a).1) (i := (selected a).2) (q := q) (Hchild := Hchild)
    hD hv hw hvq hvc hδ (hR a) (hdegree a) htail (hb a) (hRv a) (hRi a) hδw hqv hchild (hcoeff a)
  exact forecastInactiveSlicedSiteNumerics_of_uniform_envelope B selected q Hchild δ P δout D pAll E
    hδ hP hδout hD0 hpAll hE hcard (hPp.trans (Real.exp_le_exp.mpr hpLe)) hδoutE
    (fun a => (hgeom a).1.trans (Real.exp_le_exp.mpr hgLe))
    (fun a => (hgeom a).2.1.trans (Real.exp_le_exp.mpr hgLe))
    (fun a => (hgeom a).2.2.trans (Real.exp_le_exp.mpr hgLe))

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
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable {A : Type*} [Fintype A]
attribute [local instance] ScalarSiteExpansion.termFinite

variable {Vact Out : Type*} [Fintype Vact] [DecidableEq Vact] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem exists_forecastInactive_sliced_rational_site_approximation
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (poly : Out → MvPolynomial (Vact ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (Vact → ZMod N))
    (T : ℕ) (hT : 0 < T)
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (coefficients : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hcoefficients : ∀ a d, coefficients a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)
    (hstride : ∀ a b v, ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * T : ℕ) : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCtNonneg : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q)
    (hnumerics : ∀ q : ℕ, 0 < q → q ≤ T →
      forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild
        δ P Cactual δout Q Nt Vt Ct Ht Lt)
    {Cdecay Pdecay : ℝ} (hCdecay : 0 ≤ Cdecay)
    (hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay)
    (hdecay : ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
        (allocatedPrincipalSides B U basis S)) (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic pRat
        (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ‖ ≤
        Cdecay * (orderOf χ : ℝ) ^ (-Pdecay)) :
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let map := containedProgressionTupleMap B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hsubset
    let law := p.fiberLaw map
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val
          (progressionPrincipalResidue B (layerSamplerDegree I n) step c (orderOf χ.val) r.val)
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds Nt Vt Ct Lt Ht) ∧
      (∑ χ : Ch, ∑ t : Σ r : Pos χ, ∀ a, (e χ r a).Term,
        ‖forecastSiteMixtureCoefficient (e χ) (weight χ) t‖) ≤
        (T : ℝ) ^ (Fintype.card Out + 1) * Ct ^ Fintype.card A ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ) (outPoint : Out → ZMod N),
        ‖(rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U basis S selected coefficients x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (height a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          (∑ χ : Ch, (∑ r : Pos χ, weight χ r *
            siteFamilyEval (e χ r) (fun _ => z) (fun _ a => (z a : ℝ) / height a)) *
              star (χ.val outPoint))‖ ≤
          (∏ a, (height a : ℝ)) * law.fiberMean
            (forecastInactiveFixedOutput B U basis S selected coefficients x)
            (fun a _ => z a) (fun _ => 1) * (Cdecay / T) +
            (T : ℝ) ^ (Fintype.card Out + 1) * δout := by
  intro p map law Ch Pos height weight
  obtain ⟨e, he, hmass, herr⟩ := exists_forecastInactive_sliced_retained_character_sites
    B U basis hR hσ S H step c hH hsubset selected hselected poly N pRat T hT
    δ P Hchild hδ hreg hsmall hgrid coefficients hcoefficients hσ1 L hL hP hsP
    hstride hB Cactual δout Q Nt Vt Ct Ht Lt hCactual hCtNonneg hδout hQ hnumerics
  refine ⟨e, he, hmass, ?_⟩
  intro x z outPoint
  apply rationalInactiveForecast_retained_approximation law (fun _ => pRat)
    (forecastInactiveFixedOutput B U basis S selected coefficients x)
    (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
    N (show 0 ≤ ∏ a, (height a : ℝ) from
      Finset.prod_nonneg (fun a _ => Nat.cast_nonneg (height a))) hCdecay hPdecay hdecay
    T hT (fun a _ => z a) outPoint _
  simpa only [Complex.ofReal_prod, Complex.ofReal_natCast] using herr x z outPoint

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R : Fin m → ℝ} {A : Type*} [Fintype A]

theorem forecastInactiveSlicedTailCap_of_primitive_uniform_budgets
    (selected : A → Σ j : Fin m, Fin (n j)) (Hchild : ℕ)
    (δ P D p v w vchild : ℝ)
    (hδ : 0 < δ) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hvc : 0 ≤ vchild)
    (hcard : (Fintype.card A : ℝ) ≤ D) (hPp : P ≤ Real.exp p)
    (hδw : δ⁻¹ ≤ Real.exp w) (hchild : (Hchild : ℝ) ≤ Real.exp vchild)
    (hR : ∀ a, 0 < R (selected a).1)
    (hdegree : ∀ a, (((selected a).1.val + 1 : ℕ) : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hb : ∀ a, (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩) : ℝ) ≤ D)
    (hRv : ∀ a, R (selected a).1 ≤ Real.exp v)
    (hRi : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp v)
    (hcoeff : ∀ a, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1)) : ℝ) ≤ Real.exp v) :
    let Ctail := Real.exp (slicedFixedUniformSiteLog m
      (p + slicedFixedZeroGeometryLog D v w 0 vchild) 0)
    ∀ a,
      let degree := (selected a).1.val + 1
      let denom := inactiveDenominator (principalProfileSize (R (selected a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
      let torus := blockTorusFactor (Fintype.card Empty) degree
        (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
      let V := (torus : ℝ) * ((denom : ℝ) * 2 ^ degree) / δ ^ degree
      let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
        (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
        (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
      max (cutoff : ℝ)
        (uniformSpectrumAbsoluteCap (selected a).1.val 1 degree P V V) ≤ Ctail := by
  have hnum := forecastInactiveSlicedSiteNumerics_of_primitive_uniform_budgets
    B selected 1 Hchild δ P 1 D p 0 v w 0 vchild
    hδ hP (by norm_num) hD hp (le_refl 0) hv hw (le_refl 0) hvc hcard hPp
    (by simp) hδw (by simp) hchild hR hdegree htail hb hRv hRi hcoeff
  simpa only [Nat.cast_one] using (hnum.2.2 1 (by norm_num) le_rfl).1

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
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable {A : Type*} [Fintype A]
attribute [local instance] ScalarSiteExpansion.termFinite

variable {Vact Out : Type*} [Fintype Vact] [DecidableEq Vact] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem exists_forecastInactive_sliced_continuous_rational_source
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (poly : Out → MvPolynomial (Vact ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (Vact → ZMod N))
    (T : ℕ) (hT : 0 < T)
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (coefficients : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hcoefficients : ∀ a d, coefficients a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)
    (hstride : ∀ a b v, ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * T : ℕ) : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCtNonneg : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q)
    (hnumerics : ∀ q : ℕ, 0 < q → q ≤ T →
      forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild
        δ P Cactual δout Q Nt Vt Ct Ht Lt)
    {Cdecay Pdecay : ℝ} (hCdecay : 0 ≤ Cdecay)
    (hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay)
    (hdecay : ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
        (allocatedPrincipalSides B U basis S)) (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic pRat
        (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ‖ ≤
        Cdecay * (orderOf χ : ℝ) ^ (-Pdecay))
    {SmoothCoord : Type*} [PseudoMetricSpace SmoothCoord]
    (density : SmoothCoord → ℝ) (Hdensity : ℝ) (hHdensity : 1 ≤ Hdensity)
    (hdensity : ∀ y, ‖density y‖ ≤ Hdensity)
    (densityLip : ℝ≥0) (hdensityLip : LipschitzWith densityLip density) :
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let map := containedProgressionTupleMap B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hsubset
    let law := p.fiberLaw map
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val
          (progressionPrincipalResidue B (layerSamplerDegree I n) step c (orderOf χ.val) r.val)
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds Nt Vt Ct Lt Ht) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (Hdensity : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (Hdensity : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ Hdensity * ((T : ℝ) ^ (Fintype.card Out + 1) * Ct ^ Fintype.card A) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith (densityLip + Fintype.card A * Lt) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U basis S selected coefficients x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (height a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / height a)‖ ≤
          Hdensity * ((∏ a, (height a : ℝ)) * law.fiberMean
            (forecastInactiveFixedOutput B U basis S selected coefficients x)
            (fun a _ => z a) (fun _ => 1) * (Cdecay / T) +
            (T : ℝ) ^ (Fintype.card Out + 1) * δout) := by
  intro p map law Ch Pos height weight
  let _ : ∀ χ : Ch, Fintype (Pos χ) := fun _ => by
    dsimp only [Pos]
    infer_instance
  obtain ⟨e, he, hmass, herr⟩ := exists_forecastInactive_sliced_rational_site_approximation
    B U basis hR hσ S H step c hH hsubset selected hselected poly N pRat T hT
    δ P Hchild hδ hreg hsmall hgrid coefficients hcoefficients hσ1 L hL hP hsP
    hstride hB Cactual δout Q Nt Vt Ct Ht Lt hCactual hCtNonneg hδout hQ hnumerics
    hCdecay hPdecay hdecay
  refine ⟨e, he, ?_⟩
  intro Term coeff factor
  have hext (outPoint : Out → ZMod N) := forecastRetained_continuous_expansion
    density Hdensity hHdensity hdensity densityLip hdensityLip e he weight
    (fun χ : Ch => star (χ.val outPoint))
    (fun _ => by simp only [norm_star, AddChar.norm_apply]; exact le_rfl) hmass
  refine ⟨(hext 0).1, (fun b t z => (hext b).2.1 t z),
    (fun b t z => (hext b).2.2.1 t z), ?_⟩
  intro x z outPoint y
  have hfinal := forecastRetained_continuous_error density Hdensity hHdensity hdensity y (herr x z outPoint)
  rw [(hext outPoint).2.2.2 z (y, fun a => (z a : ℝ) / height a)] at hfinal
  exact hfinal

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
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable {A : Type*} [Fintype A]
attribute [local instance] ScalarSiteExpansion.termFinite

variable {Vact Out : Type*} [Fintype Vact] [DecidableEq Vact] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem exists_forecastInactive_sliced_capped_continuous_rational_source
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (poly : Out → MvPolynomial (Vact ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (Vact → ZMod N))
    (T : ℕ) (hT : 0 < T)
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (coefficients : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hcoefficients : ∀ a d, coefficients a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)
    (hstride : ∀ a b v, ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * T : ℕ) : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCtNonneg : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q)
    (hnumerics : ∀ q : ℕ, 0 < q → q ≤ T →
      forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild
        δ P Cactual δout Q Nt Vt Ct Ht Lt)
    {Cdecay Pdecay : ℝ} (hCdecay : 0 ≤ Cdecay)
    (hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay)
    (hdecay : ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
        (allocatedPrincipalSides B U basis S)) (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic pRat
        (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ‖ ≤
        Cdecay * (orderOf χ : ℝ) ^ (-Pdecay))
    {SmoothCoord : Type*} [PseudoMetricSpace SmoothCoord]
    (density : SmoothCoord → ℝ) (Hdensity : ℝ) (hHdensity : 1 ≤ Hdensity)
    (hdensity : ∀ y, ‖density y‖ ≤ Hdensity)
    (densityLip : ℝ≥0) (hdensityLip : LipschitzWith densityLip density) :
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let map := containedProgressionTupleMap B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hsubset
    let law := p.fiberLaw map
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (p.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val
          (progressionPrincipalResidue B (layerSamplerDegree I n) step c (orderOf χ.val) r.val)
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds Nt Vt Ct Lt Ht) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (Hdensity : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (Hdensity : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ Hdensity * ((T : ℝ) ^ (Fintype.card Out + 1) * Ct ^ Fintype.card A) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith (densityLip + Fintype.card A * Lt) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U basis S selected coefficients x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (height a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / height a)‖ ≤
          Hdensity * (Cactual ^ Fintype.card A * (Cdecay / T) +
            (T : ℝ) ^ (Fintype.card Out + 1) * δout) := by
  intro p map law Ch Pos height weight
  let _ : ∀ χ : Ch, Fintype (Pos χ) := fun _ => by
    dsimp only [Pos]
    infer_instance
  obtain ⟨e, he, hrest⟩ := exists_forecastInactive_sliced_continuous_rational_source
    B U basis hR hσ S H step c hH hsubset selected hselected poly N pRat T hT
    δ P Hchild hδ hreg hsmall hgrid coefficients hcoefficients hσ1 L hL hP hsP
    hstride hB Cactual δout Q Nt Vt Ct Ht Lt hCactual hCtNonneg hδout hQ hnumerics
    hCdecay hPdecay hdecay density Hdensity hHdensity hdensity densityLip hdensityLip
  refine ⟨e, he, ?_⟩
  intro Term coeff factor
  refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, ?_⟩
  intro x z outPoint y
  have h1T : 1 ≤ T := hT
  have hprimitive1 : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ P :=
    (scalarCubePrimitiveEnvelope_mono Empty L (le_refl (1 : ℝ≥0))
      (le_refl (0 : ℝ≥0)) h1T).trans hsP
  have hstride1 (a : A) b v :
      (step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ) ≤ P := by
    have hs := (Nat.cast_le.mpr (Nat.mul_le_mul_left
      (step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩) h1T)).trans (hstride a b v)
    simpa only [mul_one] using hs
  have hnum1 := hnumerics 1 zero_lt_one h1T
  have hcap := forecastInactive_sliced_fixed_grid_mass_le
    B U basis hR hσ S H step c hH hsubset selected hselected δ P Hchild hδ hreg hsmall hgrid
    coefficients hcoefficients L hL hP hprimitive1 hstride1 hB Cactual hCactual
    (by simpa only [Nat.cast_one] using hnum1.1) x z
  exact (hrest.2.2.2 x z outPoint y).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hcap (div_nonneg hCdecay (Nat.cast_nonneg T))) le_rfl)
      (zero_le_one.trans hHdensity))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastSlicedPrimitiveCutoffBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped NNReal

theorem exists_forecast_sliced_early_approximation_budget (m Dmod d : ℕ)
    {D ptail psite v w vchild Psm Plip Pbad Ppres E Pspatial Pcoord Pcut : ℝ}
    (hD : 0 ≤ D) (htail : 0 ≤ ptail) (hsite : 0 ≤ psite)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hchild : 0 ≤ vchild)
    (hsm : 0 ≤ Psm) (hlip : 0 ≤ Plip) (hbad : 0 ≤ Pbad)
    (hpres : 0 ≤ Ppres) (hE : 0 ≤ E) (hspatial : 0 ≤ Pspatial)
    (hcoord : 0 ≤ Pcoord) (hcut : 0 ≤ Pcut) :
    let pTailAll := ptail + VectorPolynomial.slicedFixedZeroGeometryLog D v w 0 vchild
    let tailLog := VectorPolynomial.slicedFixedUniformSiteLog m pTailAll 0
    let Pin := D * tailLog
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    let Esite := E + Psm + 1 + d * V
    let pAll := psite + VectorPolynomial.slicedFixedZeroGeometryLog D v w V vchild
    let Eprod := VectorPolynomial.slicedFixedUniformAccuracyLog m D pAll Esite
    let Q := VectorPolynomial.slicedFixedUniformSiteLog m pAll Eprod
    let O := siteExponentialOutputLog 1 Q
    let Pperiod := V + D * O
    let Pfactor := Plip + D + O + 1 + Pspatial
    let Pnative := Pperiod + Pfactor + Pcoord + Pcut + 1
    let Pmass := Psm + d * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    0 ≤ Pin ∧ 0 ≤ V ∧ 0 ≤ Esite ∧ 0 ≤ pAll ∧ 0 ≤ Q ∧ 0 ≤ O ∧ 0 ≤ Pnative ∧
    (∀ a : ℕ, (a : ℝ) ≤ D → (Real.exp tailLog) ^ a ≤ Real.exp Pin) ∧
    ∃ (T : ℕ) (δ : ℝ), 0 < T ∧ (T : ℝ) ≤ Real.exp V ∧
      0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp Esite ∧
      (∀ (Rbad Qpres : ℕ) (H I : ℝ),
        0 ≤ H → H ≤ Real.exp Psm → I ≤ Real.exp Pin →
        (Rbad : ℝ) ≤ Real.exp Pbad → (Qpres : ℝ) ≤ Real.exp Ppres →
        H * (I * ((((Rbad * Qpres : ℕ) : ℝ) ^
          (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
            modularRankChargeFactor m)) / T) + (T : ℝ) ^ d * δ) ≤ Real.exp (-E)) ∧
      (∀ (H C : ℝ), 0 ≤ H → H ≤ Real.exp Psm → 0 ≤ C → C ≤ Real.exp Pdec →
        H * Real.exp Pin * (1 + C) ≤ Real.exp Pcap) ∧
      (∀ (a : ℕ) (H : ℝ), (a : ℝ) ≤ D → 0 ≤ H → H ≤ Real.exp Psm →
        2 * H * ((T : ℝ) ^ d * Real.exp (a * O)) ≤ Real.exp Pmass) ∧
      (∀ (a : ℕ) (q : ℕ) (L Lsp : ℝ≥0), (a : ℝ) ≤ D →
        (q : ℝ) ≤ Real.exp (V + a * O) → (L : ℝ) ≤ Real.exp Plip →
        (Lsp : ℝ) ≤ Real.exp Pspatial →
        (q : ℝ) ≤ Real.exp Pnative ∧
        (((L + a * ⟨Real.exp O, Real.exp_nonneg _⟩) * Lsp : ℝ≥0) : ℝ) ≤
          Real.exp Pnative) ∧
      Real.exp Pcoord ≤ Real.exp Pnative ∧ Real.exp Pcut ≤ Real.exp Pnative ∧
      (∀ H I C : ℝ, 0 ≤ H → 0 ≤ C → H ≤ Real.exp Psm → I ≤ Real.exp Pin →
        C ≤ Real.exp Pdec →
        H * (I * (C / T) + (T : ℝ) ^ d * δ) ≤ Real.exp (-E)) := by
  intro pTailAll tailLog Pin Pdec V Esite pAll Eprod Q O Pperiod Pfactor Pnative Pmass Pcap
  have htailAll : 0 ≤ pTailAll := add_nonneg htail
    (VectorPolynomial.slicedFixedZeroGeometryLog_nonneg hD hv hw (le_refl 0) hchild)
  have htailLog : 0 ≤ tailLog := VectorPolynomial.slicedFixedUniformSiteLog_nonneg m htailAll (le_refl 0)
  have hPin : 0 ≤ Pin := mul_nonneg hD htailLog
  have hPdec : 0 ≤ Pdec := by dsimp only [Pdec]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hEs : 0 ≤ Esite := by dsimp only [Esite]; positivity
  have hpAll : 0 ≤ pAll := add_nonneg hsite
    (VectorPolynomial.slicedFixedZeroGeometryLog_nonneg hD hv hw hV hchild)
  have hcap : 0 ≤ VectorPolynomial.slicedFixedUniformSiteLog m pAll 0 :=
    VectorPolynomial.slicedFixedUniformSiteLog_nonneg m hpAll (le_refl 0)
  have hprod : 0 ≤ Eprod := add_nonneg
    (uniformProductAccuracyLog_nonneg hD hcap hEs) zero_le_one
  have hQ : 0 ≤ Q := VectorPolynomial.slicedFixedUniformSiteLog_nonneg m hpAll hprod
  have hO : 0 ≤ O := siteExponentialOutputLog_nonneg 1 hQ
  have hperiod : 0 ≤ Pperiod := add_nonneg hV (mul_nonneg hD hO)
  have hfactor : 0 ≤ Pfactor := by dsimp only [Pfactor]; positivity
  have hn : 0 ≤ Pnative := by dsimp only [Pnative]; positivity
  obtain ⟨T, δ, hT, hTv, hδ, hδ1, hδb, heRaw⟩ :=
    exists_forecast_weighted_approximation_parameters d hsm hPin hPdec hE
  have he := fun (Rbad Qpres : ℕ) (H I : ℝ) (hH : 0 ≤ H)
      (hHb : H ≤ Real.exp Psm) (hIb : I ≤ Real.exp Pin)
      (hR : (Rbad : ℝ) ≤ Real.exp Pbad) (hQp : (Qpres : ℝ) ≤ Real.exp Ppres) =>
    heRaw H I _ hH (Real.rpow_nonneg (Nat.cast_nonneg _) _) hHb hIb
      (forecastModularCharge_exp_bound m Dmod Rbad Qpres hR hQp)
  refine ⟨hPin, hV, hEs, hpAll, hQ, hO, hn, ?_, T, δ, hT, hTv, hδ, hδ1, hδb, he, ?_, ?_, ?_, ?_, ?_, heRaw⟩
  · intro a ha
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha htailLog)
  · intro H C hH hHb hC hCb
    have hsum : 1 + C ≤ 2 * Real.exp Pdec := by
      have h1 := Real.one_le_exp_iff.mpr hPdec
      linarith
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp Psm * Real.exp Pin * (2 * Real.exp Pdec) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hHb (Real.exp_nonneg _)) hsum
          (by positivity) (by positivity)
      _ ≤ Real.exp Psm * Real.exp Pin * (Real.exp 1 * Real.exp Pdec) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)) (by positivity)
      _ = Real.exp Pcap := by simp only [Pcap, Real.exp_add]; ring
  · intro a H ha hH hHb
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg T) hTv d
    have hao : Real.exp ((a : ℝ) * O) ≤ Real.exp (D * O) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hO)
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp 1 * Real.exp Psm * ((Real.exp V) ^ d * Real.exp (D * O)) :=
        mul_le_mul (mul_le_mul htwo hHb hH (Real.exp_nonneg _))
          (mul_le_mul hp hao (Real.exp_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = Real.exp Pmass := by rw [← Real.exp_nat_mul]; simp only [Pmass, Real.exp_add]; ring
  · intro a q L Lsp ha hq hL hLsp
    have hpq : V + a * O ≤ Pperiod := by
      dsimp only [Pperiod]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hO)
    have hpN : Pperiod ≤ Pnative := by dsimp only [Pnative]; linarith
    refine ⟨hq.trans (Real.exp_le_exp.mpr (hpq.trans hpN)), ?_⟩
    have haexp : (a : ℝ) ≤ Real.exp D := ha.trans (by linarith [Real.add_one_le_exp D])
    have hsum : (L : ℝ) + a * Real.exp O ≤ Real.exp (Plip + D + O + 1) := by
      have h1 : (L : ℝ) ≤ Real.exp (Plip + D + O) :=
        hL.trans (Real.exp_le_exp.mpr (by linarith))
      have h2 : (a : ℝ) * Real.exp O ≤ Real.exp (Plip + D + O) := by
        calc
          _ ≤ Real.exp D * Real.exp O := mul_le_mul_of_nonneg_right haexp (Real.exp_nonneg _)
          _ = Real.exp (D + O) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
      have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        _ ≤ 2 * Real.exp (Plip + D + O) := by linarith
        _ ≤ Real.exp 1 * Real.exp (Plip + D + O) :=
          mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hfactorN : Pfactor ≤ Pnative := by dsimp only [Pnative]; linarith
    simp only [NNReal.coe_mul, NNReal.coe_add]
    calc
      _ ≤ Real.exp (Plip + D + O + 1) * Real.exp Pspatial :=
        mul_le_mul hsum hLsp (NNReal.coe_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp Pfactor := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hfactorN
  · apply Real.exp_le_exp.mpr
    dsimp only [Pnative]
    linarith
  · apply Real.exp_le_exp.mpr
    dsimp only [Pnative]
    linarith

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem exists_forecast_sliced_early_native_family_budget
    {X : Type*} [Fintype X]
    (m Dmod d : ℕ) {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (localBudget : ℝ)
    {D ptail psite v w vchild Psm Plip Pbad Ppres E Pspatial Pcoord Pcut : ℝ}
    (hD : 0 ≤ D) (htail : 0 ≤ ptail) (hsite : 0 ≤ psite)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hchild : 0 ≤ vchild)
    (hsm : 0 ≤ Psm) (hlip : 0 ≤ Plip) (hbad : 0 ≤ Pbad)
    (hpres : 0 ≤ Ppres) (hE : 0 ≤ E) (hspatial : 0 ≤ Pspatial)
    (hcoord : 0 ≤ Pcoord) (hcut : 0 ≤ Pcut) :
    let pTailAll := ptail + slicedFixedZeroGeometryLog D v w 0 vchild
    let tailLog := slicedFixedUniformSiteLog m pTailAll 0
    let Pin := D * tailLog
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    let Esite := E + Psm + 1 + d * V
    let pAll := psite + slicedFixedZeroGeometryLog D v w V vchild
    let Eprod := slicedFixedUniformAccuracyLog m D pAll Esite
    let Q := slicedFixedUniformSiteLog m pAll Eprod
    let O := siteExponentialOutputLog 1 Q
    let Pperiod := V + D * O
    let Pfactor := Plip + D + O + 1 + Pspatial
    let Pnative := Pperiod + Pfactor + Pcoord + Pcut + 1
    let Pmass := Psm + d * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    let budget := max localBudget (3 * Pnative + 3)
    0 ≤ Pnative ∧ 2 ≤ budget ∧
    ∃ (T : ℕ) (δ : ℝ), 0 < T ∧ (T : ℝ) ≤ Real.exp V ∧
      0 < δ ∧ δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp Esite ∧
      ∀ (H Icap : ℝ) (Rbad Qpres a dactual : ℕ),
        0 ≤ H → H ≤ Real.exp Psm → Icap ≤ Real.exp Pin →
        (Rbad : ℝ) ≤ Real.exp Pbad → (Qpres : ℝ) ≤ Real.exp Ppres → (a : ℝ) ≤ D → dactual ≤ d →
        let Cdecay := ((Rbad * Qpres : ℕ) : ℝ) ^
          (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) * modularRankChargeFactor m)
        H * Real.exp Pin * (1 + Cdecay) ≤ Real.exp Pcap ∧
        ∀ {Term Ω : Type*} [Fintype Term],
        ∀ (twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
              (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
              ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩)
          (coeff : Term → ℂ) (N : X → ℕ)
          (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (sample : Ω → X → ℤ) (w : X → ℕ) (degree : ℕ) (target : Ω → ℂ),
          (∑ t, ‖coeff t‖) ≤ 2 * H * ((T : ℝ) ^ dactual * Real.exp (a * O)) →
          (∀ y, ‖target y - ∑ t, coeff t * (twists t).eval N poly (sample y)‖ ≤
            H * (Icap * (Cdecay / T) + (T : ℝ) ^ dactual * δ)) →
          (∀ t, (fun y => (twists t).eval N poly (sample y)) ∈
            twistedNativeSampleFunctions w degree budget sample
              (fun (V : NormalizedPolynomialTwist X (Σ j, J j)
                (Real.exp budget) (Real.exp budget) ⟨Real.exp budget, Real.exp_nonneg _⟩) y =>
                  V.eval N poly (sample y))) ∧
          (twistedNativeSampleFunctions w degree localBudget sample
              (fun (V : NormalizedPolynomialTwist X (Σ j, J j)
                (Real.exp localBudget) (Real.exp localBudget)
                ⟨Real.exp localBudget, Real.exp_nonneg _⟩) y => V.eval N poly (sample y)) ⊆
            twistedNativeSampleFunctions w degree budget sample
              (fun (V : NormalizedPolynomialTwist X (Σ j, J j)
                (Real.exp budget) (Real.exp budget) ⟨Real.exp budget, Real.exp_nonneg _⟩) y =>
                  V.eval N poly (sample y))) ∧
          (∑ t, ‖coeff t‖) ≤ Real.exp Pmass ∧
          ∀ y, ‖target y - ∑ t, coeff t * (twists t).eval N poly (sample y)‖ ≤ Real.exp (-E) := by
  intro pTailAll tailLog Pin Pdec V Esite pAll Eprod Q O Pperiod Pfactor Pnative Pmass Pcap budget
  obtain ⟨_, _, _, _, _, _, hN, _, T, δ, hT, hTv, hδ, hδ1, hδb,
      herror, hcap, hmass, _, _, _⟩ :=
    exists_forecast_sliced_early_approximation_budget m Dmod d hD htail hsite hv hw hchild hsm hlip
      hbad hpres hE hspatial hcoord hcut
  have hbudget : 2 ≤ budget :=
    (show (2 : ℝ) ≤ 3 * Pnative + 3 by linarith).trans (le_max_right _ _)
  refine ⟨hN, hbudget, T, δ, hT, hTv, hδ, hδ1, hδb, ?_⟩
  intro H Icap Rbad Qpres a dactual hH hHb hI hRbad hQpres ha hdegree Cdecay
  have hdecay : Cdecay ≤ Real.exp Pdec := forecastModularCharge_exp_bound m Dmod Rbad Qpres hRbad hQpres
  refine ⟨hcap H Cdecay hH hHb (Real.rpow_nonneg (Nat.cast_nonneg _) _) hdecay, ?_⟩
  intro Term Ω instTerm twists coeff N poly sample w degree target hcoeff happrox
  have hfamily := forecastFiniteTwists_common_family localBudget Pnative hN twists N poly sample w degree
  have hTone : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.succ_le_of_lt hT)
  have hpow : (T : ℝ) ^ dactual ≤ (T : ℝ) ^ d := pow_le_pow_right₀ hTone hdegree
  have hcoeff' : (∑ t, ‖coeff t‖) ≤ 2 * H * ((T : ℝ) ^ d * Real.exp (a * O)) :=
    hcoeff.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) (by positivity))
  refine ⟨hfamily.1, hfamily.2, hcoeff'.trans (hmass a H ha hH hHb), ?_⟩
  intro y
  exact ((happrox y).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow hδ.le)) hH)).trans
      (herror Rbad Qpres H Icap hH hHb hI hRbad hQpres)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3
open scoped NNReal

theorem forecastSlicedPrimitiveEnvelope_mul_cutoff
    (L : ℝ≥0) {Ptail p V : ℝ} {T : ℕ}
    (hT : 0 < T) (hP : 1 ≤ Ptail)
    (htail : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Ptail)
    (hPexp : Ptail ≤ Real.exp p) (hTexp : (T : ℝ) ≤ Real.exp V) :
    1 ≤ Ptail * T ∧
      scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ Ptail * T ∧
      Ptail * T ≤ Real.exp (p + V) ∧
      ∀ s : ℕ, (s : ℝ) ≤ Ptail → ((s * T : ℕ) : ℝ) ≤ Ptail * T := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.succ_le_of_lt hT)
  refine ⟨one_le_mul_of_one_le_of_one_le hP hT1, ?_, ?_, ?_⟩
  · have h := scalarCubePrimitiveEnvelope_le_scaled Empty L 1 0 (Nat.succ_le_of_lt hT)
    simpa only [Fintype.card_empty, zero_add, pow_one] using
      h.trans (mul_le_mul_of_nonneg_right htail (by positivity))
  · rw [Real.exp_add]
    exact mul_le_mul hPexp hTexp (Nat.cast_nonneg _) (Real.exp_nonneg _)
  · intro s hs
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ForecastSlicedEarlyUnrestrictedPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

@[gcongr] private theorem majorArcBiasLog_mono_budget (n : ℕ) {p p₂ : ℝ}
    (hp : p ≤ p₂) :
    majorArcBiasLog n p ≤ majorArcBiasLog n p₂ := by
  unfold majorArcBiasLog
  gcongr

@[gcongr] private theorem majorArcLocalizationLog_mono_budget (n : ℕ) {p p₂ : ℝ}
    (hp : p ≤ p₂) :
    majorArcLocalizationLog n p ≤ majorArcLocalizationLog n p₂ := by
  unfold majorArcLocalizationLog
  gcongr

@[gcongr] private theorem majorArcLengthLog_mono_budget (n : ℕ) {p p₂ : ℝ}
    (hp : p ≤ p₂) :
    majorArcLengthLog n p ≤ majorArcLengthLog n p₂ := by
  unfold majorArcLengthLog
  gcongr

@[gcongr] private theorem majorArcErrorLog_mono_budget (n : ℕ) {p p₂ : ℝ}
    (hp : p ≤ p₂) :
    majorArcErrorLog n p ≤ majorArcErrorLog n p₂ := by
  unfold majorArcErrorLog
  gcongr

@[gcongr] private theorem majorArcCoverLog_mono_budget (n j : ℕ) {p v p₂ v₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) :
    majorArcCoverLog n j p v ≤ majorArcCoverLog n j p₂ v₂ := by
  unfold majorArcCoverLog
  gcongr

@[gcongr] private theorem positiveModerateLengthLog_mono_budget (n : ℕ) {p p₂ : ℝ}
    (hp : p ≤ p₂) :
    positiveModerateLengthLog n p ≤ positiveModerateLengthLog n p₂ := by
  unfold positiveModerateLengthLog
  gcongr

@[gcongr] private theorem positiveModerateCoverLog_mono_budget (n j : ℕ) {p v p₂ v₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) :
    positiveModerateCoverLog n j p v ≤ positiveModerateCoverLog n j p₂ v₂ := by
  unfold positiveModerateCoverLog
  gcongr

@[gcongr] private theorem positiveModerateSpectrumLog_mono_budget (n j : ℕ) {p v p₂ v₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) :
    positiveModerateSpectrumLog n j p v ≤ positiveModerateSpectrumLog n j p₂ v₂ := by
  unfold positiveModerateSpectrumLog
  gcongr

@[gcongr] private theorem positiveModerateAccuracyLog_mono_budget (n j t : ℕ) {p v w p₂ v₂ w₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) :
    positiveModerateAccuracyLog n j t p v w ≤ positiveModerateAccuracyLog n j t p₂ v₂ w₂ := by
  unfold positiveModerateAccuracyLog
  gcongr

@[gcongr] private theorem positiveRetainedBiasLog_mono_budget (n j t : ℕ) {p v w E p₂ v₂ w₂ E₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) (hE : E ≤ E₂) :
    positiveRetainedBiasLog n j t p v w E ≤ positiveRetainedBiasLog n j t p₂ v₂ w₂ E₂ := by
  unfold positiveRetainedBiasLog
  gcongr

@[gcongr] private theorem positiveSpectrumCardLog_mono_budget (n j t : ℕ) {p v w E p₂ v₂ w₂ E₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) (hE : E ≤ E₂) :
    positiveSpectrumCardLog n j t p v w E ≤ positiveSpectrumCardLog n j t p₂ v₂ w₂ E₂ := by
  unfold positiveSpectrumCardLog
  gcongr

@[gcongr] private theorem positiveRetainedFrequencyLog_mono_budget (n j t : ℕ) {p v w E p₂ v₂ w₂ E₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) (hE : E ≤ E₂) :
    positiveRetainedFrequencyLog n j t p v w E ≤ positiveRetainedFrequencyLog n j t p₂ v₂ w₂ E₂ := by
  unfold positiveRetainedFrequencyLog
  gcongr

@[gcongr] private theorem positiveRetainedDenominatorLog_mono_budget (n j t : ℕ) {p v w E p₂ v₂ w₂ E₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) (hE : E ≤ E₂) :
    positiveRetainedDenominatorLog n j t p v w E ≤ positiveRetainedDenominatorLog n j t p₂ v₂ w₂ E₂ := by
  unfold positiveRetainedDenominatorLog
  gcongr

@[gcongr] private theorem positiveRetainedComplexityLog_mono_budget (n j t : ℕ) {p v w E p₂ v₂ w₂ E₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) (hE : E ≤ E₂) :
    positiveRetainedComplexityLog n j t p v w E ≤ positiveRetainedComplexityLog n j t p₂ v₂ w₂ E₂ := by
  unfold positiveRetainedComplexityLog
  gcongr

@[gcongr] private theorem majorArcSpectrumLog_mono_budget (n j : ℕ) {p v p₂ v₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) :
    majorArcSpectrumLog n j p v ≤ majorArcSpectrumLog n j p₂ v₂ := by
  unfold majorArcSpectrumLog
  gcongr

@[gcongr] private theorem uniformBlockAccuracyLog_mono_budget (n j t : ℕ) {p v w p₂ v₂ w₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) :
    uniformBlockAccuracyLog n j t p v w ≤ uniformBlockAccuracyLog n j t p₂ v₂ w₂ := by
  unfold uniformBlockAccuracyLog
  gcongr

@[gcongr] private theorem uniformSpectrumSizeLog_mono_budget (n j t : ℕ) {p v w p₂ v₂ w₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) :
    uniformSpectrumSizeLog n j t p v w ≤ uniformSpectrumSizeLog n j t p₂ v₂ w₂ := by
  unfold uniformSpectrumSizeLog
  gcongr

@[gcongr] private theorem uniformRetainedBiasLog_mono_budget (n j t : ℕ) {p v w E p₂ v₂ w₂ E₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) (hE : E ≤ E₂) :
    uniformRetainedBiasLog n j t p v w E ≤ uniformRetainedBiasLog n j t p₂ v₂ w₂ E₂ := by
  unfold uniformRetainedBiasLog
  gcongr

@[gcongr] private theorem uniformSpectrumCardLog_mono_budget (n j t : ℕ) {p v w E p₂ v₂ w₂ E₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) (hE : E ≤ E₂) :
    uniformSpectrumCardLog n j t p v w E ≤ uniformSpectrumCardLog n j t p₂ v₂ w₂ E₂ := by
  unfold uniformSpectrumCardLog
  gcongr

@[gcongr] private theorem uniformRetainedFrequencyLog_mono_budget (n j t : ℕ) {p v w E p₂ v₂ w₂ E₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) (hE : E ≤ E₂) :
    uniformRetainedFrequencyLog n j t p v w E ≤ uniformRetainedFrequencyLog n j t p₂ v₂ w₂ E₂ := by
  unfold uniformRetainedFrequencyLog
  gcongr

@[gcongr] private theorem uniformRetainedDenominatorLog_mono_budget (n j t : ℕ) {p v w E p₂ v₂ w₂ E₂ : ℝ}
    (hp : p ≤ p₂) (hv : v ≤ v₂) (hw : w ≤ w₂) (hE : E ≤ E₂) :
    uniformRetainedDenominatorLog n j t p v w E ≤ uniformRetainedDenominatorLog n j t p₂ v₂ w₂ E₂ := by
  unfold uniformRetainedDenominatorLog
  gcongr

theorem slicedGridSiteLog_mono (n d ta ti : ℕ) {D p E D' p' E' : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (_hE : 0 ≤ E)
    (hDD : D ≤ D') (hpp : p ≤ p') (hEE : E ≤ E') :
    slicedGridSiteLog n d ta ti D p E ≤ slicedGridSiteLog n d ta ti D' p' E' := by
  unfold slicedGridSiteLog
  gcongr
  linarith

theorem slicedGridSiteLog_eval (n d ta ti : ℕ) (D p E : Polynomial ℕ) (x : ℝ) :
    (slicedGridSiteLog n d ta ti D p E).eval₂ (Nat.castRingHom ℝ) x =
      slicedGridSiteLog n d ta ti (D.eval₂ (Nat.castRingHom ℝ) x)
        (p.eval₂ (Nat.castRingHom ℝ) x) (E.eval₂ (Nat.castRingHom ℝ) x) := by
  simp [slicedGridSiteLog, positiveRetainedComplexityLog, positiveRetainedDenominatorLog, positiveSpectrumCardLog, positiveRetainedFrequencyLog, positiveRetainedBiasLog, positiveModerateAccuracyLog, positiveModerateSpectrumLog, positiveModerateCoverLog, positiveModerateLengthLog, uniformSpectrumCardLog, uniformRetainedFrequencyLog, uniformRetainedDenominatorLog, uniformRetainedBiasLog, uniformSpectrumSizeLog, uniformBlockAccuracyLog, majorArcSpectrumLog, majorArcCoverLog, majorArcErrorLog, majorArcLengthLog, majorArcLocalizationLog, majorArcBiasLog, Polynomial.eval₂_pow]

theorem exists_slicedGridSiteLog_uniform_budget (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {D p E : ℝ}, 0 ≤ D → 0 ≤ p → 0 ≤ E → ∀ j : Fin m,
      slicedGridSiteLog j.val (boundedBooleanJetRows (Fin dim) (j.val + 1)).card
        ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card)
        ((j.val + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card) D p E ≤
        (D + p + E + A) ^ A := by
  classical
  let Lj := fun (j : Fin m) (D p E : Polynomial ℕ) => slicedGridSiteLog j.val
    (boundedBooleanJetRows (Fin dim) (j.val + 1)).card
    ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card)
    ((j.val + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card) D p E
  let poly := ∑ j : Fin m, Lj j Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨A, hA, ?_⟩
  intro D p E hD hp hE j
  let R := D + p + E
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply (slicedGridSiteLog_mono _ _ _ _ hD hp hE
    (by dsimp [R]; linarith : D ≤ R) (by dsimp [R]; linarith : p ≤ R)
    (by dsimp [R]; linarith : E ≤ R)).trans
  apply le_trans ?_ (hbound R hR)
  have heval (j : Fin m) : (Lj j Polynomial.X Polynomial.X Polynomial.X).eval₂ (Nat.castRingHom ℝ) R =
      slicedGridSiteLog j.val (boundedBooleanJetRows (Fin dim) (j.val + 1)).card
        ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card)
        ((j.val + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card) R R R := by
    simp only [Lj, slicedGridSiteLog_eval, Polynomial.eval₂_X]
  simp only [poly, Polynomial.eval₂_finsetSum, heval]
  apply Finset.single_le_sum ?_ (Finset.mem_univ j)
  intro i _
  exact (slicedGridSiteLog_bounds _ _ _ _ hR hR hR).1

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem slicedFixedZeroGeometryLog_mono
    {D v w vq vchild D' v' w' vq' vchild' : ℝ}
    (hD0 : 0 ≤ D) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hvq0 : 0 ≤ vq) (hvc0 : 0 ≤ vchild)
    (hD : D ≤ D') (hv : v ≤ v') (hw : w ≤ w')
    (hvq : vq ≤ vq') (hvc : vchild ≤ vchild') :
    slicedFixedZeroGeometryLog D v w vq vchild ≤
      slicedFixedZeroGeometryLog D' v' w' vq' vchild' := by
  have hD'0 : 0 ≤ D' := hD0.trans hD
  unfold slicedFixedZeroGeometryLog slicedGridGeometryLog
  gcongr

theorem slicedFixedZeroGeometryLog_eval₂
    (D v w vq vchild : Polynomial ℕ) (x : ℝ) :
    (slicedFixedZeroGeometryLog D v w vq vchild).eval₂ (Nat.castRingHom ℝ) x =
      slicedFixedZeroGeometryLog (D.eval₂ (Nat.castRingHom ℝ) x)
        (v.eval₂ (Nat.castRingHom ℝ) x) (w.eval₂ (Nat.castRingHom ℝ) x)
        (vq.eval₂ (Nat.castRingHom ℝ) x) (vchild.eval₂ (Nat.castRingHom ℝ) x) := by
  simp [slicedFixedZeroGeometryLog, slicedGridGeometryLog, Polynomial.eval₂_pow]

end Erdos3.VectorPolynomial

namespace Erdos3

theorem uniformProductAccuracyLog_mono {D T E D' T' E' : ℝ}
    (hD0 : 0 ≤ D) (hT0 : 0 ≤ T)
    (hD : D ≤ D') (hT : T ≤ T') (hE : E ≤ E') :
    uniformProductAccuracyLog D T E ≤ uniformProductAccuracyLog D' T' E' := by
  have hD'0 : 0 ≤ D' := hD0.trans hD
  unfold uniformProductAccuracyLog
  gcongr

theorem uniformProductAccuracyLog_eval₂ (D T E : Polynomial ℕ) (x : ℝ) :
    (uniformProductAccuracyLog D T E).eval₂ (Nat.castRingHom ℝ) x =
      uniformProductAccuracyLog (D.eval₂ (Nat.castRingHom ℝ) x)
        (T.eval₂ (Nat.castRingHom ℝ) x) (E.eval₂ (Nat.castRingHom ℝ) x) := by
  simp [uniformProductAccuracyLog]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def slicedFixedUniformSitePolynomial (m : ℕ) (p E : Polynomial ℕ) : Polynomial ℕ :=
  p + E + 1 + ∑ j : Fin m, slicedGridSiteLog j.val 1 (j.val + 1) (j.val + 1) 1 p E

theorem slicedFixedUniformSitePolynomial_eval (m : ℕ) (p E : Polynomial ℕ) (x : ℝ) :
    (slicedFixedUniformSitePolynomial m p E).eval₂ (Nat.castRingHom ℝ) x =
      slicedFixedUniformSiteLog m (p.eval₂ (Nat.castRingHom ℝ) x) (E.eval₂ (Nat.castRingHom ℝ) x) := by
  simp only [slicedFixedUniformSitePolynomial, slicedFixedUniformSiteLog,
    Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_finsetSum, slicedGridSiteLog_eval]

theorem slicedFixedUniformSiteLog_mono (m : ℕ) {p E p' E' : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hpp : p ≤ p') (hEE : E ≤ E') :
    slicedFixedUniformSiteLog m p E ≤ slicedFixedUniformSiteLog m p' E' := by
  unfold slicedFixedUniformSiteLog
  apply add_le_add (add_le_add (add_le_add hpp hEE) le_rfl)
  apply Finset.sum_le_sum
  intro j _
  exact slicedGridSiteLog_mono _ _ _ _ zero_le_one hp hE le_rfl hpp hEE

theorem exists_slicedFixedUniform_polynomial_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {D p E v w vq vchild : ℝ},
      0 ≤ D → 0 ≤ p → 0 ≤ E → 0 ≤ v → 0 ≤ w → 0 ≤ vq → 0 ≤ vchild →
      let pAll := p + slicedFixedZeroGeometryLog D v w vq vchild
      let capLog := slicedFixedUniformSiteLog m pAll 0
      let Eprod := slicedFixedUniformAccuracyLog m D pAll E
      let Q := slicedFixedUniformSiteLog m pAll Eprod
      let O := siteExponentialOutputLog 1 Q
      let budget := (D + p + E + v + w + vq + vchild + C) ^ C
      pAll ≤ budget ∧ capLog ≤ budget ∧ Eprod ≤ budget ∧ Q ≤ budget ∧ O ≤ budget := by
  classical
  let Pall : Polynomial ℕ := Polynomial.X +
    slicedFixedZeroGeometryLog Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  let Pcap := slicedFixedUniformSitePolynomial m Pall 0
  let Pacc := uniformProductAccuracyLog Polynomial.X Pcap Polynomial.X + 1
  let Pq := slicedFixedUniformSitePolynomial m Pall Pacc
  let Po := siteExponentialOutputLog 1 Pq
  let Ptotal := Pall + Pcap + Pacc + Pq + Po
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget Ptotal
  refine ⟨C, hC, ?_⟩
  intro D p E v w vq vchild hD hp hE hv hw hvq hvc pAll capLog Eprod Q O budget
  let R := D + p + E + v + w + vq + vchild
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hDR : D ≤ R := by dsimp [R]; linarith
  have hpR : p ≤ R := by dsimp [R]; linarith
  have hER : E ≤ R := by dsimp [R]; linarith
  have hvR : v ≤ R := by dsimp [R]; linarith
  have hwR : w ≤ R := by dsimp [R]; linarith
  have hvqR : vq ≤ R := by dsimp [R]; linarith
  have hvcR : vchild ≤ R := by dsimp [R]; linarith
  have hpAll : 0 ≤ pAll := add_nonneg hp (slicedFixedZeroGeometryLog_nonneg hD hv hw hvq hvc)
  have hcap : 0 ≤ capLog := slicedFixedUniformSiteLog_nonneg m hpAll le_rfl
  have hacc : 0 ≤ Eprod := by
    exact add_nonneg (uniformProductAccuracyLog_nonneg hD hcap hE) zero_le_one
  have hq : 0 ≤ Q := slicedFixedUniformSiteLog_nonneg m hpAll hacc
  have ho : 0 ≤ O := siteExponentialOutputLog_nonneg 1 hq
  have hAll : pAll ≤ Pall.eval₂ (Nat.castRingHom ℝ) R := by
    simp only [Pall, Polynomial.eval₂_add, Polynomial.eval₂_X, slicedFixedZeroGeometryLog_eval₂]
    exact add_le_add hpR (slicedFixedZeroGeometryLog_mono hD hv hw hvq hvc hDR hvR hwR hvqR hvcR)
  have hCap : capLog ≤ Pcap.eval₂ (Nat.castRingHom ℝ) R := by
    simp only [Pcap, slicedFixedUniformSitePolynomial_eval, Polynomial.eval₂_zero]
    exact slicedFixedUniformSiteLog_mono m hpAll (le_refl (0 : ℝ)) hAll le_rfl
  have hAcc : Eprod ≤ Pacc.eval₂ (Nat.castRingHom ℝ) R := by
    simp only [Pacc, Polynomial.eval₂_add, uniformProductAccuracyLog_eval₂, Polynomial.eval₂_X,
      Polynomial.eval₂_one]
    exact add_le_add (uniformProductAccuracyLog_mono hD hcap hDR hCap hER) le_rfl
  have hQ : Q ≤ Pq.eval₂ (Nat.castRingHom ℝ) R := by
    rw [show Pq = slicedFixedUniformSitePolynomial m Pall Pacc from rfl,
      slicedFixedUniformSitePolynomial_eval]
    exact slicedFixedUniformSiteLog_mono m hpAll hacc hAll hAcc
  have hO : O ≤ Po.eval₂ (Nat.castRingHom ℝ) R := by
    change siteExponentialOutputLog 1 Q ≤ (siteExponentialOutputLog 1 Pq).eval₂ (Nat.castRingHom ℝ) R
    simp only [siteExponentialOutputLog, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_natCast, Polynomial.eval₂_ofNat]
    gcongr
  have hsum : pAll + capLog + Eprod + Q + O ≤ Ptotal.eval₂ (Nat.castRingHom ℝ) R := by
    simp only [Ptotal, Polynomial.eval₂_add]
    exact add_le_add (add_le_add (add_le_add (add_le_add hAll hCap) hAcc) hQ) hO
  have hfinal : pAll + capLog + Eprod + Q + O ≤ budget := hsum.trans (hbound R hR)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_slicedFixedUniform_tail_polynomial_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {D p v w vchild : ℝ},
      0 ≤ D → 0 ≤ p → 0 ≤ v → 0 ≤ w → 0 ≤ vchild →
      slicedFixedUniformSiteLog m (p + slicedFixedZeroGeometryLog D v w 0 vchild) 0 ≤
        (D + p + v + w + vchild + C) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_slicedFixedUniform_polynomial_budget m
  refine ⟨C, hC, ?_⟩
  intro D p v w vchild hD hp hv hw hvc
  have h := hbound hD hp (le_refl (0 : ℝ)) hv hw (le_refl (0 : ℝ)) hvc
  simpa only [add_zero] using h.2.1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

def forecastSlicedEarlyDiagonalBudget (m : ℕ) (r : ℝ) : ℝ :=
  let pTailAll := r + slicedFixedZeroGeometryLog r r r 0 r
  let tailLog := slicedFixedUniformSiteLog m pTailAll 0
  let Pin := r * tailLog
  let Pdec := (r + r) * (r + 2) * modularRankChargeFactor m
  let V := Pin + Pdec + (r + r) + 3
  let Esite := r + r + 1 + r * V
  let pAll := (r + V) + slicedFixedZeroGeometryLog r r r V r
  let Eprod := slicedFixedUniformAccuracyLog m r pAll Esite
  let Q := slicedFixedUniformSiteLog m pAll Eprod
  let O := siteExponentialOutputLog 1 Q
  let Pperiod := V + r * O
  let Pfactor := r + r + O + 1 + r
  let Pnative := Pperiod + Pfactor + r + r + 1
  let Pmass := r + r * V + r * O + 1
  let Pcap := r + Pin + Pdec + 1
  Pnative + Pmass + Pcap

noncomputable def forecastSlicedEarlyPolynomial (m : ℕ) : Polynomial ℕ :=
  let r : Polynomial ℕ := Polynomial.X
  let pTailAll := r + slicedFixedZeroGeometryLog r r r 0 r
  let tailLog := slicedFixedUniformSitePolynomial m pTailAll 0
  let Pin := r * tailLog
  let Pdec := (r + r) * (r + 2) * Polynomial.C (modularRankChargeFactor m)
  let V := Pin + Pdec + (r + r) + 3
  let Esite := r + r + 1 + r * V
  let pAll := (r + V) + slicedFixedZeroGeometryLog r r r V r
  let Eprod := uniformProductAccuracyLog r (slicedFixedUniformSitePolynomial m pAll 0) Esite + 1
  let Q := slicedFixedUniformSitePolynomial m pAll Eprod
  let O := siteExponentialOutputLog 1 Q
  let Pperiod := V + r * O
  let Pfactor := r + r + O + 1 + r
  let Pnative := Pperiod + Pfactor + r + r + 1
  let Pmass := r + r * V + r * O + 1
  let Pcap := r + Pin + Pdec + 1
  Pnative + Pmass + Pcap

theorem forecastSlicedEarlyPolynomial_eval (m : ℕ) (r : ℝ) :
    (forecastSlicedEarlyPolynomial m).eval₂ (Nat.castRingHom ℝ) r =
      forecastSlicedEarlyDiagonalBudget m r := by
  have hcast (k : ℕ) : (Nat.castRingHom ℝ) k = (k : ℝ) := rfl
  simp only [forecastSlicedEarlyPolynomial, forecastSlicedEarlyDiagonalBudget,
    Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_zero, Polynomial.eval₂_one, Polynomial.eval₂_ofNat,
    slicedFixedZeroGeometryLog_eval₂, slicedFixedUniformSitePolynomial_eval,
    uniformProductAccuracyLog_eval₂, slicedFixedUniformAccuracyLog,
    siteExponentialOutputLog, hcast, Polynomial.eval₂_natCast]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open VectorPolynomial

theorem forecastSlicedEarlyLogs_le_diagonal (m Dmod d : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {D ptail v w vchild Psm Plip Pbad Ppres E Pspatial Pcoord Pcut : ℝ}
    (hD : 0 ≤ D ∧ D ≤ r)
    (htail : 0 ≤ ptail ∧ ptail ≤ r)
    (hv : 0 ≤ v ∧ v ≤ r)
    (hw : 0 ≤ w ∧ w ≤ r)
    (hchild : 0 ≤ vchild ∧ vchild ≤ r)
    (hsm : 0 ≤ Psm ∧ Psm ≤ r)
    (hlip : 0 ≤ Plip ∧ Plip ≤ r)
    (hbad : 0 ≤ Pbad ∧ Pbad ≤ r)
    (hpres : 0 ≤ Ppres ∧ Ppres ≤ r)
    (hE : 0 ≤ E ∧ E ≤ r)
    (hspatial : 0 ≤ Pspatial ∧ Pspatial ≤ r)
    (hcoord : 0 ≤ Pcoord ∧ Pcoord ≤ r)
    (hcut : 0 ≤ Pcut ∧ Pcut ≤ r)
    (hDmod : (Dmod : ℝ) ≤ D) (hd : (d : ℝ) ≤ D) :
    let pTailAll := ptail + VectorPolynomial.slicedFixedZeroGeometryLog D v w 0 vchild
    let tailLog := VectorPolynomial.slicedFixedUniformSiteLog m pTailAll 0
    let Pin := D * tailLog
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    let Esite := E + Psm + 1 + d * V
    let psite := ptail + V
    let pAll := psite + VectorPolynomial.slicedFixedZeroGeometryLog D v w V vchild
    let Eprod := VectorPolynomial.slicedFixedUniformAccuracyLog m D pAll Esite
    let Q := VectorPolynomial.slicedFixedUniformSiteLog m pAll Eprod
    let O := siteExponentialOutputLog 1 Q
    let Pperiod := V + D * O
    let Pfactor := Plip + D + O + 1 + Pspatial
    let Pnative := Pperiod + Pfactor + Pcoord + Pcut + 1
    let Pmass := Psm + d * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    0 ≤ Pnative ∧ 0 ≤ Pmass ∧ 0 ≤ Pcap ∧
      Pnative + Pmass + Pcap ≤ forecastSlicedEarlyDiagonalBudget m r := by
  intro pTailAll tailLog Pin Pdec V Esite psite pAll Eprod Q O Pperiod Pfactor Pnative Pmass Pcap
  have hDNonneg := hD.1
  have htailNonneg := htail.1
  have hvNonneg := hv.1
  have hwNonneg := hw.1
  have hchildNonneg := hchild.1
  have hsmNonneg := hsm.1
  have hlipNonneg := hlip.1
  have hbadNonneg := hbad.1
  have hpresNonneg := hpres.1
  have hENonneg := hE.1
  have hspatialNonneg := hspatial.1
  have hcoordNonneg := hcoord.1
  have hcutNonneg := hcut.1
  let rTail := r + slicedFixedZeroGeometryLog r r r 0 r
  let rLog := slicedFixedUniformSiteLog m rTail 0
  let rIn := r * rLog
  let rDec := (r + r) * (r + 2) * modularRankChargeFactor m
  let rV := rIn + rDec + (r + r) + 3
  let rEsite := r + r + 1 + r * rV
  let rAll := (r + rV) + slicedFixedZeroGeometryLog r r r rV r
  let rProd := slicedFixedUniformAccuracyLog m r rAll rEsite
  let rQ := slicedFixedUniformSiteLog m rAll rProd
  let rO := siteExponentialOutputLog 1 rQ
  let rPeriod := rV + r * rO
  let rFactor := r + r + rO + 1 + r
  let rNative := rPeriod + rFactor + r + r + 1
  let rMass := r + r * rV + r * rO + 1
  let rCap := r + rIn + rDec + 1
  have htail0 : 0 ≤ pTailAll := add_nonneg htail.1
    (slicedFixedZeroGeometryLog_nonneg hD.1 hv.1 hw.1 (le_refl 0) hchild.1)
  have hlog0 : 0 ≤ tailLog := slicedFixedUniformSiteLog_nonneg m htail0 (le_refl 0)
  have hin0 : 0 ≤ Pin := mul_nonneg hD.1 hlog0
  have hdec0 : 0 ≤ Pdec := by dsimp only [Pdec]; positivity
  have hV0 : 0 ≤ V := by dsimp only [V]; positivity
  have hEs0 : 0 ≤ Esite := by dsimp only [Esite]; positivity
  have hsite0 : 0 ≤ psite := add_nonneg htail.1 hV0
  have hAll0 : 0 ≤ pAll := add_nonneg hsite0
    (slicedFixedZeroGeometryLog_nonneg hD.1 hv.1 hw.1 hV0 hchild.1)
  have hcap0 : 0 ≤ slicedFixedUniformSiteLog m pAll 0 := slicedFixedUniformSiteLog_nonneg m hAll0 (le_refl 0)
  have hprod0 : 0 ≤ Eprod := add_nonneg
    (uniformProductAccuracyLog_nonneg hD.1 hcap0 hEs0) zero_le_one
  have hQ0 : 0 ≤ Q := slicedFixedUniformSiteLog_nonneg m hAll0 hprod0
  have hO0 : 0 ≤ O := siteExponentialOutputLog_nonneg 1 hQ0
  have hperiod0 : 0 ≤ Pperiod := add_nonneg hV0 (mul_nonneg hD.1 hO0)
  have hfactor0 : 0 ≤ Pfactor := by dsimp only [Pfactor]; positivity
  have hnative0 : 0 ≤ Pnative := by dsimp only [Pnative]; positivity
  have hmass0 : 0 ≤ Pmass := by dsimp only [Pmass]; positivity
  have hcapFin0 : 0 ≤ Pcap := by dsimp only [Pcap]; positivity
  have htailR : pTailAll ≤ rTail := add_le_add htail.2
    (slicedFixedZeroGeometryLog_mono hD.1 hv.1 hw.1 (le_refl 0) hchild.1
      hD.2 hv.2 hw.2 le_rfl hchild.2)
  have hlogR : tailLog ≤ rLog := slicedFixedUniformSiteLog_mono m htail0 (le_refl 0) htailR le_rfl
  have hinR : Pin ≤ rIn := mul_le_mul hD.2 hlogR hlog0 hr
  have hdecR : Pdec ≤ rDec := by
    dsimp only [Pdec, rDec]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (add_le_add hbad.2 hpres.2) (add_le_add (hDmod.trans hD.2) le_rfl)
        (by positivity) (by positivity)) (Nat.cast_nonneg _)
  have hVR : V ≤ rV := add_le_add
    (add_le_add (add_le_add hinR hdecR) (add_le_add hE.2 hsm.2)) le_rfl
  have hrV : 0 ≤ rV := hV0.trans hVR
  have hEsR : Esite ≤ rEsite := add_le_add
    (add_le_add (add_le_add hE.2 hsm.2) le_rfl)
    (mul_le_mul (hd.trans hD.2) hVR hV0 hr)
  have hAllR : pAll ≤ rAll := add_le_add (add_le_add htail.2 hVR)
    (slicedFixedZeroGeometryLog_mono hD.1 hv.1 hw.1 hV0 hchild.1
      hD.2 hv.2 hw.2 hVR hchild.2)
  have hprodR : Eprod ≤ rProd := add_le_add
    (uniformProductAccuracyLog_mono hD.1 hcap0 hD.2
      (slicedFixedUniformSiteLog_mono m hAll0 (le_refl 0) hAllR le_rfl) hEsR) le_rfl
  have hQR : Q ≤ rQ := slicedFixedUniformSiteLog_mono m hAll0 hprod0 hAllR hprodR
  have hOR : O ≤ rO := by
    dsimp only [O, rO, siteExponentialOutputLog]
    gcongr
  have hrO : 0 ≤ rO := hO0.trans hOR
  have hperiodR : Pperiod ≤ rPeriod := add_le_add hVR (mul_le_mul hD.2 hOR hO0 hr)
  have hfactorR : Pfactor ≤ rFactor := add_le_add
    (add_le_add (add_le_add (add_le_add hlip.2 hD.2) hOR) le_rfl) hspatial.2
  have hnativeR : Pnative ≤ rNative := add_le_add
    (add_le_add (add_le_add (add_le_add hperiodR hfactorR) hcoord.2) hcut.2) le_rfl
  have hmassR : Pmass ≤ rMass := add_le_add
    (add_le_add (add_le_add hsm.2 (mul_le_mul (hd.trans hD.2) hVR hV0 hr))
      (mul_le_mul hD.2 hOR hO0 hr)) le_rfl
  have hcapR : Pcap ≤ rCap := add_le_add (add_le_add (add_le_add hsm.2 hinR) hdecR) le_rfl
  refine ⟨hnative0, hmass0, hcapFin0, ?_⟩
  change Pnative + Pmass + Pcap ≤ rNative + rMass + rCap
  exact add_le_add (add_le_add hnativeR hmassR) hcapR

theorem exists_forecastSlicedEarly_polynomial_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (Dmod d : ℕ)
      {D ptail v w vchild Psm Plip Pbad Ppres E Pspatial Pcoord Pcut : ℝ},
      0 ≤ D → 0 ≤ ptail → 0 ≤ v → 0 ≤ w → 0 ≤ vchild →
      0 ≤ Psm → 0 ≤ Plip → 0 ≤ Pbad → 0 ≤ Ppres → 0 ≤ E →
      0 ≤ Pspatial → 0 ≤ Pcoord → 0 ≤ Pcut →
      (Dmod : ℝ) ≤ D → (d : ℝ) ≤ D →
    let pTailAll := ptail + VectorPolynomial.slicedFixedZeroGeometryLog D v w 0 vchild
    let tailLog := VectorPolynomial.slicedFixedUniformSiteLog m pTailAll 0
    let Pin := D * tailLog
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    let Esite := E + Psm + 1 + d * V
    let psite := ptail + V
    let pAll := psite + VectorPolynomial.slicedFixedZeroGeometryLog D v w V vchild
    let Eprod := VectorPolynomial.slicedFixedUniformAccuracyLog m D pAll Esite
    let Q := VectorPolynomial.slicedFixedUniformSiteLog m pAll Eprod
    let O := siteExponentialOutputLog 1 Q
    let Pperiod := V + D * O
    let Pfactor := Plip + D + O + 1 + Pspatial
    let Pnative := Pperiod + Pfactor + Pcoord + Pcut + 1
    let Pmass := Psm + d * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    let budget := (D + ptail + v + w + vchild + Psm + Plip + Pbad + Ppres + E + Pspatial + Pcoord + Pcut + C) ^ C
    Pnative ≤ budget ∧ Pmass ≤ budget ∧ Pcap ≤ budget := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (forecastSlicedEarlyPolynomial m)
  refine ⟨C, hC, ?_⟩
  intro Dmod d D ptail v w vchild Psm Plip Pbad Ppres E Pspatial Pcoord Pcut
    hD htail hv hw hchild hsm hlip hbad hpres hE hspatial hcoord hcut hDmod hd
    pTailAll tailLog Pin Pdec V Esite psite pAll Eprod Q O Pperiod Pfactor Pnative Pmass Pcap budget
  let r := D + ptail + v + w + vchild + Psm + Plip + Pbad + Ppres + E + Pspatial + Pcoord + Pcut
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hdiag := forecastSlicedEarlyLogs_le_diagonal m Dmod d hr
    ⟨hD, by dsimp [r]; linarith⟩
    ⟨htail, by dsimp [r]; linarith⟩
    ⟨hv, by dsimp [r]; linarith⟩
    ⟨hw, by dsimp [r]; linarith⟩
    ⟨hchild, by dsimp [r]; linarith⟩
    ⟨hsm, by dsimp [r]; linarith⟩
    ⟨hlip, by dsimp [r]; linarith⟩
    ⟨hbad, by dsimp [r]; linarith⟩
    ⟨hpres, by dsimp [r]; linarith⟩
    ⟨hE, by dsimp [r]; linarith⟩
    ⟨hspatial, by dsimp [r]; linarith⟩
    ⟨hcoord, by dsimp [r]; linarith⟩
    ⟨hcut, by dsimp [r]; linarith⟩
    hDmod hd
  have heval : forecastSlicedEarlyDiagonalBudget m r ≤ budget := by
    rw [← forecastSlicedEarlyPolynomial_eval]
    exact hbound r hr
  have hfinal : Pnative + Pmass + Pcap ≤ budget := hdiag.2.2.2.trans heval
  have hn : 0 ≤ Pnative := hdiag.1
  have hm : 0 ≤ Pmass := hdiag.2.1
  have hc : 0 ≤ Pcap := hdiag.2.2.1
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial

theorem forecastSlicedEarlyLogs_le_diagonal_of_dimensions (m Dmod d : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {D ptail v w vchild Psm Plip Pbad Ppres E Pspatial Pcoord Pcut : ℝ}
    (hD : 0 ≤ D ∧ D ≤ r)
    (htail : 0 ≤ ptail ∧ ptail ≤ r)
    (hv : 0 ≤ v ∧ v ≤ r)
    (hw : 0 ≤ w ∧ w ≤ r)
    (hchild : 0 ≤ vchild ∧ vchild ≤ r)
    (hsm : 0 ≤ Psm ∧ Psm ≤ r)
    (hlip : 0 ≤ Plip ∧ Plip ≤ r)
    (hbad : 0 ≤ Pbad ∧ Pbad ≤ r)
    (hpres : 0 ≤ Ppres ∧ Ppres ≤ r)
    (hE : 0 ≤ E ∧ E ≤ r)
    (hspatial : 0 ≤ Pspatial ∧ Pspatial ≤ r)
    (hcoord : 0 ≤ Pcoord ∧ Pcoord ≤ r)
    (hcut : 0 ≤ Pcut ∧ Pcut ≤ r)
    (hDmod : (Dmod : ℝ) ≤ r) (hd : (d : ℝ) ≤ r) :
    let pTailAll := ptail + VectorPolynomial.slicedFixedZeroGeometryLog D v w 0 vchild
    let tailLog := VectorPolynomial.slicedFixedUniformSiteLog m pTailAll 0
    let Pin := D * tailLog
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    let Esite := E + Psm + 1 + d * V
    let psite := ptail + V
    let pAll := psite + VectorPolynomial.slicedFixedZeroGeometryLog D v w V vchild
    let Eprod := VectorPolynomial.slicedFixedUniformAccuracyLog m D pAll Esite
    let Q := VectorPolynomial.slicedFixedUniformSiteLog m pAll Eprod
    let O := siteExponentialOutputLog 1 Q
    let Pperiod := V + D * O
    let Pfactor := Plip + D + O + 1 + Pspatial
    let Pnative := Pperiod + Pfactor + Pcoord + Pcut + 1
    let Pmass := Psm + d * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    0 ≤ Pnative ∧ 0 ≤ Pmass ∧ 0 ≤ Pcap ∧
      Pnative + Pmass + Pcap ≤ forecastSlicedEarlyDiagonalBudget m r := by
  intro pTailAll tailLog Pin Pdec V Esite psite pAll Eprod Q O Pperiod Pfactor Pnative Pmass Pcap
  have hDNonneg := hD.1
  have htailNonneg := htail.1
  have hvNonneg := hv.1
  have hwNonneg := hw.1
  have hchildNonneg := hchild.1
  have hsmNonneg := hsm.1
  have hlipNonneg := hlip.1
  have hbadNonneg := hbad.1
  have hpresNonneg := hpres.1
  have hENonneg := hE.1
  have hspatialNonneg := hspatial.1
  have hcoordNonneg := hcoord.1
  have hcutNonneg := hcut.1
  let rTail := r + slicedFixedZeroGeometryLog r r r 0 r
  let rLog := slicedFixedUniformSiteLog m rTail 0
  let rIn := r * rLog
  let rDec := (r + r) * (r + 2) * modularRankChargeFactor m
  let rV := rIn + rDec + (r + r) + 3
  let rEsite := r + r + 1 + r * rV
  let rAll := (r + rV) + slicedFixedZeroGeometryLog r r r rV r
  let rProd := slicedFixedUniformAccuracyLog m r rAll rEsite
  let rQ := slicedFixedUniformSiteLog m rAll rProd
  let rO := siteExponentialOutputLog 1 rQ
  let rPeriod := rV + r * rO
  let rFactor := r + r + rO + 1 + r
  let rNative := rPeriod + rFactor + r + r + 1
  let rMass := r + r * rV + r * rO + 1
  let rCap := r + rIn + rDec + 1
  have htail0 : 0 ≤ pTailAll := add_nonneg htail.1
    (slicedFixedZeroGeometryLog_nonneg hD.1 hv.1 hw.1 (le_refl 0) hchild.1)
  have hlog0 : 0 ≤ tailLog := slicedFixedUniformSiteLog_nonneg m htail0 (le_refl 0)
  have hin0 : 0 ≤ Pin := mul_nonneg hD.1 hlog0
  have hdec0 : 0 ≤ Pdec := by dsimp only [Pdec]; positivity
  have hV0 : 0 ≤ V := by dsimp only [V]; positivity
  have hEs0 : 0 ≤ Esite := by dsimp only [Esite]; positivity
  have hsite0 : 0 ≤ psite := add_nonneg htail.1 hV0
  have hAll0 : 0 ≤ pAll := add_nonneg hsite0
    (slicedFixedZeroGeometryLog_nonneg hD.1 hv.1 hw.1 hV0 hchild.1)
  have hcap0 : 0 ≤ slicedFixedUniformSiteLog m pAll 0 := slicedFixedUniformSiteLog_nonneg m hAll0 (le_refl 0)
  have hprod0 : 0 ≤ Eprod := add_nonneg
    (uniformProductAccuracyLog_nonneg hD.1 hcap0 hEs0) zero_le_one
  have hQ0 : 0 ≤ Q := slicedFixedUniformSiteLog_nonneg m hAll0 hprod0
  have hO0 : 0 ≤ O := siteExponentialOutputLog_nonneg 1 hQ0
  have hperiod0 : 0 ≤ Pperiod := add_nonneg hV0 (mul_nonneg hD.1 hO0)
  have hfactor0 : 0 ≤ Pfactor := by dsimp only [Pfactor]; positivity
  have hnative0 : 0 ≤ Pnative := by dsimp only [Pnative]; positivity
  have hmass0 : 0 ≤ Pmass := by dsimp only [Pmass]; positivity
  have hcapFin0 : 0 ≤ Pcap := by dsimp only [Pcap]; positivity
  have htailR : pTailAll ≤ rTail := add_le_add htail.2
    (slicedFixedZeroGeometryLog_mono hD.1 hv.1 hw.1 (le_refl 0) hchild.1
      hD.2 hv.2 hw.2 le_rfl hchild.2)
  have hlogR : tailLog ≤ rLog := slicedFixedUniformSiteLog_mono m htail0 (le_refl 0) htailR le_rfl
  have hinR : Pin ≤ rIn := mul_le_mul hD.2 hlogR hlog0 hr
  have hdecR : Pdec ≤ rDec := by
    dsimp only [Pdec, rDec]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (add_le_add hbad.2 hpres.2) (add_le_add hDmod le_rfl)
        (by positivity) (by positivity)) (Nat.cast_nonneg _)
  have hVR : V ≤ rV := add_le_add
    (add_le_add (add_le_add hinR hdecR) (add_le_add hE.2 hsm.2)) le_rfl
  have hrV : 0 ≤ rV := hV0.trans hVR
  have hEsR : Esite ≤ rEsite := add_le_add
    (add_le_add (add_le_add hE.2 hsm.2) le_rfl)
    (mul_le_mul hd hVR hV0 hr)
  have hAllR : pAll ≤ rAll := add_le_add (add_le_add htail.2 hVR)
    (slicedFixedZeroGeometryLog_mono hD.1 hv.1 hw.1 hV0 hchild.1
      hD.2 hv.2 hw.2 hVR hchild.2)
  have hprodR : Eprod ≤ rProd := add_le_add
    (uniformProductAccuracyLog_mono hD.1 hcap0 hD.2
      (slicedFixedUniformSiteLog_mono m hAll0 (le_refl 0) hAllR le_rfl) hEsR) le_rfl
  have hQR : Q ≤ rQ := slicedFixedUniformSiteLog_mono m hAll0 hprod0 hAllR hprodR
  have hOR : O ≤ rO := by
    dsimp only [O, rO, siteExponentialOutputLog]
    gcongr
  have hrO : 0 ≤ rO := hO0.trans hOR
  have hperiodR : Pperiod ≤ rPeriod := add_le_add hVR (mul_le_mul hD.2 hOR hO0 hr)
  have hfactorR : Pfactor ≤ rFactor := add_le_add
    (add_le_add (add_le_add (add_le_add hlip.2 hD.2) hOR) le_rfl) hspatial.2
  have hnativeR : Pnative ≤ rNative := add_le_add
    (add_le_add (add_le_add (add_le_add hperiodR hfactorR) hcoord.2) hcut.2) le_rfl
  have hmassR : Pmass ≤ rMass := add_le_add
    (add_le_add (add_le_add hsm.2 (mul_le_mul hd hVR hV0 hr))
      (mul_le_mul hD.2 hOR hO0 hr)) le_rfl
  have hcapR : Pcap ≤ rCap := add_le_add (add_le_add (add_le_add hsm.2 hinR) hdecR) le_rfl
  refine ⟨hnative0, hmass0, hcapFin0, ?_⟩
  change Pnative + Pmass + Pcap ≤ rNative + rMass + rCap
  exact add_le_add (add_le_add hnativeR hmassR) hcapR

theorem exists_forecastSlicedEarly_unrestricted_polynomial_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (Dmod d : ℕ)
      {D ptail v w vchild Psm Plip Pbad Ppres E Pspatial Pcoord Pcut : ℝ},
      0 ≤ D → 0 ≤ ptail → 0 ≤ v → 0 ≤ w → 0 ≤ vchild →
      0 ≤ Psm → 0 ≤ Plip → 0 ≤ Pbad → 0 ≤ Ppres → 0 ≤ E →
      0 ≤ Pspatial → 0 ≤ Pcoord → 0 ≤ Pcut →
    let pTailAll := ptail + VectorPolynomial.slicedFixedZeroGeometryLog D v w 0 vchild
    let tailLog := VectorPolynomial.slicedFixedUniformSiteLog m pTailAll 0
    let Pin := D * tailLog
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + Psm) + 3
    let Esite := E + Psm + 1 + d * V
    let psite := ptail + V
    let pAll := psite + VectorPolynomial.slicedFixedZeroGeometryLog D v w V vchild
    let Eprod := VectorPolynomial.slicedFixedUniformAccuracyLog m D pAll Esite
    let Q := VectorPolynomial.slicedFixedUniformSiteLog m pAll Eprod
    let O := siteExponentialOutputLog 1 Q
    let Pperiod := V + D * O
    let Pfactor := Plip + D + O + 1 + Pspatial
    let Pnative := Pperiod + Pfactor + Pcoord + Pcut + 1
    let Pmass := Psm + d * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    let budget := (D + (Dmod : ℝ) + (d : ℝ) + ptail + v + w + vchild + Psm + Plip + Pbad + Ppres + E + Pspatial + Pcoord + Pcut + C) ^ C
    Pnative ≤ budget ∧ Pmass ≤ budget ∧ Pcap ≤ budget := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (forecastSlicedEarlyPolynomial m)
  refine ⟨C, hC, ?_⟩
  intro Dmod d D ptail v w vchild Psm Plip Pbad Ppres E Pspatial Pcoord Pcut
    hD htail hv hw hchild hsm hlip hbad hpres hE hspatial hcoord hcut
    pTailAll tailLog Pin Pdec V Esite psite pAll Eprod Q O Pperiod Pfactor Pnative Pmass Pcap budget
  let r := D + (Dmod : ℝ) + (d : ℝ) + ptail + v + w + vchild + Psm + Plip + Pbad + Ppres + E + Pspatial + Pcoord + Pcut
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hDmod0 : (0 : ℝ) ≤ Dmod := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdiag := forecastSlicedEarlyLogs_le_diagonal_of_dimensions m Dmod d hr
    ⟨hD, by dsimp [r]; linarith⟩
    ⟨htail, by dsimp [r]; linarith⟩
    ⟨hv, by dsimp [r]; linarith⟩
    ⟨hw, by dsimp [r]; linarith⟩
    ⟨hchild, by dsimp [r]; linarith⟩
    ⟨hsm, by dsimp [r]; linarith⟩
    ⟨hlip, by dsimp [r]; linarith⟩
    ⟨hbad, by dsimp [r]; linarith⟩
    ⟨hpres, by dsimp [r]; linarith⟩
    ⟨hE, by dsimp [r]; linarith⟩
    ⟨hspatial, by dsimp [r]; linarith⟩
    ⟨hcoord, by dsimp [r]; linarith⟩
    ⟨hcut, by dsimp [r]; linarith⟩
    (by dsimp [r]; linarith)
    (by dsimp [r]; linarith)
  have heval : forecastSlicedEarlyDiagonalBudget m r ≤ budget := by
    rw [← forecastSlicedEarlyPolynomial_eval]
    exact hbound r hr
  have hfinal : Pnative + Pmass + Pcap ≤ budget := hdiag.2.2.2.trans heval
  have hn : 0 ≤ Pnative := hdiag.1
  have hm : 0 ≤ Pmass := hdiag.2.1
  have hc : 0 ≤ Pcap := hdiag.2.2.1
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedSlicedGridResourceBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

noncomputable def allocatedSlicedGridResourceLog {A : Type*} [Semiring A]
    (m dim : ℕ) (D p v E : A) : A :=
  let L := fun (j : Fin m) (e : A) => slicedGridSiteLog j.val
    (boundedBooleanJetRows (Fin dim) (j.val + 1)).card
    ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card)
    ((j.val + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card) D p e
  let Cp := ∑ j, (L j 0 + D * (v + 1))
  let E' := uniformProductAccuracyLog D Cp E + D * (v + 1) + 1
  ∑ j, (siteExponentialOutputLog (Fintype.card (Finset (Fin dim))) (L j E') + (D + 1) * (v + 1))

theorem allocatedSlicedGridResourceLog_nonneg (m dim : ℕ) {D p v E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    0 ≤ allocatedSlicedGridResourceLog m dim D p v E := by
  unfold allocatedSlicedGridResourceLog
  dsimp only
  apply Finset.sum_nonneg
  intro j _
  apply add_nonneg
  · apply siteExponentialOutputLog_nonneg
    apply (slicedGridSiteLog_bounds _ _ _ _ hD hp ?_).1
    apply add_nonneg _ zero_le_one
    apply add_nonneg _ (by positivity)
    apply uniformProductAccuracyLog_nonneg hD _ hE
    exact Finset.sum_nonneg (fun i _ =>
      add_nonneg (slicedGridSiteLog_bounds _ _ _ _ hD hp (le_refl 0)).1 (by positivity))
  · positivity

theorem exists_allocatedSlicedGridResource_budget (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {D p v E : ℝ}, 0 ≤ D → 0 ≤ p → 0 ≤ v → 0 ≤ E →
      allocatedSlicedGridResourceLog m dim D p v E ≤ (D + p + v + E + A) ^ A := by
  obtain ⟨b, hb, hsite⟩ := exists_slicedGridSiteLog_uniform_budget m dim
  let X : Polynomial ℕ := Polynomial.X
  let Cp : Polynomial ℕ := (m : Polynomial ℕ) * ((X + Polynomial.C b) ^ b + X * (X + 1))
  let Epoly := uniformProductAccuracyLog X Cp X + X * (X + 1) + 1
  let poly : Polynomial ℕ := (m : Polynomial ℕ) *
    (siteExponentialOutputLog (Fintype.card (Finset (Fin dim))) ((2 * X + Epoly + Polynomial.C b) ^ b) + (X + 1) ^ 2)
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨A, hA, ?_⟩
  intro D p v E hD hp hv hE
  let R := D + p + v + E
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hDR : D ≤ R := by dsimp [R]; linarith
  have hpR : p ≤ R := by dsimp [R]; linarith
  have hvR : v ≤ R := by dsimp [R]; linarith
  have hER : E ≤ R := by dsimp [R]; linarith
  let L := fun (j : Fin m) (e : ℝ) => slicedGridSiteLog j.val
    (boundedBooleanJetRows (Fin dim) (j.val + 1)).card
    ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card)
    ((j.val + 1) * (boundedBooleanJetRows (Fin dim) (j.val + 1)).card) D p e
  have hL0 (j : Fin m) : L j 0 ≤ (R + b) ^ b :=
    (hsite hD hp (le_refl (0 : ℝ)) j).trans
      (pow_le_pow_left₀ (by positivity) (by dsimp [R]; linarith) b)
  let Cbound := (m : ℝ) * ((R + b) ^ b + R * (R + 1))
  have hCb : 0 ≤ Cbound := by dsimp [Cbound]; positivity
  have hCp0 : 0 ≤ ∑ j : Fin m, (L j 0 + D * (v + 1)) :=
    Finset.sum_nonneg (fun j _ => add_nonneg (slicedGridSiteLog_bounds _ _ _ _ hD hp (le_refl 0)).1 (by positivity))
  have hCp : (∑ j : Fin m, (L j 0 + D * (v + 1))) ≤ Cbound := by
    calc
      _ ≤ ∑ _j : Fin m, ((R + b) ^ b + R * (R + 1)) := Finset.sum_le_sum (fun j _ => by
        apply add_le_add (hL0 j)
        exact mul_le_mul hDR (add_le_add hvR le_rfl) (by positivity) hR)
      _ = _ := by simp [Cbound, mul_add]
  let E' := uniformProductAccuracyLog D (∑ j, (L j 0 + D * (v + 1))) E + D * (v + 1) + 1
  let Ebound := uniformProductAccuracyLog R Cbound R + R * (R + 1) + 1
  have hE' : 0 ≤ E' := by
    dsimp only [E']
    exact add_nonneg (add_nonneg (uniformProductAccuracyLog_nonneg hD hCp0 hE) (by positivity)) zero_le_one
  have hEb : 0 ≤ Ebound := by
    dsimp only [Ebound]
    exact add_nonneg (add_nonneg (uniformProductAccuracyLog_nonneg hR hCb hR) (by positivity)) zero_le_one
  have hEbound : E' ≤ Ebound := by
    dsimp only [E', Ebound, uniformProductAccuracyLog]
    gcongr
  have hL (j : Fin m) : L j E' ≤ (2 * R + Ebound + b) ^ b :=
    (hsite hD hp hE' j).trans (pow_le_pow_left₀ (by positivity)
      (by linarith only [hDR, hpR, hEbound]) b)
  have htotal : allocatedSlicedGridResourceLog m dim D p v E ≤
      (m : ℝ) * (siteExponentialOutputLog (Fintype.card (Finset (Fin dim)))
        ((2 * R + Ebound + b) ^ b) + (R + 1) ^ 2) := by
    change (∑ j : Fin m, (siteExponentialOutputLog _ (L j E') + (D + 1) * (v + 1))) ≤ _
    calc
      _ ≤ ∑ _j : Fin m, (siteExponentialOutputLog (Fintype.card (Finset (Fin dim)))
          ((2 * R + Ebound + b) ^ b) + (R + 1) ^ 2) := Finset.sum_le_sum (fun j _ => by
        apply add_le_add
        · unfold siteExponentialOutputLog
          gcongr
          all_goals exact hL j
        · rw [pow_two]
          exact mul_le_mul (add_le_add hDR le_rfl) (add_le_add hvR le_rfl) (by positivity) (by positivity))
      _ = _ := by simp [mul_add]
  apply htotal.trans
  simpa [poly, X, Epoly, Cp, Ebound, Cbound, uniformProductAccuracyLog,
    siteExponentialOutputLog, Polynomial.eval₂_pow] using hbound R hR

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FullChartHomogeneousCorrection
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

variable {m : ℕ} {X M : Type} [LieRing M] [LieAlgebra ℚ M]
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
variable (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ) (N : X → ℕ) (budget : ℝ)

def FullChartDetectedMajorGradeConclusion
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
    (fast : Submodule ℚ F.AssociatedGraded)
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
    (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (K₀ : Set (X ⊕ (Σ j, J j) → ℝ)) (Utag : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ) (N : X → ℕ) (budget : ℝ) : Prop :=

  ∃ (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J k) k))
    (gen : η → Fin (finrank ℚ (PairAlgebra (weightedSubalgebra (lowTaggedWeight J k) k) M)) → weightedSubalgebra (lowTaggedWeight J k) k)
    (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))) (q : ℕ),
    (∀ i, (finrank ℚ (PairAlgebra (weightedSubalgebra (lowTaggedWeight J k) k) M) : ℝ) ≤ budget ∧
      Submodule.span ℚ (Set.range (gen i)) = (detectedfast i).toSubmodule ∧
      BasisGradedSubmodule (weightedBasis (lowTaggedWeight J k) k (lowTaggedWeight_pos J k))
        (weightedBasisGrade (lowTaggedWeight J k) k) (detectedfast i).toSubmodule ∧
      ∀ j a, rationalLogHeight
        ((weightedBasis (lowTaggedWeight J k) k (lowTaggedWeight_pos J k)).repr (gen i j) a) ≤ budget) ∧
    (∀ i, BasisGradedSubmodule (Pi.basisFun ℝ (Fin (Fintype.card (LowTaggedIndex J k)))) (lowTaggedWeight J k)
      (majorPhaseDetectedRealBase J k (detectedfast i))) ∧
    (∀ i h, lowTaggedRetained J k Utag h ≤ majorPhaseDetectedRealBase J k (detectedfast i)) ∧
    (∀ i α, |basis.coord i (coefficients slow α)| ≤ Real.exp budget) ∧
    0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget) ∧
    (∀ i, realPolynomialCoefficientGrid q (coordinate (basis.coord i).toAddMonoidHom rat)) ∧
    RestrictedMajorGradeCorrectionConclusion (σ := X ⊕ (Σ j, J j)) F b ω hF (fullTaggedVariableWeight (X := X) J) fast lift k Z left right
      (fullTaggedGradedBaseIntersection J k K₀ (fun i => majorPhaseDetectedRealBase J k (detectedfast i)))
      (realChartSubstitute (normalizedRealPolynomialChart (fun i => (N i : ℝ))
        (fullTaggedMajorTopCoordinates J poly)) (lowTaggedVectorExtend J k slow)) (lowTaggedVectorExtend J k rat)

theorem fullChartDetectedMajorGradeConclusion_of_fullTagged
    (h : FullTaggedDetectedMajorGradeConclusion (M := M)
      F b ω hF J k fast basis lift Z left right K₀ Utag poly c N budget) :
    FullChartDetectedMajorGradeConclusion (M := M)
      F b ω hF J k fast basis lift Z left right K₀ Utag poly c N budget := by
  unfold FullTaggedDetectedMajorGradeConclusion at h
  obtain ⟨detectedfast, gen, slow, rat, q, hgen, hgrade, hretain, hcoeff,
    hq, hqB, hgrid, hstep⟩ := h
  rw [lowTaggedVectorExtend_majorChart] at hstep
  unfold FullChartDetectedMajorGradeConclusion
  refine ⟨detectedfast, gen, slow, rat, q, hgen, hgrade, hretain, hcoeff,
    hq, hqB, hgrid, ?_⟩
  with_reducible exact hstep

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

variable {m : ℕ} {X M : Type} [LieRing M] [LieAlgebra ℚ M]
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

def FullChartGradeCorrectionData : Prop :=
  ∃ (pS pR : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal)
    (q : ℕ) (K' : Set (X ⊕ (Σ j, J j) → ℝ)),
    0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget) ∧
    K' ⊆ K₀ ∧
    (∀ t ∈ K', ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ K') ∧
    (∀ t ∈ K₀, (∀ j, (fun a => t (Sum.inr ⟨j, a⟩)) ∈ Utag j) → t ∈ K') ∧
    (∀ α i, |basis.coord i (coefficients pS α)| ≤ Real.exp budget) ∧
    (∀ α, (fun i => basis.coord i (coefficients pR α)) ∈ realDenominatorGrid q) ∧
    (∀ t ∈ K', ∀ j ≤ k,
      F.realSymbolGradeEvaluation b ω hF wt j t
        ((left * F.restrictedMajorCorrection b ω hF wt fast lift k
            (realChartSubstitute chart pS))⁻¹ * Z *
          (F.restrictedMajorCorrection b ω hF wt fast lift k pR * right)⁻¹).coord ∈
        fast.baseChange ℝ) ∧
    ∃ (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J k) k))
      (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ quotientReal),
      pS = lowTaggedVectorExtend J k slow ∧ pR = lowTaggedVectorExtend J k rat ∧
      K' = fullTaggedGradedBaseIntersection J k K₀
        (fun i => majorPhaseDetectedRealBase J k (detectedfast i))

theorem fullChartGradeCorrectionData_of_detected
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
    (hK₀ : ∀ t ∈ K₀, ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ K₀)
    (h : FullChartDetectedMajorGradeConclusion (M := M)
      F b ω hF J k fast basis lift Z left right K₀ Utag poly c N budget) :
    FullChartGradeCorrectionData F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget := by
  unfold FullChartDetectedMajorGradeConclusion at h
  obtain ⟨detectedfast, gen, slow, rat, q, hgen, hgrade, hretain, hcoeff,
    hq, hqB, hgrid, hstep⟩ := h
  let K := fun i => majorPhaseDetectedRealBase J k (detectedfast i)
  have hcap := lowTaggedVectorExtend_coordinate_coefficient_bound J k
    (fun i => (basis.coord i).toAddMonoidHom) slow (Real.exp budget)
    (Real.exp_pos budget).le hcoeff
  have hden := lowTaggedVectorExtend_coefficients_grid J k
    (fun i => (basis.coord i).toAddMonoidHom) rat q hgrid
  unfold RestrictedMajorGradeCorrectionConclusion at hstep
  obtain ⟨A, D, hA, hD, _, _, _, _, hnext⟩ := hstep
  have hAc : A = F.restrictedMajorCorrection b ω hF wt fast lift k
      (realChartSubstitute chart (lowTaggedVectorExtend J k slow)) := by
    apply NilpotentLieBCHGroup.ext
    dsimp only [restrictedMajorCorrection]
    with_reducible exact hA
  have hDc : D = F.restrictedMajorCorrection b ω hF wt fast lift k
      (lowTaggedVectorExtend J k rat) := by
    apply NilpotentLieBCHGroup.ext
    dsimp only [restrictedMajorCorrection]
    with_reducible exact hD
  rw [hAc, hDc] at hnext
  unfold FullChartGradeCorrectionData
  refine ⟨lowTaggedVectorExtend J k slow, lowTaggedVectorExtend J k rat, q,
    fullTaggedGradedBaseIntersection J k K₀ K, hq, hqB,
    fullTaggedGradedBaseIntersection_subset J k K₀ K,
    fullTaggedGradedBaseIntersection_rat_dilation J k K₀ K hgrade hK₀,
    ?_, hcap, hden, ?_, ?_⟩
  · intro t ht hU
    refine ⟨ht, ?_⟩
    intro i
    change lowTaggedCoordinates J k (fun j a => t (Sum.inr ⟨j, a⟩)) ∈ K i
    apply (lowTaggedCoordinates_mem_iff J k (K i) (hgrade i) _).mpr
    intro j
    exact le_lowTaggedSubspaceFamily J k Utag (K i) (hretain i) j (hU j)
  · with_reducible exact hnext
  · exact ⟨detectedfast, slow, rat, rfl, rfl, rfl⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

variable {m : ℕ} {X M : Type} [LieRing M] [LieAlgebra ℚ M]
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

def CertifiedFullChartGradeCorrectionData : Prop :=
  ∃ (pS pR : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal)
    (q : ℕ) (K' : Set (X ⊕ (Σ j, J j) → ℝ)),
    0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget) ∧
    K' ⊆ K₀ ∧
    (∀ t ∈ K', ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ K') ∧
    (∀ t ∈ K₀, (∀ j, (fun a => t (Sum.inr ⟨j, a⟩)) ∈ Utag j) → t ∈ K') ∧
    (∀ α i, |basis.coord i (coefficients pS α)| ≤ Real.exp budget) ∧
    (∀ α, (fun i => basis.coord i (coefficients pR α)) ∈ realDenominatorGrid q) ∧
    (∀ t ∈ K', ∀ j ≤ k,
      F.realSymbolGradeEvaluation b ω hF wt j t
        ((left * F.restrictedMajorCorrection b ω hF wt fast lift k
            (realChartSubstitute chart pS))⁻¹ * Z *
          (F.restrictedMajorCorrection b ω hF wt fast lift k pR * right)⁻¹).coord ∈
        fast.baseChange ℝ) ∧
    (∃ (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J k) k))
      (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ quotientReal),
      pS = lowTaggedVectorExtend J k slow ∧ pR = lowTaggedVectorExtend J k rat ∧
      K' = fullTaggedGradedBaseIntersection J k K₀
        (fun i => majorPhaseDetectedRealBase J k (detectedfast i))) ∧
    RationalTaggedConstraintCertificate J K₀ K' budget (Fintype.card η * m)

theorem certifiedFullChartGradeCorrectionData_of_detected
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
    (hK₀ : ∀ t ∈ K₀, ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ K₀)
    (h : FullChartDetectedMajorGradeConclusion (M := M)
      F b ω hF J k fast basis lift Z left right K₀ Utag poly c N budget) :
    CertifiedFullChartGradeCorrectionData F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget := by
  unfold FullChartDetectedMajorGradeConclusion at h
  obtain ⟨detectedfast, gen, slow, rat, q, hgen, hgrade, hretain, hcoeff,
    hq, hqB, hgrid, hstep⟩ := h
  let K := fun i => majorPhaseDetectedRealBase J k (detectedfast i)
  have hcap := lowTaggedVectorExtend_coordinate_coefficient_bound J k
    (fun i => (basis.coord i).toAddMonoidHom) slow (Real.exp budget)
    (Real.exp_pos budget).le hcoeff
  have hden := lowTaggedVectorExtend_coefficients_grid J k
    (fun i => (basis.coord i).toAddMonoidHom) rat q hgrid
  unfold RestrictedMajorGradeCorrectionConclusion at hstep
  obtain ⟨A, D, hA, hD, _, _, _, _, hnext⟩ := hstep
  have hAc : A = F.restrictedMajorCorrection b ω hF wt fast lift k
      (realChartSubstitute chart (lowTaggedVectorExtend J k slow)) := by
    apply NilpotentLieBCHGroup.ext
    dsimp only [restrictedMajorCorrection]
    with_reducible exact hA
  have hDc : D = F.restrictedMajorCorrection b ω hF wt fast lift k
      (lowTaggedVectorExtend J k rat) := by
    apply NilpotentLieBCHGroup.ext
    dsimp only [restrictedMajorCorrection]
    with_reducible exact hD
  rw [hAc, hDc] at hnext
  have hcertificate := majorPhase_rationalTaggedConstraintCertificate J k
    detectedfast gen K₀ budget hgen
  unfold CertifiedFullChartGradeCorrectionData
  refine ⟨lowTaggedVectorExtend J k slow, lowTaggedVectorExtend J k rat, q,
    fullTaggedGradedBaseIntersection J k K₀ K, hq, hqB,
    fullTaggedGradedBaseIntersection_subset J k K₀ K,
    fullTaggedGradedBaseIntersection_rat_dilation J k K₀ K hgrade hK₀,
    ?_, hcap, hden, ?_, ?_, hcertificate⟩
  · intro t ht hU
    refine ⟨ht, ?_⟩
    intro i
    change lowTaggedCoordinates J k (fun j a => t (Sum.inr ⟨j, a⟩)) ∈ K i
    apply (lowTaggedCoordinates_mem_iff J k (K i) (hgrade i) _).mpr
    intro j
    exact le_lowTaggedSubspaceFamily J k Utag (K i) (hretain i) j (hU j)
  · with_reducible exact hnext
  · exact ⟨detectedfast, slow, rat, rfl, rfl, rfl⟩

theorem CertifiedFullChartGradeCorrectionData.to_uncertified
    (h : CertifiedFullChartGradeCorrectionData F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget) :
    FullChartGradeCorrectionData F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget := by
  obtain ⟨pS, pR, q, K', hq, hqB, hsub, hdilate, hretain, hcap, hgrid,
    hnext, horigin, _⟩ := h
  refine ⟨pS, pR, q, K', hq, hqB, hsub, hdilate, hretain, hcap, hgrid,
    ?_, horigin⟩
  with_reducible exact hnext

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {m : ℕ} {X : Type} {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}

structure FullChartFiniteHistory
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

namespace FullChartFiniteHistory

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
local notation "State" => FullChartFiniteHistory F b ω hF J fast basis lift Z Kinitial Utag poly N Bphase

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
    FullChartFiniteHistory F b ω hF J fast basis lift Z Kinitial Utag poly N B' n where
  slow := H.slow
  rat := H.rat
  q := H.q
  K := H.K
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

theorem exists_step {n : ℕ} (H : State n) (budget : ℝ) (hbudget : budget ≤ Bphase)
    (hdata : FullChartGradeCorrectionData F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N budget) :
    ∃ Hnext : State (n + 1),
      (∀ j < n, Hnext.slow j = H.slow j ∧ Hnext.rat j = H.rat j ∧ Hnext.q j = H.q j) ∧
      Hnext.K ⊆ H.K := by
  classical
  unfold FullChartGradeCorrectionData at hdata
  obtain ⟨pS, pR, q, K', hq, hqB, hsub, hdilate, hretain, hcap, hgrid, hnext, _⟩ := hdata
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

end FullChartFiniteHistory
end Erdos3.NilpotentLieFiltration

end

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

theorem certifiedFullChartGradeCorrectionData_of_representative
    (K' : Set (X ⊕ (Σ j, J j) → ℝ))
    (pS pR qS qR : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal)
    (q : ℕ) (hq : 0 < q) (hqB : (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget))
    (hsub : K' ⊆ K₀)
    (hdilate : ∀ t ∈ K', ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ K')
    (hretain : ∀ t ∈ K₀, (∀ j, (fun a => t (Sum.inr ⟨j, a⟩)) ∈ Utag j) → t ∈ K')
    (hcap : ∀ α i, |basis.coord i (coefficients qS α)| ≤ Real.exp budget)
    (hgrid : ∀ α, (fun i => basis.coord i (coefficients qR α)) ∈ realDenominatorGrid q)
    (horigin : ∃ (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J k) k))
        (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ quotientReal),
      qS = lowTaggedVectorExtend J k slow ∧ qR = lowTaggedVectorExtend J k rat ∧
      K' = fullTaggedGradedBaseIntersection J k K₀
        (fun i => majorPhaseDetectedRealBase J k (detectedfast i)))
    (hcertificate : RationalTaggedConstraintCertificate J K₀ K' budget (Fintype.card η * m))
    (hslowEq : ∀ t ∈ K', eval₂ t (realChartSubstitute chart pS) =
      eval₂ t (realChartSubstitute chart qS))
    (hratEq : ∀ t ∈ K', eval₂ t pR = eval₂ t qR)
    (hnext : ∀ t ∈ K', ∀ j ≤ k,
      F.realSymbolGradeEvaluation b ω hF wt j t
        ((left * F.restrictedMajorCorrection b ω hF wt fast lift k
            (realChartSubstitute chart pS))⁻¹ * Z *
          (F.restrictedMajorCorrection b ω hF wt fast lift k pR * right)⁻¹).coord ∈
        fast.baseChange ℝ) :
    CertifiedFullChartGradeCorrectionData F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget := by
  refine ⟨qS, qR, q, K', hq, hqB, hsub, hdilate, hretain, hcap, hgrid, ?_,
    horigin, hcertificate⟩
  intro t ht j hj
  have heq := F.restrictedMajorCorrection_residual_grades_congr_on b ω hF wt fast lift
    k Z left right K' hdilate (realChartSubstitute chart pS) pR
    (realChartSubstitute chart qS) qR hslowEq hratEq t ht j hj
  rw [← heq]
  exact hnext t ht j hj

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

variable {m : ℕ} {X M : Type} [LieRing M] [LieAlgebra ℚ M]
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

def CertifiedFullChartDetectedDecomposition : Prop :=
  ∃ (pS pR : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal)
    (q : ℕ) (K' : Set (X ⊕ (Σ j, J j) → ℝ)),
    0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget) ∧
    K' ⊆ K₀ ∧
    (∀ t ∈ K', ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ K') ∧
    (∀ t ∈ K₀, (∀ j, (fun a => t (Sum.inr ⟨j, a⟩)) ∈ Utag j) → t ∈ K') ∧
    (∀ α i, |basis.coord i (coefficients pS α)| ≤ Real.exp budget) ∧
    (∀ α, (fun i => basis.coord i (coefficients pR α)) ∈ realDenominatorGrid q) ∧
    (∀ t ∈ K', ∀ j ≤ k,
      F.realSymbolGradeEvaluation b ω hF wt j t
        ((left * F.restrictedMajorCorrection b ω hF wt fast lift k
            (realChartSubstitute chart pS))⁻¹ * Z *
          (F.restrictedMajorCorrection b ω hF wt fast lift k pR * right)⁻¹).coord ∈
        fast.baseChange ℝ) ∧
    (∃ (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J k) k))
      (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ quotientReal),
      pS = lowTaggedVectorExtend J k slow ∧ pR = lowTaggedVectorExtend J k rat ∧
      K' = fullTaggedGradedBaseIntersection J k K₀
        (fun i => majorPhaseDetectedRealBase J k (detectedfast i))) ∧
    RationalTaggedConstraintCertificate J K₀ K' budget (Fintype.card η * m) ∧
    ∀ t ∈ K', fast.mkQ.baseChange ℝ
      (F.realSymbolGradeEvaluation b ω hF wt k t (left⁻¹ * Z * right⁻¹).coord) =
      eval₂ t (realChartSubstitute chart pS) + eval₂ t pR

omit [Fintype η] in

theorem fullChart_grade_quotient_of_low_value
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
    (K : η → Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J k)) → ℝ))
    (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ quotientReal)
    (hvalue : ∀ (u : X → ℝ) (z : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ),
      (∀ i, z ∈ K i) →
      eval₂ (Sum.elim u z) (lowTaggedVectorRestrict J k
        (F.realSymbolGradeQuotientPolynomial b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord)) =
        eval₂ (Sum.elim u z) (realChartSubstitute
          (normalizedRealPolynomialChart (fun i => (N i : ℝ))
            (majorTranslationTopCoordinates (lowTaggedWeight J k)
              (fun i => lowTaggedPolynomial J k poly i - MvPolynomial.C (c i)))) slow) +
          eval₂ (Sum.elim u z) rat) :
    ∀ t ∈ fullTaggedGradedBaseIntersection J k K₀ K,
      fast.mkQ.baseChange ℝ
        (F.realSymbolGradeEvaluation b ω hF wt k t (left⁻¹ * Z * right⁻¹).coord) =
        eval₂ t (realChartSubstitute chart (lowTaggedVectorExtend J k slow)) +
          eval₂ t (lowTaggedVectorExtend J k rat) := by
  let P := F.realSymbolGradeQuotientPolynomial b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord
  let lowchart := normalizedRealPolynomialChart (fun i => (N i : ℝ))
    (majorTranslationTopCoordinates (lowTaggedWeight J k)
      (fun i => lowTaggedPolynomial J k poly i - MvPolynomial.C (c i)))
  have hP : DegreeLE wt k P := by
    rw [degreeLE_iff]
    intro α hα
    by_contra hle
    have hz := F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF wt fast k
      (left⁻¹ * Z * right⁻¹).coord α (ne_of_gt (Nat.lt_of_not_ge hle))
    exact Finsupp.mem_support_iff.mp hα hz
  have hquotLow : ∀ t ∈ fullTaggedGradedBaseIntersection J k K₀ K,
      fast.mkQ.baseChange ℝ
        (F.realSymbolGradeEvaluation b ω hF wt k t (left⁻¹ * Z * right⁻¹).coord) =
        eval₂ t (lowTaggedVectorExtend J k (realChartSubstitute lowchart slow)) +
          eval₂ t (lowTaggedVectorExtend J k rat) := by
    intro t ht
    have h := hvalue (fun i => t (Sum.inl i))
      (fun b => t (lowTaggedVariableEmbedding J k (Sum.inr b))) ht.2
    have hsplit : Sum.elim (fun i => t (Sum.inl i))
        (fun b => t (lowTaggedVariableEmbedding J k (Sum.inr b))) =
        t ∘ lowTaggedVariableEmbedding J k := by
      funext i
      cases i <;> rfl
    rw [hsplit] at h
    rw [← F.realSymbolGradeQuotientPolynomial_eval,
      lowTaggedVectorRestrict_eval₂ J k _ hP, lowTaggedVectorExtend_eval₂,
      lowTaggedVectorExtend_eval₂]
    with_reducible exact h
  intro t ht
  have h := hquotLow t ht
  dsimp only [lowchart] at h
  simp only [lowTaggedVectorExtend_majorChart J k poly c (fun i => (N i : ℝ)) slow] at h
  with_reducible exact h

theorem certifiedFullChartDetectedDecomposition_of_vector_detection
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
    (hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast)
    (hsection : ∀ y, fast.mkQ (lift y) = y)
    (hK₀ : ∀ t ∈ K₀, ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ K₀)
    (hlower : ∀ t ∈ K₀, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF wt j t
        (left⁻¹ * Z * right⁻¹).coord ∈ fast.baseChange ℝ)
    (hdetected : MajorPhaseVectorDetectedConclusion (L := M) J k Utag poly c N budget basis
      (lowTaggedVectorRestrict J k
        (F.realSymbolGradeQuotientPolynomial b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord))) :
    CertifiedFullChartDetectedDecomposition F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget := by
  obtain ⟨detectedfast, gen, slow, rat, q, hgen, hgrade, hretain, _, hcoeff,
    hq, hqB, hgrid, _, _, hvalue⟩ := hdetected
  let K := fun i => majorPhaseDetectedRealBase J k (detectedfast i)
  have hquot := fullChart_grade_quotient_of_low_value F b ω hF J k fast
    Z left right K₀ poly N c K slow rat (by with_reducible exact hvalue)
  have hstep := F.restricted_symbol_major_grade_step b ω hF wt fast hfast lift hsection
    k Z left right K₀ (fullTaggedGradedBaseIntersection J k K₀ K)
    (fullTaggedGradedBaseIntersection_subset J k K₀ K)
    (fullTaggedGradedBaseIntersection_rat_dilation J k K₀ K hgrade hK₀)
    (realChartSubstitute chart (lowTaggedVectorExtend J k slow))
    (lowTaggedVectorExtend J k rat) hlower (by with_reducible exact hquot)
  have hcap := lowTaggedVectorExtend_coordinate_coefficient_bound J k
    (fun i => (basis.coord i).toAddMonoidHom) slow (Real.exp budget)
    (Real.exp_pos budget).le hcoeff
  have hden := lowTaggedVectorExtend_coefficients_grid J k
    (fun i => (basis.coord i).toAddMonoidHom) rat q hgrid
  obtain ⟨A, D, hA, hD, _, _, _, _, hnext⟩ := hstep
  have hAc : A = F.restrictedMajorCorrection b ω hF wt fast lift k
      (realChartSubstitute chart (lowTaggedVectorExtend J k slow)) := by
    apply NilpotentLieBCHGroup.ext
    dsimp only [restrictedMajorCorrection]
    with_reducible exact hA
  have hDc : D = F.restrictedMajorCorrection b ω hF wt fast lift k
      (lowTaggedVectorExtend J k rat) := by
    apply NilpotentLieBCHGroup.ext
    dsimp only [restrictedMajorCorrection]
    with_reducible exact hD
  rw [hAc, hDc] at hnext
  have hcertificate := majorPhase_rationalTaggedConstraintCertificate J k
    detectedfast gen K₀ budget hgen
  unfold CertifiedFullChartDetectedDecomposition
  refine ⟨lowTaggedVectorExtend J k slow, lowTaggedVectorExtend J k rat, q,
    fullTaggedGradedBaseIntersection J k K₀ K, hq, hqB,
    fullTaggedGradedBaseIntersection_subset J k K₀ K,
    fullTaggedGradedBaseIntersection_rat_dilation J k K₀ K hgrade hK₀,
    ?_, hcap, hden, ?_, ?_, hcertificate, ?_⟩
  · intro t ht hU
    refine ⟨ht, ?_⟩
    intro i
    change lowTaggedCoordinates J k (fun j a => t (Sum.inr ⟨j, a⟩)) ∈ K i
    apply (lowTaggedCoordinates_mem_iff J k (K i) (hgrade i) _).mpr
    intro j
    exact le_lowTaggedSubspaceFamily J k Utag (K i) (hretain i) j (hU j)
  · with_reducible exact hnext
  · exact ⟨detectedfast, slow, rat, rfl, rfl, rfl⟩
  · with_reducible exact hquot

theorem CertifiedFullChartDetectedDecomposition.to_correctionData
    (h : CertifiedFullChartDetectedDecomposition F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget) :
    CertifiedFullChartGradeCorrectionData F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget := by
  obtain ⟨pS, pR, q, K', hq, hqB, hsub, hdilate, hretain, hcap, hgrid,
    hnext, horigin, hcertificate, _⟩ := h
  refine ⟨pS, pR, q, K', hq, hqB, hsub, hdilate, hretain, hcap, hgrid,
    ?_, horigin, hcertificate⟩
  with_reducible exact hnext

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

theorem weightedHomogeneousComponent_totalDegree_le_of_positive
    {σ R : Type*} [CommRing R] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (k : ℕ) (p : MvPolynomial σ R) :
    (MvPolynomial.weightedHomogeneousComponent w k p).totalDegree ≤ k := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro α hα
  rw [MvPolynomial.support_weightedHomogeneousComponent] at hα
  exact (exponentSum_le_positive_weight w hw α).trans (Finset.mem_filter.mp hα).2.le

namespace VectorPolynomial

variable {σ R V η : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem weightedHomogeneousPart_idempotent (w : σ → ℕ) (k : ℕ)
    (p : VectorPolynomial σ R V) :
    weightedHomogeneousPart w k (weightedHomogeneousPart w k p) =
      weightedHomogeneousPart w k p :=
  weightedHomogeneousPart_eq_self (weightedHomogeneousPart_homogeneous w k p)

theorem weightedHomogeneousPart_coordinate_bound (w : σ → ℕ) (k : ℕ)
    (f : η → V →+ ℝ) (p : VectorPolynomial σ R V) {C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ α i, |f i (coefficients p α)| ≤ C) :
    ∀ α i, |f i (coefficients (weightedHomogeneousPart w k p) α)| ≤ C := by
  intro α i
  rw [coefficients_weightedHomogeneousPart]
  split_ifs
  · exact hp α i
  · simpa only [map_zero, abs_zero] using hC

theorem weightedHomogeneousPart_coefficients_grid (w : σ → ℕ) (k : ℕ)
    (f : η → V →+ ℝ) (p : VectorPolynomial σ R V) (q : ℕ)
    (hp : ∀ α, (fun i => f i (coefficients p α)) ∈ realDenominatorGrid q) :
    ∀ α, (fun i => f i (coefficients (weightedHomogeneousPart w k p) α)) ∈
      realDenominatorGrid q := by
  intro α
  simp only [coefficients_weightedHomogeneousPart]
  split_ifs
  · exact hp α
  · refine ⟨fun _ => 0, ?_⟩
    ext i
    simp

theorem weightedHomogeneousPart_coordinate_totalDegree_le
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (k : ℕ) (f : V →+ ℝ)
    (p : VectorPolynomial σ R V) :
    (coordinate f (weightedHomogeneousPart w k p)).totalDegree ≤ k := by
  rw [coordinate_weightedHomogeneousPart]
  exact weightedHomogeneousComponent_totalDegree_le_of_positive w hw k _

end VectorPolynomial

namespace NilpotentLieFiltration

open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ) (fast : Submodule ℚ F.AssociatedGraded)
  (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)

theorem restrictedMajorCorrection_weightedHomogeneousPart (k : ℕ)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))) :
    F.restrictedMajorCorrection b ω hF w fast lift k (weightedHomogeneousPart w k p) =
      F.restrictedMajorCorrection b ω hF w fast lift k p := by
  simp only [restrictedMajorCorrection, weightedHomogeneousPart_idempotent]

variable {m : ℕ} {X : Type} (J : Fin m → Type)

theorem restrictedMajorCorrection_fullChart_homogeneous (k : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (H : X → ℝ)
    (p : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ
      (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))) :
    F.restrictedMajorCorrection b ω hF (fullTaggedVariableWeight J) fast lift k
      (realChartSubstitute (normalizedRealPolynomialChart H (fullTaggedMajorTopCoordinates J poly))
        (weightedHomogeneousPart (fullTaggedVariableWeight J) k p)) =
    F.restrictedMajorCorrection b ω hF (fullTaggedVariableWeight J) fast lift k
      (realChartSubstitute (normalizedRealPolynomialChart H (fullTaggedMajorTopCoordinates J poly)) p) := by
  rw [realChartSubstitute_weightedHomogeneousPart _ _ _
    (fullTaggedMajorChart_homogeneous J poly H),
    restrictedMajorCorrection_weightedHomogeneousPart]

theorem fullChart_quotient_identity_homogeneous (k : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (H : X → ℝ)
    (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight J))
    (K : Set (X ⊕ (Σ j, J j) → ℝ))
    (hK : ∀ t ∈ K, ∀ r : ℚ,
      (fun i => (r : ℝ) ^ fullTaggedVariableWeight J i * t i) ∈ K)
    (pS pR : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ
      (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (hquot : ∀ t ∈ K, fast.mkQ.baseChange ℝ
      (F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) k t
        (left⁻¹ * Z * right⁻¹).coord) =
      eval₂ t (realChartSubstitute
        (normalizedRealPolynomialChart H (fullTaggedMajorTopCoordinates J poly)) pS) + eval₂ t pR) :
    ∀ t ∈ K, eval₂ t
      (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J) fast k
        (left⁻¹ * Z * right⁻¹).coord) =
      eval₂ t (realChartSubstitute
        (normalizedRealPolynomialChart H (fullTaggedMajorTopCoordinates J poly))
          (weightedHomogeneousPart (fullTaggedVariableWeight J) k pS)) +
      eval₂ t (weightedHomogeneousPart (fullTaggedVariableWeight J) k pR) := by
  intro t ht
  rw [realChartSubstitute_weightedHomogeneousPart _ _ _
    (fullTaggedMajorChart_homogeneous J poly H)]
  apply eval₂_weightedHomogeneousPart_decomposition_on _ _ _ _ K hK k
    (F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF _ fast k _) _ t ht
  intro x hx
  rw [realSymbolGradeQuotientPolynomial_eval]
  exact hquot x hx

section Certified

variable {η : Type*} [Fintype η] [∀ j, Fintype (J j)] (k : ℕ)
  (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
  (K₀ : Set (X ⊕ (Σ j, J j) → ℝ)) (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ) (budget : ℝ)

local notation "wt" => fullTaggedVariableWeight (X := X) J
local notation "quotientReal" => ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)

theorem CertifiedFullChartDetectedDecomposition.exists_homogeneous
    (h : CertifiedFullChartDetectedDecomposition F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget) :
    ∃ (pS pR : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ quotientReal)
      (q : ℕ) (K' : Set (X ⊕ (Σ j, J j) → ℝ)),
      (∀ α, Finsupp.weight wt α ≠ k → coefficients pS α = 0) ∧
      (∀ α, Finsupp.weight wt α ≠ k → coefficients pR α = 0) ∧
      (∀ i, (coordinate (basis.coord i).toAddMonoidHom pS).totalDegree ≤ k) ∧
      (∀ i, (coordinate (basis.coord i).toAddMonoidHom pR).totalDegree ≤ k) ∧
      0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget) ∧
      K' ⊆ K₀ ∧
      (∀ t ∈ K', ∀ r : ℚ, (fun i => (r : ℝ) ^ wt i * t i) ∈ K') ∧
      (∀ t ∈ K₀, (∀ j, (fun a => t (Sum.inr ⟨j, a⟩)) ∈ Utag j) → t ∈ K') ∧
      (∀ α i, |basis.coord i (coefficients pS α)| ≤ Real.exp budget) ∧
      (∀ α, (fun i => basis.coord i (coefficients pR α)) ∈ realDenominatorGrid q) ∧
      (∀ t ∈ K', ∀ j ≤ k,
        F.realSymbolGradeEvaluation b ω hF wt j t
          ((left * F.restrictedMajorCorrection b ω hF wt fast lift k
              (realChartSubstitute chart pS))⁻¹ * Z *
            (F.restrictedMajorCorrection b ω hF wt fast lift k pR * right)⁻¹).coord ∈
          fast.baseChange ℝ) ∧
      (∃ (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J k) k))
        (slow rat : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ quotientReal),
        pS = lowTaggedVectorExtend J k slow ∧ pR = lowTaggedVectorExtend J k rat ∧
        K' = fullTaggedGradedBaseIntersection J k K₀
          (fun i => majorPhaseDetectedRealBase J k (detectedfast i))) ∧
      RationalTaggedConstraintCertificate J K₀ K' budget (Fintype.card η * m) ∧
      ∀ t ∈ K', eval₂ t
        (F.realSymbolGradeQuotientPolynomial b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord) =
        eval₂ t (realChartSubstitute chart pS) + eval₂ t pR := by
  obtain ⟨pS, pR, q, K', hq, hqB, hsub, hdilate, hretain, hcap, hgrid,
    hnext, horigin, hcertificate, hquot⟩ := h
  refine ⟨weightedHomogeneousPart wt k pS, weightedHomogeneousPart wt k pR, q, K',
    weightedHomogeneousPart_homogeneous wt k pS,
    weightedHomogeneousPart_homogeneous wt k pR,
    (fun i => weightedHomogeneousPart_coordinate_totalDegree_le wt
      (fullTaggedVariableWeight_pos J) k (basis.coord i).toAddMonoidHom pS),
    (fun i => weightedHomogeneousPart_coordinate_totalDegree_le wt
      (fullTaggedVariableWeight_pos J) k (basis.coord i).toAddMonoidHom pR),
    hq, hqB, hsub, hdilate, hretain,
    weightedHomogeneousPart_coordinate_bound wt k (fun i => (basis.coord i).toAddMonoidHom)
      pS (Real.exp_nonneg budget) hcap,
    weightedHomogeneousPart_coefficients_grid wt k (fun i => (basis.coord i).toAddMonoidHom)
      pR q hgrid, ?_, ?_, hcertificate, ?_⟩
  · intro t ht j hj
    rw [restrictedMajorCorrection_fullChart_homogeneous,
      restrictedMajorCorrection_weightedHomogeneousPart]
    with_reducible exact hnext t ht j hj
  · obtain ⟨detectedfast, slow, rat, hs, hr, hK⟩ := horigin
    refine ⟨detectedfast, weightedHomogeneousPart (lowTaggedVariableWeight J k) k slow,
      weightedHomogeneousPart (lowTaggedVariableWeight J k) k rat, ?_, ?_, hK⟩
    · rw [hs, lowTaggedVectorExtend_weightedHomogeneousPart]
    · rw [hr, lowTaggedVectorExtend_weightedHomogeneousPart]
  · with_reducible
      exact fullChart_quotient_identity_homogeneous F b ω hF fast J k poly
        (fun i => (N i : ℝ)) Z left right K' hdilate pS pR (by with_reducible exact hquot)

end Certified

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CertifiedFullChartDecompositionSource
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

def FullChartMajorCorrelation
    {m : ℕ} {X L M ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
    (fast : Submodule ℚ F.AssociatedGraded)
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (D : RationalFilteredNilmanifold M t e)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (p Rrank : ℝ) (C : ℕ) : Prop :=
  ∃ (periodCap coverCap : ℝ) (Lip : ℝ≥0)
    (W : η → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (R : η → D.Niltest (fun _ : X => 1))
    (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J k)))
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
    (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J k)) → ℤ),
    (∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j)) ∧
    (∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j) ∧
    (∀ u ∈ integerBox N, ∀ i,
      |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly i) -
        c i - (β u i : ℝ)| ≤ 1 / 2) ∧
    0 ≤ p ∧ (∀ j, (R j).ComplexityLE p) ∧
    (∀ j, ((R j).normBound : ℝ) ≤ 1) ∧
    ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p ∧
    (∀ j, ((W j).modulus : ℝ) ≤ Real.exp p) ∧
    (∀ j, ((W j).cover : ℝ) ≤ Real.exp p) ∧
    (Lip : ℝ) ≤ Real.exp p ∧ (Ψ.lip : ℝ) ≤ Real.exp p ∧
    (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) ∧
    Real.exp ((p + C) ^ C) ≤ Rrank ∧
    (∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) ∧
    (∀ j, Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
      (W j).eval N poly u * majorPhaseSample J k poly Ψ c
        (coordinate (basis.coord j).toAddMonoidHom
          (lowTaggedVectorRestrict J k (F.realSymbolGradeQuotientPolynomial b ω hF
            (fullTaggedVariableWeight (X := X) J) fast k (left⁻¹ * Z * right⁻¹).coord))) β (R j).eval u‖)

theorem exists_full_chart_grade_correction_of_major_correlation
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
      FullChartGradeCorrectionData F b ω hF J k fast basis lift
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
  exact fullChartGradeCorrectionData_of_detected F b ω hF J k fast basis lift
    Z left right K₀ U poly N ((p + C) ^ C) c hK₀ hchart

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

def FullChartControlledFactors
    {m : ℕ} {X L ι : Type} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (budget : ℝ) : Prop :=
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
      CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) q
        (F.realGradedSymbolPolynomialHom b ω hF
          (fullTaggedVariableWeight (X := X) J) right).coord

theorem FullChartControlledFactors.mono
    {m : ℕ} {X L ι : Type} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    {budget budget' : ℝ} (h : FullChartControlledFactors F b ω hF J poly N left right budget)
    (hle : budget ≤ budget') :
    FullChartControlledFactors F b ω hF J poly N left right budget' := by
  obtain ⟨q, hq, hqB, Echart, hchart, hslow, hgrid⟩ := h
  refine ⟨q, hq, hqB.trans (Real.exp_le_exp.mpr hle), Echart, hchart, ?_, hgrid⟩
  exact CoefficientBound.mono _ _ (fun _ => zero_lt_one) hslow (Real.exp_le_exp.mpr hle)

def FullChartControlledCorrelationSource
    {m : ℕ} {X L ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {M : ℕ → Type} [∀ n, LieRing (M n)] [∀ n, LieAlgebra ℚ (M n)] {edim : ℕ → ℕ}
    [∀ n, TopologicalSpace (ℝ ⊗[ℚ] M n)]
    [∀ n, IsTopologicalAddGroup (ℝ ⊗[ℚ] M n)]
    [∀ n, ContinuousSMul ℝ (ℝ ⊗[ℚ] M n)] [∀ n, T2Space (ℝ ⊗[ℚ] M n)]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (fast : Submodule ℚ F.AssociatedGraded)
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
    (Utag : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (D : ∀ n, RationalFilteredNilmanifold (M n) n (edim n))
    (pPhase Rrank : ℝ) (Cphase : ℕ → ℕ) (controlBudget : ℝ) : Prop :=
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
      FullChartControlledFactors F b ω hF J poly N left right controlBudget →
      FullChartMajorCorrelation F b ω hF J (n + 1) fast basis Z left right
        (D n) N poly Utag pPhase Rrank (Cphase n)

def FullChartControlledCorrelationSourceStages
    {m : ℕ} {X L ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {M : ℕ → Type} [∀ n, LieRing (M n)] [∀ n, LieAlgebra ℚ (M n)] {edim : ℕ → ℕ}
    [∀ n, TopologicalSpace (ℝ ⊗[ℚ] M n)]
    [∀ n, IsTopologicalAddGroup (ℝ ⊗[ℚ] M n)]
    [∀ n, ContinuousSMul ℝ (ℝ ⊗[ℚ] M n)] [∀ n, T2Space (ℝ ⊗[ℚ] M n)]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (fast : Submodule ℚ F.AssociatedGraded)
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (Kinitial : Set (X ⊕ (Σ j, J j) → ℝ))
    (Utag : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (D : ∀ n, RationalFilteredNilmanifold (M n) n (edim n))
    (pPhase : ℕ → ℝ) (Rrank : ℝ) (Cphase : ℕ → ℕ) (controlBudget : ℕ → ℝ) : Prop :=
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
      FullChartControlledFactors F b ω hF J poly N left right (controlBudget n) →
      FullChartMajorCorrelation F b ω hF J (n + 1) fast basis Z left right
        (D n) N poly Utag (pPhase n) Rrank (Cphase n)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_bounded_full_chart_major_iteration (m s a : ℕ) :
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
      ∀ {M : ℕ → Type} [∀ n, LieRing (M n)] [∀ n, LieAlgebra ℚ (M n)]
        [∀ n, TopologicalSpace (ℝ ⊗[ℚ] M n)] [∀ n, IsTopologicalAddGroup (ℝ ⊗[ℚ] M n)]
        [∀ n, ContinuousSMul ℝ (ℝ ⊗[ℚ] M n)] [∀ n, T2Space (ℝ ⊗[ℚ] M n)]
        (edim : ℕ → ℕ) (D : ∀ n, RationalFilteredNilmanifold (M n) n (edim n))
        (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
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
        FullChartControlledCorrelationSourceStages F b ω hF J fast (eQ.baseChange ℝ) Z
          Kinitial Utag poly N D pPhase Rrank Cphase (fun n => (pControl n + Ccontrol) ^ Ccontrol) →
        ∃ history : FullChartFiniteHistory F b ω hF J fast (eQ.baseChange ℝ) lift
          Z Kinitial Utag poly N (Bpast s) s,
          FullChartControlledFactors F b ω hF J poly N history.outer.1 history.outer.2
            ((pControl s + Ccontrol) ^ Ccontrol) ∧
          ∀ t ∈ history.K,
            eval₂ t (F.realGradedSymbolPolynomial b ω hF (fullTaggedVariableWeight J)
              (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈ fast.baseChange ℝ := by
  classical
  choose Cphase hCphase hstep using
    (fun n : ℕ => exists_full_chart_grade_correction_of_major_correlation
      m (n + 1) (Nat.zero_lt_succ n))
  obtain ⟨Ccontrol, hCcontrol, hprefix⟩ := exists_restricted_chart_prefix_control s a
  refine ⟨Cphase, Ccontrol, hCphase, hCcontrol, ?_⟩
  intro X L ι Γ _ _ _ _ _ _ F b ω hF J _ fast v hspan H hHpos hv
    p₀ hp₀ hrows hcols hH hfast
  obtain ⟨d, hd, eQ, lift, qS, hsection, hsectionR, hqS, hqSB, hentry, hgrid, hcoord⟩ :=
    exists_bounded_submodule_quotient_section_with_coordinates (F.associatedGradedBasis b ω hF)
      fast v hspan hHpos hv hp₀ hrows hcols hH
  refine ⟨d, hd, eQ, lift, qS, hsection, hsectionR, hqS, hqSB, hentry, hgrid, hcoord, ?_⟩
  intro M _ _ _ _ _ _ edim D Z Kinitial hKinitial Utag poly N pPhase Bpast Rrank
    hBpast hBmono hphaseBudget Hcontrol pControl hHcontrol hpControl hι hσ hHexp hstructure
    hdenbudget hcost hsource
  have hcontrol : ∀ n ≤ s,
      ∀ history : FullChartFiniteHistory F b ω hF J fast (eQ.baseChange ℝ) lift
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
    unfold FullChartControlledFactors FullChartFiniteHistory.outer
    with_reducible exact ⟨q, hq, hqB, Echart, hE, hEbound, hRgrid⟩
  have hexists : ∀ n ≤ s,
      Nonempty (FullChartFiniteHistory F b ω hF J fast (eQ.baseChange ℝ) lift
        Z Kinitial Utag poly N (Bpast n) n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨FullChartFiniteHistory.initial F b ω hF J fast (eQ.baseChange ℝ) lift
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
        history.subset history.dilation history.retained hlower (hcontrol n (by omega) history)
      have hdata := hstep n F b ω hF J fast (eQ.baseChange ℝ) lift hfast hsection
        Z history.outer.1 history.outer.2 history.K history.dilation hlower
        (D n) (Nat.lt_succ_self n) N poly Utag (pPhase n) Rrank hcorr
      let larger := history.mono_bound (hBmono (Nat.le_succ n))
      have hdata' : FullChartGradeCorrectionData F b ω hF J (n + 1) fast
          (eQ.baseChange ℝ) lift Z larger.outer.1 larger.outer.2 larger.K Utag poly N
          ((pPhase n + Cphase n) ^ Cphase n) := by
        simpa only [larger, FullChartFiniteHistory.outer_mono_bound,
          FullChartFiniteHistory.mono_bound_K] using hdata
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

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct

structure FullChartMajorCorrelationWitness
    {m : ℕ} {X L ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
    (fast : Submodule ℚ F.AssociatedGraded)
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (p Rrank : ℝ) (C : ℕ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  step : ℕ
  dim : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L step dim
  lower : step < k
  correlation : FullChartMajorCorrelation F b ω hF J k fast basis
    Z left right model N poly U p Rrank C

attribute [local instance] FullChartMajorCorrelationWitness.lie
  FullChartMajorCorrelationWitness.algebra FullChartMajorCorrelationWitness.topology
  FullChartMajorCorrelationWitness.topologicalAdd FullChartMajorCorrelationWitness.continuousSMul
  FullChartMajorCorrelationWitness.hausdorff

theorem exists_full_chart_grade_correction_of_major_correlation_witness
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
      FullChartGradeCorrectionData F b ω hF J k fast basis lift
        Z left right K₀ U poly N ((p + C) ^ C) := by
  obtain ⟨C, hC, hstep⟩ := exists_full_chart_grade_correction_of_major_correlation m k hk
  refine ⟨C, hC, ?_⟩
  intro X L ι η _ _ _ _ _ s F b ω hF J _ fast basis lift hfast hsection
    Z left right K₀ hK₀ hlower N poly U p Rrank hwitness
  obtain ⟨witness⟩ := hwitness
  exact hstep F b ω hF J fast basis lift hfast hsection Z left right K₀ hK₀ hlower
    witness.model witness.lower N poly U p Rrank witness.correlation

def BundledFullChartControlledCorrelationSourceStages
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
    (pPhase : ℕ → ℝ) (Rrank : ℝ) (Cphase : ℕ → ℕ) (controlBudget : ℕ → ℝ) : Prop :=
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
      FullChartControlledFactors F b ω hF J poly N left right (controlBudget n) →
      Nonempty (FullChartMajorCorrelationWitness F b ω hF J (n + 1) fast basis
        Z left right N poly Utag (pPhase n) Rrank (Cphase n))

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

theorem exists_bounded_bundled_full_chart_major_iteration (m s a : ℕ) :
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
        BundledFullChartControlledCorrelationSourceStages F b ω hF J fast (eQ.baseChange ℝ) Z
          Kinitial Utag poly N pPhase Rrank Cphase (fun n => (pControl n + Ccontrol) ^ Ccontrol) →
        ∃ history : FullChartFiniteHistory F b ω hF J fast (eQ.baseChange ℝ) lift
          Z Kinitial Utag poly N (Bpast s) s,
          FullChartControlledFactors F b ω hF J poly N history.outer.1 history.outer.2
            ((pControl s + Ccontrol) ^ Ccontrol) ∧
          ∀ t ∈ history.K,
            eval₂ t (F.realGradedSymbolPolynomial b ω hF (fullTaggedVariableWeight J)
              (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈ fast.baseChange ℝ := by
  classical
  choose Cphase hCphase hstep using
    (fun n : ℕ => exists_full_chart_grade_correction_of_major_correlation_witness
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
      ∀ history : FullChartFiniteHistory F b ω hF J fast (eQ.baseChange ℝ) lift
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
    unfold FullChartControlledFactors FullChartFiniteHistory.outer
    with_reducible exact ⟨q, hq, hqB, Echart, hE, hEbound, hRgrid⟩
  have hexists : ∀ n ≤ s,
      Nonempty (FullChartFiniteHistory F b ω hF J fast (eQ.baseChange ℝ) lift
        Z Kinitial Utag poly N (Bpast n) n) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨FullChartFiniteHistory.initial F b ω hF J fast (eQ.baseChange ℝ) lift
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
        history.subset history.dilation history.retained hlower (hcontrol n (by omega) history)
      have hdata := hstep n F b ω hF J fast (eQ.baseChange ℝ) lift hfast hsection
        Z history.outer.1 history.outer.2 history.K history.dilation hlower
        N poly Utag (pPhase n) Rrank hcorr
      let larger := history.mono_bound (hBmono (Nat.le_succ n))
      have hdata' : FullChartGradeCorrectionData F b ω hF J (n + 1) fast
          (eQ.baseChange ℝ) lift Z larger.outer.1 larger.outer.2 larger.K Utag poly N
          ((pPhase n + Cphase n) ^ Cphase n) := by
        simpa only [larger, FullChartFiniteHistory.outer_mono_bound,
          FullChartFiniteHistory.mono_bound_K] using hdata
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

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem exists_certified_full_chart_decomposition_of_major_correlation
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
      CertifiedFullChartDetectedDecomposition F b ω hF J k fast basis lift
        Z left right K₀ U poly N ((p + C) ^ C) := by
  obtain ⟨C, hC, hdetect⟩ := exists_full_restricted_grade_vector_major_detection m k hk
  refine ⟨C, hC, ?_⟩
  intro X L M ι η _ _ _ _ _ _ _ s t e _ _ _ _ F b ω hF J _ fast basis lift hfast hsection
    Z left right K₀ hK₀ hlower D htk N poly U p Rrank hcorrelation
  obtain ⟨periodCap, coverCap, Lip, W, R, Ψ, c, β, hpoly, hcoeff, hβ,
    hp, hR, hRcap, hdim, hmod, hcover, hLip, hΨ, hN, hRrank, hrank, hcorr⟩ := hcorrelation
  have hdetected := hdetect F b ω hF J fast basis (left⁻¹ * Z * right⁻¹).coord
    W D htk R N poly hpoly U hcoeff Ψ c β hβ
    p Rrank hp hR hRcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr
  exact certifiedFullChartDetectedDecomposition_of_vector_detection F b ω hF J k fast
    basis lift Z left right K₀ U poly N ((p + C) ^ C) c hfast hsection hK₀ hlower hdetected.1

attribute [local instance] FullChartMajorCorrelationWitness.lie
  FullChartMajorCorrelationWitness.algebra FullChartMajorCorrelationWitness.topology
  FullChartMajorCorrelationWitness.topologicalAdd FullChartMajorCorrelationWitness.continuousSMul
  FullChartMajorCorrelationWitness.hausdorff

theorem exists_certified_full_chart_decomposition_of_major_correlation_witness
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
      CertifiedFullChartDetectedDecomposition F b ω hF J k fast basis lift
        Z left right K₀ U poly N ((p + C) ^ C) := by
  obtain ⟨C, hC, hstep⟩ := exists_certified_full_chart_decomposition_of_major_correlation m k hk
  refine ⟨C, hC, ?_⟩
  intro X L ι η _ _ _ _ _ s F b ω hF J _ fast basis lift hfast hsection
    Z left right K₀ hK₀ hlower N poly U p Rrank hwitness
  obtain ⟨witness⟩ := hwitness
  exact hstep F b ω hF J fast basis lift hfast hsection Z left right K₀ hK₀ hlower
    witness.model witness.lower N poly U p Rrank witness.correlation

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FullChartPolynomialLiftControl
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module

variable {σ τ ι V : Type*}

theorem CoefficientBound.realChartSubstitute_sharp [Fintype σ]
    [LieRing V] [LieAlgebra ℚ V] [LieAlgebra ℝ V] [IsScalarTower ℚ ℝ V]
    (b : Basis ι ℝ V) (T : τ → ℝ) (hT : ∀ i, 0 < T i)
    (f : σ → MvPolynomial τ ℝ) {A B : ℝ} {s : ℕ} {P : VectorPolynomial σ ℚ V}
    (hP : CoefficientBound b (fun _ => 1) A P) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hdegree : DegreeLE (fun _ : σ => 1) s P)
    (hf : ∀ i, realPolynomialMass (scaleMvPolynomialAxes T (f i)) ≤ B) :
    CoefficientBound b T
      (((Fintype.card σ : ℝ) + 1) ^ s * A * B ^ s)
      (Erdos3.VectorPolynomial.realChartSubstitute f P) := by
  intro α i
  let Q := coordinate (b.coord i).toAddMonoidHom P
  have hQdeg : Q.totalDegree ≤ s :=
    (degreeLE_one_iff_basis_totalDegree b s P).mp hdegree i
  have hQcoeff (β) : |Q.coeff β| ≤ A := by
    change |b.repr (coefficients P β) i| ≤ A
    simpa [monomialScale] using hP β i
  have hcard : (Q.support.card : ℝ) ≤ ((Fintype.card σ : ℝ) + 1) ^ s := by
    exact_mod_cast mvPolynomial_support_card_le_totalDegree Q hQdeg
  have hbound := scaled_substitution_coeff_bound T hT f Q hB hf hQcoeff hQdeg α
  have heq := congrArg (fun q : MvPolynomial τ ℝ => q.coeff α)
    (coordinate_realChartSubstitute (b.coord i) f P)
  rw [coeff_coordinate] at heq
  change (b.coord i)
    (coefficients (Erdos3.VectorPolynomial.realChartSubstitute f P) α) = _ at heq
  change |(b.coord i)
    (coefficients (Erdos3.VectorPolynomial.realChartSubstitute f P) α)| ≤ _
  rw [heq]
  apply hbound.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos T hT α).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hA)
    (pow_nonneg (zero_le_one.trans hB) s)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators

variable {σ τ R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

noncomputable def weightedDegreeTruncate (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ R V) : VectorPolynomial σ R V :=
  ∑ j ∈ Finset.range (d + 1), weightedHomogeneousPart w j p

theorem coefficients_weightedDegreeTruncate (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ R V) (α : σ →₀ ℕ) :
    coefficients (weightedDegreeTruncate w d p) α =
      if Finsupp.weight w α ≤ d then coefficients p α else 0 := by
  classical
  simp [weightedDegreeTruncate, coefficients_weightedHomogeneousPart]

theorem degreeLE_weightedDegreeTruncate (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ R V) : DegreeLE w d (weightedDegreeTruncate w d p) := by
  intro α hα
  rw [coefficients_weightedDegreeTruncate, ite_eq_right (not_le_of_gt hα)]

theorem weightedDegreeTruncate_eq_self (w : σ → ℕ) (d : ℕ)
    (p : VectorPolynomial σ R V) (hp : DegreeLE w d p) :
    weightedDegreeTruncate w d p = p := by
  classical
  apply coefficients.injective
  ext α
  rw [coefficients_weightedDegreeTruncate]
  split_ifs with h
  · rfl
  · exact (hp α (lt_of_not_ge h)).symm

theorem degreeLE_one_weightedDegreeTruncate (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (d : ℕ) (p : VectorPolynomial σ R V) :
    DegreeLE (fun _ => 1) d (weightedDegreeTruncate w d p) := by
  intro α hα
  apply degreeLE_weightedDegreeTruncate w d p α
  have h := exponentSum_le_positive_weight w hw α
  have he : Finsupp.weight (fun _ : σ => 1) α = α.sum (fun _ n => n) := by
    simp [Finsupp.weight_apply]
  rw [he] at hα
  exact hα.trans_le h

section Real
variable {W : Type*} [AddCommGroup W] [Module ℚ W] [Module ℝ W] [IsScalarTower ℚ ℝ W]

theorem realChartSubstitute_weightedDegreeTruncate (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ i, (f i).IsWeightedHomogeneous v (w i))
    (d : ℕ) (p : VectorPolynomial σ ℚ W) :
    realChartSubstitute f (weightedDegreeTruncate w d p) =
      weightedDegreeTruncate v d (realChartSubstitute f p) := by
  simp only [weightedDegreeTruncate, map_sum,
    realChartSubstitute_weightedHomogeneousPart w v f hf]
end Real

section Bounds
variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]

theorem CoefficientBound.weightedDegreeTruncate (b : Basis ι ℝ L)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    {p : VectorPolynomial σ ℚ L} (hp : CoefficientBound b T M p)
    (w : σ → ℕ) (d : ℕ) : CoefficientBound b T M (weightedDegreeTruncate w d p) := by
  intro α i
  rw [coefficients_weightedDegreeTruncate]
  split_ifs
  · exact hp α i
  · simp only [map_zero, Finsupp.zero_apply, abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le
end Bounds

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieBCHGroup

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ}

attribute [local irreducible] realChartSubstitute

theorem realPolynomialChartSubstitution_truncate_of_degreeLE
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥) (w : σ → ℕ)
    (f : σ → MvPolynomial σ ℝ) (hf : ∀ i, (f i).IsWeightedHomogeneous w (w i))
    (d : ℕ) (g E : PolynomialGroup σ hnil)
    (heq : g = realPolynomialChartSubstitution hnil f E) (hg : DegreeLE w d g.coord) :
    g = realPolynomialChartSubstitution hnil f ⟨weightedDegreeTruncate w d E.coord⟩ := by
  apply NilpotentLieBCHGroup.ext
  rw [realPolynomialChartSubstitution_coord]
  have he := congrArg NilpotentLieBCHGroup.coord heq
  rw [realPolynomialChartSubstitution_coord] at he
  have ht := weightedDegreeTruncate_eq_self w d g.coord hg
  have hc := realChartSubstitute_weightedDegreeTruncate w w f hf d E.coord
  exact ht.symm.trans ((congrArg (weightedDegreeTruncate w d) he).trans hc.symm)

end Erdos3.NilpotentLieBCHGroup

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

theorem realGradedSymbolPolynomialHom_degreeLE
    {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (left : F.RealPolynomialSymbolGroup w) :
    DegreeLE w s (F.realGradedSymbolPolynomialHom b ω hF w left).coord := by
  intro α hα
  apply ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  exact F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w left.coord α i (by
    have hi := F.adaptedBasis_weight_le_step b ω hF i
    omega)

attribute [local irreducible] realChartSubstitute

theorem FullChartControlledFactors.exists_degree_bounded_chart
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
        DegreeLE (fullTaggedVariableWeight (X := X) J) s Echart.coord ∧
        DegreeLE (fun _ => 1) s Echart.coord ∧
        CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) q
          (F.realGradedSymbolPolynomialHom b ω hF
            (fullTaggedVariableWeight (X := X) J) right).coord := by
  obtain ⟨q, hq, hqB, E, hchart, hbound, hgrid⟩ := h
  let w := fullTaggedVariableWeight (X := X) J
  let E' : PolynomialGroup (X ⊕ (Σ j, J j))
      F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot :=
    ⟨weightedDegreeTruncate w s E.coord⟩
  refine ⟨q, hq, hqB, E', ?_, ?_, degreeLE_weightedDegreeTruncate w s E.coord,
    degreeLE_one_weightedDegreeTruncate w (fullTaggedVariableWeight_pos J) s E.coord, hgrid⟩
  · have hd := F.realGradedSymbolPolynomialHom_degreeLE b ω hF
      (fullTaggedVariableWeight (X := X) J) left
    have he := realPolynomialChartSubstitution_truncate_of_degreeLE
      F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot
      (fullTaggedVariableWeight (X := X) J)
      (normalizedRealPolynomialChart (fun i => (N i : ℝ)) (fullTaggedMajorTopCoordinates J poly))
      (fullTaggedMajorChart_homogeneous J poly (fun i => (N i : ℝ))) s
      (F.realGradedSymbolPolynomialHom b ω hF (fullTaggedVariableWeight (X := X) J) left)
      E hchart hd
    exact he
  · exact CoefficientBound.weightedDegreeTruncate _ _ (fun _ => zero_lt_one)
      (Real.exp_pos budget).le hbound w s

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

variable {σ : Type*} {ι L : Type} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem realPolynomialSymbolLift_coordinate (w : σ → ℕ)
    (x : F.RealPolynomialSymbolGroup w) (α : σ →₀ ℕ) (i : ι) :
    (b.baseChange ℝ).repr
      (coefficients (F.realPolynomialSymbolLift b ω hF w x).coord.val α) i =
      ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (coefficients (F.realGradedSymbolPolynomialHom b ω hF w x).coord α) i := by
  rw [F.realPolynomialSymbolLift_log, F.realSymbolRepresentative_coefficient_splitting,
    F.gradedBasisSplitting_real_coordinate]
  rfl

theorem realPolynomialSymbolLift_slow_iff (w : σ → ℕ)
    (T : σ → ℝ) (M : ℝ) (x : F.RealPolynomialSymbolGroup w) :
    F.PolynomialSlowBound b w T M (F.realPolynomialSymbolLift b ω hF w x) ↔
      CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T M
        (F.realGradedSymbolPolynomialHom b ω hF w x).coord := by
  unfold PolynomialSlowBound CoefficientBound
  simp only [F.realPolynomialSymbolLift_coordinate]

theorem realPolynomialSymbolLift_rationalGrid_iff (w : σ → ℕ)
    (q : ℕ) (x : F.RealPolynomialSymbolGroup w) :
    F.PolynomialRationalGrid b w q (F.realPolynomialSymbolLift b ω hF w x) ↔
      CoefficientGrid ((F.associatedGradedBasis b ω hF).baseChange ℝ) q
        (F.realGradedSymbolPolynomialHom b ω hF w x).coord := by
  unfold PolynomialRationalGrid CoefficientGrid
  simp only [F.realPolynomialSymbolLift_coordinate]
  constructor
  · rintro ⟨a, ha⟩ α
    exact ⟨fun i => a (α, i), funext (fun i => congrFun ha (α, i))⟩
  · intro h
    choose a ha using h
    exact ⟨fun z => a z.1 z.2, funext (fun z => congrFun (ha z.1) z.2)⟩

theorem coefficientBound_gradedBasisSplitting
    (T : σ → ℝ) (M : ℝ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded)) :
    CoefficientBound (b.baseChange ℝ) T M
      (VectorPolynomial.map
        (((F.gradedBasisSplitting b ω hF).toLinearMap.baseChange ℝ).restrictScalars ℚ) P) ↔
      CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T M P := by
  unfold CoefficientBound
  simp only [coefficients_map, LinearMap.restrictScalars_apply,
    F.gradedBasisSplitting_real_coordinate]

attribute [local irreducible] realChartSubstitute

theorem realPolynomialSymbolLift_chart_pullback_bound [Fintype σ]
    {τ : Type*} (w : σ → ℕ) (v : τ → ℕ)
    (x : F.RealPolynomialSymbolGroup w)
    (f : σ → MvPolynomial σ ℝ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded))
    (hchart : (F.realGradedSymbolPolynomialHom b ω hF w x).coord =
      realChartSubstitute f P)
    (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    (T : τ → ℝ) (hT : ∀ i, 0 < T i) {A B : ℝ} {d : ℕ}
    (hP : CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ)
      (fun _ => 1) A P) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hdegree : DegreeLE (fun _ : σ => 1) d P)
    (hmass : ∀ i, realPolynomialMass
      (scaleMvPolynomialAxes T (MvPolynomial.aeval β (f i))) ≤ B) :
    F.PolynomialSlowBound b v T
      (((Fintype.card σ : ℝ) + 1) ^ d * A * B ^ d)
      (F.weightedAdaptedRealChartHom w v β hβ
        (F.realPolynomialSymbolLift b ω hF w x)) := by
  let S := (F.gradedBasisSplitting b ω hF).toLinearMap.baseChange ℝ
  have heq : (F.realPolynomialSymbolLift b ω hF w x).coord.val =
      realChartSubstitute f (VectorPolynomial.map (S.restrictScalars ℚ) P) := by
    rw [F.realPolynomialSymbolLift_log, F.realSymbolRepresentative_eq_map,
      realChartSubstitute_map]
    exact congrArg (VectorPolynomial.map (S.restrictScalars ℚ)) hchart
  change CoefficientBound (b.baseChange ℝ) T _
    (realChartSubstitute β (F.realPolynomialSymbolLift b ω hF w x).coord.val)
  rw [heq, realChartSubstitute_comp]
  exact CoefficientBound.realChartSubstitute_sharp (b.baseChange ℝ) T hT _
    ((F.coefficientBound_gradedBasisSplitting b ω hF _ _ P).mpr hP)
    hA hB (hdegree.map _) hmass

theorem FullChartControlledFactors.exists_fullPolynomial_lifts
    {m : ℕ} {X : Type} (J : Fin m → Type) [∀ j, Fintype (J j)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    {budget : ℝ} (h : FullChartControlledFactors F b ω hF J poly N left right budget) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
      ∃ (e r : (F.realification.adaptedPolynomialFiltration
          (fullTaggedVariableWeight (X := X) J)).Group)
        (Echart : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] L)),
        e = F.realPolynomialSymbolLift b ω hF _ left ∧
        r = F.realPolynomialSymbolLift b ω hF _ right ∧
        F.realPolynomialSymbolHom b ω hF _ e = left ∧
        F.realPolynomialSymbolHom b ω hF _ r = right ∧
        e.coord.val = realChartSubstitute
          (normalizedRealPolynomialChart (fun i => (N i : ℝ))
            (fullTaggedMajorTopCoordinates J poly)) Echart ∧
        CoefficientBound (b.baseChange ℝ) (fun _ => 1) (Real.exp budget) Echart ∧
        DegreeLE (fullTaggedVariableWeight (X := X) J) s Echart ∧
        DegreeLE (fun _ => 1) s Echart ∧
        F.PolynomialRationalGrid b (fullTaggedVariableWeight (X := X) J) q r := by
  obtain ⟨q, hq, hqB, E, hchart, hbound, hweighted, hdegree, hgrid⟩ :=
    FullChartControlledFactors.exists_degree_bounded_chart F b ω hF J poly N left right h
  let S := (F.gradedBasisSplitting b ω hF).toLinearMap.baseChange ℝ
  refine ⟨q, hq, hqB, F.realPolynomialSymbolLift b ω hF _ left,
    F.realPolynomialSymbolLift b ω hF _ right,
    VectorPolynomial.map (S.restrictScalars ℚ) E.coord, rfl, rfl,
    F.realPolynomialSymbolHom_lift b ω hF _ left,
    F.realPolynomialSymbolHom_lift b ω hF _ right, ?_,
    (F.coefficientBound_gradedBasisSplitting b ω hF _ _ E.coord).mpr hbound,
    hweighted.map _, hdegree.map _,
    (F.realPolynomialSymbolLift_rationalGrid_iff b ω hF _ q right).mpr hgrid⟩
  rw [F.realPolynomialSymbolLift_log, F.realSymbolRepresentative_eq_map,
    realChartSubstitute_map]
  have hc := congrArg NilpotentLieBCHGroup.coord hchart
  rw [realPolynomialChartSubstitution_coord] at hc
  exact congrArg (VectorPolynomial.map (S.restrictScalars ℚ)) hc

theorem FullChartControlledFactors.restricted_left_slowBound
    {m : ℕ} {X τ : Type} [Fintype X]
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    {budget : ℝ} (h : FullChartControlledFactors F b ω hF J poly N left right budget)
    (v : τ → ℕ) (β : (X ⊕ (Σ j, J j)) → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE v
      (fullTaggedVariableWeight (X := X) J i))
    (T : τ → ℝ) (hT : ∀ i, 0 < T i) {B : ℝ} (hB : 1 ≤ B)
    (hmass : ∀ i, realPolynomialMass (scaleMvPolynomialAxes T
      (MvPolynomial.aeval β (normalizedRealPolynomialChart (fun i => (N i : ℝ))
        (fullTaggedMajorTopCoordinates J poly) i))) ≤ B) :
    F.PolynomialSlowBound b v T
      (((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s * Real.exp budget * B ^ s)
      (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight (X := X) J) v β hβ
        (F.realPolynomialSymbolLift b ω hF _ left)) := by
  obtain ⟨q, hq, hqB, E, hchart, hbound, hweighted, hdegree, hgrid⟩ :=
    FullChartControlledFactors.exists_degree_bounded_chart F b ω hF J poly N left right h
  have hc := congrArg NilpotentLieBCHGroup.coord hchart
  rw [realPolynomialChartSubstitution_coord] at hc
  exact F.realPolynomialSymbolLift_chart_pullback_bound b ω hF _ v left _ E.coord hc
    β hβ T hT hbound (Real.exp_pos budget).le hB hdegree hmass

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerFrozenChart
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped Classical

variable {I R : Type*} [CommRing R]

noncomputable def frozenCoordinate (keep : I → Prop) (fixed : {i // ¬keep i} → R)
    (i : I) : MvPolynomial {i // keep i} R :=
  if hi : keep i then X ⟨i, hi⟩ else C (fixed ⟨i, hi⟩)

noncomputable def freezePolynomial (keep : I → Prop) (fixed : {i // ¬keep i} → R) :
    MvPolynomial I R →ₐ[R] MvPolynomial {i // keep i} R :=
  aeval (frozenCoordinate keep fixed)

theorem frozenCoordinate_support (keep : I → Prop) (fixed : {i // ¬keep i} → R) (i : I) :
    frozenCoordinate keep fixed i ∈ weightedSupportLE (fun _ => 1) 1 := by
  by_cases hi : keep i
  · simp only [frozenCoordinate, dite_eq_left hi]
    exact weightedSupportLE_X (R := R) (fun _ : {i // keep i} => 1) ⟨i, hi⟩
  · simp only [frozenCoordinate, dite_eq_right hi]
    exact weightedSupportLE_C (fun _ : {i // keep i} => 1) 1 (fixed ⟨i, hi⟩)

theorem freezePolynomial_support (keep : I → Prop) (fixed : {i // ¬keep i} → R)
    {P : MvPolynomial I R} {d : ℕ} (hP : P ∈ weightedSupportLE (fun _ => 1) d) :
    freezePolynomial keep fixed P ∈ weightedSupportLE (fun _ => 1) d :=
  weightedSupportLE_aeval (fun _ => 1) (fun _ => 1) _ (frozenCoordinate_support keep fixed) hP

theorem freezePolynomial_degree (keep : I → Prop) (fixed : {i // ¬keep i} → R)
    {P : MvPolynomial I R} {d : ℕ} (hP : P.totalDegree ≤ d) :
    (freezePolynomial keep fixed P).totalDegree ≤ d :=
  (mem_weightedSupportLE_one_iff _ _).mp
    (freezePolynomial_support keep fixed ((mem_weightedSupportLE_one_iff _ _).mpr hP))

theorem freezePolynomial_eval (keep : I → Prop) (fixed : {i // ¬keep i} → R)
    (P : MvPolynomial I R) (x : {i // keep i} → R) :
    eval x (freezePolynomial keep fixed P) = eval (finiteSplitPoint keep x fixed) P := by
  calc
    _ = eval (fun i => eval x (frozenCoordinate keep fixed i)) P :=
      MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval x) P
    _ = _ := by
      apply congrArg (fun y => eval y P)
      funext i
      by_cases hi : keep i <;> simp [frozenCoordinate, finiteSplitPoint, hi]

theorem freezePolynomial_sub_lower (keep : I → Prop)
    (fixed fixed' : {i // ¬keep i} → R) {P : MvPolynomial I R} {d : ℕ}
    (hP : P ∈ weightedSupportLE (fun _ => 1) d) :
    freezePolynomial keep fixed P - freezePolynomial keep fixed' P ∈
      weightedSupportLT (fun _ => 1) d := by
  apply weightedComparison_difference (fun _ => 1) (fun _ => 1)
    (freezePolynomial keep fixed) (freezePolynomial keep fixed')
    (fun i => by simpa only [freezePolynomial, aeval_X] using frozenCoordinate_support keep fixed i)
    (fun i => by simpa only [freezePolynomial, aeval_X] using frozenCoordinate_support keep fixed' i)
    _ hP
  intro i
  by_cases hi : keep i
  · simp only [freezePolynomial, aeval_X, frozenCoordinate, dite_eq_left hi, sub_self]
    exact Submodule.zero_mem _
  · simp only [freezePolynomial, aeval_X, frozenCoordinate, dite_eq_right hi, ← map_sub]
    exact weightedSupportLE_lt_succ (weightedSupportLE_C (fun _ => 1) 0 _)

theorem freezePolynomial_top_independent (keep : I → Prop)
    (fixed fixed' : {i // ¬keep i} → R) {P : MvPolynomial I R} {d : ℕ}
    (hP : P.totalDegree ≤ d) :
    homogeneousComponent d (freezePolynomial keep fixed P) =
      homogeneousComponent d (freezePolynomial keep fixed' P) := by
  have hlower := freezePolynomial_sub_lower keep fixed fixed'
    ((mem_weightedSupportLE_one_iff _ _).mpr hP)
  change weightedHomogeneousComponent (fun _ => 1) d _ =
    weightedHomogeneousComponent (fun _ => 1) d _
  ext α
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  split_ifs with hα
  · have hz : (freezePolynomial keep fixed P - freezePolynomial keep fixed' P).coeff α = 0 := by
      by_contra hn
      have hlt := hlower (mem_support_iff.mpr hn)
      exact (Nat.lt_irrefl d) (hα ▸ hlt)
    exact sub_eq_zero.mp (by simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] using hz)
  · rfl

theorem freezePolynomial_map {S : Type*} [CommRing S] (φ : R →+* S)
    (keep : I → Prop) (fixed : {i // ¬keep i} → R) (P : MvPolynomial I R) :
    MvPolynomial.map φ (freezePolynomial keep fixed P) =
      freezePolynomial keep (fun i => φ (fixed i)) (MvPolynomial.map φ P) := by
  change MvPolynomial.map φ (eval₂ C (frozenCoordinate keep fixed) P) =
    eval₂ C (frozenCoordinate keep (fun i => φ (fixed i))) (MvPolynomial.map φ P)
  rw [map_eval₂]
  apply congrArg (fun f => eval₂ C f (MvPolynomial.map φ P))
  funext i
  by_cases hi : keep i <;> simp [frozenCoordinate, hi]

theorem frozenCoordinate_zero_homogeneous (keep : I → Prop) (i : I) :
    (frozenCoordinate keep (0 : {i // ¬keep i} → R) i).IsWeightedHomogeneous
      (fun _ => 1) 1 := by
  by_cases hi : keep i
  · simp only [frozenCoordinate, dite_eq_left hi]
    exact isWeightedHomogeneous_X R (fun _ : {i // keep i} => 1) ⟨i, hi⟩
  · simp only [frozenCoordinate, dite_eq_right hi, Pi.zero_apply, map_zero]
    exact isWeightedHomogeneous_zero R (fun _ : {i // keep i} => 1) 1

theorem freezePolynomial_top (keep : I → Prop) (fixed : {i // ¬keep i} → R)
    {P : MvPolynomial I R} {d : ℕ} (hP : P.totalDegree ≤ d) :
    homogeneousComponent d (freezePolynomial keep fixed P) =
      freezePolynomial keep 0 (homogeneousComponent d P) := by
  rw [freezePolynomial_top_independent keep fixed 0 hP]
  exact (aeval_weightedHomogeneousComponent (fun _ : I => 1) (fun _ => 1)
    (frozenCoordinate keep 0) (frozenCoordinate_zero_homogeneous keep) d P).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealSymbolGradedCoefficientBound
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local irreducible] realChartSubstitute realGradedSymbolPolynomial
  realSymbolHomogeneousPullback

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem symbolSlowBound_iff_gradedCoefficientBound
    (w : σ → ℕ) (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.RealPolynomialSymbolGroup w) :
    F.SymbolSlowBound b ω hF w T M g ↔
      CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T M
        (F.realGradedSymbolPolynomialHom b ω hF w g).coord := by
  constructor
  · exact F.realGradedSymbolPolynomial_slow_coefficients b ω hF w T hT hM g
  · exact F.symbolSlowBound_of_gradedPolynomial b ω hF w T M g

theorem realGradedSymbolPolynomialHom_homogeneousPullback
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (g : F.RealPolynomialSymbolGroup w) :
    F.realGradedSymbolPolynomialHom b ω hF v
      (F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ g) =
      realPolynomialChartSubstitution F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot
        β (F.realGradedSymbolPolynomialHom b ω hF w g) := by
  apply NilpotentLieBCHGroup.ext
  exact F.realGradedSymbolPolynomial_homogeneousPullback b ω hF w v β hβ g.coord

theorem realGradedSymbolPolynomialHom_homogeneousPullback_coord
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (g : F.RealPolynomialSymbolGroup w) :
    (F.realGradedSymbolPolynomialHom b ω hF v
      (F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ g)).coord =
      realChartSubstitute β (F.realGradedSymbolPolynomialHom b ω hF w g).coord := by
  rw [F.realGradedSymbolPolynomialHom_homogeneousPullback b ω hF w v β hβ,
    realPolynomialChartSubstitution_coord]

theorem symbolSlowBound_homogeneousPullback_of_coefficientBound
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (g : F.RealPolynomialSymbolGroup w) (T : τ → ℝ) (M : ℝ)
    (hbound : CoefficientBound ((F.associatedGradedBasis b ω hF).baseChange ℝ) T M
      (realChartSubstitute β (F.realGradedSymbolPolynomialHom b ω hF w g).coord)) :
    F.SymbolSlowBound b ω hF v T M (F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ g) := by
  apply F.symbolSlowBound_of_gradedPolynomial b ω hF v T M
  rw [F.realGradedSymbolPolynomialHom_homogeneousPullback_coord b ω hF w v β hβ]
  exact hbound

theorem realGradedSymbolPolynomialHom_homogeneousPullback_of_chart
    {ν : Type*} (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (g : F.RealPolynomialSymbolGroup w) (chart : ν → MvPolynomial σ ℝ)
    (E : PolynomialGroup ν F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot)
    (hchart : F.realGradedSymbolPolynomialHom b ω hF w g =
      realPolynomialChartSubstitution F.associatedGradedFiltration.realification.lowerCentralSeries_eq_bot
        chart E) :
    (F.realGradedSymbolPolynomialHom b ω hF v
      (F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ g)).coord =
      realChartSubstitute (fun i => MvPolynomial.aeval β (chart i)) E.coord := by
  rw [F.realGradedSymbolPolynomialHom_homogeneousPullback_coord b ω hF w v β hβ,
    hchart, realPolynomialChartSubstitution_coord, realChartSubstitute_comp]

theorem FullChartControlledFactors.homogeneousPullback_slow
    {L ι : Type} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {m : ℕ} {X : Type} [Fintype X]
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
    (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    {budget : ℝ} (hcontrol : FullChartControlledFactors F b ω hF J poly N left right budget)
    (v : τ → ℕ) (β : (X ⊕ (Σ j, J j)) → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (fullTaggedVariableWeight (X := X) J i))
    (T : τ → ℝ) (hT : ∀ i, 0 < T i) {B : ℝ} (hB : 1 ≤ B)
    (hmass : ∀ i, realPolynomialMass (scaleMvPolynomialAxes T
      (MvPolynomial.aeval β (normalizedRealPolynomialChart (fun x => (N x : ℝ))
        (fullTaggedMajorTopCoordinates J poly) i))) ≤ B) :
    F.SymbolSlowBound b ω hF v T
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s *
        Real.exp budget * B ^ s)
      (F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight (X := X) J)
        v β hβ left) := by
  obtain ⟨q, hq, hqB, E, hchart, hbound, hweighted, hdegree, hgrid⟩ :=
    FullChartControlledFactors.exists_degree_bounded_chart F b ω hF J poly N left right hcontrol
  apply F.symbolSlowBound_of_gradedPolynomial b ω hF v T _
  rw [F.realGradedSymbolPolynomialHom_homogeneousPullback_of_chart b ω hF
    (fullTaggedVariableWeight (X := X) J) v β hβ left
    (normalizedRealPolynomialChart (fun x => (N x : ℝ)) (fullTaggedMajorTopCoordinates J poly)) E hchart]
  exact CoefficientBound.realChartSubstitute
    ((F.associatedGradedBasis b ω hF).baseChange ℝ) T hT
    (fun i => MvPolynomial.aeval β
      (normalizedRealPolynomialChart (fun x => (N x : ℝ)) (fullTaggedMajorTopCoordinates J poly) i))
    hbound (Real.exp_pos budget).le hB hdegree hmass

end Erdos3.NilpotentLieFiltration

end

end OAI
end

