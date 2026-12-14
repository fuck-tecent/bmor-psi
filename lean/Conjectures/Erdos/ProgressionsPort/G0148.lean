import Conjectures.Erdos.ProgressionsPort.G0145
import Conjectures.Erdos.ProgressionsPort.G0146

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFittingCoverFamily
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX uT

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
variable {T : Type uT} (period : T → ℕ) [∀ q, NeZero (period q)]
variable (witnesses : (q : T) → (r : AllocatedPositiveResidue (dim := dim) B U b S (period q)) →
  AllocatedResidueSiteWitness (dim := dim) B U b S (period q) r.val)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "siteH" => (fun a : activeAxes => allocatedNaturalSiteRadius (G := G) B
  (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a)))
  (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)

def AllocatedPointwiseResidueCoverFamily (L : ℝ≥0) (Cc : activeAxes → ℝ) : Prop :=
  ∀
  (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
  (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
  {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
  (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
  (d : ℕ) [NeZero d]
  (Qsite : ℝ≥0)
  (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
    (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
  (Cforward : Fin m → ℝ≥0)
  (_hforward : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ Cforward j * ‖z‖)
  (Kcap : ℝ≥0) (_hKcap : ∀ j, (R j)⁻¹ ≤ Kcap) (_hσ1 : ∀ j, σ j ≤ 1)
  (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
  (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
  (_hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
  ∃ g : (q : T) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (period q)) →
      (∀ a, ((witnesses q r).expansion a).Term) →
      Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
    (∀ q r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Qsite) *
      (Kcap * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod (witnesses q r).expansion k)
        (4 * commonSitePeriod (witnesses q r).expansion k)) (g q r k s) ∧
      ∀ z, ‖g q r k s z‖ ≤ 1) ∧
    (∀ q r, (∑ k, ‖coverSiteCoefficient (witnesses q r).expansion k‖) ≤
      (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
    (∀ q, allocatedResidueCoverCoefficientMass B U b S (period q) (witnesses q) ≤
      (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
    ∀ (q : T) (τ : ℝ≥0), 0 < τ → τ ≤ 1 →
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) (S.value))
        {X : Type uX} (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
        (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
        ∀ (hm : ∀ j a, coefficients (poly j) a ∈ U j)
          (input : X → (Unit ⊕ Fin dim) → ℤ)
          (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (period q)),
          allocatedSupportedResidueSiteProfile B U b hR hσ S (period q) x hb o bW d
            (allocatedPhysicalLongIdeal B U b hR S rowSets τ) (witnesses q) r
            (physicalCubeRowSample U d rows poly hm input) =
          allocatedSupportedIdealCoverValue B U b hR hσ S (period q) (witnesses q)
            hb o bW d (g q) τ x poly hm input r

theorem allocatedPointwiseResidueCoverFamily_of_bounds
    {Nt V Cc : activeAxes → ℝ} {L : ℝ≥0}
    (hBounds : ∀ q r a, ((witnesses q r).expansion a).Bounds (Nt a) (V a) (Cc a) L ((siteH) a)) :
    AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,uT}
      B U b hR hσ S period witnesses L Cc := by
  intro hb o Q _ bW d _ Qsite hQsite Cforward hforward Kcap hKcap hσ1 Cinv hCinv hchart hsmall
  have hcover (q : T) :=
    exists_allocated_ideal_residue_cover_pointwise B U b hR hσ S (period q)
      (witnesses q) hb o bW d (hBounds q)
      Qsite hQsite Cforward hforward Kcap hKcap hσ1 Cinv hCinv hchart hsmall
  choose g hg hcoeff hmass hvalue using hcover
  exact ⟨g, hg, hcoeff, hmass, hvalue⟩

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {p c P e E w v : ℝ}

local notation "cutoff" => allocatedRefinedPeriodCutoff m P
local notation "cutoffLog" => allocatedRefinedPeriodLog m P + 1
local notation "S" => allocatedCommonScale (G := G) B U b hR hσ p c cutoffLog e E
local notation "sourceParameter" => allocatedCommonSourceLog m p c cutoffLog e E
local notation "scalarEnvelope" => canonicalScalarSourceEnvelope m cutoff
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter w v E
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter w v E
local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ

local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B scalarEnvelope (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

theorem exists_common_scale_pointwise_residue_cover
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (q : AllocatedRefinedPeriodCandidate m P) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r, allocatedActiveSiteBounds B U b S rowSets scalarEnvelope pointTolerance Λ
        sitePeriods (witnesses q r).expansion) ∧
      (∀ q r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (q.val : ℕ) (witnesses q r) δ) ∧
      AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,0}
        B U b hR hσ S (fun q : AllocatedRefinedPeriodCandidate m P => (q.val : ℕ))
        witnesses siteLip coefficientCap := by
  obtain ⟨witnesses, hBounds, hSampling⟩ :=
    exists_common_scale_uniform_period_sampling.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ hp hc hP he hE hw hv hdimSmall hvars hI hn hR1 hBlocks
  refine ⟨witnesses, hBounds, hSampling, ?_⟩
  have hBounds' := hBounds
  dsimp only [allocatedActiveSiteBounds] at hBounds'
  exact allocatedPointwiseResidueCoverFamily_of_bounds
    B U b hR hσ S (fun q : AllocatedRefinedPeriodCandidate m P => (q.val : ℕ))
    witnesses hBounds'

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {p c P e Eraw Esite w v : ℝ}

local notation "cutoff" => allocatedRefinedPeriodCutoff m P
local notation "cutoffLog" => allocatedRefinedPeriodLog m P + 1
local notation "S" => allocatedCommonScale (G := G) B U b hR hσ p c P e Eraw
local notation "sourceParameter" => allocatedCommonRefinedSourceLog m p c P e Eraw Esite
local notation "scalarEnvelope" => canonicalScalarSourceEnvelope m cutoff
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter w v Esite
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter w v Esite
local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ

local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B scalarEnvelope (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

theorem exists_original_common_pointwise_cover
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e)
    (hEraw : 0 ≤ Eraw) (hEsite : 0 ≤ Esite)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m P) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r, allocatedActiveSiteBounds B U b S rowSets scalarEnvelope pointTolerance Λ
        sitePeriods (witnesses q r).expansion) ∧
      (∀ q r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (q.val : ℕ) (witnesses q r) δ) ∧
      AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,0}
        B U b hR hσ S (fun q : AllocatedRefinedPeriodIndex m P => (q.val : ℕ))
        witnesses siteLip coefficientCap := by
  obtain ⟨witnesses, hBounds, hSampling⟩ :=
    exists_original_common_period_sampling.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ hp hc hP he hEraw hEsite hw hv hdimSmall hvars hI hn hR1 hBlocks
  refine ⟨witnesses, hBounds, hSampling, ?_⟩
  have hBounds' := hBounds
  dsimp only [allocatedActiveSiteBounds] at hBounds'
  exact allocatedPointwiseResidueCoverFamily_of_bounds
    B U b hR hσ S (fun q : AllocatedRefinedPeriodIndex m P => (q.val : ℕ))
    witnesses hBounds'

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {p c P e E : ℝ}

local notation "cutoff" => allocatedRefinedPeriodCutoff m P
local notation "cutoffLog" => allocatedRefinedPeriodLog m P + 1
local notation "S" => allocatedCommonScale (G := G) B U b hR hσ p c P e (E + 5)
local notation "sourceParameter" => allocatedCompatibleSourceLog m p c P e E
local notation "maskLog" => allocatedSiteKernelMaskLog m P
local notation "idealLog" => allocatedIdealProfileLog m sourceParameter e
local notation "accuracy" => allocatedOriginalCoverAccuracy P (E + 1)
local notation "scalarEnvelope" => canonicalScalarSourceEnvelope m cutoff
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter maskLog idealLog accuracy
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter maskLog idealLog accuracy
local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ

local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B scalarEnvelope (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

theorem exists_fitting_common_scale_pointwise_cover
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hR1 : ∀ j, R j ≤ 1)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (q : AllocatedFittingPeriod m dim (LayerSamplerScale.value S) P) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r, allocatedActiveSiteBounds B U b S rowSets scalarEnvelope pointTolerance Λ
        sitePeriods (witnesses q r).expansion) ∧
      (∀ q r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (q.val : ℕ) (witnesses q r) δ) ∧
      AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,0}
        B U b hR hσ S (fun q : AllocatedFittingPeriod m dim (LayerSamplerScale.value S) P => (q.val : ℕ))
        witnesses siteLip coefficientCap := by
  obtain ⟨hp₁, hpp₁, _hcp₁, _hPp₁, _hcutp₁, hcanon, _hcommon, _hscale, _hnum, _haccuracy⟩ :=
    allocatedCompatibleSourceLog_bounds m hp hc hP he hE
  have hcutoffLog : 0 ≤ cutoffLog := by
    unfold allocatedRefinedPeriodLog
    positivity
  have hw : 0 ≤ maskLog := allocatedSiteKernelMaskLog_nonneg m hP
  have hv : 0 ≤ idealLog := allocatedIdealProfileLog_nonneg m hp₁ he
  have haccuracy : 0 ≤ accuracy := by
    have := coefficientErrorSpatialLog_nonneg hP
    unfold allocatedOriginalCoverAccuracy
    linarith
  have hblocks := allocatedUniformBlocks_spectrum_bound B rowSets
    (by simpa only [Fintype.card_fin] using hdimSmall) hBlocks
  have hgamma (a : activeAxes) : principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤
        LayerSamplerScale.value S :=
    principalProfileSize_le_natScale (hR _).le (hR1 _) _
      (LayerSamplerScale.value S) (LayerSamplerScale.positive S)
  obtain ⟨witnesses, hBounds, hSampling⟩ :=
    exists_allocated_uniform_period_sampling_of_sizes.{uG,uI,uB,uJ,uQ,uX,0}
      B U b hR hσ S (fun q : AllocatedFittingPeriod m dim (LayerSamplerScale.value S) P => (q.val : ℕ))
      cutoff sitePeriods hcutoffLog (allocatedRefinedPeriodCutoff_bounds m hP).2 hcanon
      hw hv haccuracy hdimSmall (hvars.trans hpp₁) (fun j => (hI j).trans hpp₁)
      (fun j => (hn j).trans hpp₁) (allocatedFittingPeriod_power hP)
      (fun q => by simpa only [Fintype.card_fin] using q.property.2)
      hgamma (fun _ => rfl) (fun a => hblocks (ig a.val))
  refine ⟨witnesses, hBounds, hSampling, ?_⟩
  have hBounds' := hBounds
  dsimp only [allocatedActiveSiteBounds] at hBounds'
  exact allocatedPointwiseResidueCoverFamily_of_bounds
    B U b hR hσ S (fun q : AllocatedFittingPeriod m dim (LayerSamplerScale.value S) P => (q.val : ℕ))
    witnesses hBounds'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedFiniteIdealMaskBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

def allocatedFiniteIdealProfileLog {A : Type*} [Semiring A] (D p : A) : A :=
  3 * D + (2 * D + 2) * p + 1

def allocatedFiniteIdealCoefficientLog {A : Type*} [Semiring A]
    (m : ℕ) (D p : A) : A :=
  (2 ^ (m + 1) : ℕ) * D * (4 * allocatedFiniteIdealProfileLog D p + 8) +
    allocatedFiniteIdealProfileLog D p

def allocatedFiniteIdealLipschitzLog {A : Type*} [Semiring A] (D p c : A) : A :=
  D + 6 * allocatedFiniteIdealProfileLog D p + c + 14

theorem idealSiteLogBudget_le_finite_profile {outputs dim : ℕ} {D p : ℝ}
    (hp : 0 ≤ p) (hout : (outputs : ℝ) ≤ D) (hdim : (dim : ℝ) ≤ D)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ D) :
    idealSiteLogBudget outputs dim p ≤ allocatedFiniteIdealProfileLog D p := by
  have hm := mul_le_mul_of_nonneg_right hout hp
  dsimp only [idealSiteLogBudget, affineProfileLogBound, allocatedFiniteIdealProfileLog]
  nlinarith only [hout, hdim, hprofile, hm]

theorem allocatedFiniteIdeal_budget_nonneg (m : ℕ) {D p c : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hc : 0 ≤ c) :
    0 ≤ allocatedFiniteIdealProfileLog D p ∧
      0 ≤ allocatedFiniteIdealCoefficientLog m D p ∧
      0 ≤ allocatedFiniteIdealLipschitzLog D p c := by
  dsimp only [allocatedFiniteIdealProfileLog, allocatedFiniteIdealCoefficientLog,
    allocatedFiniteIdealLipschitzLog]
  refine ⟨?_, ?_, ?_⟩ <;> positivity

theorem allocatedFiniteIdeal_coefficient_log_le {m dim axes outputs : ℕ} {D p : ℝ}
    (hp : 0 ≤ p) (hD : 0 ≤ D) (hdim : dim ≤ m + 1) (hcube : (dim : ℝ) ≤ D)
    (haxes : (axes : ℝ) ≤ D) (hout : (outputs : ℝ) ≤ D)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ D) :
    ((2 ^ dim * axes : ℕ) : ℝ) * (4 * idealSiteLogBudget outputs dim p + 8) +
        idealSiteLogBudget outputs dim p ≤ allocatedFiniteIdealCoefficientLog m D p := by
  have hQ := idealSiteLogBudget_le_finite_profile hp hout hcube hprofile
  have hQ0 := (idealSiteLogBudget_bounds outputs dim hp).1
  have hsites : ((2 ^ dim : ℕ) : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdim
  have hprod : ((2 ^ dim * axes : ℕ) : ℝ) ≤ (2 ^ (m + 1) : ℕ) * D := by
    rw [Nat.cast_mul]
    exact mul_le_mul hsites haxes (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul hprod (by linarith only [hQ])
    (by positivity) (by positivity)) hQ

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin dim)))
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
  (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hR : ∀ j, 0 < R j)
variable {δ : ℝ≥0} {ε p M D : ℝ} (F : AllocatedFiniteIdealData (Fin dim) I n)
variable (hF : F.Bounds B U b S rowSets x y₀ q d period hb o bW hR δ ε p M)

local notation "axes" => LayerSamplerAxis I n
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})
local notation "radius" => allocatedProductIdealSiteRadius (G := G) B rowSets
local notation "positiveRadius" => allocatedProductIdealSiteRadius_pos (G := G) B rowSets

include hF in
theorem allocatedFiniteIdeal_coefficient_budget (hp : 0 ≤ p) (hD : 0 ≤ D)
    (hdim : dim ≤ m + 1) (hcube : (dim : ℝ) ≤ D)
    (haxes : (Fintype.card axes : ℝ) ≤ D)
    (hout : (Fintype.card (Σ a : axes, rowTypes a.1) : ℝ) ≤ D)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ D) :
    (∑ i, ‖F.coefficient i‖) ≤ Real.exp (allocatedFiniteIdealCoefficientLog m D p) := by
  apply hF.2.2.1.trans
  apply Real.exp_le_exp.mpr
  simpa only [Fintype.card_finset, Fintype.card_fin] using
    allocatedFiniteIdeal_coefficient_log_le hp hD hdim hcube haxes hout hprofile

include hF in
theorem allocatedFiniteIdeal_buffered_lipschitz_budget (hp : 0 ≤ p) (hD : 0 ≤ D)
    (hcube : (dim : ℝ) ≤ D) (haxes : (Fintype.card axes : ℝ) ≤ D)
    (hout : (Fintype.card (Σ a : axes, rowTypes a.1) : ℝ) ≤ D)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ D)
    (i : F.Term) (s : Finset (Fin dim)) :
    LipschitzWith
      ⟨Real.exp (allocatedFiniteIdealLipschitzLog D p (normalizedSiteCutoffBound : ℝ)), Real.exp_nonneg _⟩
      (bufferedCoordinateProjection (allocatedGridAxis (I := I) U b S.value)
        radius positiveRadius (F.factor i s)) := by
  have hQ := idealSiteLogBudget_le_finite_profile hp hout hcube hprofile
  have hQ0 := (allocatedFiniteIdeal_budget_nonneg m hD hp (le_refl (0 : ℝ))).1
  have hf := hF.2.2.2.1 i s
  have hLip := hF.2.2.2.2.1 i s
  have hbuf := bufferedCoordinateProjection_lipschitz_uniform
    (allocatedGridAxis (I := I) U b S.value) radius positiveRadius
    (allocatedProductIdealSiteRadius_one_le B rowSets) (F.factor i s) hLip hf
  apply hbuf.weaken
  apply NNReal.coe_le_coe.mp
  change (Real.exp ((Fintype.card axes : ℝ) + 6 * idealSiteLogBudget
      (Fintype.card (Σ a : axes, rowTypes a.1)) (Fintype.card (Fin dim)) p + 12) +
      (Fintype.card axes : ℝ) * normalizedSiteCutoffBound / (2 * (radius : ℝ))) +
      (Fintype.card axes : ℝ) * normalizedSiteCutoffBound ≤
    Real.exp (allocatedFiniteIdealLipschitzLog D p (normalizedSiteCutoffBound : ℝ))
  have hden : (1 : ℝ) ≤ 2 * (radius : ℝ) := by
    have hr : (1 : ℝ) ≤ radius := allocatedProductIdealSiteRadius_one_le B rowSets
    linarith only [hr]
  have hcut := div_le_self
    (mul_nonneg (Nat.cast_nonneg (Fintype.card axes)) normalizedSiteCutoffBound.coe_nonneg) hden
  let Q := allocatedFiniteIdealProfileLog D p
  let c : ℝ := normalizedSiteCutoffBound
  let A := D + 6 * Q + 12 + c
  have hc : 0 ≤ c := normalizedSiteCutoffBound.coe_nonneg
  have hraw : Real.exp (Fintype.card axes + 6 * idealSiteLogBudget
      (Fintype.card (Σ a : axes, rowTypes a.1)) (Fintype.card (Fin dim)) p + 12) ≤ Real.exp A := by
    apply Real.exp_le_exp.mpr
    simp only [Fintype.card_fin]
    dsimp only [A, Q]
    linarith only [haxes, hQ, hc]
  have hDc : (Fintype.card axes : ℝ) * c ≤ Real.exp A := by
    calc
      _ ≤ D * c := mul_le_mul_of_nonneg_right haxes hc
      _ ≤ Real.exp D * Real.exp c := mul_le_mul
        (by linarith [Real.add_one_le_exp D]) (by linarith [Real.add_one_le_exp c]) hc (Real.exp_pos _).le
      _ = Real.exp (D + c) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [A, Q]; linarith only [hQ0])
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ 3 * Real.exp A := by linarith only [hraw, hcut, hDc]
    _ ≤ Real.exp 2 * Real.exp A := mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [A, Q, c, allocatedFiniteIdealLipschitzLog]; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

def allocatedFiniteIdealMaskedLog {A : Type*} [Semiring A]
    (m : ℕ) (D p w eP : A) : A :=
  (2 * D ^ 2 * (2 ^ (m + 1) : ℕ)) * eP + (D * w + D ^ 3 * eP) +
    allocatedFiniteIdealCoefficientLog m D p

theorem allocatedFiniteIdeal_mask_cost {m dim : ℕ}
    (I : Fin m → Type*) [∀ j, Fintype (I j)] (n : Fin m → ℕ)
    (O E : Fin m → Type*) [∀ j, Fintype (O j)] [∀ j, Fintype (E j)]
    (period : ℕ) [NeZero period] {M D w eP : ℝ}
    (hD : 0 ≤ D) (hw : 0 ≤ w) (heP : 0 ≤ eP) (hM : 0 ≤ M)
    (hMw : M ≤ Real.exp w) (hperiod : (period : ℝ) ≤ Real.exp eP)
    (hm : (m : ℝ) ≤ D) (hdim : dim ≤ m + 1)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (hO : ∀ j, (Fintype.card (O j) : ℝ) ≤ D)
    (hE : ∀ j, (Fintype.card (E j) : ℝ) ≤ D) (hn : ∀ j, (n j : ℝ) ≤ D) :
    M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap O E period ≤
      Real.exp (D * w + D ^ 3 * eP) ∧
    (Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^
      Fintype.card (Finset (Fin dim)) ≤ Real.exp ((2 * D ^ 2 * (2 ^ (m + 1) : ℕ)) * eP) := by
  have hmask := pow_le_exp_mul_of_le_exp hM hMw hw _ haxes
  have hdeck := coefficientDeckPeriodCap_exp_bound O E period hD heP hm hO hE hperiod
  refine ⟨(mul_le_mul hmask hdeck (coefficientDeckPeriodCap_nonneg O E period)
    (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm, ?_⟩
  have hnSum : (∑ j, (n j : ℝ)) ≤ D ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin m, D := Finset.sum_le_sum (fun j _ => hn j)
      _ = (m : ℝ) * D := by simp
      _ ≤ D ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hm hD
  have hESum : (∑ j, (Fintype.card (E j) : ℝ)) ≤ D ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin m, D := Finset.sum_le_sum (fun j _ => hE j)
      _ = (m : ℝ) * D := by simp
      _ ≤ D ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hm hD
  have hcoordinates : (((∑ j, n j) + ∑ j, Fintype.card (E j) : ℕ) : ℝ) ≤ 2 * D ^ 2 := by
    push_cast
    linarith only [hnSum, hESum]
  have hsites : (Fintype.card (Finset (Fin dim)) : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by
    simp only [Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdim
  have hcard := mixedCoveredSiteResidueLabels_card_le_exp n E (Finset (Fin dim)) period hperiod
  simp only [Fintype.card_fun, Nat.cast_pow] at hcard
  apply hcard.trans
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hcoordinates hsites (Nat.cast_nonneg _) (by positivity)) heP

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (rowSets : Fin m → Finset (Finset (Fin dim)))
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
  (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hR : ∀ j, 0 < R j)
variable {δ : ℝ≥0} {ε p M D w eP : ℝ} (F : AllocatedFiniteIdealData (Fin dim) I n)
variable (hF : F.Bounds B U b S rowSets x y₀ q d period hb o bW hR δ ε p M)

local notation "axes" => LayerSamplerAxis I n
local notation "rowTypes" => (fun j : Fin m => {s : Finset (Fin dim) // s ∈ rowSets j})

include hF in
theorem allocatedFiniteIdeal_masked_coefficient_budget
    (hp : 0 ≤ p) (hD : 0 ≤ D) (hw : 0 ≤ w) (heP : 0 ≤ eP)
    (hM : 0 ≤ M) (hMw : M ≤ Real.exp w) (hperiod : (period : ℝ) ≤ Real.exp eP)
    (hm : (m : ℝ) ≤ D) (hdim : dim ≤ m + 1) (hcube : (dim : ℝ) ≤ D)
    (haxes : (Fintype.card axes : ℝ) ≤ D)
    (hout : (Fintype.card (Σ a : axes, rowTypes a.1) : ℝ) ≤ D)
    (hrows : ∀ j, (Fintype.card (rowTypes j) : ℝ) ≤ D)
    (hE : ∀ j, (Fintype.card (E j) : ℝ) ≤ D) (hn : ∀ j, (n j : ℝ) ≤ D)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ D) :
    (∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)),
      ∑ i, ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period
        F.coefficient label i‖) ≤
      ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ *
        Real.exp (allocatedFiniteIdealMaskedLog m D p w eP) := by
  obtain ⟨hmask, hlabels⟩ := allocatedFiniteIdeal_mask_cost I n rowTypes E period
    hD hw heP hM hMw hperiod hm hdim haxes hrows hE hn
  have hraw := allocatedFiniteIdeal_coefficient_log_le hp hD hdim hcube haxes hout hprofile
  have hrawExp : Real.exp
      (((Fintype.card (Finset (Fin dim)) * Fintype.card axes : ℕ) : ℝ) *
        (4 * idealSiteLogBudget (Fintype.card (Σ a : axes, rowTypes a.1))
          (Fintype.card (Fin dim)) p + 8) +
        idealSiteLogBudget (Fintype.card (Σ a : axes, rowTypes a.1)) (Fintype.card (Fin dim)) p) ≤
      Real.exp (allocatedFiniteIdealCoefficientLog m D p) := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using Real.exp_le_exp.mpr hraw
  apply hF.2.2.2.2.2.2.1.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ (Real.exp ((2 * D ^ 2 * (2 ^ (m + 1) : ℕ)) * eP) *
        Real.exp (D * w + D ^ 3 * eP)) * Real.exp (allocatedFiniteIdealCoefficientLog m D p) :=
      mul_le_mul (mul_le_mul hlabels hmask
        (mul_nonneg (pow_nonneg hM _) (coefficientDeckPeriodCap_nonneg rowTypes E period))
        (Real.exp_pos _).le) hrawExp (Real.exp_pos _).le (by positivity)
    _ = _ := by simp only [← Real.exp_add, allocatedFiniteIdealMaskedLog]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCommonCoarsePartition
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped NNReal

theorem allocatedCoarseInputEnvelope_bounds (m dim : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    let R := s + (m + dim + 2 : ℕ)
    let T := allocatedCoarseInputEnvelope m dim s
    0 ≤ T ∧ R ≤ T ∧ R ^ 3 ≤ T ∧
      R ^ 3 + anisotropicSpatialCapLog R ≤ T ∧
      R ^ 3 + spatialLipschitzEnvelope R + R ≤ T ∧
      allocatedCoarseMassBudget m dim s ≤ T := by
  intro R T
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hcap := anisotropicSpatialCapLog_nonneg hR
  have hlip := (spatialCostEnvelopes_nonneg hR (le_refl (0 : ℝ))).2.2.2.2
  have hmass := allocatedCoarseMassBudget_nonneg m dim hs
  have hcube : 0 ≤ R ^ 3 := pow_nonneg hR _
  dsimp only [T, allocatedCoarseInputEnvelope]
  change 0 ≤ 2 * R + R ^ 3 + anisotropicSpatialCapLog R + spatialLipschitzEnvelope R +
      allocatedCoarseMassBudget m dim s + 4 ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem allocatedCommonCoarseMesh_partition_budget (m : ℕ) {dim : ℕ}
    {G : Type*} [Fintype G] (X : Type*) [Fintype X]
    (selection : Fin dim ↪ G) {M modulus : ℕ} {p c P e E : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ P)
    (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp P) (hmod : modulus ≤ M ^ (m + 1)) :
    let r := allocatedCommonCoarseMesh m X selection M modulus p c P e E
    let T := allocatedCoarseInputEnvelope m dim (p + c + P + e + E)
    r⁻¹ ≤ Real.exp (coarseSpatialReciprocalLog T) ∧
      allocatedSpatialCoefficientCap X selection M modulus r ≤
        Real.exp (coarseSpatialPartitionLog T) := by
  let s := p + c + P + e + E
  let R := s + (m + dim + 2 : ℕ)
  let T := allocatedCoarseInputEnvelope m dim s
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hR2 : 2 ≤ R := by
    dsimp [R]
    push_cast
    linarith only [hs, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hR : 0 ≤ R := by linarith only [hR2]
  obtain ⟨hT, hRT, hcubeT, hcapT, hlipT, hmassT⟩ :=
    allocatedCoarseInputEnvelope_bounds m dim hs
  change R ≤ T at hRT
  have hPR : P ≤ R := by
    dsimp [R, s]; push_cast
    linarith only [hp, hc, he, hE, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hpR : p + 1 ≤ R := by
    dsimp [R, s]; push_cast
    linarith only [hc, hP, he, hE, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hER : E + 2 ≤ R := by
    dsimp [R, s]; push_cast
    linarith only [hp, hc, hP, he, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hmR : ((m + 1 : ℕ) : ℝ) ≤ R := by
    dsimp [R]; push_cast
    linarith only [hs, Nat.cast_nonneg (α := ℝ) dim]
  have hnR : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one]
    dsimp [R]
    push_cast
    linarith only [hs, Nat.cast_nonneg (α := ℝ) m]
  have hGR : (Fintype.card G : ℝ) ≤ R := hG.trans (by linarith only [hpR])
  have hXR : (Fintype.card X : ℝ) ≤ R := hX.trans hPR
  have hMR := hMP.trans (Real.exp_le_exp.mpr hPR)
  have hmodR := coefficientErrorPeriod_exp_sq hR hmR hMR hmod
  have hΓ : (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) ≤ Real.exp (R ^ 3) :=
    (pow_le_exp_mul_of_le_exp (Nat.cast_nonneg _) hmodR (sq_nonneg R) _ hnR).trans_eq
      (congrArg Real.exp (by ring))
  have hκ : 0 ≤ 1 / (M : ℝ) := by positivity
  have hC0 := anisotropicSpatialDensityCap_nonneg selection hκ
  have hL0 := anisotropicSpatialDensityLip_nonneg selection hκ
  have hC := anisotropicSpatialDensityCap_exp_bound selection hR hM hMR hnR hGR
  have hfree : (Fintype.card (UnselectedColumn selection) : ℝ) ≤ 2 * R := by
    have hcard := selectedColumn_card selection
    have hb : (Fintype.card (UnselectedColumn selection) : ℝ) ≤ R :=
      (Nat.cast_le.mpr (by omega)).trans hGR
    linarith only [hb, hR]
  have hprofile := spatialProfileLog_le_fixedEnvelope _ _ hR hnR hfree
  have hL : anisotropicSpatialDensityLip selection (1 / (M : ℝ)) ≤
      Real.exp (spatialLipschitzEnvelope R) :=
    (anisotropicSpatialDensityLip_le_exp selection hR hM hMR hnR hGR).trans
      (Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprofile (by norm_num))))
  have hQ : (allocatedPrimitiveRootRatio p : ℝ) ≤ Real.exp R :=
    (allocatedPrimitiveRootRatio_bounds hp).2.2.trans (Real.exp_le_exp.mpr hpR)
  have hcapInput : (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ)) ≤ Real.exp T := by
    calc
      _ ≤ Real.exp (R ^ 3) * Real.exp (anisotropicSpatialCapLog R) := by gcongr
      _ = Real.exp (R ^ 3 + anisotropicSpatialCapLog R) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hcapT
  have hlipInput : (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * allocatedPrimitiveRootRatio p) ≤
      Real.exp T := by
    calc
      _ ≤ Real.exp (R ^ 3) * (Real.exp (spatialLipschitzEnvelope R) * Real.exp R) := by gcongr
      _ = Real.exp (R ^ 3 + spatialLipschitzEnvelope R + R) := by
        rw [← Real.exp_add, ← Real.exp_add, add_assoc]
      _ ≤ _ := Real.exp_le_exp.mpr hlipT
  have hmassInput := (allocatedCommonCoarseMass_le_exp m dim X hp hc hP he hE hX).trans
    (Real.exp_le_exp.mpr hmassT)
  have hε : 0 < normalizedSpatialShare E := Real.exp_pos _
  have hεInput : (normalizedSpatialShare E)⁻¹ ≤ Real.exp T := by
    rw [normalizedSpatialShare, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr (hER.trans hRT)
  have hsquare : R ^ 2 ≤ R ^ 3 := by
    calc
      R ^ 2 = R ^ 2 * 1 := (mul_one _).symm
      _ ≤ R ^ 2 * R := mul_le_mul_of_nonneg_left (by linarith only [hR2]) (sq_nonneg R)
      _ = R ^ 3 := by ring
  have hmodInput := hmodR.trans (Real.exp_le_exp.mpr (hsquare.trans hcubeT))
  have hΓInput := hΓ.trans (Real.exp_le_exp.mpr hcubeT)
  have hCInput := hC.trans (Real.exp_le_exp.mpr
    (show anisotropicSpatialCapLog R ≤ T from
      (le_add_of_nonneg_left (pow_nonneg hR 3)).trans hcapT))
  exact spatialTupleCoarseMesh_partition_budget (Fintype.card X)
    (Fintype.card (Unit ⊕ Fin dim)) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hC0)
    (allocatedCommonCoarseMass_nonneg m dim X hp)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hL0 (NNReal.coe_nonneg _)))
    (Nat.cast_nonneg _) hC0 hε hT (hXR.trans hRT) (hnR.trans hRT)
    hcapInput hmassInput hlipInput hεInput hmodInput hΓInput hCInput

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedCommonCoarseLogPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_allocatedCommonCoarseLog_bound (m dim : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {s : ℝ}, 0 ≤ s →
      coarseSpatialReciprocalLog (allocatedCoarseInputEnvelope m dim s) ≤ (s + a) ^ a ∧
      coarseSpatialPartitionLog (allocatedCoarseInputEnvelope m dim s) ≤ (s + a) ^ a := by
  let poly : Polynomial ℕ :=
    coarseSpatialReciprocalLog (allocatedCoarseInputEnvelope m dim Polynomial.X) +
      coarseSpatialPartitionLog (allocatedCoarseInputEnvelope m dim Polynomial.X)
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro s hs
  let f : Polynomial ℕ →+* ℝ := Polynomial.eval₂RingHom (Nat.castRingHom ℝ) s
  have hearly (q : Polynomial ℕ) :
      f (allocatedCommonCoverEarlyLog m q q q q (q + 1)) =
        allocatedCommonCoverEarlyLog m (f q) (f q) (f q) (f q) (f q + 1) := by
    simp [map_ofNat, allocatedCommonCoverEarlyLog, allocatedComparisonDimension, allocatedSiteKernelMaskLog,
      allocatedCommonScaleNumeric, allocatedSiteScaleNumeric, allocatedReferenceIdealError,
      allocatedProfileGainLog, allocatedOriginalCoverAccuracy, profileReferenceErrorLog,
      coefficientErrorSpatialLog, coefficientErrorVolumeLog, anisotropicSpatialCapLog]
  have hrefined (q : Polynomial ℕ) :
      f (allocatedCommonRefinedSourceLog m q q q q q q) =
        allocatedCommonRefinedSourceLog m (f q) (f q) (f q) (f q) (f q) (f q) := by
    simp [map_ofNat, allocatedCommonRefinedSourceLog, allocatedRefinedPeriodLog,
      allocatedCommonSourceLog, allocatedCommonScaleLog, allocatedCommonScaleNumeric,
      allocatedSiteScaleNumeric, allocatedSiteKernelMaskLog, canonicalScalarSourceLog,
      allocatedReferenceIdealError, profileReferenceErrorLog, coefficientErrorSpatialLog,
      coefficientErrorVolumeLog, anisotropicSpatialCapLog, allocatedComparisonDimension,
      allocatedIdealScaleLog, allocatedIdealScaleInput, allocatedPhysicalIdealLengthEnvelope,
      allocatedTestLengthEnvelope, allocatedJointLengthEnvelope, allocatedTestEnvelope,
      allocatedFrontEnvelope, allocatedAccuracyEnvelope, allocatedTupleEnvelope,
      allocatedKernelEnvelope, allocatedIdealMeshEnvelope, allocatedIdealGridEnvelope,
      allocatedIdealRadiusEnvelope, allocatedProxyLipEnvelope, allocatedIdealLipEnvelope,
      allocatedSupportEnvelope, allocatedDensityEnvelope, kernelOutputEnvelope,
      kernelGeometryEnvelope, kernelInverseEnvelope]
  have hsource (q : Polynomial ℕ) :
      f (allocatedCoarseSourceEnvelope m q) = allocatedCoarseSourceEnvelope m (f q) := by
    dsimp only [allocatedCoarseSourceEnvelope]
    rw [hrefined, hearly]
  have hmass (q : Polynomial ℕ) :
      f (allocatedCoarseMassEnvelope m q) = allocatedCoarseMassEnvelope m (f q) := by
    simp [map_ofNat, allocatedCoarseMassEnvelope, coefficientMajorantMassLog,
      allocatedComparisonDimension, hsource, hearly]
  have hinput (q : Polynomial ℕ) :
      f (allocatedCoarseInputEnvelope m dim q) = allocatedCoarseInputEnvelope m dim (f q) := by
    simp [map_ofNat, allocatedCoarseInputEnvelope, allocatedCoarseMassBudget, anisotropicSpatialCapLog,
      spatialLipschitzEnvelope, spatialFixedProfileEnvelope, hmass]
  have hx : f Polynomial.X = s := by simp [f]
  have heval : poly.eval₂ (Nat.castRingHom ℝ) s =
      coarseSpatialReciprocalLog (allocatedCoarseInputEnvelope m dim s) +
        coarseSpatialPartitionLog (allocatedCoarseInputEnvelope m dim s) := by
    change f poly = _
    simp [map_ofNat, poly, coarseSpatialReciprocalLog, coarseSpatialPartitionLog,
      spatialTupleToleranceLog, hinput, hx]
  have hsum := hpoly s hs
  rw [heval] at hsum
  have hR : 0 ≤ s + (m + dim + 2 : ℕ) := by positivity
  have hcap := anisotropicSpatialCapLog_nonneg hR
  have hlip := (spatialCostEnvelopes_nonneg hR (le_refl (0 : ℝ))).2.2.2.2
  have hmass0 := allocatedCoarseMassBudget_nonneg m dim hs
  have hT : 0 ≤ allocatedCoarseInputEnvelope m dim s := by
    unfold allocatedCoarseInputEnvelope
    positivity
  obtain ⟨hinv, hpartition⟩ := coarseSpatialLogs_nonneg hT
  exact ⟨(le_add_of_nonneg_right hpartition).trans hsum,
    (le_add_of_nonneg_left hinv).trans hsum⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedGenuineCoverFromRaw
noncomputable section
namespace OAI

section

namespace Erdos3

def sourceCoverParameter {A : Type*} [Semiring A] (dim Kraw : ℕ)
    (P pNum Qraw F G : A) : A :=
  4 + P + (dim + 1 : ℕ) * P + pNum ^ 2 +
    ((Qraw + (Kraw : A)) ^ Kraw) ^ 2 + F ^ 2 + G ^ 2

theorem sourceCoverParameter_bounds (dim Kraw : ℕ) {P pNum Qraw F G : ℝ}
    (hP : 0 ≤ P) :
    let Q := sourceCoverParameter dim Kraw P pNum Qraw F G
    1 ≤ Q ∧ P ≤ Q ∧ (dim + 1 : ℕ) * P ≤ Q ∧ pNum ≤ Q ∧
      (Qraw + Kraw) ^ Kraw ≤ Q ∧ F ≤ Q ∧ G ≤ Q := by
  have hdim : 0 ≤ ((dim + 1 : ℕ) : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hP
  have hp := sq_nonneg pNum
  have hq := sq_nonneg ((Qraw + Kraw) ^ Kraw)
  have hf := sq_nonneg F
  have hg := sq_nonneg G
  have hp' := sq_nonneg (pNum - 1 / 2)
  have hq' := sq_nonneg ((Qraw + Kraw) ^ Kraw - 1 / 2)
  have hf' := sq_nonneg (F - 1 / 2)
  have hg' := sq_nonneg (G - 1 / 2)
  dsimp only [sourceCoverParameter]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem sourceCoverParameter_threshold (dim Kraw : ℕ) {P pNum Qraw F G : ℝ}
    (hP : 0 ≤ P) {K : ℕ} (hK : 1 ≤ K) :
    Real.exp ((Qraw + Kraw) ^ Kraw) ≤
      Real.exp ((sourceCoverParameter dim Kraw P pNum Qraw F G + K) ^ K) := by
  obtain ⟨hQ, _, _, _, hraw, _, _⟩ := sourceCoverParameter_bounds dim Kraw (pNum := pNum)
    (Qraw := Qraw) (F := F) (G := G) hP
  apply Real.exp_le_exp.mpr
  apply hraw.trans
  have hbase : 1 ≤ sourceCoverParameter dim Kraw P pNum Qraw F G + K :=
    hQ.trans (le_add_of_nonneg_right (Nat.cast_nonneg K))
  apply (le_add_of_nonneg_right (Nat.cast_nonneg K)).trans
  simpa only [pow_one] using pow_le_pow_right₀ hbase hK

theorem sourceCoverParameter_mono (dim Kraw : ℕ)
    {P pNum Qraw F G P' pNum' Qraw' F' G' : ℝ}
    (_hP : 0 ≤ P) (hpNum : 0 ≤ pNum) (hQraw : 0 ≤ Qraw) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hPP : P ≤ P') (hpp : pNum ≤ pNum') (hqq : Qraw ≤ Qraw') (hff : F ≤ F') (hgg : G ≤ G') :
    sourceCoverParameter dim Kraw P pNum Qraw F G ≤
      sourceCoverParameter dim Kraw P' pNum' Qraw' F' G' := by
  unfold sourceCoverParameter
  gcongr

theorem exists_sourceCoverParameter_bound (dim Kraw : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {P pNum Qraw F G : ℝ},
      0 ≤ P → 0 ≤ pNum → 0 ≤ Qraw → 0 ≤ F → 0 ≤ G →
      sourceCoverParameter dim Kraw P pNum Qraw F G ≤ (P + pNum + Qraw + F + G + a) ^ a := by
  let poly : Polynomial ℕ := sourceCoverParameter dim Kraw
    Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro P pNum Qraw F G hP hpNum hQraw hF hG
  have hm := sourceCoverParameter_mono dim Kraw hP hpNum hQraw hF hG
    (show P ≤ P + pNum + Qraw + F + G by linarith)
    (show pNum ≤ P + pNum + Qraw + F + G by linarith)
    (show Qraw ≤ P + pNum + Qraw + F + G by linarith)
    (show F ≤ P + pNum + Qraw + F + G by linarith)
    (show G ≤ P + pNum + Qraw + F + G by linarith)
  apply hm.trans
  simpa [poly, sourceCoverParameter, Polynomial.eval₂_pow] using
    hbound (P + pNum + Qraw + F + G) (by positivity)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

section Parameter

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedCommonCoverParameter (dim A Kraw : ℕ) (p c P e E : ℝ) : ℝ :=
  let Eraw := E + 1 + 4
  let Esite := allocatedOriginalCoverAccuracy P (E + 1)
  let D := allocatedComparisonDimension m p
  let pNum := allocatedCommonScaleNumeric m p c P Eraw
  let p₁ := allocatedCommonRefinedSourceLog m p c P e Eraw Esite
  let w := allocatedSiteKernelMaskLog m P
  let v := allocatedIdealProfileLog m p₁ e
  let error := allocatedReferenceIdealError m D P Eraw
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  let gainLog := allocatedProfileGainLog m D P w
  let Pbase := allocatedIdealSourceBudget m D pNum e w error
  let lateLog := allocatedSpatialLateLog (G := G) B Pbase Pbase
  let F := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
  let Qraw := allocatedSourceSamplingBudget m dim A Pbase (E + 1) lateLog F
  sourceCoverParameter dim Kraw P pNum Qraw
    (allocatedSiteErrorFourierOutput m p₁ w v)
    (allocatedOriginalGeometryLog m P p₁ w v (E + 1))

end Parameter

theorem exists_allocatedCommonCoverThreshold_bound (m dim A Kraw Ksite : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ b, Fintype (B b)] {p c P e E : ℝ},
        0 ≤ p → 0 ≤ c → 0 ≤ P → 0 ≤ e → 0 ≤ E →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (allocatedCommonCoverParameter (G := G) B dim A Kraw p c P e E + Ksite) ^ Ksite ≤
          (p + c + P + e + E + a) ^ a := by
  obtain ⟨b₀, _, hEarly⟩ := exists_allocatedCommonCoverEarlyLog_bound m
  obtain ⟨bBase, _, hBase⟩ := exists_allocatedIdealSourceBudget_bound m
  obtain ⟨bF, _, hFourier⟩ := exists_allocatedActualProfileFourier_bound m
  obtain ⟨bLate, _, hLate⟩ := exists_allocatedSpatialLateLog_bound m
  obtain ⟨bRaw, _, hRaw⟩ := exists_allocatedSourceSamplingBudget_bound m dim A
  obtain ⟨bRef, _, hRef⟩ := exists_allocatedCommonRefinedSourceLog_bound m
  obtain ⟨bGeom, _, hGeom⟩ := exists_allocatedOriginalGeometryLog_bound m
  obtain ⟨bSite, _, hSite⟩ := exists_allocatedSiteFourier_total_bound m
  let qPoly : Polynomial ℕ := (Polynomial.X + Polynomial.C b₀) ^ b₀
  let basePoly := qPoly + (5 * qPoly + Polynomial.C bBase) ^ bBase
  let fPoly := (5 * basePoly + Polynomial.C bF) ^ bF
  let latePoly := (basePoly + Polynomial.C bLate) ^ bLate
  let rawPoly := (basePoly + qPoly + latePoly + fPoly + Polynomial.C bRaw) ^ bRaw
  let refPoly := (6 * qPoly + Polynomial.C bRef) ^ bRef
  let vPoly := allocatedIdealProfileLog m refPoly qPoly
  let geomPoly := (3 * qPoly + refPoly + vPoly + Polynomial.C bGeom) ^ bGeom
  let sitePoly := (refPoly + qPoly + vPoly + Polynomial.C bSite) ^ bSite
  let poly := (sourceCoverParameter dim Kraw qPoly qPoly rawPoly sitePoly geomPoly + Ksite) ^ Ksite
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ p c P e E hp hc hP he hE hvars
  let q := (p + c + P + e + E + b₀) ^ b₀
  let base := q + (5 * q + bBase) ^ bBase
  let fBound := (5 * base + bF) ^ bF
  let lateBound := (base + bLate) ^ bLate
  let rawBound := (base + q + lateBound + fBound + bRaw) ^ bRaw
  let refBound := (6 * q + bRef) ^ bRef
  let vBound := allocatedIdealProfileLog m refBound q
  let geomBound := (3 * q + refBound + vBound + bGeom) ^ bGeom
  let siteBound := (refBound + q + vBound + bSite) ^ bSite
  let D := allocatedComparisonDimension m p
  let Eraw := E + 1 + 4
  let Esite := allocatedOriginalCoverAccuracy P (E + 1)
  let pNum := allocatedCommonScaleNumeric m p c P Eraw
  let w := allocatedSiteKernelMaskLog m P
  let error := allocatedReferenceIdealError m D P Eraw
  let gainLog := allocatedProfileGainLog m D P w
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  let Pbase := allocatedIdealSourceBudget m D pNum e w error
  let lateLog := allocatedSpatialLateLog (G := G) B Pbase Pbase
  let F := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
  let Qraw := allocatedSourceSamplingBudget m dim A Pbase (E + 1) lateLog F
  let p₁ := allocatedCommonRefinedSourceLog m p c P e Eraw Esite
  let v := allocatedIdealProfileLog m p₁ e
  have hEarlyQ : allocatedCommonCoverEarlyLog m p c P e E ≤ q := hEarly hp hc hP he hE
  obtain ⟨hq1, hpq, hcq, hPq, heq, hEq, hDq, hNumq, hwq, hErrorq, hGainq, hSiteq⟩ :=
    allocatedCommonCoverEarlyLog_bounds m hp hc hP he hE
  replace hq1 := hq1.trans hEarlyQ
  replace hpq := hpq.trans hEarlyQ
  replace hcq := hcq.trans hEarlyQ
  replace hPq := hPq.trans hEarlyQ
  replace heq := heq.trans hEarlyQ
  replace hEq := hEq.trans hEarlyQ
  replace hDq := hDq.trans hEarlyQ
  replace hNumq := hNumq.trans hEarlyQ
  replace hwq := hwq.trans hEarlyQ
  replace hErrorq := hErrorq.trans hEarlyQ
  replace hGainq := hGainq.trans hEarlyQ
  replace hSiteq := hSiteq.trans hEarlyQ
  have hq : 0 ≤ q := zero_le_one.trans hq1
  have hD : 0 ≤ D := (allocatedComparisonDimension_bounds m hp).1
  have hEraw : 0 ≤ Eraw := by dsimp [Eraw]; linarith
  have hEsite : 0 ≤ Esite := by
    have h := coefficientErrorSpatialLog_nonneg hP
    dsimp [Esite, allocatedOriginalCoverAccuracy]
    linarith
  have hNum : 0 ≤ pNum := (allocatedCommonScaleNumeric_bounds m hp hc hP hEraw).1
  have hw : 0 ≤ w := allocatedSiteKernelMaskLog_nonneg m hP
  have hError : 0 ≤ error := allocatedReferenceIdealError_nonneg m hD hP hEraw
  have hGain : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hD hP hw
  have hBaseData := allocatedIdealSourceBudget_bounds m hD hNum he hw hError
  have hPbase : 0 ≤ Pbase := zero_le_one.trans hBaseData.1
  have hLength : 0 ≤ lengthLog := by
    have h := allocatedIdealScaleInput_bounds m hD hNum he hw hError
    exact h.2.1.trans h.2.2.2.2.2
  have hBaseBound : Pbase ≤ base := by
    have h := hBase hD hNum he hw hError
    have hs : D + pNum + e + w + error ≤ 5 * q := by linarith
    exact (h.trans (pow_le_pow_left₀ (by positivity) (add_le_add hs le_rfl) bBase)).trans
      (le_add_of_nonneg_left hq)
  have hqBase : q ≤ base := le_add_of_nonneg_right (by positivity)
  have hbase : 0 ≤ base := hq.trans hqBase
  have hLengthBase : lengthLog ≤ base := hBaseData.2.2.2.1.trans hBaseBound
  have hF : 0 ≤ F := allocatedActualProfileFourier_nonneg m hD hNum he hGain hLength
  have hFBound : F ≤ fBound := by
    have h := hFourier hD hNum he hGain hLength
    have hs : D + pNum + e + gainLog + lengthLog ≤ 5 * base := by linarith
    exact h.trans (pow_le_pow_left₀ (by positivity) (add_le_add hs le_rfl) bF)
  have hLate0 : 0 ≤ lateLog := allocatedSpatialLateLog_nonneg B hPbase hPbase
  have hLateBound : lateLog ≤ lateBound :=
    hLate B hPbase hPbase hBaseBound hBaseBound (hvars.trans (hpq.trans hqBase))
  have hRaw0 : 0 ≤ Qraw := zero_le_one.trans
    (allocatedSourceSamplingBudget_bounds m dim A hPbase (by linarith) hLate0 hF).1
  have hRawBound : Qraw ≤ rawBound := by
    have h := hRaw hPbase (show 0 ≤ E + 1 by linarith) hLate0 hF
    have hs : Pbase + (E + 1) + lateLog + F ≤ base + q + lateBound + fBound := by linarith
    exact h.trans (pow_le_pow_left₀ (by positivity) (add_le_add hs le_rfl) bRaw)
  have hRef0 : 0 ≤ p₁ := (allocatedCommonRefinedSourceLog_bounds m hp hc hP he hEraw hEsite).1
  have hRefBound : p₁ ≤ refBound := by
    have h := hRef hp hc hP he hEraw hEsite
    have hs : p + c + P + e + Eraw + Esite ≤ 6 * q := by dsimp only [Eraw, Esite]; linarith
    exact h.trans (pow_le_pow_left₀ (by positivity) (add_le_add hs le_rfl) bRef)
  have hv : 0 ≤ v := allocatedIdealProfileLog_nonneg m hRef0 he
  have hvBound : v ≤ vBound := by
    have hdim := allocatedComparisonDimension_mono m hRef0 hRefBound
    have hdim0 := (allocatedComparisonDimension_bounds m hRef0).1
    dsimp only [v, vBound, allocatedIdealProfileLog]
    exact mul_le_mul hdim (add_le_add hRefBound heq) (add_nonneg hRef0 he)
      (hdim0.trans hdim)
  have hGeom0 := allocatedOriginalGeometryLog_nonneg m hP hRef0 hw hv (show 0 ≤ E + 1 by linarith)
  have hGeomBound : allocatedOriginalGeometryLog m P p₁ w v (E + 1) ≤ geomBound := by
    have h := hGeom hP hRef0 hw hv (show 0 ≤ E + 1 by linarith)
    have hs : P + p₁ + w + v + (E + 1) ≤ 3 * q + refBound + vBound := by linarith
    exact h.trans (pow_le_pow_left₀ (by positivity) (add_le_add hs le_rfl) bGeom)
  have hSite0 : 0 ≤ allocatedSiteErrorFourierOutput m p₁ w v :=
    hRef0.trans (allocatedSiteErrorFourier_budgets m hRef0 hw hv).2.2.2.2.1
  have hSiteBound : allocatedSiteErrorFourierOutput m p₁ w v ≤ siteBound := by
    have h := hSite hRef0 hw hv
    have hs : p₁ + w + v ≤ refBound + q + vBound := by linarith
    exact h.trans (pow_le_pow_left₀ (by positivity) (add_le_add hs le_rfl) bSite)
  have hParameter : allocatedCommonCoverParameter (G := G) B dim A Kraw p c P e E ≤
      sourceCoverParameter dim Kraw q q rawBound siteBound geomBound :=
    sourceCoverParameter_mono dim Kraw hP hNum hRaw0 hSite0 hGeom0
      hPq hNumq hRawBound hSiteBound hGeomBound
  have hParameter0 : 0 ≤ allocatedCommonCoverParameter (G := G) B dim A Kraw p c P e E :=
    zero_le_one.trans (sourceCoverParameter_bounds dim Kraw (pNum := pNum) (Qraw := Qraw)
      (F := allocatedSiteErrorFourierOutput m p₁ w v)
      (G := allocatedOriginalGeometryLog m P p₁ w v (E + 1)) hP).1
  apply (pow_le_pow_left₀ (add_nonneg hParameter0 (Nat.cast_nonneg _))
    (add_le_add hParameter le_rfl) Ksite).trans
  simpa [poly, qPoly, basePoly, fPoly, latePoly, rawPoly, refPoly, vPoly, geomPoly, sitePoly,
    q, base, fBound, lateBound, rawBound, refBound, vBound, geomBound, siteBound,
    sourceCoverParameter, allocatedIdealProfileLog, allocatedComparisonDimension,
    Polynomial.eval₂_pow] using hpoly (p + c + P + e + E) (by positivity)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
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

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedResidueSiteWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_original_exponential_comparison_mesh
    {p₁ w v E Psp : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hPsp : 0 ≤ Psp) (hdimSp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hGsp : (Fintype.card G : ℝ) ≤ Psp) (hXsp : (Fintype.card X : ℝ) ≤ Psp)
    (hperiodSp : (modulus : ℝ) ≤ Real.exp (Psp ^ 2))
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v (allocatedOriginalCoverAccuracy Psp E))
    (hEbudget : allocatedOriginalCoverAccuracy Psp E + 4 ≤ p₁) :
  let shiftSize := allocatedOriginalCoverMesh m Psp p₁ w v E
  ∀ (mesh : ℝ), 0 < mesh → mesh ≤ shiftSize →
  ∀ {K : ℕ}, 2 ≤ K → AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    (_hgeometry : allocatedOriginalGeometryLog m Psp p₁ w v E ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W) (D : ℝ), D ≤ Real.exp Psp → W ≤ D * S.value →
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    ∀ (M : ℕ) (hM : 0 < M), (M : ℝ) ≤ Real.exp Psp →
    ∀ (selection : Fin dim ↪ G) (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z → Z⁻¹ ≤ 2 →
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y modulus f z : ℂ)
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    ‖(law.complexMean (allocatedResidueWeightedProfileTerm (τ := ρ) (ξ := ξ)
        B U b S x X hM selection hx modulus stride longReference N hW mesh base cells point test profile) -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v)))) / (Z : ℂ)‖ ≤
      Real.exp (-E) := by
  intro shiftSize mesh hmeshPos hmeshLe K hK hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget hgeometry _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW D hD hWD H point law target reference
    base cells ξ hξ V₀ hZ₀ M hM hMP selection hx hroot hspatial
    longReference href test htest Z hZ hZi profile reconstruct weight
  have hmesh := allocatedOriginalCoverMesh_spec m hPsp hp₁ hw hv hE
  have hN (t : X) : 0 < N t := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  have hH (t : X) : 0 < H t :=
    (trimmedSpatial_scales_pos hW hρ N stride t (hN t) (hs t)).1
  have hgeom := allocatedOriginalCover_geometry m (Fintype.card (LayerSamplerVariables G I n B))
    N stride hPsp hp₁ hw hv hE hgeometry hK hvars (Nat.cast_nonneg S.value) hS₁
    hρ hρP hs (fun t => (hstride t).trans hSP) hsize₁
  have hentry : allocatedPhysicalEntryBudget B U b S (fun _ => 0) =
      1 + ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 1) * S.value := by
    simp only [allocatedPhysicalEntryBudget, allocatedPhysicalRootBudget, Int.cast_zero,
      abs_zero, Finset.sum_const_zero, zero_add]
    ring
  have hshiftSize (t : X) : Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ shiftSize * H t := by
    simpa only [hentry, Fintype.card_option, Nat.cast_add, Nat.cast_one] using (hgeom t).1
  have hscale (t : X) : 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t := (hgeom t).2
  have hmesh1 : shiftSize ≤ 1 := by linarith [hmesh.2.1]
  have hrows (t : X) : Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t := by
    have hsmall := mul_le_mul_of_nonneg_right hmesh1 (hH t).le
    nlinarith [hshiftSize t, hH t]
  have hnum := allocatedOriginalCover_error_bound_mesh m dim selection
    hPsp hp₁ hw hv hE hM hMP hperiodSp hdimSp hGsp hXsp
    (by exact_mod_cast S.positive) hW hD hWD hZ hZi mesh hmeshPos hmeshLe
  have hEcover : 0 ≤ allocatedOriginalCoverAccuracy Psp E := by
    have := coefficientErrorSpatialLog_nonneg hPsp
    unfold allocatedOriginalCoverAccuracy
    positivity
  have hprevious := allocated_original_bounded_comparison B U b hR hσ S stride hs modulus δ witnesses
    hWitness hp₁ hw hv hEcover hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hcomparison := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW
    base cells ξ hξ hZ₀ hrows hscale M hM selection hx mesh hmeshPos hroot hspatial
    (Real.toNNReal (1 + D)) hnum.1 hnum.2.1 shiftSize hmesh.1.le
    (show (3 + 2 * mesh) + 2 * shiftSize ≤ 4 by linarith [hmesh.2.1]) hshiftSize
    longReference href test htest Z hZ
  exact hcomparison.trans hnum.2.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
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

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedResidueSiteWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_original_ideal_exponential_comparison
    {p₁ w v e E Psp : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hPsp : 0 ≤ Psp) (hdimSp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hGsp : (Fintype.card G : ℝ) ≤ Psp) (hXsp : (Fintype.card X : ℝ) ≤ Psp)
    (hperiodSp : (modulus : ℝ) ≤ Real.exp (Psp ^ 2))
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v (allocatedOriginalCoverAccuracy Psp E))
    (hEbudget : allocatedOriginalCoverAccuracy Psp E + 4 ≤ p₁)
    (hmaskLog : allocatedSiteKernelMaskLog m Psp ≤ w)
    (hidealLog : allocatedIdealProfileLog m p₁ e ≤ v) :
  let shiftSize := allocatedOriginalCoverMesh m Psp p₁ w v E
  ∀ (mesh : ℝ), 0 < mesh → mesh ≤ shiftSize →
  ∀ {K : ℕ}, 2 ≤ K → AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) →
    ∀ (δideal : ℝ≥0), 0 < δideal → (δideal : ℝ)⁻¹ ≤ Real.exp e →
    (∀ j, (R j)⁻¹ ≤ Real.exp p₁) →
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets δideal
    ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    (_hgeometry : allocatedOriginalGeometryLog m Psp p₁ w v E ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W) (D : ℝ), D ≤ Real.exp Psp → W ≤ D * S.value →
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    ∀ (M : ℕ) (hM : 0 < M), (M : ℝ) ≤ Real.exp Psp →
    ∀ (selection : Fin dim ↪ G) (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z → Z⁻¹ ≤ 2 →
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    ‖allocatedWholeIdealReference (τ := ρ) (ξ := ξ)
        B U b hR hσ S x
        (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))
        X hM selection hx modulus stride longReference hb o bW d
        N hW mesh base cells (physicalCubeEuclideanSample U d p hmp) test Z δideal -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v))) / (Z : ℂ)‖ ≤
      Real.exp (-E) := by
  intro shiftSize mesh hmeshPos hmeshLe K hK hSampling δideal hδideal hδe hRi f
    x hb o Q _ bW d _ _ hperiod C V hC hV hCexp hVexp P₀ hP₀ hn hdim hbudget hgeometry
    _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ hS hSP hρ hρP hstride N hsize₁ hrank hR₁
    W hW D hD hWD H point law target reference base cells ξ hξ V₀ hZ₀ M hM hMP selection hx
    hroot hspatial longReference href test htest Z hZ hZi reconstruct weight
  let CM : ℝ≥0 := ⟨Real.exp (allocatedSiteKernelMaskLog m Psp), (Real.exp_pos _).le⟩
  let Cf : ℝ≥0 := ⟨Real.exp (allocatedIdealProfileLog m p₁ e), (Real.exp_pos _).le⟩
  have hCM : 1 ≤ (CM : ℝ) := Real.one_le_exp_iff.mpr (allocatedSiteKernelMaskLog_nonneg m hPsp)
  have hfb := allocatedPhysicalLongIdeal_primitive_bound B U b hR S rowSets hp₁ he
    (by simpa only [Fintype.card_fin] using hdimSmall) hvars hI hn₁ hRi δideal hδideal hδe
  have hrows (j : Fin m) (r : rowSets j) : r.val.card ≤ j.val + 1 :=
    (mem_boundedBooleanJetRows (j.val + 1) r.val).mp r.property
  have hqdim : Fintype.card (Fin dim) ≤ m + 1 := by simpa only [Fintype.card_fin] using hdimSmall
  have hprevious := allocated_original_exponential_comparison_mesh B U b hR hσ S stride hs modulus δ
    witnesses hWitness hp₁ hw hv hE hPsp hdimSp hGsp hXsp hperiodSp hdimSmall
    hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget mesh hmeshPos hmeshLe hK hSampling
  have hcomparison := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb
    (Real.exp_le_exp.mpr hmaskLog) (Real.exp_le_exp.mpr hidealLog)
    (fun y j z => ⟨(allocatedIntegerKernelMask_bound B U b S x rows hM selection hx hqdim
      (fun _ => Subtype.val_injective) hrows j _ _ z).1,
      allocatedIntegerKernelMask_le_exp B U b S x rows hM selection hx hqdim
        (fun _ => Subtype.val_injective) hrows hMP j _ _ z⟩)
    hperiod C V hC hV hCexp hVexp P₀ hP₀ hn hdim hbudget hgeometry _ _ _ μ _ _ ν _ _
    p hp hmp R₁ S₀ ρ hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW D hD hWD
    base cells ξ hξ hZ₀ M hM hMP selection hx hroot hspatial longReference href test htest Z hZ hZi
  rw [allocatedWholeIdealReference_full_rows B U b hR hσ S x X hM selection hx modulus stride
    longReference hb o bW d N hW mesh base cells test Z p hmp δideal]
  simpa only [allocatedWholeIdealReference, sub_div, f, allocatedPhysicalLongIdeal,
    law, V₀, H, weight, target, point, reconstruct, reference] using hcomparison

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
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

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedResidueSiteWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_original_source_exponential_comparison
    {p₁ w v e E Psp : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hPsp : 0 ≤ Psp) (hdimSp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hGsp : (Fintype.card G : ℝ) ≤ Psp) (hXsp : (Fintype.card X : ℝ) ≤ Psp)
    (hperiodSp : (modulus : ℝ) ≤ Real.exp (Psp ^ 2))
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v (allocatedOriginalCoverAccuracy Psp (E + 1)))
    (hEbudget : allocatedOriginalCoverAccuracy Psp (E + 1) + 4 ≤ p₁)
    (hmaskLog : allocatedSiteKernelMaskLog m Psp ≤ w)
    (hidealLog : allocatedIdealProfileLog m p₁ e ≤ v) :
  let shiftSize := allocatedOriginalCoverMesh m Psp p₁ w v (E + 1)
  ∀ (sourceMesh : ℝ), 0 < sourceMesh →
  let mesh := min sourceMesh shiftSize
  ∀ {K : ℕ}, 2 ≤ K → AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) →
    ∀ (δideal : ℝ≥0), 0 < δideal → (δideal : ℝ)⁻¹ ≤ Real.exp e →
    (∀ j, (R j)⁻¹ ≤ Real.exp p₁) →
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets δideal
    ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    (_hgeometry : allocatedOriginalGeometryLog m Psp p₁ w v (E + 1) ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W) (D : ℝ), D ≤ Real.exp Psp → W ≤ D * S.value →
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ) (hξ : 0 < ξ),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    ∀ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z),
    ∀ (M : ℕ) (hM : 0 < M), (M : ℝ) ≤ Real.exp Psp →
    ∀ (selection : Fin dim ↪ G) (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z → Z⁻¹ ≤ 2 →
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    let hN : ∀ t, 0 < N t := fun t => Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize t))
    ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hρ hξ
        base cells hmass test Z p hmp -
      allocatedWholeIdealReference (τ := ρ) (ξ := ξ)
        B U b hR hσ S x
        (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))
        X hM selection hx modulus stride longReference hb o bW d
        N hW mesh base cells (physicalCubeEuclideanSample U d p hmp) test Z δideal‖ ≤ Real.exp (-(E + 1)) →
    ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hρ hξ
        base cells hmass test Z p hmp -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v))) / (Z : ℂ)‖ ≤
      Real.exp (-E) := by
  intro shiftSize sourceMesh hsourceMesh mesh K hK hSampling δideal hδideal hδe hRi f
    x hb o Q _ bW d _ _ hperiod C V hC hV hCexp hVexp P₀ hP₀ hn hdim hbudget hgeometry
    _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ hS hSP hρ hρP hstride N hsize hrank hR₁
    W hW D hD hWD H point law target reference base cells ξ hξ V₀ hmass M hM hMP selection hx
    hroot hspatial longReference href test htest Z hZ hZi reconstruct weight hN hsource
  have hshift := (allocatedOriginalCoverMesh_spec m hPsp hp₁ hw hv (by linarith : 0 ≤ E + 1)).1
  have hmesh : 0 < mesh := lt_min hsourceMesh hshift
  have hmeshLe : mesh ≤ shiftSize := min_le_right _ _
  have hprevious := allocated_original_ideal_exponential_comparison B U b hR hσ S stride hs modulus δ
    witnesses hWitness hp₁ hw hv he (by linarith : 0 ≤ E + 1) hPsp hdimSp hGsp hXsp hperiodSp hdimSmall
    hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget hmaskLog hidealLog
    mesh hmesh hmeshLe hK hSampling δideal hδideal hδe hRi
  have hcomparison := @hprevious x hb o Q _ bW d _ _ hperiod C V hC hV hCexp hVexp
    P₀ hP₀ hn hdim hbudget hgeometry _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize hrank hR₁ W hW D hD hWD
    base cells ξ hξ hmass M hM hMP selection hx hroot hspatial longReference href test htest Z hZ hZi
  have hsum : Real.exp (-(E + 1)) + Real.exp (-(E + 1)) ≤ Real.exp (-E) := by
    calc
      _ = 2 * Real.exp (-(E + 1)) := by ring
      _ ≤ Real.exp 1 * Real.exp (-(E + 1)) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hsource hcomparison)).trans hsum

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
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

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedResidueSiteWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

def AllocatedSourceCoverContract
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (p₁ w v e E Psp : ℝ) : Prop :=
  let shiftSize := allocatedOriginalCoverMesh m Psp p₁ w v (E + 1)
  ∀ (sourceMesh : ℝ), 0 < sourceMesh →
  let mesh := min sourceMesh shiftSize
  ∀ {K : ℕ}, 2 ≤ K → AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) →
    ∀ (δideal : ℝ≥0), 0 < δideal → (δideal : ℝ)⁻¹ ≤ Real.exp e →
    (∀ j, (R j)⁻¹ ≤ Real.exp p₁) →
    let f := allocatedPhysicalLongIdeal B U b hR S rowSets δideal
    ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    (_hgeometry : allocatedOriginalGeometryLog m Psp p₁ w v (E + 1) ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W) (D : ℝ), D ≤ Real.exp Psp → W ≤ D * S.value →
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d f witnesses
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ) (hξ : 0 < ξ),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    ∀ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z),
    ∀ (M : ℕ) (hM : 0 < M), (M : ℝ) ≤ Real.exp Psp →
    ∀ (selection : Fin dim ↪ G) (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x),
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (longReference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
        (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus stride)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
        (allocatedPrincipalSides B U b S)),
    (∀ u r, principalResidueLabel refined (longReference u r) = r) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z → Z⁻¹ ≤ 2 →
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    let hN : ∀ t, 0 < N t := fun t => Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize t))
    ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hρ hξ
        base cells hmass test Z p hmp -
      allocatedWholeIdealReference (τ := ρ) (ξ := ξ)
        B U b hR hσ S x
        (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))
        X hM selection hx modulus stride longReference hb o bW d
        N hW mesh base cells (physicalCubeEuclideanSample U d p hmp) test Z δideal‖ ≤ Real.exp (-(E + 1)) →
    ‖allocatedOriginalTupleSource B U b hR hσ S x X stride hb o N hN hW hρ hξ
        base cells hmass test Z p hmp -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v))) / (Z : ℂ)‖ ≤
      Real.exp (-E)

include hWitness hs in
theorem allocatedSourceCoverContract_of_sampling
    {p₁ w v e E Psp : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hPsp : 0 ≤ Psp) (hdimSp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (hGsp : (Fintype.card G : ℝ) ≤ Psp) (hXsp : (Fintype.card X : ℝ) ≤ Psp)
    (hperiodSp : (modulus : ℝ) ≤ Real.exp (Psp ^ 2))
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v (allocatedOriginalCoverAccuracy Psp (E + 1)))
    (hEbudget : allocatedOriginalCoverAccuracy Psp (E + 1) + 4 ≤ p₁)
    (hmaskLog : allocatedSiteKernelMaskLog m Psp ≤ w)
    (hidealLog : allocatedIdealProfileLog m p₁ e ≤ v)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))) :
    AllocatedSourceCoverContract.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S stride modulus witnesses o p₁ w v e E Psp := by
  have hprevious := allocated_original_source_exponential_comparison B U b hR hσ S stride hs modulus δ
    witnesses hWitness hp₁ hw hv he hE hPsp hdimSp hGsp hXsp hperiodSp hdimSmall
    hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget hmaskLog hidealLog
  unfold AllocatedSourceCoverContract
  intro shiftSize sourceMesh hsourceMesh mesh K hK hSampling δideal hδideal hδe hRi f x hb Q instQ
  exact @hprevious sourceMesh hsourceMesh K hK (@hSampling) δideal hδideal hδe hRi x hb o Q instQ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {p c P e Eraw E : ℝ}

local notation "Esite" => allocatedOriginalCoverAccuracy P (E + 1)
local notation "cutoff" => allocatedRefinedPeriodCutoff m P
local notation "cutoffLog" => allocatedRefinedPeriodLog m P + 1
local notation "S" => allocatedCommonScale (G := G) B U b hR hσ p c P e Eraw
local notation "sourceParameter" => allocatedCommonRefinedSourceLog m p c P e Eraw Esite
local notation "maskLog" => allocatedSiteKernelMaskLog m P
local notation "profileLog" => allocatedIdealProfileLog m sourceParameter e
local notation "scalarEnvelope" => canonicalScalarSourceEnvelope m cutoff
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "sitePeriods" => (fun a : activeAxes =>
  (allocatedPositiveSitePeriod B (Fin dim) U b hR S (Subtype.val a) : ℕ))
local notation "δ" => allocatedSitePrimitiveTolerance m sourceParameter maskLog profileLog Esite
local notation "Λ" => allocatedSiteSpectrumLog m sourceParameter maskLog profileLog Esite
local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ

local notation "siteLip" => (NNReal.mk (Real.exp (1 + 6 * Λ + 12)) (Real.exp_nonneg _) + 4 : ℝ≥0)
local notation "coefficientCap" => (fun a : activeAxes =>
  allocatedGridPointCap B scalarEnvelope (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))) *
    Real.exp (Fintype.card (Finset (Fin dim)) * (4 * Λ + 8) + Λ))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

set_option maxHeartbeats 610000 in
theorem exists_original_common_source_cover
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hP : 0 ≤ P) (he : 0 ≤ e)
    (hEraw : 0 ≤ Eraw) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1) (hmP : ((m + 2 : ℕ) : ℝ) ≤ P) (hpP : p ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hR1 : ∀ j, R j ≤ 1)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp c) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp c)
    (hBlocks : ∀ j i, siteSpectrumBlockCount m ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    ∃ witnesses : (q : AllocatedRefinedPeriodIndex m P) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val,
      (∀ q r, allocatedActiveSiteBounds B U b S rowSets scalarEnvelope pointTolerance Λ
        sitePeriods (witnesses q r).expansion) ∧
      (∀ q r, AllocatedResidueSiteSampling.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S (q.val : ℕ) (witnesses q r) δ) ∧
      AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,0}
        B U b hR hσ S (fun q : AllocatedRefinedPeriodIndex m P => (q.val : ℕ))
        witnesses siteLip coefficientCap ∧
      ∀ (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
        {X : Type uX} [Fintype X] [DecidableEq X] {M modulus : ℕ}
        (hM : (M : ℝ) ≤ Real.exp P) (hmodulus : modulus ≤ M ^ (m + 1))
        (hX : (Fintype.card X : ℝ) ≤ P) (hmodulusPos : 0 < modulus)
        (stride : X → ℕ) (hs : ∀ t, 0 < stride t)
        (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P),
      let index := allocatedRefinedPeriodIndex m hP hM hmodulus hX hmodulusPos stride hs hstride
      let _ : NeZero modulus := ⟨hmodulusPos.ne'⟩
      let _ : NeZero (residueRefinedPeriod modulus stride) :=
        ⟨(residueRefinedPeriod_pos hmodulusPos stride hs).ne'⟩
      AllocatedSourceCoverContract.{uG,uI,uB,uJ,uQ,uX}
        B U b hR hσ S stride modulus (witnesses index) o sourceParameter maskLog profileLog e E P := by
  have hEsite : 0 ≤ Esite := by
    have hsp := coefficientErrorSpatialLog_nonneg hP
    unfold allocatedOriginalCoverAccuracy
    linarith
  obtain ⟨hp₁, hpSource, htwoP, _, _, hEbudget, hcutoffSource, _, _, _, _⟩ :=
    allocatedCommonRefinedSourceLog_bounds m hp hc hP he hEraw hEsite
  have hw := allocatedSiteKernelMaskLog_nonneg m hP
  have hv := allocatedIdealProfileLog_nonneg m hp₁ he
  obtain ⟨witnesses, hBounds, hSampling, hCover⟩ :=
    exists_original_common_pointwise_cover.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ hp hc hP he hEraw hEsite hw hv hdimSmall hvars hI hn hR1 hBlocks
  refine ⟨witnesses, hBounds, hSampling, hCover, ?_⟩
  intro o X _ _ M modulus hM hmodulus hX hmodulusPos stride hs hstride index _ _
  have hJ (j : Fin m) : (Fintype.card (J j) : ℝ) ≤ sourceParameter := by
    rw [← allocatedAmbientDimension_eq U b o j, Nat.cast_add]
    linarith [hI j, hn j]
  have hdimSp : ((dim + 1 : ℕ) : ℝ) ≤ P := by
    apply le_trans _ hmP
    exact_mod_cast (show dim + 1 ≤ m + 2 by omega)
  have hGsp : (Fintype.card G : ℝ) ≤ P :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans (hvars.trans hpP)
  have hperiodSp : (modulus : ℝ) ≤ Real.exp (P ^ 2) := by
    have hmOne : ((m + 1 : ℕ) : ℝ) ≤ P := by
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ m + 2)
      exact hcast.trans hmP
    calc
      _ ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hmodulus
      _ ≤ (Real.exp P) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = Real.exp ((m + 1 : ℕ) * P) := (Real.exp_nat_mul P (m + 1)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_right hmOne hP)
  have hqM : residueRefinedPeriod modulus stride ≤ cutoff ^ (m + 1) :=
    allocatedRefinedPeriodIndex_power m hP index
  have hM₀ : (cutoff : ℝ) ≤ Real.exp sourceParameter :=
    (allocatedRefinedPeriodCutoff_bounds m hP).2.trans (Real.exp_le_exp.mpr hcutoffSource)
  have hS₁ : ((LayerSamplerScale.value S) : ℝ) ≤ Real.exp sourceParameter :=
    original_common_period_scale_upper B U b hR hσ hp hc hP he hEraw hEsite
      hdimSmall hvars hI hn hRi hσi
  exact allocatedSourceCoverContract_of_sampling B U b hR hσ S stride hs modulus δ
    (witnesses index) (hSampling index) hp₁ hw hv he hE hP hdimSp hGsp hX hperiodSp hdimSmall
    (hvars.trans hpSource) (fun j => (hI j).trans hpSource) (fun j => (hn j).trans hpSource)
    hJ cutoff hqM hM₀ hS₁ le_rfl hEbudget le_rfl le_rfl o

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "fullRows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

def AllocatedRawCoverData (Psp E e pNum Pbase Qraw p₁ : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val) : Prop :=
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m p₁ e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m p₁ w v)
    (allocatedOriginalGeometryLog m Psp p₁ w v (E + 1))
  ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1) (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp),
  ∃ (d : ℕ) (hd : 0 < d),
    let : NeZero d := ⟨hd.ne'⟩
    (d : ℝ) ≤ Real.exp ((Pbase + A) ^ A) ∧
  ∀ (modulus : ℕ) (hmodulus : 0 < modulus),
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    ∀ (hmodulusSize : modulus ≤ Mk ^ (m + 1))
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
    {Kcov : Fin m → Type uQ} [∀ j, Fintype (Kcov j)]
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
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μsmall : Measure (CoefficientTorus (K := Fin dim) U)) [μsmall.IsAddLeftInvariant] [IsProbabilityMeasure μsmall]
    {X : Type uX} [Fintype X] [DecidableEq X]
    (hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (q : X → ℕ) (hq : ∀ t, 0 < q t) (hqPsp : ∀ t, (q t : ℝ) ≤ Real.exp Psp),
    let refined := residueRefinedPeriod modulus q
    let index := allocatedRefinedPeriodIndex m hP hMkPsp hmodulusSize hXPsp hmodulus q hq hqPsp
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
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp ((E + 1) + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp ((E + 1) + 2)
    let sourceMesh := normalizedTupleRadius X selection Mk Psp ((E + 1) + 2) W / 4
    let mesh := min sourceMesh (allocatedOriginalCoverMesh m Psp p₁ w v (E + 1))
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (Z : ℝ) (_hZ : 1 / 2 ≤ Z),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let H := trimmedSpatialRootScale τ N q
    let point := physicalCubeRowSample U d fullRows poly hmem
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d
      (allocatedPhysicalLongIdeal B U b hR S rowSets δ) (witnesses index)
    let wholeReference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    let weight := allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hMk selection hx
      N hW mesh base cells (physicalCubeSiteTest test)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    ‖allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
        (physicalCubeSiteTest test) Z poly hmem -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight r a z * target r (point (reconstruct r a.val z))) / (Z : ℂ)‖ ≤
      Real.exp (-E)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "fullRows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

def AllocatedGenuineCoverData (Psp E e pNum Pbase Qraw p₁ : ℝ) (hP : 0 ≤ Psp)
    (δ : ℝ≥0) (A Kraw Ksite : ℕ)
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    (L : ℝ≥0) (Cc : activeAxes → ℝ) : Prop :=
  let w := allocatedSiteKernelMaskLog m Psp
  let v := allocatedIdealProfileLog m p₁ e
  let Pfinal := sourceCoverParameter dim Kraw Psp pNum Qraw
    (allocatedSiteErrorFourierOutput m p₁ w v)
    (allocatedOriginalGeometryLog m Psp p₁ w v (E + 1))
  ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1) (hMkPsp : (Mk : ℝ) ≤ Real.exp Psp),
  ∃ (d : ℕ) (hd : 0 < d),
    let : NeZero d := ⟨hd.ne'⟩
    (d : ℝ) ≤ Real.exp ((Pbase + A) ^ A) ∧
  ∀ (modulus : ℕ) (hmodulus : 0 < modulus),
    let : NeZero modulus := ⟨hmodulus.ne'⟩
    ∀ (hmodulusSize : modulus ≤ Mk ^ (m + 1))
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
    {Kcov : Fin m → Type uQ} [∀ j, Fintype (Kcov j)]
    (bW : ∀ j, Basis (Kcov j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B (Fin dim) Cinv 1 j)
    (Qsite : ℝ≥0)
    (_hQsite : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Qsite)
    (Kcap : ℝ≥0) (_hKcap : ∀ j, (R j)⁻¹ ≤ Kcap) (_hσ1 : ∀ j, σ j ≤ 1)
    (_hcoverSmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets Cinv j),
    ∃ g : (q : AllocatedRefinedPeriodIndex m Psp) →
        (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
        (∀ a, ((witnesses q r).expansion a).Term) →
        Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ q r k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Qsite) *
        (Kcap * ∑ j, C j * Fintype.card (J j)) * commonSitePeriod (witnesses q r).expansion k)
          (4 * commonSitePeriod (witnesses q r).expansion k)) (g q r k s) ∧
        ∀ z, ‖g q r k s z‖ ≤ 1) ∧
      (∀ q r, (∑ k, ‖coverSiteCoefficient (witnesses q r).expansion k‖) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
      (∀ q, allocatedResidueCoverCoefficientMass B U b S (q.val : ℕ) (witnesses q) ≤
        (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) ∧
    ∀
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μsmall : Measure (CoefficientTorus (K := Fin dim) U)) [μsmall.IsAddLeftInvariant] [IsProbabilityMeasure μsmall]
    {X : Type uX} [Fintype X] [DecidableEq X]
    (hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (q : X → ℕ) (hq : ∀ t, 0 < q t) (hqPsp : ∀ t, (q t : ℝ) ≤ Real.exp Psp),
    let refined := residueRefinedPeriod modulus q
    let index := allocatedRefinedPeriodIndex m hP hMkPsp hmodulusSize hXPsp hmodulus q hq hqPsp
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
    let ξ := normalizedTupleNarrowWidth X indices selection Mk Psp ((E + 1) + 2)
    let hξ := normalizedTupleNarrowWidth_pos X indices selection Mk Psp ((E + 1) + 2)
    let sourceMesh := normalizedTupleRadius X selection Mk Psp ((E + 1) + 2) W / 4
    let mesh := min sourceMesh (allocatedOriginalCoverMesh m Psp p₁ w v (E + 1))
    ∀ {τ : ℝ} (hτ : 0 < τ) (_hτP : 1 / τ ≤ Real.exp pNum)
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    (_hsize : ∀ t, Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ (N t : ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    {rank : ℝ}
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) rank (U j) (poly j))
    (_hRank : Real.exp ((Pfinal + Ksite) ^ Ksite) ≤ rank)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hcells : cells.Nonempty)
    (test : Finset (Fin dim) → (X → ℝ) → ℂ) (_htest : ∀ site v, ‖test site v‖ ≤ 1)
    (Z : ℝ) (_hZ : 1 / 2 ≤ Z),
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := indices) W τ ξ N
    let H := trimmedSpatialRootScale τ N q
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coverValue := allocatedSupportedIdealCoverValue B U b hR hσ S refined (witnesses index)
      hb o bW d (g index) δ x poly hmem
    let wholeReference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    let weight := allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hMk selection hx
      N hW mesh base cells (physicalCubeSiteTest test)
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V₀ z,
    ‖allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
        (physicalCubeSiteTest test) Z poly hmem -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
          ∑ z ∈ spatialWindow H 4, weight r a z * coverValue (reconstruct r a.val z) r) / (Z : ℂ)‖ ≤
      Real.exp (-E)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype activeAmbientAxisDecidableEq
attribute [local instance] ScalarSiteExpansion.termFinite

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) (Fin.val j + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : jets j → Finset (Fin dim)))
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "fullRows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))

local notation "activeAxes" => {a : {a // allocatedGridAxis (I := I) U b S.value a} //
  allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S

theorem allocatedGenuineCoverData_of_raw
    {Psp E e pNum Pbase Qraw p₁ : ℝ} (hP : 0 ≤ Psp)
    {δ : ℝ≥0} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A Kraw Ksite : ℕ}
    (witnesses : (q : AllocatedRefinedPeriodIndex m Psp) →
      (r : AllocatedPositiveResidue (dim := dim) B U b S (q.val : ℕ)) →
      AllocatedResidueSiteWitness (dim := dim) B U b S (q.val : ℕ) r.val)
    {L : ℝ≥0} {Cc : activeAxes → ℝ}
    (hraw : AllocatedRawCoverData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses)
    (hFamily : AllocatedPointwiseResidueCoverFamily.{uG,uI,uB,uJ,uQ,uX,0}
      B U b hR hσ S (fun q : AllocatedRefinedPeriodIndex m Psp => (q.val : ℕ)) witnesses L Cc) :
    AllocatedGenuineCoverData.{uG,uI,uB,uJ,uQ,uX}
      B U b hR hσ S Psp E e pNum Pbase Qraw p₁ hP δ A Kraw Ksite witnesses L Cc := by
  unfold AllocatedGenuineCoverData
  intro w v Pfinal x Mk hMk selection hx hqDim hMkPsp
  obtain ⟨d, hd, hdb, hraw⟩ := hraw x hMk selection hx hqDim hMkPsp
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro modulus hmodulus
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  intro _ hmodulusSize hspatialPeriod hcoefficientPeriod
  obtain ⟨s, hA, hinverse, hraw⟩ := hraw modulus hmodulus
    hmodulusSize hspatialPeriod hcoefficientPeriod
  refine ⟨s, hA, hinverse, ?_⟩
  intro block _ _ _ _ _ _ hb o Kcov _ bW C V hC hV hCp hVp Cinv hCinv hchart hsmall
    Qsite hQsite Kcap hKcap hσ1 hcoverSmall
  obtain ⟨g, hg, hcoeff, hmassCover, hvalue⟩ :=
    hFamily hb o bW d Qsite hQsite C hC Kcap hKcap hσ1 Cinv hCinv hchart hcoverSmall
  refine ⟨g, hg, hcoeff, hmassCover, ?_⟩
  intro μ _ _ ν _ _ _ _ _ μsmall _ _ X _ _ hXPsp q hq hqPsp refined index
  obtain ⟨hRefined, hdiv, hRefinedBound, hsize, reference, residue, href, hresidue, hraw⟩ :=
    hraw block hb o bW C V hC hV hCp hVp Cinv hCinv hchart hsmall μ ν μsmall hXPsp q hq hqPsp
  let : NeZero (residueRefinedPeriod modulus q) := ⟨hRefined.ne'⟩
  refine ⟨hRefined, hdiv, hRefinedBound, hsize, reference, residue, href, hresidue, ?_⟩
  intro W hW indices ξ hξ sourceMesh mesh τ hτ hτP N hN hsizeN poly hpoly hmem
    rank hrank hRank base cells hcells test htest Z hZ V₀ H law coverValue wholeReference reconstruct weight
  obtain ⟨hmass, hsource⟩ := hraw hτ hτP N hN hsizeN poly hpoly hmem hrank hRank base cells hcells test htest Z hZ
  refine ⟨hmass, ?_⟩
  have hpoint (input : X → (Unit ⊕ Fin dim) → ℤ)
      (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined) :
      allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d
        (allocatedPhysicalLongIdeal B U b hR S rowSets δ) (witnesses index) r
        (physicalCubeRowSample U d fullRows poly hmem input) = coverValue input r := by
    exact hvalue index δ hδ hδ1 x poly hpoly hmem input r
  have hfun :
      (fun r => ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
        ∑ z ∈ spatialWindow H 4, weight r a z *
          allocatedSupportedResidueSiteProfile B U b hR hσ S refined x hb o bW d
            (allocatedPhysicalLongIdeal B U b hR S rowSets δ) (witnesses index) r
            (physicalCubeRowSample U d fullRows poly hmem (reconstruct r a.val z))) =
      (fun r => ∑ a : cells, (selectedResidueCellWeight q cells V₀ a : ℂ) *
        ∑ z ∈ spatialWindow H 4, weight r a z * coverValue (reconstruct r a.val z) r) := by
    funext r
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg (fun z : ℂ => (selectedResidueCellWeight q cells V₀ a : ℂ) * z)
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg (fun t : ℂ => weight r a z * t) (hpoint (reconstruct r a.val z) r)
  have hmean := congrArg (fun f => (law.fiberLaw (principalResidueLabel refined)).complexMean f / (Z : ℂ)) hfun
  have hnorm := congrArg (fun z : ℂ =>
    ‖allocatedOriginalTupleSource B U b hR hσ S x X q hb o N hN hW hτ hξ base cells hmass
      (physicalCubeSiteTest test) Z poly hmem - z‖) hmean
  exact hnorm.symm.le.trans hsource

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedBufferedGridIdeal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {A V : Type*} [Fintype A] (e : A → ScalarSiteExpansion V)
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (r : ℝ≥0) (hr : 0 < r) (k : ∀ a, (e a).Term) (s : V)
variable (residue : ∀ a, ZMod ((e a).period (k a)))
variable (f : (LayerSamplerAxis I n → ℝ) → ℂ)

noncomputable def allocatedNormalizedGridIdealFactor (y : LayerSamplerAxis I n → ℝ) : ℂ :=
  (allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s residue y / 2) *
    bufferedCoordinateProjection (allocatedGridAxis (I := I) U b S.value) r hr f y

theorem allocatedNormalizedGridIdealFactor_bounds (hR : ∀ j, 0 < R j)
    {T C H K : A → ℝ} {L LI : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (C a) (H a) L (K a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (hf : ∀ y, ‖f y‖ ≤ 1)
    (hI : LipschitzWith LI (bufferedCoordinateProjection
      (allocatedGridAxis (I := I) U b S.value) r hr f)) :
    (∀ y, ‖allocatedNormalizedGridIdealFactor B U b S e selected r hr k s residue f y‖ ≤ 1) ∧
      LipschitzWith ((Fintype.card A * L) * Q + LI)
        (allocatedNormalizedGridIdealFactor B U b S e selected r hr k s residue f) := by
  have hg := allocatedFullGridSiteFactor_bounds B U b e selected hR he Q hQ k s residue
  have hgn (y : LayerSamplerAxis I n → ℝ) :
      ‖allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s residue y / 2‖ ≤ 1 :=
    complex_div_two_norm_le ((hg.1 y).trans (by norm_num))
  have hgL := lipschitz_complex_div_two
    (allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s residue)
    ((Fintype.card A * L) * Q) (hg.2.weaken (by nlinarith [show (0 : ℝ≥0) ≤ (Fintype.card A * L) * Q from zero_le]))
  have hin := bufferedCoordinateProjection_norm_le
    (allocatedGridAxis (I := I) U b S.value) r hr f hf
  refine ⟨fun y => ?_, ?_⟩
  · rw [allocatedNormalizedGridIdealFactor, norm_mul]
    exact (mul_le_mul (hgn y) (hin y) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · have hprod := lipschitz_mul_of_bounds _ _ hgL hI (Bf := 1) (Bg := 1) hgn hin
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa only [allocatedNormalizedGridIdealFactor, one_mul, add_comm] using hprod.dist_le_mul y z

theorem allocatedNormalizedGridIdealFactor_pre_lipschitz (hR : ∀ j, 0 < R j)
    {T C H K : A → ℝ} {L LI : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (C a) (H a) L (K a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (hf : ∀ y, ‖f y‖ ≤ 1)
    (hI : LipschitzWith LI (bufferedCoordinateProjection
      (allocatedGridAxis (I := I) U b S.value) r hr f))
    {D eL eQ eI : ℝ} (hD : 0 ≤ D) (heL : 0 ≤ eL) (heQ : 0 ≤ eQ) (heI : 0 ≤ eI)
    (hA : (Fintype.card A : ℝ) ≤ D) (hL : (L : ℝ) ≤ Real.exp eL)
    (hQexp : (Q : ℝ) ≤ Real.exp eQ) (hIexp : (LI : ℝ) ≤ Real.exp eI) :
    LipschitzWith ⟨Real.exp (D + eL + eQ + eI + 1), Real.exp_nonneg _⟩
      (allocatedNormalizedGridIdealFactor B U b S e selected r hr k s residue f) := by
  apply (allocatedNormalizedGridIdealFactor_bounds B U b S e selected r hr k s residue f
    hR he Q hQ hf hI).2.weaken
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
  have hcard : (Fintype.card A : ℝ) ≤ Real.exp D := hA.trans (by linarith [Real.add_one_le_exp D])
  have hgrid : (Fintype.card A : ℝ) * L * Q ≤ Real.exp (D + eL + eQ) := by
    calc
      _ ≤ (Real.exp D * Real.exp eL) * Real.exp eQ :=
        mul_le_mul (mul_le_mul hcard hL L.coe_nonneg (Real.exp_pos _).le)
          hQexp Q.coe_nonneg (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  have hsum : (Fintype.card A : ℝ) * L * Q + LI ≤ 2 * Real.exp (D + eL + eQ + eI) := by
    have hg : (Fintype.card A : ℝ) * L * Q ≤ Real.exp (D + eL + eQ + eI) :=
      hgrid.trans (Real.exp_le_exp.mpr (by linarith only [heI]))
    have hi : (LI : ℝ) ≤ Real.exp (D + eL + eQ + eI) :=
      hIexp.trans (Real.exp_le_exp.mpr (by linarith only [hD, heL, heQ]))
    linarith only [hg, hi]
  apply hsum.trans
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j a, coefficients (p j) a ∈ U j) (u : X → ℝ)

local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "base" => (fun w : MixedCoveredJetSource I single E n d =>
  fun j => mixedArrayRegroup (I j) (Fin (n j)) Unit ((Prod.fst w) j) ())

theorem physicalSingleSiteChart_base_matching
    (w : MixedCoveredJetSource I (fun _ : Fin m => Unit) E n d)
    (hw : chart w = physicalSingleSiteValue U d p hm u) (j : Fin m) :
    (QuotientAddGroup.mk (physicalEuclideanSitePoint U p hm u j) : euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
      normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j)
        (orthonormalMixedChart (o j) (base w j)) := by
  have h := congrArg (fun y : EuclideanJetLayers U (fun _ => Unit) =>
    quotientIntegerCover (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j))).toAddSubgroup d (y j ())) hw
  rw [physicalSingleSiteValue_projection] at h
  change quotientIntegerCover _ d (normalizedCoveredChart (euclideanSubspace (U j))
    (b j) (hb j) (bW j) d (mixedCoveredJetCoordinates U o d w j ())) = _ at h
  rw [normalizedCoveredChart_projection] at h
  exact h.symm

theorem allocatedNormalizedGridIdealFactor_physical
    (g : (((Σ j, J j) → UnitAddCircle) → ℂ))
    (hg : ∀ (u₀ : ∀ j, euclideanSubspace (U j)) (w₀ : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
      (∀ j, (QuotientAddGroup.mk (u₀ j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w₀ j))) →
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w₀ j)) i| ≤ 1 / 4) →
      g (fun a => ((((u₀ a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
          (fun a => ((w₀ (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
          (allocatedFullMixedSiteValue (R := R) U b w₀) / 2)
    (period : ℕ) (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (w : MixedCoveredJetSource I (fun _ : Fin m => Unit) E n d)
    (hw : w ∈ mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)))
    (hphysical : chart w = physicalSingleSiteValue U d p hm u) :
    g (fun a => (((eval u (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) *
      allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f
        (physicalSingleSiteValue U d p hm u) =
      (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0) *
        allocatedNormalizedGridIdealFactor B U b S e selected r hr k s
          (fun a => ((base w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a)))) f
          (allocatedFullMixedSiteValue (R := R) U b (base w)) := by
  have hmatch := physicalSingleSiteChart_base_matching U b o hb bW d p hm u w hphysical
  have hvalue := hg (physicalEuclideanSitePoint U p hm u) (base w) hmatch
    (fun j i => (hw j (Set.mem_univ j) () (Set.mem_univ ())).1 i)
  simp only [physicalEuclideanSitePoint_apply] at hvalue
  rw [hvalue, ← hphysical, allocatedMaskedSiteChartFactor_normalized B U b S o hb bW d r hr period label f w hw]
  simp only [allocatedNormalizedGridIdealFactor]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {A V : Type*} [Fintype A] (e : A → ScalarSiteExpansion V)
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (r : ℝ≥0) (hr : 0 < r) (k : ∀ a, (e a).Term) (s : V)
variable (residue : ∀ a, ZMod ((e a).period (k a)))
variable (f : (LayerSamplerAxis I n → ℝ) → ℂ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j a, coefficients (p j) a ∈ U j) (u : X → ℝ)

local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "base" => (fun w : MixedCoveredJetSource I single E n d =>
  fun j => mixedArrayRegroup (I j) (Fin (n j)) Unit ((Prod.fst w) j) ())

variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)

include hR hC hchart hbudget in
theorem allocatedNormalizedGridIdealFactor_smallBox
    (g : (((Σ j, J j) → UnitAddCircle) → ℂ))
    (hg : ∀ (u₀ : ∀ j, euclideanSubspace (U j)) (w₀ : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
      (∀ j, (QuotientAddGroup.mk (u₀ j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w₀ j))) →
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w₀ j)) i| ≤ 1 / 4) →
      g (fun a => ((((u₀ a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
          (fun a => ((w₀ (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
          (allocatedFullMixedSiteValue (R := R) U b w₀) / 2)
    (period : ℕ) (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (w : MixedCoveredJetSource I (fun _ : Fin m => Unit) E n d)
    (hw : w ∈ mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeSmallBox (J j)))
    (hphysical : chart w = physicalSingleSiteValue U d p hm u) :
    g (fun a => (((eval u (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) *
      allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f
        (physicalSingleSiteValue U d p hm u) =
      (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0) *
        allocatedNormalizedGridIdealFactor B U b S e selected r hr k s
          (fun a => ((base w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a)))) f
          (allocatedFullMixedSiteValue (R := R) U b (base w)) := by
  by_cases hbuf : bufferedCoordinateProjection (allocatedGridAxis (I := I) U b S.value)
      r hr f (allocatedFullMixedSiteValue (R := R) U b (base w)) = 0
  · have hmasked := allocatedMaskedSiteChartFactor_smallBox B U b S o hb bW d r hr period
      hR C hC hchart hbudget label f w hw
    rw [← hphysical, hmasked]
    simp only [allocatedNormalizedGridIdealFactor, hbuf, mul_zero]
  · have hquarter := allocatedBufferedMixedSiteFactor_nonzero_mem_quarter B U b S r hr f
      hR o d w hbuf C hC hchart hbudget
    exact allocatedNormalizedGridIdealFactor_physical B U b S e selected r hr k s f
      o hb bW d p hm u g hg period label w hquarter hphysical

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFullGridRefinedMixture
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "tuples" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  sides (allocatedPrincipalSides_pos B U b S)
local notation "tupleType" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides
local notation "vars" => LayerSamplerVariables G I n B

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (modulus refined : ℕ) (hdiv : modulus ∣ refined)
variable (hperiod : ∀ j : Fin m,
  integerScalarLattice {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)}
    (modulus : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1)
    (Subtype.val : {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)} →
      Finset (Fin dim))).mulVecLin.range)
variable (f : ((Σ a : {a : LayerSamplerAxis I n // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) ((Sigma.fst (Subtype.val a)).val + 1)}) → ℝ) → ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S refined) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S refined r.val)

local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)
local notation "target" => allocatedSupportedFullGridResidueProfile B U b hR hσ S refined x hb o bW d f witnesses
local notation "conditionalError" r => allocatedSelectedConditionalError (O := rowTypes)
  B U b hR hσ S x (rows) hb o bW d refined
  (AllocatedFullGridResidueWitness.representative (witnesses r))
  (AllocatedFullGridResidueWitness.positive (witnesses r))
  (fun _ => True) f
  (allocatedFullGridSelectedApproximation B U b S rowSets (AllocatedFullGridResidueWitness.expansion (witnesses r)))
  (allocatedFullGridNaturalVolume B U b S rowSets)

include hdiv hperiod f

theorem allocatedSupportedFullGridResidueProfile_refined_error
    (r : AllocatedPositiveResidue (dim := dim) B U b S refined) :
    (fun z => ((tuples).condition _ r.property).complexMean (fun y =>
      (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
        hb o bW d y modulus f z : ℂ)) - target r.val z) = conditionalError r := by
  simp_rw [allocatedWholeMaskedCoveredProfile_refine B U b S x (rows)
    hR hσ hb o bW d _ modulus refined hdiv hperiod f]
  exact allocatedSupportedFullGridResidueProfile_error B U b hR hσ S refined x hb o bW d f witnesses r

variable [NeZero refined]

theorem allocatedFullGridRefinedCover_reconstruction_error
    {X : Type*} [Fintype X]
    (reference : labels → tupleType)
    (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (base : X → ℤ)
    (residue : labels → ColumnResiduePattern (Option vars) X stride)
    (H : X → ℝ) (hH : ∀ t, 0 < H t)
    (hrows : ∀ t, Fintype.card (Option vars) * allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t)
    (hscale : ∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t)
    (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U rowTypes)
    (weight : labels → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ r v, v ∈ spatialWindow H 4 → ‖weight r v‖ ≤ C)
    (ε : labels → ℝ)
    (hsampled : ∀ r : AllocatedPositiveResidue (dim := dim) B U b S refined,
      let root := allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r.val)
      let dirs := allocatedPhysicalCubeDirections B U b S x (reference r.val)
      let a := boundedColumnResidueRepresentative stride (residue r.val)
      let cell := columnResiduePattern stride
        (standardPhysicalCubeFrame (physicalCubeRootDifferences root dirs 0 a))
      let V := referenceJetEnvelopeWidths (q := dim) stride H
      (0 < ∑' z, selectedResidueSmoothWeight stride {cell} V z) ∧
      selectedResidueDensityMass stride {cell} V (fun z =>
        ‖(conditionalError r) (point (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ ε r.val) :
    let reconstruct := fun r => physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r))
      (allocatedPhysicalCubeDirections B U b S x (reference r)) base
      (boundedColumnResidueRepresentative stride (residue r)) stride
    let factor := (3 / 2 : ℝ) ^ Fintype.card (Option (Fin dim) × X) *
      (∏ i, residueProfileWidth stride (referenceJetEnvelopeWidths (q := dim) stride H) i) /
      (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)
    ‖(tuples).complexMean (fun y => ∑ v ∈ spatialWindow H 4,
        weight (principalResidueLabel refined y) v *
          (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
            hb o bW d y modulus f (point (reconstruct (principalResidueLabel refined y) v)) : ℂ)) -
      ((tuples).fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ v ∈ spatialWindow H 4, weight r v * target r (point (reconstruct r v)))‖ ≤
      C * factor * ((tuples).fiberLaw (principalResidueLabel refined)).mean ε := by
  intro reconstruct factor
  apply physicalReconstruction_fiber_error (tuples) (principalResidueLabel refined) stride hs
    (fun r => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r))
    (fun r => allocatedPhysicalCubeDirections B U b S x (reference r)) (fun _ => base)
    residue H hH (fun r t i =>
      (allocatedPhysicalCube_coefficient_row_sum B U b S (fun _ => 0) x (reference r) i).trans (hrows t))
    hscale
    (fun y v => (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
      hb o bW d y modulus f (point v) : ℂ))
    (fun r v => target r (point v)) weight hC hw ε
  intro r hr
  let rr : AllocatedPositiveResidue (dim := dim) B U b S refined := ⟨r, hr⟩
  refine ⟨(hsampled rr).1, ?_⟩
  have he := allocatedSupportedFullGridResidueProfile_refined_error B U b hR hσ S x
    hb o bW d modulus refined hdiv hperiod f witnesses rr
  refine (le_of_eq ?_).trans (hsampled rr).2
  apply congrArg (selectedResidueDensityMass stride _ _)
  funext z
  exact congrArg norm (congrFun he (point (translatePhysicalCube base (standardPhysicalCubeOutput z))))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "rowTypes" => (fun j => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "tuples" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  sides (allocatedPrincipalSides_pos B U b S)
local notation "tupleType" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides
local notation "vars" => LayerSamplerVariables G I n B

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (modulus refined : ℕ) [NeZero refined] (hdiv : modulus ∣ refined)
variable (hperiod : ∀ j : Fin m,
  integerScalarLattice {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)}
    (modulus : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1)
    (Subtype.val : {s : Finset (Fin dim) // s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)} →
      Finset (Fin dim))).mulVecLin.range)
variable (f : ((Σ a : {a : LayerSamplerAxis I n // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ boundedBooleanJetRows (Fin dim) ((Sigma.fst (Subtype.val a)).val + 1)}) → ℝ) → ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S refined) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S refined r.val)

local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)
local notation "target" => allocatedSupportedFullGridResidueProfile B U b hR hσ S refined x hb o bW d f witnesses
local notation "conditionalError" r => allocatedSelectedConditionalError (O := rowTypes)
  B U b hR hσ S x (rows) hb o bW d refined
  (AllocatedFullGridResidueWitness.representative (witnesses r))
  (AllocatedFullGridResidueWitness.positive (witnesses r))
  (fun _ => True) f
  (allocatedFullGridSelectedApproximation B U b S rowSets (AllocatedFullGridResidueWitness.expansion (witnesses r)))
  (allocatedFullGridNaturalVolume B U b S rowSets)

include hdiv hperiod f

theorem allocatedFullGridRefinedCover_selected_reconstruction_error
    {X : Type*} [Fintype X]
    (reference : labels → tupleType)
    (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option vars) X stride))
    (V₀ : Option vars × X → ℝ) (hV₀ : ∀ z, 0 < V₀ z)
    (hZ₀ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z)
    (H : X → ℝ) (hH : ∀ t, 0 < H t)
    (T : X → ℝ) {W L : ℝ} (hL : L ≠ 0) (hRatio : ∀ t, H t = (1 + W) * T t)
    (hA : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) L i)
    (hrows : ∀ t, Fintype.card (Option vars) * allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t)
    (hscale : ∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t)
    (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U rowTypes)
    (weight : labels → cells → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)
    {C Z : ℝ} (hC : 0 ≤ C) (hZ : 0 < Z)
    (hw : ∀ r a v, v ∈ spatialWindow H 4 → ‖weight r a v‖ ≤
      C / (∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) L i))
    (ε : labels → ℝ)
    (hsampled : ∀ (a : cells) (r : AllocatedPositiveResidue (dim := dim) B U b S refined),
      let root := allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r.val)
      let dirs := allocatedPhysicalCubeDirections B U b S x (reference r.val)
      let cell := columnResiduePattern stride (standardPhysicalCubeFrame
        (physicalCubeRootDifferences root dirs 0 (boundedColumnResidueRepresentative stride a.val)))
      let V := referenceJetEnvelopeWidths (q := dim) stride H
      (0 < ∑' z, selectedResidueSmoothWeight stride {cell} V z) ∧
      selectedResidueDensityMass stride {cell} V (fun z =>
        ‖(conditionalError r) (point (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ ε r.val) :
    let reconstruct := fun r (a : cells) => physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r))
      (allocatedPhysicalCubeDirections B U b S x (reference r)) base
      (boundedColumnResidueRepresentative stride a.val) stride
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X
    ‖((tuples).complexMean (fun y => ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
        ∑ v ∈ spatialWindow H 4, weight (principalResidueLabel refined y) a v *
          (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
            hb o bW d y modulus f (point (reconstruct (principalResidueLabel refined y) a v)) : ℂ)) -
      ((tuples).fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a v)))) / (Z : ℂ)‖ ≤
      (C * factor * ((tuples).fiberLaw (principalResidueLabel refined)).mean ε) / Z := by
  intro reconstruct factor
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) L i
  let E := C * factor * ((tuples).fiberLaw (principalResidueLabel refined)).mean ε
  have hcancel : (C / A) * ((3 / 2 : ℝ) ^ Fintype.card (Option (Fin dim) × X) *
      (∏ i, residueProfileWidth stride (referenceJetEnvelopeWidths (q := dim) stride H) i) /
      (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) = C * factor := by
    rw [referenceJetEnvelope_anisotropic_volume stride hs H T hL hRatio]
    change (C / A) * (factor * A) = C * factor
    field_simp [show A ≠ 0 from hA.ne']
  have heach (a : cells) := (allocatedFullGridRefinedCover_reconstruction_error
    B U b hR hσ S x hb o bW d modulus refined hdiv hperiod f witnesses reference
    stride hs base (fun _ => a.val) H hH hrows hscale point
    (fun r => weight r a) (div_nonneg hC hA.le) (fun r => hw r a) ε (hsampled a)).trans_eq
      (congrArg (fun c => c * ((tuples).fiberLaw (principalResidueLabel refined)).mean ε) hcancel)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  apply div_le_div_of_nonneg_right _ hZ.le
  rw [(tuples).complexMean_sum, ((tuples).fiberLaw (principalResidueLabel refined)).complexMean_sum]
  simp_rw [FiniteProbabilityWeights.complexMean_mul_left]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ a : cells, ‖(selectedResidueCellWeight stride cells V₀ a : ℂ) *
        ((tuples).complexMean (fun y => ∑ v ∈ spatialWindow H 4,
          weight (principalResidueLabel refined y) a v *
            (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
              hb o bW d y modulus f (point (reconstruct (principalResidueLabel refined y) a v)) : ℂ)) -
        ((tuples).fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a v))))‖ := norm_sum_le _ _
    _ ≤ ∑ a : cells, selectedResidueCellWeight stride cells V₀ a * E := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (selectedResidueCellWeight_nonneg _ _ _ a)]
      exact mul_le_mul_of_nonneg_left (heach a) (selectedResidueCellWeight_nonneg _ _ _ a)
    _ = E := by
      rw [← Finset.sum_mul, selectedResidueCellWeight_sum stride cells V₀ hV₀ hZ₀, one_mul]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedActualCoarseBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

attribute [local instance 2000] fullBooleanRowSetFintype

section Logs

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]

noncomputable def allocatedCommonSmoothingLog (dim : ℕ) (A T : ℝ≥0) (p P E : ℝ) : ℝ :=
  physicalIdealSmoothingLog (B := B)
    (O := fun i : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (i.1.val + 1))
    (α := Fin dim) (layerSamplerDegree I n) A T
    (profileReferenceErrorLog P ((E + 1) + 1 + 4))
    (allocatedProfileGainLog m (allocatedComparisonDimension m p) P (allocatedSiteKernelMaskLog m P))

noncomputable def allocatedCommonTailLog (dim : ℕ) (A T : ℝ≥0) (p P E : ℝ) : ℝ :=
  physicalIdealTailLog (B := B)
    (O := fun i : LayerSamplerAxis I n => BoundedBooleanJet (Fin dim) (i.1.val + 1))
    (α := Fin dim) G (G × Option (Fin dim)) (layerSamplerDegree I n) A T m
    (profileReferenceErrorLog P ((E + 1) + 1 + 4))
    (allocatedProfileGainLog m (allocatedComparisonDimension m p) P (allocatedSiteKernelMaskLog m P))

theorem allocatedCommonSmoothingLog_nonneg (dim : ℕ) (A T : ℝ≥0) {p P E : ℝ}
    (hp : 0 ≤ p) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ allocatedCommonSmoothingLog B dim A T p P E := by
  have htarget : 0 ≤ profileReferenceErrorLog P ((E + 1) + 1 + 4) := by
    have h := coefficientErrorSpatialLog_nonneg hP
    unfold profileReferenceErrorLog
    linarith
  exact physicalIdealSmoothingLog_nonneg (layerSamplerDegree I n) A T htarget
    (allocatedProfileGainLog_nonneg m (allocatedComparisonDimension_bounds m hp).1 hP
      (allocatedSiteKernelMaskLog_nonneg m hP))

end Logs

theorem exists_allocatedCommonRegularizationLog_bound (m dim : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)] (A T : ℝ≥0)
        {p P E : ℝ}, 0 ≤ p → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        allocatedCommonSmoothingLog B dim A T p P E ≤ (p + A + T + P + E + a) ^ a ∧
          allocatedCommonTailLog (G := G) B dim A T p P E ≤ (p + A + T + P + E + a) ^ a := by
  obtain ⟨b, _, hLogs⟩ := exists_allocatedPhysicalIdealLogs_bound m dim
  obtain ⟨b₀, _, hEarly⟩ := exists_allocatedCommonCoverEarlyLog_bound m
  let poly : Polynomial ℕ :=
    (Polynomial.X + 2 * (Polynomial.X + 1 + Polynomial.C b₀) ^ b₀ + Polynomial.C b) ^ b
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ A T p P E hp hP hE hdim hvars hI hn
  let target := profileReferenceErrorLog P ((E + 1) + 1 + 4)
  let gain := allocatedProfileGainLog m (allocatedComparisonDimension m p) P (allocatedSiteKernelMaskLog m P)
  have htarget : 0 ≤ target := by
    have h := coefficientErrorSpatialLog_nonneg hP
    dsimp [target, profileReferenceErrorLog]
    linarith
  have hgain : 0 ≤ gain := allocatedProfileGainLog_nonneg m (allocatedComparisonDimension_bounds m hp).1 hP
    (allocatedSiteKernelMaskLog_nonneg m hP)
  obtain ⟨hSmooth, hTail⟩ := hLogs B A T hp htarget hgain hdim hvars hI hn
  obtain ⟨_, _, _, _, _, _, _, _, _, herror, hgainBound, _⟩ :=
    allocatedCommonCoverEarlyLog_bounds m hp (le_refl 0) hP (le_refl 0) (show 0 ≤ E + 1 by linarith)
  have htargetError : target ≤ allocatedReferenceIdealError m (allocatedComparisonDimension m p) P
      ((E + 1) + 1 + 4) := by
    have hD := (allocatedComparisonDimension_bounds m hp).1
    change target ≤ target + (allocatedComparisonDimension m p) ^ 3 * ((m + 1 : ℕ) * P)
    exact le_add_of_nonneg_right (by positivity)
  let s : ℝ := p + A + T + P + E
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hEarlyBound : allocatedCommonCoverEarlyLog m p 0 P 0 (E + 1) ≤ (s + 1 + b₀) ^ b₀ := by
    have h := hEarly hp (le_refl 0) hP (le_refl 0) (show 0 ≤ E + 1 by linarith)
    apply h.trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [s]
    linarith [A.coe_nonneg, T.coe_nonneg]
  have htargetBound : target ≤ (s + 1 + b₀) ^ b₀ := (htargetError.trans herror).trans hEarlyBound
  have hgainBound' : gain ≤ (s + 1 + b₀) ^ b₀ := hgainBound.trans hEarlyBound
  have hsum : p + A + T + target + gain ≤ s + 2 * (s + 1 + b₀) ^ b₀ := by
    dsimp only [s] at *
    linarith
  have hFinal : (p + A + T + target + gain + b) ^ b ≤ (s + a) ^ a := by
    apply (pow_le_pow_left₀ (by positivity) (add_le_add hsum le_rfl) b).trans
    simpa [poly, Polynomial.eval₂_pow] using hpoly s hs
  exact ⟨hSmooth.trans hFinal, hTail.trans hFinal⟩

theorem exists_regularizedCommonCoverThreshold_bound (m dim A₀ Kraw Ksite : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)] (A T : ℝ≥0)
        {p c P E : ℝ}, 0 ≤ p → 0 ≤ c → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (allocatedCommonCoverParameter (G := G) B dim A₀ Kraw p c P
            (allocatedCommonSmoothingLog B dim A T p P E) (E + 1) + Ksite) ^ Ksite ≤
          (p + c + A + T + P + E + a) ^ a := by
  obtain ⟨b, _, hSmooth⟩ := exists_allocatedCommonRegularizationLog_bound m dim
  obtain ⟨k, _, hThreshold⟩ := exists_allocatedCommonCoverThreshold_bound m dim A₀ Kraw Ksite
  let poly : Polynomial ℕ := (Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b + 1 + Polynomial.C k) ^ k
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ A T p c P E hp hc hP hE hdim hvars hI hn
  have he := allocatedCommonSmoothingLog_nonneg B dim A T hp hP hE
  have hsmooth := (hSmooth B A T hp hP hE hdim hvars hI hn).1
  have hthreshold := hThreshold B hp hc hP he (show 0 ≤ E + 1 by linarith) hvars
  let s : ℝ := p + c + A + T + P + E
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have heBound : allocatedCommonSmoothingLog B dim A T p P E ≤ (s + b) ^ b := by
    apply hsmooth.trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [s]
    linarith
  have hsum : p + c + P + allocatedCommonSmoothingLog B dim A T p P E + (E + 1) ≤
      s + (s + b) ^ b + 1 := by
    dsimp only [s] at *
    linarith [A.coe_nonneg, T.coe_nonneg]
  apply hthreshold.trans
  apply (pow_le_pow_left₀ (by positivity) (add_le_add hsum le_rfl) k).trans
  simpa [poly, Polynomial.eval₂_pow] using hpoly s hs

theorem exists_fixedRegularizedCommonCoverThreshold_bound (m dim A₀ Kraw Ksite : ℕ)
    (A T : ℝ≥0) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
        {p c P E : ℝ}, 0 ≤ p → 0 ≤ c → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (allocatedCommonCoverParameter (G := G) B dim A₀ Kraw p c P
            (allocatedCommonSmoothingLog B dim A T p P E) (E + 1) + Ksite) ^ Ksite ≤
          (p + c + P + E + a) ^ a := by
  obtain ⟨b, hb, hbound⟩ := exists_regularizedCommonCoverThreshold_bound m dim A₀ Kraw Ksite
  let a := b + ⌈(A : ℝ) + T⌉₊ + 2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hba : b ≤ a := by dsimp [a]; omega
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ p c P E hp hc hP hE hdim hvars hI hn
  have h := hbound B A T hp hc hP hE hdim hvars hI hn
  have hcut : (A : ℝ) + T ≤ (⌈(A : ℝ) + T⌉₊ : ℝ) := Nat.le_ceil _
  have hside : p + c + A + T + P + E + b ≤ p + c + P + E + a := by
    dsimp only [a]
    push_cast
    linarith
  have hbase : 1 ≤ p + c + P + E + (a : ℝ) := by
    have har : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  exact (h.trans (pow_le_pow_left₀ (by positivity) hside b)).trans (pow_le_pow_right₀ hbase hba)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical NNReal

attribute [local instance 2000] fullBooleanRowSetFintype

section Scales

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]

theorem allocatedCommonTailLog_nonneg (dim : ℕ) (A T : ℝ≥0) {p P E : ℝ}
    (hp : 0 ≤ p) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ allocatedCommonTailLog (G := G) B dim A T p P E := by
  have htarget : 0 ≤ profileReferenceErrorLog P ((E + 1) + 1 + 4) := by
    have h := coefficientErrorSpatialLog_nonneg hP
    unfold profileReferenceErrorLog
    linarith
  exact physicalIdealTailLog_nonneg G (G × Option (Fin dim)) (layerSamplerDegree I n) A T m htarget
    (allocatedProfileGainLog_nonneg m (allocatedComparisonDimension_bounds m hp).1 hP
      (allocatedSiteKernelMaskLog_nonneg m hP))

noncomputable def allocatedCommonWidth (dim : ℕ) (A T : ℝ≥0) (p P E : ℝ) : ℝ :=
  Real.exp (-allocatedCommonTailLog (G := G) B dim A T p P E)

noncomputable def allocatedCommonGeometryLog (dim : ℕ) (A T : ℝ≥0) (p g P E : ℝ) : ℝ :=
  g + allocatedCommonRadiusLog m p g + allocatedCommonTailLog (G := G) B dim A T p P E

theorem allocatedCommonWidth_bounds (dim : ℕ) (A T : ℝ≥0) {p P E : ℝ}
    (hp : 0 ≤ p) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 < allocatedCommonWidth (G := G) B dim A T p P E ∧
      allocatedCommonWidth (G := G) B dim A T p P E ≤ 1 ∧
      (allocatedCommonWidth (G := G) B dim A T p P E)⁻¹ =
        Real.exp (allocatedCommonTailLog (G := G) B dim A T p P E) := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (allocatedCommonTailLog_nonneg (G := G) B dim A T hp hP hE))
  · simp only [allocatedCommonWidth, Real.exp_neg, inv_inv]

theorem allocatedCommonWidth_le (dim : ℕ) (A T : ℝ≥0) {p P E t : ℝ}
    (ht : 0 < t) (hti : t⁻¹ ≤ Real.exp (allocatedCommonTailLog (G := G) B dim A T p P E)) :
    allocatedCommonWidth (G := G) B dim A T p P E ≤ t := by
  have h := (inv_le_inv₀ (Real.exp_pos (allocatedCommonTailLog (G := G) B dim A T p P E))
    (inv_pos.mpr ht)).2 hti
  simpa only [allocatedCommonWidth, Real.exp_neg, inv_inv] using h

theorem allocatedCommonGeometryLog_bounds (dim : ℕ) (A T : ℝ≥0) {p g P E : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    let c := allocatedCommonGeometryLog (G := G) B dim A T p g P E
    0 ≤ c ∧ g ≤ c ∧ allocatedCommonRadiusLog m p g ≤ c ∧
      allocatedCommonTailLog (G := G) B dim A T p P E ≤ c ∧
      (allocatedCommonRadius m p g)⁻¹ ≤ Real.exp c ∧
      (allocatedCommonWidth (G := G) B dim A T p P E)⁻¹ ≤ Real.exp c := by
  have hr := (allocatedCommonRadiusLog_bounds m hp hg).1
  have ht := allocatedCommonTailLog_nonneg (G := G) B dim A T hp hP hE
  have hrg : allocatedCommonRadiusLog m p g ≤ allocatedCommonGeometryLog (G := G) B dim A T p g P E := by
    unfold allocatedCommonGeometryLog
    linarith
  have htg : allocatedCommonTailLog (G := G) B dim A T p P E ≤
      allocatedCommonGeometryLog (G := G) B dim A T p g P E := by
    unfold allocatedCommonGeometryLog
    linarith
  refine ⟨hr.trans hrg, ?_, hrg, htg, ?_, ?_⟩
  · unfold allocatedCommonGeometryLog
    linarith
  · rw [(allocatedCommonRadius_bounds m hp hg).2.2]
    exact Real.exp_le_exp.mpr hrg
  · rw [(allocatedCommonWidth_bounds (G := G) B dim A T hp hP hE).2.2]
    exact Real.exp_le_exp.mpr htg

end Scales

theorem exists_allocatedCommonGeometryLog_bound (m dim : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)] (A T : ℝ≥0)
        {p g P E : ℝ}, 0 ≤ p → 0 ≤ g → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        allocatedCommonGeometryLog (G := G) B dim A T p g P E ≤ (p + g + A + T + P + E + a) ^ a := by
  obtain ⟨b, _, hRadius⟩ := exists_allocatedCommonRadiusLog_bound m
  obtain ⟨k, _, hTail⟩ := exists_allocatedCommonRegularizationLog_bound m dim
  let poly : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b +
    (Polynomial.X + Polynomial.C k) ^ k
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ A T p g P E hp hg hP hE hdim hvars hI hn
  let s : ℝ := p + g + A + T + P + E
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hr : allocatedCommonRadiusLog m p g ≤ (s + b) ^ b := by
    apply (hRadius p g hp hg).trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [s]
    linarith [A.coe_nonneg, T.coe_nonneg]
  have ht : allocatedCommonTailLog (G := G) B dim A T p P E ≤ (s + k) ^ k := by
    apply (hTail B A T hp hP hE hdim hvars hI hn).2.trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [s]
    linarith
  have hsum : allocatedCommonGeometryLog (G := G) B dim A T p g P E ≤
      s + (s + b) ^ b + (s + k) ^ k := by
    unfold allocatedCommonGeometryLog
    dsimp only [s] at *
    linarith [A.coe_nonneg, T.coe_nonneg]
  apply hsum.trans
  simpa [poly, Polynomial.eval₂_pow] using hpoly s hs

theorem exists_geometricCommonCoverThreshold_bound (m dim A₀ Kraw Ksite : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)] (A T : ℝ≥0)
        {p g P E : ℝ}, 0 ≤ p → 0 ≤ g → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (allocatedCommonCoverParameter (G := G) B dim A₀ Kraw p
            (allocatedCommonGeometryLog (G := G) B dim A T p g P E) P
            (allocatedCommonSmoothingLog B dim A T p P E) (E + 1) + Ksite) ^ Ksite ≤
          (p + g + A + T + P + E + a) ^ a := by
  obtain ⟨b, _, hGeometry⟩ := exists_allocatedCommonGeometryLog_bound m dim
  obtain ⟨k, _, hThreshold⟩ := exists_regularizedCommonCoverThreshold_bound m dim A₀ Kraw Ksite
  let poly : Polynomial ℕ := (Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b + Polynomial.C k) ^ k
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ A T p g P E hp hg hP hE hdim hvars hI hn
  have hc := (allocatedCommonGeometryLog_bounds (G := G) B dim A T hp hg hP hE).1
  have hgeom := hGeometry B A T hp hg hP hE hdim hvars hI hn
  have hthreshold := hThreshold B A T hp hc hP hE hdim hvars hI hn
  let s : ℝ := p + g + A + T + P + E
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsum : p + allocatedCommonGeometryLog (G := G) B dim A T p g P E + A + T + P + E ≤
      s + (s + b) ^ b := by
    dsimp only [s] at *
    linarith
  apply hthreshold.trans
  apply (pow_le_pow_left₀ (by positivity) (add_le_add hsum le_rfl) k).trans
  simpa [poly, Polynomial.eval₂_pow] using hpoly s hs

theorem exists_fixedGeometricCommonCoverThreshold_bound (m dim A₀ Kraw Ksite : ℕ)
    (A T : ℝ≥0) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
        {p g P E : ℝ}, 0 ≤ p → 0 ≤ g → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (allocatedCommonCoverParameter (G := G) B dim A₀ Kraw p
            (allocatedCommonGeometryLog (G := G) B dim A T p g P E) P
            (allocatedCommonSmoothingLog B dim A T p P E) (E + 1) + Ksite) ^ Ksite ≤
          (p + g + P + E + a) ^ a := by
  obtain ⟨b, hb, hbound⟩ := exists_geometricCommonCoverThreshold_bound m dim A₀ Kraw Ksite
  let a := b + ⌈(A : ℝ) + T⌉₊ + 2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hba : b ≤ a := by dsimp [a]; omega
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ p g P E hp hg hP hE hdim hvars hI hn
  have h := hbound B A T hp hg hP hE hdim hvars hI hn
  have hcut : (A : ℝ) + T ≤ (⌈(A : ℝ) + T⌉₊ : ℝ) := Nat.le_ceil _
  have hside : p + g + A + T + P + E + b ≤ p + g + P + E + a := by
    dsimp only [a]
    push_cast
    linarith
  have hbase : 1 ≤ p + g + P + E + (a : ℝ) := by
    have har : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  exact (h.trans (pow_le_pow_left₀ (by positivity) hside b)).trans (pow_le_pow_right₀ hbase hba)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical NNReal

attribute [local instance 2000] fullBooleanRowSetFintype

section Scales

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedProductGeometryLog (dim : ℕ) (A T : ℝ≥0) (p g P E : ℝ) : ℝ :=
  g + allocatedCommonProductRadiusLog m p g + allocatedCommonTailLog (G := G) B dim A T p P E

theorem allocatedProductGeometryLog_bounds (dim : ℕ) (A T : ℝ≥0) {p g P E : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    let c := allocatedProductGeometryLog (G := G) B dim A T p g P E
    0 ≤ c ∧ g ≤ c ∧ allocatedCommonProductRadiusLog m p g ≤ c ∧
      allocatedCommonTailLog (G := G) B dim A T p P E ≤ c ∧
      (allocatedCommonProductRadius m p g)⁻¹ ≤ Real.exp c ∧
      (allocatedCommonWidth (G := G) B dim A T p P E)⁻¹ ≤ Real.exp c := by
  have hr := (allocatedCommonProductRadius_bounds m hp hg).1
  have ht := allocatedCommonTailLog_nonneg (G := G) B dim A T hp hP hE
  have hrg : allocatedCommonProductRadiusLog m p g ≤
      allocatedProductGeometryLog (G := G) B dim A T p g P E := by
    unfold allocatedProductGeometryLog
    linarith
  have htg : allocatedCommonTailLog (G := G) B dim A T p P E ≤
      allocatedProductGeometryLog (G := G) B dim A T p g P E := by
    unfold allocatedProductGeometryLog
    linarith
  refine ⟨hr.trans hrg, ?_, hrg, htg, ?_, ?_⟩
  · unfold allocatedProductGeometryLog
    linarith
  · rw [(allocatedCommonProductRadius_bounds m hp hg).2.2.2.1]
    exact Real.exp_le_exp.mpr hrg
  · rw [(allocatedCommonWidth_bounds (G := G) B dim A T hp hP hE).2.2]
    exact Real.exp_le_exp.mpr htg

end Scales

theorem exists_allocatedProductGeometryLog_bound (m dim : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)] (A T : ℝ≥0)
        {p g P E : ℝ}, 0 ≤ p → 0 ≤ g → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        allocatedProductGeometryLog (G := G) B dim A T p g P E ≤ (p + g + A + T + P + E + a) ^ a := by
  obtain ⟨b, _, hRadius⟩ := exists_allocatedCommonProductRadiusLog_bound m
  obtain ⟨k, _, hTail⟩ := exists_allocatedCommonRegularizationLog_bound m dim
  let poly : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b +
    (Polynomial.X + Polynomial.C k) ^ k
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ A T p g P E hp hg hP hE hdim hvars hI hn
  let s : ℝ := p + g + A + T + P + E
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hr : allocatedCommonProductRadiusLog m p g ≤ (s + b) ^ b := by
    apply (hRadius (p := p) (g := g) hp hg).trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [s]
    linarith [A.coe_nonneg, T.coe_nonneg]
  have ht : allocatedCommonTailLog (G := G) B dim A T p P E ≤ (s + k) ^ k := by
    apply (hTail B A T hp hP hE hdim hvars hI hn).2.trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [s]
    linarith
  have hsum : allocatedProductGeometryLog (G := G) B dim A T p g P E ≤
      s + (s + b) ^ b + (s + k) ^ k := by
    unfold allocatedProductGeometryLog
    dsimp only [s] at *
    linarith [A.coe_nonneg, T.coe_nonneg]
  apply hsum.trans
  simpa [poly, Polynomial.eval₂_pow] using hpoly s hs

theorem exists_productGeometricCommonCoverThreshold_bound (m dim A₀ Kraw Ksite : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)] (A T : ℝ≥0)
        {p g P E : ℝ}, 0 ≤ p → 0 ≤ g → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (allocatedCommonCoverParameter (G := G) B dim A₀ Kraw p
            (allocatedProductGeometryLog (G := G) B dim A T p g P E) P
            (allocatedCommonSmoothingLog B dim A T p P E) (E + 1) + Ksite) ^ Ksite ≤
          (p + g + A + T + P + E + a) ^ a := by
  obtain ⟨b, _, hGeometry⟩ := exists_allocatedProductGeometryLog_bound m dim
  obtain ⟨k, _, hThreshold⟩ := exists_regularizedCommonCoverThreshold_bound m dim A₀ Kraw Ksite
  let poly : Polynomial ℕ := (Polynomial.X + (Polynomial.X + Polynomial.C b) ^ b + Polynomial.C k) ^ k
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ A T p g P E hp hg hP hE hdim hvars hI hn
  have hc := (allocatedProductGeometryLog_bounds (G := G) B dim A T hp hg hP hE).1
  have hgeom := hGeometry B A T hp hg hP hE hdim hvars hI hn
  have hthreshold := hThreshold B A T hp hc hP hE hdim hvars hI hn
  let s : ℝ := p + g + A + T + P + E
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsum : p + allocatedProductGeometryLog (G := G) B dim A T p g P E + A + T + P + E ≤
      s + (s + b) ^ b := by
    dsimp only [s] at *
    linarith
  apply hthreshold.trans
  apply (pow_le_pow_left₀ (by positivity) (add_le_add hsum le_rfl) k).trans
  simpa [poly, Polynomial.eval₂_pow] using hpoly s hs

theorem exists_fixedProductGeometricCommonCoverThreshold_bound (m dim A₀ Kraw Ksite : ℕ)
    (A T : ℝ≥0) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
        {p g P E : ℝ}, 0 ≤ p → 0 ≤ g → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (allocatedCommonCoverParameter (G := G) B dim A₀ Kraw p
            (allocatedProductGeometryLog (G := G) B dim A T p g P E) P
            (allocatedCommonSmoothingLog B dim A T p P E) (E + 1) + Ksite) ^ Ksite ≤
          (p + g + P + E + a) ^ a := by
  obtain ⟨b, hb, hbound⟩ := exists_productGeometricCommonCoverThreshold_bound m dim A₀ Kraw Ksite
  let a := b + ⌈(A : ℝ) + T⌉₊ + 2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hba : b ≤ a := by dsimp [a]; omega
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ p g P E hp hg hP hE hdim hvars hI hn
  have h := hbound B A T hp hg hP hE hdim hvars hI hn
  have hcut : (A : ℝ) + T ≤ (⌈(A : ℝ) + T⌉₊ : ℝ) := Nat.le_ceil _
  have hside : p + g + A + T + P + E + b ≤ p + g + P + E + a := by
    dsimp only [a]
    push_cast
    linarith
  have hbase : 1 ≤ p + g + P + E + (a : ℝ) := by
    have har : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  exact (h.trans (pow_le_pow_left₀ (by positivity) hside b)).trans (pow_le_pow_right₀ hbase hba)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped NNReal

theorem exists_allocatedCommonCoarseBudget (m dim : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {G : Type*} [Fintype G] (X : Type*) [Fintype X]
      (selection : Fin dim ↪ G) {M modulus : ℕ} {p c P e E : ℝ},
      0 ≤ p → 0 ≤ c → 0 ≤ P → 0 ≤ e → 0 ≤ E →
      (Fintype.card G : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ P →
      0 < M → (M : ℝ) ≤ Real.exp P → modulus ≤ M ^ (m + 1) →
      let r := allocatedCommonCoarseMesh m X selection M modulus p c P e E
      r⁻¹ ≤ Real.exp ((p + c + P + e + E + a) ^ a) ∧
        allocatedSpatialCoefficientCap X selection M modulus r ≤
          Real.exp ((p + c + P + e + E + a) ^ a) := by
  obtain ⟨a, ha, hlog⟩ := exists_allocatedCommonCoarseLog_bound m dim
  refine ⟨a, ha, ?_⟩
  intro G _ X _ selection M modulus p c P e E hp hc hP he hE hG hX hM hMP hmod
  obtain ⟨hr, hcap⟩ := allocatedCommonCoarseMesh_partition_budget m X selection
    hp hc hP he hE hG hX hM hMP hmod
  obtain ⟨hlogr, hlogcap⟩ := hlog (show 0 ≤ p + c + P + e + E by positivity)
  exact ⟨hr.trans (Real.exp_le_exp.mpr hlogr), hcap.trans (Real.exp_le_exp.mpr hlogcap)⟩

noncomputable def allocatedActualCommonCoarseMesh {m dim : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
    (X : Type*) [Fintype X] (selection : Fin dim ↪ G) (M modulus : ℕ)
    (A T : ℝ≥0) (p g P E : ℝ) : ℝ :=
  allocatedCommonCoarseMesh m X selection M modulus p
    (allocatedCommonGeometryLog (G := G) B dim A T p g P E) P
    (allocatedCommonSmoothingLog B dim A T p P E) E

theorem exists_actualCommonCoarseBudget (m dim : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)] (A T : ℝ≥0)
        (X : Type*) [Fintype X] (selection : Fin dim ↪ G) {M modulus : ℕ}
        {p g P E : ℝ}, 0 ≤ p → 0 ≤ g → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (Fintype.card X : ℝ) ≤ P → 0 < M → (M : ℝ) ≤ Real.exp P →
        modulus ≤ M ^ (m + 1) →
        let r := allocatedActualCommonCoarseMesh B X selection M modulus A T p g P E
        r⁻¹ ≤ Real.exp ((p + g + A + T + P + E + a) ^ a) ∧
          allocatedSpatialCoefficientCap X selection M modulus r ≤
            Real.exp ((p + g + A + T + P + E + a) ^ a) := by
  obtain ⟨b, _, hCoarse⟩ := exists_allocatedCommonCoarseBudget m dim
  obtain ⟨k, _, hGeometry⟩ := exists_allocatedCommonGeometryLog_bound m dim
  obtain ⟨l, _, hSmoothing⟩ := exists_allocatedCommonRegularizationLog_bound m dim
  let poly : Polynomial ℕ :=
    (Polynomial.X + (Polynomial.X + Polynomial.C k) ^ k +
      (Polynomial.X + Polynomial.C l) ^ l + Polynomial.C b) ^ b
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ A T X _ selection M modulus p g P E hp hg hP hE hdim hvars hI hn hX hM hMP hmod
  have hc := (allocatedCommonGeometryLog_bounds (G := G) B dim A T hp hg hP hE).1
  have he := allocatedCommonSmoothingLog_nonneg B dim A T hp hP hE
  have hG : (Fintype.card G : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans hvars
  obtain ⟨hr, hcap⟩ := hCoarse X selection hp hc hP he hE hG hX hM hMP hmod
  have hcBound := hGeometry B A T hp hg hP hE hdim hvars hI hn
  let s : ℝ := p + g + A + T + P + E
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have heBound : allocatedCommonSmoothingLog B dim A T p P E ≤ (s + l) ^ l := by
    apply (hSmoothing B A T hp hP hE hdim hvars hI hn).1.trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [s]
    linarith only [hg]
  have hsum : p + allocatedCommonGeometryLog (G := G) B dim A T p g P E + P +
      allocatedCommonSmoothingLog B dim A T p P E + E + b ≤
        s + (s + k) ^ k + (s + l) ^ l + b := by
    change allocatedCommonGeometryLog (G := G) B dim A T p g P E ≤ (s + k) ^ k at hcBound
    dsimp only [s] at *
    linarith only [hcBound, heBound, hg, A.coe_nonneg, T.coe_nonneg]
  have hfinal : (p + allocatedCommonGeometryLog (G := G) B dim A T p g P E + P +
      allocatedCommonSmoothingLog B dim A T p P E + E + b) ^ b ≤ (s + a) ^ a := by
    apply (pow_le_pow_left₀ (by positivity) hsum b).trans
    simpa [poly, Polynomial.eval₂_pow] using hpoly s hs
  exact ⟨hr.trans (Real.exp_le_exp.mpr hfinal), hcap.trans (Real.exp_le_exp.mpr hfinal)⟩

theorem exists_fixedActualCommonCoarseBudget (m dim : ℕ) (A T : ℝ≥0) :
    ∃ a : ℕ, 2 ≤ a ∧
      ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
        (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
        (X : Type*) [Fintype X] (selection : Fin dim ↪ G) {M modulus : ℕ}
        {p g P E : ℝ}, 0 ≤ p → 0 ≤ g → 0 ≤ P → 0 ≤ E → dim ≤ m + 1 →
        (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
        (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
        (Fintype.card X : ℝ) ≤ P → 0 < M → (M : ℝ) ≤ Real.exp P →
        modulus ≤ M ^ (m + 1) →
        let r := allocatedActualCommonCoarseMesh B X selection M modulus A T p g P E
        r⁻¹ ≤ Real.exp ((p + g + P + E + a) ^ a) ∧
          allocatedSpatialCoefficientCap X selection M modulus r ≤
            Real.exp ((p + g + P + E + a) ^ a) := by
  obtain ⟨b, _, hbound⟩ := exists_actualCommonCoarseBudget m dim
  let a := b + ⌈(A : ℝ) + T⌉₊ + 2
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hba : b ≤ a := by dsimp [a]; omega
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ X _ selection M modulus p g P E hp hg hP hE hdim hvars hI hn hX hM hMP hmod
  obtain ⟨hr, hcap⟩ := hbound B A T X selection hp hg hP hE hdim hvars hI hn hX hM hMP hmod
  have hcut : (A : ℝ) + T ≤ (⌈(A : ℝ) + T⌉₊ : ℝ) := Nat.le_ceil _
  have hside : p + g + A + T + P + E + b ≤ p + g + P + E + a := by
    dsimp only [a]
    push_cast
    linarith only [hcut]
  have hbase : 1 ≤ p + g + P + E + (a : ℝ) := by
    have har : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith only [hp, hg, hP, hE, har]
  have hfinal := Real.exp_le_exp.mpr
    ((pow_le_pow_left₀ (by positivity) hside b).trans (pow_le_pow_right₀ hbase hba))
  exact ⟨hr.trans hfinal, hcap.trans hfinal⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedGridResidueRefinement
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem residueSelectedSiteProduct {S R : Type*} [Fintype S] [Fintype R] [DecidableEq R]
    (label : S → R) (f : R → S → ℂ) :
    (∏ s, f (label s) s) =
      ∑ r : S → R, ∏ s, (if label s = r s then (1 : ℂ) else 0) * f (r s) s := by
  symm
  rw [Finset.sum_eq_single label]
  · simp
  · intro r _ hr
    have hne : ∃ s, label s ≠ r s := by
      by_contra h
      apply hr
      funext s
      exact (not_ne_iff.mp (not_exists.mp h s)).symm
    obtain ⟨s, hs⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp only [hs, ite_false, zero_mul])
  · simp

variable {A V : Type*} [Fintype A] (e : A → ScalarSiteExpansion V)
variable (k : ∀ a, (e a).Term) [∀ a, NeZero ((e a).period (k a))]

theorem gridResidueLabels_card :
    Fintype.card (∀ a, ZMod ((e a).period (k a))) = commonSitePeriod e k := by
  simp only [Fintype.card_pi, ZMod.card, commonSitePeriod]

theorem gridResidueLabels_card_le_exp
    {T C H K : A → ℝ} {L : ℝ≥0} (he : ∀ a, (e a).Bounds (T a) (C a) (H a) L (K a))
    {D E : ℝ} (hE : 0 ≤ E) (hA : (Fintype.card A : ℝ) ≤ D)
    (hperiod : ∀ a, C a ≤ Real.exp E) :
    (Fintype.card (∀ a, ZMod ((e a).period (k a))) : ℝ) ≤ Real.exp (D * E) := by
  rw [gridResidueLabels_card]
  apply (commonSitePeriod_le_pow e he hperiod k).trans
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA hE)

theorem gridSiteResidueLabels_card_le_exp [Fintype V]
    {T C H K : A → ℝ} {L : ℝ≥0} (he : ∀ a, (e a).Bounds (T a) (C a) (H a) L (K a))
    {D DS E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hA : (Fintype.card A : ℝ) ≤ D)
    (hS : (Fintype.card V : ℝ) ≤ DS) (hperiod : ∀ a, C a ≤ Real.exp E) :
    (Fintype.card (V → ∀ a, ZMod ((e a).period (k a))) : ℝ) ≤ Real.exp (DS * D * E) := by
  simp only [Fintype.card_fun, Nat.cast_pow]
  exact (pow_le_exp_mul_of_le_exp (Nat.cast_nonneg _)
    (gridResidueLabels_card_le_exp e k he hE hA hperiod) (mul_nonneg hD hE) _ hS).trans_eq
    (congrArg Real.exp (by ring))

theorem gridResidueRefinement_coefficient_bound [Fintype V]
    {T C H K : A → ℝ} {L : ℝ≥0} (he : ∀ a, (e a).Bounds (T a) (C a) (H a) L (K a))
    {D DS E Ec : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hA : (Fintype.card A : ℝ) ≤ D)
    (hS : (Fintype.card V : ℝ) ≤ DS) (hperiod : ∀ a, C a ≤ Real.exp E)
    {J : Type*} [Fintype J] (c : J → ℂ) (hc : (∑ j, ‖c j‖) ≤ Real.exp Ec) :
    (∑ _r : V → ∀ a, ZMod ((e a).period (k a)), ∑ j, ‖c j‖) ≤ Real.exp (DS * D * E + Ec) := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul (gridSiteResidueLabels_card_le_exp e k he hD hE hA hS hperiod)
    hc (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm

open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (radius : ℝ≥0) (hradius : 0 < radius)

include hradius in
theorem allocatedNormalizedGridIdealFactor_residue_product [Fintype V]
    (label : V → ∀ a, ZMod ((e a).period (k a)))
    (f : V → (LayerSamplerAxis I n → ℝ) → ℂ) (y : V → LayerSamplerAxis I n → ℝ) :
    (∏ s, allocatedNormalizedGridIdealFactor B U b S e selected radius hradius k s (label s) (f s) (y s)) =
      ∑ r : V → ∀ a, ZMod ((e a).period (k a)), ∏ s,
        (if label s = r s then (1 : ℂ) else 0) *
          allocatedNormalizedGridIdealFactor B U b S e selected radius hradius k s (r s) (f s) (y s) := by
  exact residueSelectedSiteProduct label (fun r s =>
    allocatedNormalizedGridIdealFactor B U b S e selected radius hradius k s r (f s) (y s))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFullGridRecenteredCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (rowSets : Fin m → Finset (Finset α))
local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
variable {D : ℝ}
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
local notation "selected" => (fun _ : {a // allocatedGridAxis (I := I) U b S.value a} => True)
local notation "W" => allocatedFullGridSiteWindow B U b S rowSets D
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  (rowSets (Sigma.fst (Subtype.val a)) : Type uα)) → ℝ) → ℝ)
variable [NeZero q]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "density" => allocatedSupportedGridJetDensity B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "weight" => allocatedGridWindowWeight B U b S O selected W laws
local notation "χ" => allocatedChartGridMultiplier B U b S O hb o bW d weight
local notation "profile" => allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f
local notation "residue" => fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q

variable (CM Cf : ℝ≥0) (hCM : 1 ≤ (CM : ℝ)) (hfb : ∀ v, |f v| ≤ Cf)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)

local notation "amplitude" => Real.toNNReal (coefficientDeckPeriodCap O Q q) *
  CM ^ Fintype.card (LayerSamplerAxis I n) * Cf

include hCM hfb hm in
theorem allocatedFullGridConditionalError_le_probability_majorant
    (hD : AllocatedComparisonDimensions (G := G) B α (fun j : Fin m => (rowSets j : Type uα)) D)
    (hσ1 : ∀ a : {a // grid a}, σ (allocatedGridIntegerAxis B U b S a).1 ≤ 1)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (e : {a // grid a} → ScalarSiteExpansion.{uα,uα} (Finset α))
    (hsupport : ∀ a i s r v, Real.exp (allocatedInactiveSupportLog D) ≤ |v| → (e a).factor i s r v = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ z : AllocatedFrozenJetRows B U b S O,
      ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
        ((∏ a, (laws a (z a)).toReal : ℝ) : ℂ) -
        allocatedFullGridSiteApproximation B U b S rowSets e z‖ ≤ allocatedFullGridPointTolerance D δ)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (y : EuclideanJetLayers U O) :
    ‖allocatedSelectedConditionalError B U b hR hσ S x (rows) hb o bW d q y₀ hcell
      selected f (allocatedFullGridSelectedApproximation B U b S rowSets e)
      (allocatedFullGridNaturalVolume B U b S rowSets) y‖ ≤
    allocatedProbabilityMajorant B U b S o
      (allocatedGridWindowPMF B U b S O selected W laws
        (fun a _ => allocatedFullGridSiteWindow_nonempty B U b S rowSets D a))
      (Real.toNNReal δ) amplitude d y := by
  have hpoint := allocatedFullGridSelected_error B U b hR hσ S rowSets q
    (principalResidueLabel q y₀) hcell x e he
  have hzero := allocatedFullGridSelected_zero B U b hR hσ S rowSets q
    (principalResidueLabel q y₀) hcell x e hD hσ1 hrows hsupport
  apply allocatedSelectedConditionalError_le_probability_majorant B U b hR hσ S x (rows)
    hb o bW d q y₀ hcell selected W f CM Cf hCM hfb hm hperiod
    (allocatedFullGridSelectedApproximation B U b S rowSets e)
    (allocatedFullGridNaturalVolume_pos B U b hR S rowSets)
    (allocatedFullGridPointTolerance_pos hδ).le hzero hpoint
    (fun a _ => allocatedFullGridSiteWindow_nonempty B U b S rowSets D a) (Real.toNNReal δ) _
    C V hC hV y
  simpa only [ite_true, Real.coe_toNNReal δ hδ.le] using
    allocatedFullGridSiteWindow_error_budget B U b hR S rowSets hD hδ

end Erdos3.VectorPolynomial

end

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

variable (q : ℕ) [NeZero q]

variable {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q}
variable (w : AllocatedFullGridResidueWitness (dim := dim) B U b S q r)

def AllocatedFullGridResidueSampling (δ : ℝ) : Prop :=
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) w.representative)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) w.representative)) q) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) w.representative)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) w.representative)) q) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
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
    {R₁ S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P₀) (_hεP : 1 / ε ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (_hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {δFourier LFourier : ℝ} (_hδFourier : 0 < δFourier) (_hLFourier : 0 ≤ LFourier)
    (_hamb : (Fintype.card (JetAmbientIndex (rowTypes) J) : ℝ) ≤ LFourier)
    (_hδL : δFourier⁻¹ ≤ Real.exp LFourier),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := rowTypes) (Real.toNNReal δ) A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) (Real.toNNReal δ) A V ≤ Real.exp P₀ →
    let error := allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows)
      hb o bW d q w.representative w.positive (fun _ => True) f
      (allocatedFullGridSelectedApproximation B U b S rowSets w.expansion)
      (allocatedFullGridNaturalVolume B U b S rowSets)
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z))‖)
        ≤ mass + 2 * δFourier + ε

theorem allocatedFullGridResidueSampling_of_approximation {D δ : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B (Fin dim)
      (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)) D)
    (hσ1 : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      σ (allocatedGridIntegerAxis B U b S a).1 ≤ 1)
    (hδ : 0 < δ)
    (hsupport : ∀ a i s r v, Real.exp (allocatedInactiveSupportLog D) ≤ |v| →
      (w.expansion a).factor i s r v = 0)
    (he : ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (z : AllocatedFrozenJetRows B U b S (rowTypes)),
      ‖(allocatedFullGridNaturalVolume B U b S rowSets : ℂ) *
        ((∏ a, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q
          (principalResidueLabel q w.representative) w.positive a (z a)).toReal : ℝ) : ℂ) -
        allocatedFullGridSiteApproximation B U b S rowSets w.expansion z‖ ≤
          allocatedFullGridPointTolerance D δ) :
    AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX} B U b hR hσ S q w δ := by
  unfold AllocatedFullGridResidueSampling
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP error mass
  let laws := allocatedSupportedGridJetPMF (O := rowTypes) B U b hR hσ S x (rows)
    q (principalResidueLabel q w.representative) w.positive
  let aux := allocatedGridWindowPMF B U b S (rowTypes) (fun _ => True)
    (allocatedFullGridSiteWindow B U b S rowSets D) laws
    (fun a _ => allocatedFullGridSiteWindow_nonempty B U b S rowSets D a)
  have hrows (j : Fin m) (t : Finset (Fin dim)) (ht : t ∈ rowSets j) : t.card ≤ j.val + 1 :=
    (mem_boundedBooleanJetRows (j.val + 1) t).mp ht
  have hδcast : (Real.toNNReal δ : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  have herror := allocatedFullGridConditionalError_le_probability_majorant B U b hR hσ S x rowSets
    hb o bW d q w.representative w.positive f CM Cf hCM hfb hmask hD hσ1 hrows hperiod
    w.expansion hsupport hδ (he x) C V hC hV
  dsimp only [AllocatedBooleanRowsSampling] at hSampling
  dsimp only at hLip hcoeffP hamb
  obtain ⟨hZ, hbound⟩ := @hSampling X _ _ J _ P₀ hP₀ hn hdim U _ _ _ μ _ _ ν _ _
    p hp hmp d _ stride hs R₁ S₀ ρ ε hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁
    cells hcells W hW hwidth G _ I _ n B _ b R σ S o aux _ hb Q _ bW
    (Real.toNNReal δ) A C V hC hV δFourier LFourier hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
  refine ⟨hZ, ?_⟩
  apply (selectedResidueDensityMass_mono stride cells W hW hZ
    (fun z => herror (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)))).trans
  simpa only [hδcast] using hbound

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "ig" => allocatedGridIntegerAxis B U b S

theorem exists_allocated_full_grid_residue_sampling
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
      (∀ r a, ((W r).expansion a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX} B U b hR hσ S q (W r) δ := by
  obtain ⟨W, hW⟩ := exists_allocated_full_grid_residue_witnesses B U b hR hσ S q
    hD hα hP hp hv hPp hq hqv hδ hE hδE hsize hgamma hσ1 L hL hcP hsP hrows hB
  refine ⟨W, fun r => (hW r).1, ?_⟩
  intro r
  exact allocatedFullGridResidueSampling_of_approximation B U b hR hσ S q (W r)
    hD hσ1 hδ (fun a => ((hW r).1 a).support) (hW r).2

end Erdos3.VectorPolynomial

end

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

variable (q : ℕ) [NeZero q]

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S q (witnesses r) δ)

include hWitness in
omit [NeZero q] in
theorem allocated_full_grid_reference_envelope_error :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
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
    {R₁ S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P₀) (_hεP : 1 / ε ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    {δFourier LFourier : ℝ} (_hδFourier : 0 < δFourier) (_hLFourier : 0 ≤ LFourier)
    (_hamb : (Fintype.card (JetAmbientIndex (rowTypes) J) : ℝ) ≤ LFourier)
    (_hδL : δFourier⁻¹ ≤ Real.exp LFourier),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := rowTypes) (Real.toNNReal δ) A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) (Real.toNNReal δ) A V ≤ Real.exp P₀ →
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    let envelope := referenceJetEnvelopeWidths (q := dim) stride (trimmedSpatialRootScale ρ N stride)
    ∀ (base : X → ℤ) (cell : ColumnResiduePattern (Option (Fin dim)) X stride)
      (r : AllocatedPositiveResidue (dim := dim) B U b S q),
    let error := allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows)
      hb o bW d q (witnesses r).representative (witnesses r).positive (fun _ => True) f
      (allocatedFullGridSelectedApproximation B U b S rowSets (witnesses r).expansion)
      (allocatedFullGridNaturalVolume B U b S rowSets)
    (0 < ∑' z, selectedResidueSmoothWeight stride {cell} envelope z) ∧
      selectedResidueDensityMass stride {cell} envelope
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
          (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖)
        ≤ mass + 2 * δFourier + ε := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride N hsize₁ hrank hR₁
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP
    mass envelope base cell r error
  have hN (t : X) : (0 : ℝ) < N t := (Real.exp_pos _).trans_le (hsize₁ t)
  have hEnvelope (z : Option (Fin dim) × X) : 0 < envelope z := by
    change 0 < referenceJetEnvelopeWidths stride (trimmedSpatialRootScale ρ N stride) z
    rw [referenceJetEnvelopeWidths_trimmed stride N hs ρ z]
    exact mul_pos (mul_pos (by norm_num) hρ) (hN z.2)
  have hWidth (z : Option (Fin dim) × X) : ρ * (N z.2 : ℝ) ≤ envelope z := by
    change ρ * (N z.2 : ℝ) ≤ referenceJetEnvelopeWidths stride (trimmedSpatialRootScale ρ N stride) z
    rw [referenceJetEnvelopeWidths_trimmed stride N hs ρ z]
    nlinarith [mul_pos hρ (hN z.2)]
  have hp' (j : Fin m) : DegreeLE (1 : X → ℕ) (j.val + 1)
      (translate (fun t => (base t : ℝ)) (p j)) :=
    degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ _ (hp j)
  have hrank' (j : Fin m) : HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁
      (U j) (translate (fun t => (base t : ℝ)) (p j)) :=
    (hasLayerSamplingRank_translate_iff _ _ _ _ _ _ (hp j)).mpr (hrank j)
  have hc := @hWitness r
  dsimp only [AllocatedFullGridResidueSampling] at hc
  obtain ⟨hZ, hbound⟩ := @hc K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb
    (hmask (witnesses r).representative) hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _
    (fun j => translate (fun t => (base t : ℝ)) (p j)) hp'
    (fun j => coefficients_translate_mem (U j) (fun t => (base t : ℝ)) (p j) (hmp j))
    stride hs R₁ S₀ ρ ε hS hSP hρ hε hρP hεP hstride (fun t => (N t : ℝ))
    hsize₁ hrank' hR₁ {cell} (Finset.singleton_nonempty cell) envelope hEnvelope hWidth
    δFourier LFourier hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
  refine ⟨hZ, ?_⟩
  refine (le_of_eq ?_).trans hbound
  apply congrArg (selectedResidueDensityMass stride {cell} envelope)
  funext z
  exact congrArg (fun v => ‖error v‖)
    (physicalCubeRowSample_translate U d (rows) p hmp base (standardPhysicalCubeOutput z)).symm

end Erdos3.VectorPolynomial

end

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

variable (q : ℕ) [NeZero q]

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S q (witnesses r) δ)

include hWitness in
theorem allocated_full_grid_sampled_error :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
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
    {R₁ S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P₀) (_hεP : 1 / ε ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {δFourier LFourier : ℝ} (_hδFourier : 0 < δFourier) (_hLFourier : 0 ≤ LFourier)
    (_hamb : (Fintype.card (JetAmbientIndex (rowTypes) J) : ℝ) ≤ LFourier)
    (_hδL : δFourier⁻¹ ≤ Real.exp LFourier),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := rowTypes) (Real.toNNReal δ) A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) (Real.toNNReal δ) A V ≤ Real.exp P₀ →
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses
    let error := fun y : EuclideanJetLayers U (rowTypes) =>
      law.complexMean (fun y₀ =>
        (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f y : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean (fun r => target r y)
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z))‖)
        ≤ mass + 2 * δFourier + ε ∧
      ∀ φ : (Option (Fin dim) × X → ℤ) → ℂ, (∀ z, ‖φ z‖ ≤ 1) →
        ‖∑' z, ((selectedResidueSmoothPMF stride cells W hW hZ z).toReal : ℂ) *
          (error (physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)) * φ z)‖
          ≤ mass + 2 * δFourier + ε := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP law target error mass
  let sample := fun z : Option (Fin dim) × X → ℤ =>
    physicalCubeRowSample (O := rowTypes) U d (rows) p hmp (standardPhysicalCubeOutput z)
  let source := fun (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S)) (z : Option (Fin dim) × X → ℤ) =>
    (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows) hb o bW d y₀ q f (sample z) : ℂ)
  let targetSample := fun r (z : Option (Fin dim) × X → ℤ) => target r (sample z)
  have hlocal (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q)
      (hr : 0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))) :
      ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
        selectedResidueDensityMass stride cells W
          (fun z => ‖(law.condition _ hr).complexMean (fun y => source y z) - targetSample r z‖)
          ≤ mass + 2 * δFourier + ε := by
    let rr : AllocatedPositiveResidue (dim := dim) B U b S q := ⟨r, hr⟩
    have hc := @hWitness rr
    dsimp only [AllocatedFullGridResidueSampling] at hc
    obtain ⟨hZ, hbound⟩ := @hc K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb
      (hmask (witnesses rr).representative) hperiod C V hC hV
      X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
      hS hSP hρ hε hρP hεP hstride H hsize₁ hrank hR₁ cells hcells W hW hwidth
      δFourier LFourier hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
    refine ⟨hZ, ?_⟩
    have hid := allocatedSupportedFullGridResidueProfile_error B U b hR hσ S q x hb o bW d f witnesses rr
    have hfun :
        (fun z => ‖(law.condition _ hr).complexMean (fun y => source y z) - targetSample r z‖) =
        (fun z => ‖allocatedSelectedConditionalError (O := rowTypes) B U b hR hσ S x (rows)
          hb o bW d q (witnesses rr).representative (witnesses rr).positive
          (fun _ => True) f
          (allocatedFullGridSelectedApproximation B U b S rowSets (witnesses rr).expansion)
          (allocatedFullGridNaturalVolume B U b S rowSets) (sample z)‖) := by
      funext z
      exact congrArg norm (congrFun hid (sample z))
    rw [hfun]
    exact hbound
  obtain ⟨r₀, hr₀⟩ := (law.fiberLaw (principalResidueLabel q)).exists_weight_pos
  rw [law.fiberLaw_weight_eq_mass] at hr₀
  obtain ⟨hZ, _⟩ := hlocal r₀ hr₀
  have heach r hr := (hlocal r hr).choose_spec
  refine ⟨hZ, ?_, ?_⟩
  · exact selectedResidue_supported_fiber_error_uniform law (principalResidueLabel q)
      stride cells W hW hZ source targetSample heach
  · intro φ hφ
    have h := selectedResidue_supported_fiber_test_error law (principalResidueLabel q)
      stride cells W hW hZ source targetSample (fun _ => mass + 2 * δFourier + ε) heach φ hφ
    simpa only [FiniteProbabilityWeights.mean_const] using h

end Erdos3.VectorPolynomial

end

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

variable (q : ℕ) [NeZero q]

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S q (witnesses r) δ)

include hWitness in
theorem allocated_full_grid_reconstructed_comparison :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)
    (modulus : ℕ) (_hdiv : modulus ∣ q)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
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
    {R₁ S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P₀) (_hεP : 1 / ε ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁)
    {δFourier LFourier : ℝ} (_hδFourier : 0 < δFourier) (_hLFourier : 0 ≤ LFourier)
    (_hamb : (Fintype.card (JetAmbientIndex (rowTypes) J) : ℝ) ≤ LFourier)
    (_hδL : δFourier⁻¹ ≤ Real.exp LFourier),
    let A := Real.toNNReal (coefficientDeckPeriodCap (rowTypes) Q q) *
      CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := rowTypes) (Real.toNNReal δ) A C V : ℝ) ≤ Real.exp LFourier →
    Real.exp ((2 * LFourier + 2) ^ 4) ≤ Real.exp P₀ →
    Real.exp (2 * LFourier * (2 * LFourier + 2) ^ 4) *
      allocatedErrorKernelCap B U b S (O := rowTypes) (Real.toNNReal δ) A V ≤ Real.exp P₀ →
    let mass := δ * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, (rowTypes) a.1)
    ∀ (W : ℝ), 0 ≤ W →
    let H := trimmedSpatialRootScale ρ N stride
    let T := trimmedSpatialSlopeScale W ρ N stride
    let outputVolume := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses
    ∀ (reference : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) →
        PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
      (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (V₀ : Option (LayerSamplerVariables G I n B) × X → ℝ),
    (∀ z, 0 < V₀ z) → (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (weight : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) →
        cells → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cweight Z : ℝ),
    0 ≤ Cweight → 0 < Z →
    (∀ r a v, v ∈ spatialWindow H 4 → ‖weight r a v‖ ≤ Cweight / outputVolume) →
    let reconstruct := fun r (a : cells) => physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r))
      (allocatedPhysicalCubeDirections B U b S x (reference r)) base
      (boundedColumnResidueRepresentative stride a.val) stride
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    ‖(law.complexMean (fun y => ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
        ∑ v ∈ spatialWindow H 4, weight (principalResidueLabel q y) a v *
          (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
            hb o bW d y modulus f (point (reconstruct (principalResidueLabel q y) a v)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a v)))) / (Z : ℂ)‖ ≤
      (Cweight * factor * (mass + 2 * δFourier + ε)) / Z := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask modulus hdiv hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride N hsize₁ hrank hR₁
    δFourier LFourier hδFourier hLFourier hamb hδL A hLip hfreqP hcoeffP
    mass W hW H T outputVolume point law target reference base cells V₀ hV₀ hZ₀
    hrows hscale weight Cweight Z hCweight hZ hweight reconstruct factor
  have hperiod' (j : Fin m) : integerScalarLattice (rowTypes j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range :=
    (integerScalarLattice_nat_refinement (rowTypes j) hdiv).trans (hperiod j)
  have hEnvelope := allocated_full_grid_reference_envelope_error B U b hR hσ S q δ witnesses
    hWitness hSampling x hb o bW d f CM Cf hCM hfb hmask hperiod' C V hC hV
    hP₀ hn hdim μ ν p hp hmp stride hs hS hSP hρ hε hρP hεP hstride N hsize₁ hrank hR₁
    hδFourier hLFourier hamb hδL hLip hfreqP hcoeffP
  have hN (t : X) : 0 < N t := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  have hscales (t : X) : 0 < H t ∧ 0 < T t := trimmedSpatial_scales_pos hW hρ N stride t (hN t) (hs t)
  have houtput : 0 < outputVolume := Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hscales t).1 (hscales t).2
      (Nat.cast_pos.mpr S.positive) i))
  have hbound := allocatedFullGridRefinedCover_selected_reconstruction_error
    B U b hR hσ S x hb o bW d modulus q hdiv hperiod f witnesses reference
    stride hs base cells V₀ hV₀ hZ₀ H (fun t => (hscales t).1) T
    (Nat.cast_pos.mpr S.positive).ne' (trimmedSpatial_scale_ratio hW N stride) houtput
    hrows hscale point weight hCweight hZ hweight (fun _ => mass + 2 * δFourier + ε)
    (fun a r => hEnvelope base _ r)
  simpa only [FiniteProbabilityWeights.mean_const] using hbound

end Erdos3.VectorPolynomial

end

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

variable (q : ℕ) [NeZero q]

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S q) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S q r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S q (witnesses r) δ)

include hWitness in
theorem allocated_full_grid_reconstructed_primitive_comparison
    {p₁ w v E : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : q ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v E) (hEbudget : E + 4 ≤ p₁) :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)
    (modulus : ℕ) (_hdiv : modulus ∣ q)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {X : Type uX} [Fintype X] [DecidableEq X]
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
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
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ), 0 ≤ W →
    let H := trimmedSpatialRootScale ρ N stride
    let T := trimmedSpatialSlopeScale W ρ N stride
    let outputVolume := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S q x hb o bW d f witnesses
    ∀ (reference : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) →
        PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
      (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (V₀ : Option (LayerSamplerVariables G I n B) × X → ℝ),
    (∀ z, 0 < V₀ z) → (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (weight : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod q) →
        cells → (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cweight Z : ℝ),
    0 ≤ Cweight → 0 < Z →
    (∀ r a v, v ∈ spatialWindow H 4 → ‖weight r a v‖ ≤ Cweight / outputVolume) →
    let reconstruct := fun r (a : cells) => physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (reference r))
      (allocatedPhysicalCubeDirections B U b S x (reference r)) base
      (boundedColumnResidueRepresentative stride a.val) stride
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    ‖(law.complexMean (fun y => ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
        ∑ v ∈ spatialWindow H 4, weight (principalResidueLabel q y) a v *
          (allocatedWholeMaskedCoveredProfile (O := rowTypes) B U b hR hσ S x (rows)
            hb o bW d y modulus f (point (reconstruct (principalResidueLabel q y) a v)) : ℂ)) -
      (law.fiberLaw (principalResidueLabel q)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a v)))) / (Z : ℂ)‖ ≤
      (Cweight * factor * Real.exp (-E)) / Z := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask modulus hdiv hperiod C V hC hV
    hCexp hVexp X _ _ P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H T outputVolume point law target
    reference base cells V₀ hV₀ hZ₀ hrows hscale weight Cweight Z hCweight hZ hweight reconstruct factor
  have hδnn : Real.toNNReal δ ≤ 1 := Real.toNNReal_le_one.mpr
    (hδ.trans (allocatedSitePrimitiveTolerance_le_one m hp₁ hw hv hE))
  have hrowdim : Fintype.card (Fin dim) ≤ m + 1 := by
    simpa only [Fintype.card_fin] using hdimSmall
  have hshare : (physicalIdealErrorShare E 1)⁻¹ ≤ Real.exp p₁ := by
    rw [physicalIdealErrorShare_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨hLF, hpP, hamb, hδL, hLip, hfreq, hcoeff⟩ :=
    allocatedSiteErrorPrimitive_fourier_budget B U b S (rows) hrowdim
      (fun _ => Subtype.val_injective) hb bW M₀ q hqM (Real.toNNReal δ) CM Cf C V
      hp₁ hw hv hvars hI hn₁ hJ hδnn hM₀ hS₁ hCexp hVexp hCMexp hCfexp hshare
  have heP := Real.exp_le_exp.mpr hbudget
  have hεP : 1 / physicalIdealErrorShare E 1 ≤ Real.exp P₀ := by
    simpa only [one_div] using hshare.trans (Real.exp_le_exp.mpr (hpP.trans hbudget))
  have hprevious := allocated_full_grid_reconstructed_comparison B U b hR hσ S q δ witnesses
    hWitness (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hmask modulus hdiv hperiod C V hC hV
    X _ _ P₀ hP₀ hn hdim _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ (physicalIdealErrorShare E 1)
    hS hSP hρ (physicalIdealErrorShare_pos E 1) hρP hεP hstride N hsize₁ hrank hR₁
    (physicalIdealErrorShare E 1) (allocatedSiteErrorFourierInput m p₁ w v)
    (physicalIdealErrorShare_pos E 1) hLF hamb hδL hLip (hfreq.trans heP) (hcoeff.trans heP)
    W hW reference base cells V₀ hV₀ hZ₀ hrows hscale weight Cweight Z hCweight hZ hweight
  have hmass := allocatedSiteSpatial_primitive_error_budget B U b (rows) hrowdim
    (fun _ => Subtype.val_injective) hb bW M₀ q hqM CM Cf C hp₁ hw hvars hI hn₁ hJ
    hM₀ hCexp hCMexp hCfexp hδ (le_refl (physicalIdealErrorShare E 1))
    (le_refl (physicalIdealErrorShare E 1))
  have hfactor : 0 ≤ factor := mul_nonneg
    (pow_nonneg (div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le) _)
    (pow_nonneg (pow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg S.value)) _) _)
  exact hbound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmass (mul_nonneg hCweight hfactor)) hZ.le)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped BigOperators Classical NNReal

universe uG uI uB uJ uQ uX

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m dim : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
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

variable {X : Type uX} [Fintype X] [DecidableEq X]
variable (stride : X → ℕ) (hs : ∀ t, 0 < stride t) (modulus : ℕ) [NeZero modulus]
variable [NeZero (residueRefinedPeriod modulus stride)]
local notation "refined" => residueRefinedPeriod modulus stride

variable (δ : ℝ)
variable (witnesses : (r : AllocatedPositiveResidue (dim := dim) B U b S (residueRefinedPeriod modulus stride)) →
  AllocatedFullGridResidueWitness (dim := dim) B U b S (residueRefinedPeriod modulus stride) r.val)
variable (hWitness : ∀ r, AllocatedFullGridResidueSampling.{uG,uI,uB,uJ,uQ,uX}
  B U b hR hσ S (residueRefinedPeriod modulus stride) (witnesses r) δ)

include hWitness hs in
theorem allocated_full_grid_recentered_primitive_comparison
    {p₁ w v E : ℝ} (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hdimSmall : dim ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p₁)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p₁) (hn₁ : ∀ j, (n j : ℝ) ≤ p₁)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p₁)
    (M₀ : ℕ) (hqM : refined ≤ M₀ ^ (m + 1)) (hM₀ : (M₀ : ℝ) ≤ Real.exp p₁)
    (hS₁ : (S.value : ℝ) ≤ Real.exp p₁)
    (hδ : δ ≤ allocatedSitePrimitiveTolerance m p₁ w v E) (hEbudget : E + 4 ≤ p₁) :
  ∀ {K : ℕ}, AllocatedBooleanRowsSampling.{uX,uJ,uG,uI,uB,uQ} m dim K (rowTypes) (rows) → ∀
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type uQ} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d]
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hCMexp : (CM : ℝ) ≤ Real.exp w) (_hCfexp : (Cf : ℝ) ≤ Real.exp v)
    (_hmask : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim)
      (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ∧
  allocatedIntegerKernelMask (O := rowTypes) B U b S x
    (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j refined
    (integerResidueMatrix (allocatedNonkernelJetMatrix (O := rowTypes) B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset (Fin dim))) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) refined) z ≤ CM)
    (_hperiod : ∀ j, integerScalarLattice (rowTypes j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hCexp : ∀ j, (C j : ℝ) ≤ Real.exp p₁) (_hVexp : ∀ j, (V j : ℝ) ≤ Real.exp p₁)
    {P₀ : ℝ} (_hP : 0 ≤ P₀) (_hn : (Fintype.card X : ℝ) ≤ P₀)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P₀)
    (_hbudget : allocatedSiteErrorFourierOutput m p₁ w v ≤ P₀)
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hmp : ∀ j e, coefficients (p j) e ∈ U j)
    {R₁ S₀ ρ : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P₀) (_hρ : 0 < ρ)
    (_hρP : 1 / ρ ≤ Real.exp P₀)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (N : X → ℕ) (_hsize : ∀ x, Real.exp ((P₀ + K) ^ K) ≤ (N x : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) R₁ (U j) (p j))
    (_hR : Real.exp ((P₀ + K) ^ K) ≤ R₁),
    ∀ (W : ℝ) (hW : 0 ≤ W),
    let H := trimmedSpatialRootScale ρ N stride
    let point := physicalCubeRowSample (O := rowTypes) U d (rows) p hmp
    let law := principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let target := allocatedSupportedFullGridResidueProfile B U b hR hσ S refined x hb o bW d f witnesses
    let reference := allocatedSupportedWholeReference (dim := dim) B U b S refined
    ∀ (base : X → ℤ)
      (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
      (ξ : ℝ), 0 < ξ →
    let V₀ := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W ρ ξ N
    (0 < ∑' z, selectedResidueSmoothWeight stride cells V₀ z) →
    (∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    ∀ (M : ℕ) (hM : 0 < M) (selection : Fin dim ↪ G)
      (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
      (mesh : ℝ), 0 < mesh →
    (allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) →
    (integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)) →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ (Z : ℝ), 0 < Z →
    let profile := fun y z => (allocatedWholeMaskedCoveredProfile (O := rowTypes)
      B U b hR hσ S x (rows) hb o bW d y modulus f z : ℂ)
    let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus stride reference x base
    let weight := allocatedRecenteredResidueWeight (τ := ρ) B U b S X modulus stride reference x hM selection hx
      N hW mesh base cells test
    let cap := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / (S.value : ℝ)) ^ dim) ^ Fintype.card X
    ‖(law.complexMean (allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ)
        B U b S X modulus stride reference x hM selection hx N hW mesh base cells point test profile) -
      (law.fiberLaw (principalResidueLabel refined)).complexMean (fun r =>
        ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
          ∑ v ∈ spatialWindow H 4, weight r a v * target r (point (reconstruct r a.val v)))) / (Z : ℂ)‖ ≤
      (cap * factor * Real.exp (-E)) / Z := by
  intro K hSampling x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask hperiod C V hC hV
    hCexp hVexp P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW H point law target reference
    base cells ξ hξ V₀ hZ₀ hrows hscale M hM selection hx mesh hmesh hroot hspatial test htest Z hZ
    profile reconstruct weight cap factor
  have hN (t : X) : 0 < N t := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize₁ t))
  have hV₀ : ∀ z, 0 < V₀ z := narrowTrimmedSpatialWidths_pos hW hρ hξ N hN
  have hcap : 0 ≤ cap := pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg modulus) _)
    (anisotropicSpatialDensityCap_nonneg selection (one_div_nonneg.mpr (Nat.cast_nonneg M)))) _
  have hweight := allocatedRecenteredResidueWeight_norm_le B U b S X modulus stride reference x
    hM selection hx N hW mesh base cells test hs hN hρ hroot hmesh hspatial htest
  have hprevious := allocated_full_grid_reconstructed_primitive_comparison B U b hR hσ S refined δ witnesses
    hWitness hp₁ hw hv hE hdimSmall hvars hI hn₁ hJ M₀ hqM hM₀ hS₁ hδ hEbudget (K := K) hSampling
  have hbound := @hprevious x hb o Q _ bW d _ _ f CM Cf hCM hfb hCMexp hCfexp hmask
    modulus ⟨∏ t, stride t, rfl⟩ hperiod C V hC hV hCexp hVexp
    X _ _ P₀ hP₀ hn hdim hbudget _ _ _ μ _ _ ν _ _ p hp hmp stride hs R₁ S₀ ρ
    hS hSP hρ hρP hstride N hsize₁ hrank hR₁ W hW reference base cells V₀ hV₀ hZ₀ hrows hscale
    weight cap Z hcap hZ hweight
  have hsource : law.complexMean
      (allocatedRecenteredProfileTerm (τ := ρ) (ξ := ξ)
        B U b S X modulus stride reference x hM selection hx N hW mesh base cells point test profile) =
      law.complexMean (fun y => ∑ a : cells, (selectedResidueCellWeight stride cells V₀ a : ℂ) *
        ∑ v ∈ spatialWindow H 4, weight (principalResidueLabel refined y) a v *
          profile y (point (reconstruct (principalResidueLabel refined y) a.val v))) := by
    apply law.complexMean_congr_support
    intro y hy
    exact allocatedRecenteredProfileTerm_residue_weight B U b S X modulus stride reference x
      hM selection hx N hW mesh base cells point test profile y
      (allocatedSupportedWholeReference_label B U b S refined y hy)
  rw [hsource]
  exact hbound

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedCanonicalBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem coefficientDeckPeriodCap_le_exp {m : ℕ} (O E : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (E j)] (period : ℕ) {P : ℝ}
    (hperiod : (period : ℝ) ≤ Real.exp P) :
    coefficientDeckPeriodCap O E period ≤
      Real.exp (∑ j, (Fintype.card (E j) : ℝ) * (Fintype.card (O j) * P)) := by
  have hrow (j : Fin m) : (period : ℝ) ^ Fintype.card (O j) ≤
      Real.exp (Fintype.card (O j) * P) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hperiod _
  calc
    _ ≤ ∏ j, ∏ _i : E j, Real.exp (Fintype.card (O j) * P) := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact Finset.prod_nonneg (fun _ _ => by positivity)
      · intro j _
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => hrow j)
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, ← Real.exp_sum]

theorem slicedSourcePrefactor_le_exp {m : ℕ} (O E : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (E j)] (period axes : ℕ)
    {C M N W P : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ Real.exp N)
    (hM0 : 0 ≤ M) (hM : M ≤ Real.exp W) (hperiod : (period : ℝ) ≤ Real.exp P) :
    C * (M ^ axes * coefficientDeckPeriodCap O E period) ≤
      Real.exp (N + axes * W + ∑ j, (Fintype.card (E j) : ℝ) * (Fintype.card (O j) * P)) := by
  have hMp : M ^ axes ≤ Real.exp (axes * W) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hM0 hM _
  calc
    _ ≤ Real.exp N * (Real.exp (axes * W) *
        Real.exp (∑ j, (Fintype.card (E j) : ℝ) * (Fintype.card (O j) * P))) :=
      mul_le_mul hC
        (mul_le_mul hMp (coefficientDeckPeriodCap_le_exp O E period hperiod)
          (coefficientDeckPeriodCap_nonneg O E period) (Real.exp_nonneg _))
        (mul_nonneg (pow_nonneg hM0 _) (coefficientDeckPeriodCap_nonneg O E period)) (hC0.trans hC)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, add_assoc]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "naturalVolume" => allocatedFullGridNaturalVolume B U b S rowSets
local notation "gridScale" => allocatedGridJetScale B U b S (O := rowTypes)
local notation "longScale" => (∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)
local notation "radiusVolume" => (∏ t : (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a))), R (Sigma.fst (Subtype.val (Sigma.fst t))))

omit [DecidableEq α] in
theorem allocatedIdealNormalizer_row_counts {P : ℝ} (hP : 0 ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P) :
    ((∑ j, Fintype.card (rowTypes j) : ℕ) : ℝ) ≤ m * (2 : ℝ) ^ Fintype.card α ∧
      (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)) : ℝ) ≤
        (m * (2 : ℝ) ^ Fintype.card α) * (2 * P) := by
  have hrow (j : Fin m) : (Fintype.card (rowTypes j) : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by
    have h := Finset.card_le_univ (rowSets j)
    rw [Fintype.card_finset] at h
    rw [Fintype.card_coe]
    exact_mod_cast h
  constructor
  · push_cast
    calc
      _ ≤ ∑ _j : Fin m, (2 : ℝ) ^ Fintype.card α := Finset.sum_le_sum (fun j _ => hrow j)
      _ = _ := by simp
  · have hcount : (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes (Sigma.fst a)) : ℝ) =
        ∑ j, ((Fintype.card (I j) : ℝ) + n j) * Fintype.card (rowTypes j) := by
      simp only [Fintype.card_sigma, Fintype.sum_sigma, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (∑ _a : I j ⊕ Fin (n j), (Fintype.card (rowTypes j) : ℝ)) = _
      simp
    rw [hcount]
    calc
      _ ≤ ∑ _j : Fin m, (2 * P) * (2 : ℝ) ^ Fintype.card α := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul (by linarith [hI j, hn j]) (hrow j) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by simp; ring

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

omit [DecidableEq α] in
theorem allocatedProductIdealNormalizer_early_budget
    (hR : ∀ j, 0 < R j) {P : ℝ} (hP0 : 0 ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hcoeff : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp P) :
    ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ ≤
      Real.exp ((m * (2 : ℝ) ^ Fintype.card α) * (P + 8) * (1 + 4 * P)) := by
  have hP8 : 0 ≤ P + 8 := by linarith [hP0]
  have hP : P ≤ P + 8 := by linarith
  have hslots (j : Fin m) (i : Fin (n j)) :
      8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1) ≤ Real.exp (P + 8) := by
    have hc : (Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) ≤ P :=
      (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (hcoeff j)
    have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    calc
      _ ≤ 8 * (P + 1) := by linarith
      _ ≤ Real.exp 8 * Real.exp P := mul_le_mul h8 (Real.add_one_le_exp P)
        (by linarith [hP0]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h := allocatedProductIdealNormalizer_inv_le_exp B U b S rowSets hR hP8
    (fun j => (hV j).trans (Real.exp_le_exp.mpr hP))
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hP)) hslots
  have hc := allocatedIdealNormalizer_row_counts (I := I) (n := n) rowSets
    hP0 hI hn
  apply h.trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ (m * (2 : ℝ) ^ Fintype.card α) * (P + 8) +
        ((m * (2 : ℝ) ^ Fintype.card α) * (2 * P)) * (2 * (P + 8)) :=
      add_le_add (mul_le_mul_of_nonneg_right hc.1 hP8)
        (mul_le_mul_of_nonneg_right hc.2 (by positivity))
    _ = _ := by ring

omit [DecidableEq α] in
theorem allocatedProductIdealNormalizer_source_budget
    (hR : ∀ j, 0 < R j) (C V : Fin m → ℝ≥0) {P : ℝ}
    (hnum : AllocatedSourceNumerics B U b S C V P)
    (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    ‖((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹‖ ≤
      Real.exp ((m * (2 : ℝ) ^ Fintype.card α) * (P + 8) * (1 + 4 * P)) :=
  allocatedProductIdealNormalizer_early_budget B U b S rowSets hR hnum.nonneg
    hnum.real_axes hnum.integer_axes hnum.coefficients hnum.radius_inv
    (fun j => (hV j).trans (hnum.covolume j))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (E : Fin m → Type*) [∀ j, Fintype (E j)]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hR : ∀ j, 0 < R j) (C V : Fin m → ℝ≥0) {Pnum : ℝ}
variable (hnum : AllocatedSourceNumerics B U b S C V Pnum)
variable (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hR hnum hV

omit [DecidableEq α] in
theorem allocatedSlicedSourcePrefactor_le_exp
    {Mk period : ℕ} {Pk Pper : ℝ}
    (hMk : (Mk : ℝ) ≤ Real.exp Pk) (hperiod : (period : ℝ) ≤ Real.exp Pper) :
    ‖inverseNormalizer‖ * ((layerKernelIndexBound m Mk : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
      coefficientDeckPeriodCap rowTypes E period) ≤
    Real.exp ((m * (2 : ℝ) ^ Fintype.card α) * (Pnum + 8) * (1 + 4 * Pnum) +
      Fintype.card (LayerSamplerAxis I n) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
      ∑ j, (Fintype.card (E j) : ℝ) * (Fintype.card (rowTypes j) * Pper)) := by
  exact slicedSourcePrefactor_le_exp rowTypes E period (Fintype.card (LayerSamplerAxis I n))
    (norm_nonneg _) (allocatedProductIdealNormalizer_source_budget B U b S rowSets hR C V hnum hV)
    (Nat.cast_nonneg _) (layerKernelIndexBound_le_exp m hMk) hperiod

omit [DecidableEq α] in
theorem exists_allocatedSlicedSourceUniformAccuracy
    (O : ℕ) {Pcap Pk Pper target a δ : ℝ} {Mk : ℕ}
    (hPcap : 0 ≤ Pcap) (hPk : 0 ≤ Pk) (hPper : 0 ≤ Pper) (htarget : 0 ≤ target)
    (hMk : (Mk : ℝ) ≤ Real.exp Pk)
    (ha : a⁻¹ ≤ Real.exp Pcap) (hδ : δ⁻¹ ≤ Real.exp Pcap) :
    let F := (m * (2 : ℝ) ^ Fintype.card α) * (Pnum + 8) * (1 + 4 * Pnum) +
      Fintype.card (LayerSamplerAxis I n) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
      ∑ j, (Fintype.card (E j) : ℝ) * (Fintype.card (rowTypes j) * Pper)
    ∃ εgrid : ℝ, 0 < εgrid ∧ εgrid ≤ 1 ∧
      εgrid⁻¹ = Real.exp (slicedJointDensityLogBudget O m Pcap + (target + F) + 1) ∧
      ∀ (ι : Type*) [Fintype ι] (Op : ℝ),
        ∃ εlong P : ℝ, 0 < εlong ∧ εlong ≤ 1 ∧ εlong⁻¹ ≤ Real.exp P ∧
          0 ≤ P ∧ a⁻¹ ≤ Real.exp P ∧ δ⁻¹ ≤ Real.exp P ∧ 4 ≤ Real.exp P ∧
          ∀ period : ℕ, (period : ℝ) ≤ Real.exp Pper →
            ‖inverseNormalizer‖ *
              ((layerKernelIndexBound m Mk : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
                coefficientDeckPeriodCap rowTypes E period) *
              (Real.exp (slicedJointDensityLogBudget O m Pcap) * εgrid +
                εlong * ∏ _i : ι, Real.exp Op) ≤ Real.exp (-target) := by
  intro F
  have hF : 0 ≤ F := by
    have hP := hnum.nonneg
    dsimp only [F]
    positivity
  obtain ⟨εgrid, hg0, hg1, hgi, hl⟩ := exists_slicedSourceUniformAccuracy O m hPcap htarget hF ha hδ
  refine ⟨εgrid, hg0, hg1, hgi, ?_⟩
  intro ι hι Op
  obtain ⟨εlong, P, hl0, hl1, hli, hP, haP, hδP, h4, herr⟩ := hl ι Op
  refine ⟨εlong, P, hl0, hl1, hli, hP, haP, hδP, h4, ?_⟩
  intro period hperiod
  apply herr
  · exact mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (coefficientDeckPeriodCap_nonneg rowTypes E period))
  · exact allocatedSlicedSourcePrefactor_le_exp B U b S rowSets E hR C V hnum hV hMk hperiod

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (E : Fin m → Type*) [∀ j, Fintype (E j)]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

variable (hR : ∀ j, 0 < R j) {Pnum : ℝ} (hPnum : 0 ≤ Pnum)
variable (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ Pnum) (hn : ∀ j, (n j : ℝ) ≤ Pnum)
variable (hcoeff : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
  (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Pnum)
variable (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp Pnum)
variable (hV : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pnum)

include hR hPnum hI hn hcoeff hRi hV

omit [DecidableEq α] in
theorem allocatedSlicedSourceEarlyPrefactor_le_exp
    {Mk period : ℕ} {Pk Pper : ℝ}
    (hMk : (Mk : ℝ) ≤ Real.exp Pk) (hperiod : (period : ℝ) ≤ Real.exp Pper) :
    ‖inverseNormalizer‖ * ((layerKernelIndexBound m Mk : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
      coefficientDeckPeriodCap rowTypes E period) ≤
    Real.exp ((m * (2 : ℝ) ^ Fintype.card α) * (Pnum + 8) * (1 + 4 * Pnum) +
      Fintype.card (LayerSamplerAxis I n) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
      ∑ j, (Fintype.card (E j) : ℝ) * (Fintype.card (rowTypes j) * Pper)) := by
  exact slicedSourcePrefactor_le_exp rowTypes E period (Fintype.card (LayerSamplerAxis I n))
    (norm_nonneg _) (allocatedProductIdealNormalizer_early_budget B U b S rowSets hR hPnum hI hn hcoeff hRi hV)
    (Nat.cast_nonneg _) (layerKernelIndexBound_le_exp m hMk) hperiod

omit [DecidableEq α] in
theorem exists_allocatedSlicedSourceEarlyUniformAccuracy
    (O : ℕ) {Pcap Pk Pper target a δ : ℝ} {Mk : ℕ}
    (hPcap : 0 ≤ Pcap) (hPk : 0 ≤ Pk) (hPper : 0 ≤ Pper) (htarget : 0 ≤ target)
    (hMk : (Mk : ℝ) ≤ Real.exp Pk)
    (ha : a⁻¹ ≤ Real.exp Pcap) (hδ : δ⁻¹ ≤ Real.exp Pcap) :
    let F := (m * (2 : ℝ) ^ Fintype.card α) * (Pnum + 8) * (1 + 4 * Pnum) +
      Fintype.card (LayerSamplerAxis I n) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
      ∑ j, (Fintype.card (E j) : ℝ) * (Fintype.card (rowTypes j) * Pper)
    ∃ εgrid : ℝ, 0 < εgrid ∧ εgrid ≤ 1 ∧
      εgrid⁻¹ = Real.exp (slicedJointDensityLogBudget O m Pcap + (target + F) + 1) ∧
      ∀ (ι : Type*) [Fintype ι] (Op : ℝ),
        ∃ εlong P : ℝ, 0 < εlong ∧ εlong ≤ 1 ∧ εlong⁻¹ ≤ Real.exp P ∧
          0 ≤ P ∧ a⁻¹ ≤ Real.exp P ∧ δ⁻¹ ≤ Real.exp P ∧ 4 ≤ Real.exp P ∧
          ∀ period : ℕ, (period : ℝ) ≤ Real.exp Pper →
            ‖inverseNormalizer‖ *
              ((layerKernelIndexBound m Mk : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
                coefficientDeckPeriodCap rowTypes E period) *
              (Real.exp (slicedJointDensityLogBudget O m Pcap) * εgrid +
                εlong * ∏ _i : ι, Real.exp Op) ≤ Real.exp (-target) := by
  intro F
  have hF : 0 ≤ F := by
    have hP := hPnum
    dsimp only [F]
    positivity
  obtain ⟨εgrid, hg0, hg1, hgi, hl⟩ := exists_slicedSourceUniformAccuracy O m hPcap htarget hF ha hδ
  refine ⟨εgrid, hg0, hg1, hgi, ?_⟩
  intro ι hι Op
  obtain ⟨εlong, P, hl0, hl1, hli, hP, haP, hδP, h4, herr⟩ := hl ι Op
  refine ⟨εlong, P, hl0, hl1, hli, hP, haP, hδP, h4, ?_⟩
  intro period hperiod
  apply herr
  · exact mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (coefficientDeckPeriodCap_nonneg rowTypes E period))
  · exact allocatedSlicedSourceEarlyPrefactor_le_exp B U b S rowSets E hR hPnum hI hn hcoeff hRi hV hMk hperiod

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedCutoffAmplitudeLog {A : Type*} [Semiring A]
    (m dim : ℕ) (P : A) : A :=
  (m * 2 ^ dim) * (P + 8) * (1 + 4 * P)

noncomputable def allocatedCutoffLipschitzLog {A : Type*} [Semiring A]
    (m dim : ℕ) (P c : A) : A :=
  allocatedCutoffAmplitudeLog m dim P + 2 * P + 2 * c * (m : A) ^ 3 * (2 ^ dim : A) ^ 2 * P ^ 2

noncomputable def allocatedCutoffFourierLog {A : Type*} [Semiring A]
    (m dim : ℕ) (P c E : A) : A :=
  allocatedCutoffLipschitzLog m dim P c + (m * 2 ^ dim) * P + E + 1

noncomputable def allocatedCutoffSamplingLog {A : Type*} [Semiring A]
    (m dim : ℕ) (P c E S : A) : A :=
  let L := allocatedCutoffFourierLog m dim P c E
  S + 2 * L * (2 * L + 2) ^ 4 + L + (2 * L + 2) ^ 4

theorem allocatedCutoffLipschitzLog_bounds (m dim : ℕ) {P c : ℝ}
    (hP : 0 ≤ P) (hc : 0 ≤ c) :
    0 ≤ allocatedCutoffAmplitudeLog m dim P ∧
      allocatedCutoffAmplitudeLog m dim P ≤ allocatedCutoffLipschitzLog m dim P c ∧
      P ≤ allocatedCutoffLipschitzLog m dim P c ∧
      0 ≤ allocatedCutoffLipschitzLog m dim P c := by
  have ha : 0 ≤ allocatedCutoffAmplitudeLog m dim P := by
    unfold allocatedCutoffAmplitudeLog
    positivity
  have hf : 0 ≤ 2 * c * (m : ℝ) ^ 3 * ((2 : ℝ) ^ dim) ^ 2 * P ^ 2 := by positivity
  dsimp only [allocatedCutoffLipschitzLog]
  exact ⟨ha, by linarith, by linarith, by linarith⟩

theorem allocatedCutoffFourierLog_bounds (m dim : ℕ) {P c E : ℝ}
    (hP : 0 ≤ P) (hc : 0 ≤ c) (hE : 0 ≤ E) :
    let L := allocatedCutoffFourierLog m dim P c E
    0 ≤ L ∧ allocatedCutoffAmplitudeLog m dim P ≤ L ∧
      allocatedCutoffLipschitzLog m dim P c ≤ L ∧
      (m * (2 : ℝ) ^ dim) * P ≤ L ∧ E ≤ L ∧ P ≤ L := by
  obtain ⟨ha, hal, hpl, hl⟩ := allocatedCutoffLipschitzLog_bounds m dim hP hc
  have hd : 0 ≤ (m * (2 : ℝ) ^ dim) * P := by positivity
  dsimp only [allocatedCutoffFourierLog]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem allocatedCutoffSamplingLog_bounds (m dim : ℕ) {P c E S : ℝ}
    (hP : 0 ≤ P) (hc : 0 ≤ c) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    let L := allocatedCutoffFourierLog m dim P c E
    let Q := allocatedCutoffSamplingLog m dim P c E S
    0 ≤ Q ∧ S ≤ Q ∧ L ≤ Q ∧ (2 * L + 2) ^ 4 ≤ Q ∧
      2 * L * (2 * L + 2) ^ 4 + L ≤ Q := by
  have hL := (allocatedCutoffFourierLog_bounds m dim hP hc hE).1
  have hF : 0 ≤ (2 * allocatedCutoffFourierLog m dim P c E + 2) ^ 4 := by positivity
  have hC : 0 ≤ 2 * allocatedCutoffFourierLog m dim P c E *
      (2 * allocatedCutoffFourierLog m dim P c E + 2) ^ 4 := by positivity
  dsimp only [allocatedCutoffSamplingLog]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem normalizedCutoff_product_bound {a A h u U v V w W : ℝ}
    (ha : a ≤ A) (hu : u ≤ U) (hv : v ≤ V) (hw : w ≤ W)
    (hA : 0 ≤ A) (hh : 0 ≤ h) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w) :
    a * (h * ((u * v) * w)) ≤ A * (h * ((U * V) * W)) := by
  have hU := hu0.trans hu
  have hV := hv0.trans hv
  exact mul_le_mul ha
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hu hv hv0 hU) hw hw0 (mul_nonneg hU hV)) hh)
    (mul_nonneg hh (mul_nonneg (mul_nonneg hu0 hv0) hw0)) hA

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped NNReal

theorem allocatedIdealProfileLog_mono (m : ℕ) {p e p' e' : ℝ}
    (hp : 0 ≤ p) (he : 0 ≤ e) (hpp : p ≤ p') (hee : e ≤ e') :
    allocatedIdealProfileLog m p e ≤ allocatedIdealProfileLog m p' e' := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hDD := allocatedComparisonDimension_mono m hp hpp
  unfold allocatedIdealProfileLog
  exact mul_le_mul hDD (add_le_add hpp hee) (add_nonneg hp he) (hD.trans hDD)

theorem allocatedSiteErrorFourierOutput_mono (m : ℕ) {p w v p' w' v' : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hpp : p ≤ p') (hww : w ≤ w') (hvv : v ≤ v') :
    allocatedSiteErrorFourierOutput m p w v ≤ allocatedSiteErrorFourierOutput m p' w' v' := by
  have hp' := hp.trans hpp
  have hw' := hw.trans hww
  have hv' := hv.trans hvv
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hDD := allocatedComparisonDimension_mono m hp hpp
  have hD' := hD.trans hDD
  have hT : allocatedSiteErrorPrimitiveLog m p w v ≤ allocatedSiteErrorPrimitiveLog m p' w' v' := by
    dsimp only [allocatedSiteErrorPrimitiveLog, allocatedErrorPrimitiveLog]
    gcongr
  have hT0 := (allocatedSiteErrorPrimitiveLog_bounds m hp hw hv).1
  have hT' := hT0.trans hT
  have hL : allocatedSiteErrorFourierInput m p w v ≤ allocatedSiteErrorFourierInput m p' w' v' := by
    dsimp only [allocatedSiteErrorFourierInput, allocatedErrorKernelLog]
    gcongr
  have hL0 := (allocatedSiteErrorFourier_budgets m hp hw hv).1
  have hL' := hL0.trans hL
  dsimp only [allocatedSiteErrorFourierOutput]
  gcongr

theorem allocatedSeparatedGeometryLog_nonneg (m : ℕ) {P pa ps w v E : ℝ}
    (hP : 0 ≤ P) (hpa : 0 ≤ pa) (hps : 0 ≤ ps) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    0 ≤ allocatedSeparatedGeometryLog m P pa ps w v E := by
  have hshift := recenteredShiftLog_nonneg hP (by linarith : 0 ≤ P + 1)
  have hmass := allocatedSiteSpatialMassLog_nonneg (allocatedComparisonDimension_bounds m hpa).1 hw hv
  unfold allocatedSeparatedGeometryLog allocatedOriginalMassLog coefficientErrorVolumeLog
  positivity

theorem allocatedSeparatedGeometryLog_le_original (m : ℕ) {P pa ps w va vs E : ℝ}
    (hpa : 0 ≤ pa) (hw : 0 ≤ w) (_hva : 0 ≤ va) (haps : pa ≤ ps) (hvs : va ≤ vs) :
    allocatedSeparatedGeometryLog m P pa ps w va E ≤ allocatedOriginalGeometryLog m P ps w vs E := by
  have hD := (allocatedComparisonDimension_bounds m hpa).1
  have hDD := allocatedComparisonDimension_mono m hpa haps
  have hD' := hD.trans hDD
  dsimp only [allocatedSeparatedGeometryLog, allocatedOriginalGeometryLog,
    allocatedOriginalMassLog, allocatedSiteSpatialMassLog, coefficientMajorantMassLog]
  gcongr

theorem allocatedCutoffSamplingLog_mono (m dim : ℕ) {P c E S P' c' E' S' : ℝ}
    (hP : 0 ≤ P) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (hPP : P ≤ P') (hcc : c ≤ c') (hEE : E ≤ E') (hSS : S ≤ S') :
    allocatedCutoffSamplingLog m dim P c E S ≤ allocatedCutoffSamplingLog m dim P' c' E' S' := by
  have hP' := hP.trans hPP
  have hc' := hc.trans hcc
  have hL : allocatedCutoffFourierLog m dim P c E ≤ allocatedCutoffFourierLog m dim P' c' E' := by
    dsimp only [allocatedCutoffFourierLog, allocatedCutoffLipschitzLog, allocatedCutoffAmplitudeLog]
    gcongr
  have hL0 := (allocatedCutoffFourierLog_bounds m dim hP hc hE).1
  have hL' := hL0.trans hL
  dsimp only [allocatedCutoffSamplingLog]
  gcongr

section CoverParameter

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedCanonicalCoverParameter (dim A Kraw : ℕ)
    (p cEarly cLate P e E : ℝ) : ℝ :=
  let Eraw := E + 1 + 1 + 4
  let Esite := allocatedOriginalCoverAccuracy P (E + 1 + 1)
  let D := allocatedComparisonDimension m p
  let pNum := allocatedCommonScaleNumeric m p cLate P Eraw
  let pa := allocatedCommonRefinedSourceLog m p cEarly P e 0 Esite
  let ps := allocatedCommonRefinedSourceLog m p cLate P e Eraw Esite
  let w := allocatedSiteKernelMaskLog m P
  let v := allocatedIdealProfileLog m pa e
  let error := allocatedReferenceIdealError m D P Eraw
  let lengthLog := allocatedIdealScaleLog m D pNum e w error
  let gainLog := allocatedProfileGainLog m D P w
  let Pbase := allocatedIdealSourceBudget m D pNum e w error
  let lateLog := allocatedSpatialLateLog (G := G) B Pbase Pbase
  let F := allocatedProfileFourierOutput (allocatedActualProfileInput m D pNum e gainLog lengthLog)
  let Qraw := allocatedSourceSamplingBudget m dim A Pbase (E + 1 + 1) lateLog F
  sourceCoverParameter dim Kraw P pNum Qraw (allocatedSiteErrorFourierOutput m ps w v)
    (allocatedSeparatedGeometryLog m P pa ps w v (E + 1 + 1))

theorem allocatedCanonicalCoverParameter_le_common (dim A Kraw : ℕ)
    {p cEarly cLate P e E : ℝ} (hp : 0 ≤ p) (hcEarly : 0 ≤ cEarly)
    (hc : cEarly ≤ cLate) (hP : 0 ≤ P) (he : 0 ≤ e) (hE : 0 ≤ E) :
    allocatedCanonicalCoverParameter (G := G) B dim A Kraw p cEarly cLate P e E ≤
      allocatedCommonCoverParameter (G := G) B dim A Kraw p cLate P e (E + 1) := by
  let Esite := allocatedOriginalCoverAccuracy P (E + 1 + 1)
  let pa := allocatedCommonRefinedSourceLog m p cEarly P e 0 Esite
  let ps := allocatedCommonRefinedSourceLog m p cLate P e (E + 1 + 1 + 4) Esite
  let w := allocatedSiteKernelMaskLog m P
  let va := allocatedIdealProfileLog m pa e
  let vs := allocatedIdealProfileLog m ps e
  have hEsite : 0 ≤ Esite := by
    have hs := coefficientErrorSpatialLog_nonneg hP
    dsimp [Esite, allocatedOriginalCoverAccuracy]
    linarith
  have hpa : 0 ≤ pa := (allocatedCommonRefinedSourceLog_bounds m hp hcEarly hP he (le_refl 0) hEsite).1
  have hps : 0 ≤ ps := (allocatedCommonRefinedSourceLog_bounds m hp (hcEarly.trans hc) hP he
    (by linarith : 0 ≤ E + 1 + 1 + 4) hEsite).1
  have haps : pa ≤ ps := allocatedCommonRefinedSourceLog_mono m hp hcEarly hP he (le_refl 0)
    le_rfl hc le_rfl le_rfl (by linarith) le_rfl
  have hw : 0 ≤ w := allocatedSiteKernelMaskLog_nonneg m hP
  have hva : 0 ≤ va := allocatedIdealProfileLog_nonneg m hpa he
  have hvs : va ≤ vs := allocatedIdealProfileLog_mono m hpa he haps le_rfl
  have hFourier := allocatedSiteErrorFourierOutput_mono m hps hw hva le_rfl le_rfl hvs
  have hFourier0 : 0 ≤ allocatedSiteErrorFourierOutput m ps w va :=
    hps.trans (allocatedSiteErrorFourier_budgets m hps hw hva).2.2.2.2.1
  have hGeometry := allocatedSeparatedGeometryLog_le_original m hpa hw hva haps hvs (P := P) (E := E + 1 + 1)
  have hGeometry0 := allocatedSeparatedGeometryLog_nonneg m hP hpa hps hw hva (by linarith : 0 ≤ E + 1 + 1)
  unfold allocatedCanonicalCoverParameter allocatedCommonCoverParameter sourceCoverParameter
  dsimp only
  change _ + (allocatedSiteErrorFourierOutput m ps w va) ^ 2 +
      (allocatedSeparatedGeometryLog m P pa ps w va (E + 1 + 1)) ^ 2 ≤
    _ + (allocatedSiteErrorFourierOutput m ps w vs) ^ 2 +
      (allocatedOriginalGeometryLog m P ps w vs (E + 1 + 1)) ^ 2
  gcongr

end CoverParameter

theorem exists_allocatedCanonicalCoverThreshold_bound (m dim A Kraw Ksite : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧
    ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] {p cEarly cLate P e E : ℝ},
      0 ≤ p → 0 ≤ cEarly → cEarly ≤ cLate → 0 ≤ P → 0 ≤ e → 0 ≤ E →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
      (allocatedCanonicalCoverParameter (G := G) B dim A Kraw p cEarly cLate P e E + Ksite) ^ Ksite ≤
        (p + cLate + P + e + E + a) ^ a := by
  obtain ⟨b, hb, hbound⟩ := exists_allocatedCommonCoverThreshold_bound m dim A Kraw Ksite
  let a := b + 2
  have ha : 2 ≤ a := by dsimp [a]; omega
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ p cEarly cLate P e E hp hcEarly hc hP he hE hvars
  have hparam := allocatedCanonicalCoverParameter_le_common (G := G) B dim A Kraw hp hcEarly hc hP he hE
  have hparam0 : 0 ≤ allocatedCanonicalCoverParameter (G := G) B dim A Kraw p cEarly cLate P e E :=
    zero_le_one.trans (sourceCoverParameter_bounds dim Kraw hP).1
  have hfirst := pow_le_pow_left₀ (add_nonneg hparam0 (Nat.cast_nonneg Ksite))
    (add_le_add hparam (le_refl (Ksite : ℝ))) Ksite
  have hsecond := hbound B hp (hcEarly.trans hc) hP he (show 0 ≤ E + 1 by linarith) hvars
  have hbase : p + cLate + P + e + (E + 1) + b ≤ p + cLate + P + e + E + a := by
    dsimp [a]
    push_cast
    linarith
  have hbase1 : 1 ≤ p + cLate + P + e + E + (a : ℝ) := by
    have har : (2 : ℝ) ≤ a := Nat.cast_le.mpr ha
    linarith
  have hcLate := hcEarly.trans hc
  exact ((hfirst.trans hsecond).trans (pow_le_pow_left₀ (by positivity) hbase b)).trans
    (pow_le_pow_right₀ hbase1 (by dsimp [a]; omega))

theorem exists_regularizedCanonicalCoverThreshold_bound (m dim A₀ Kraw Ksite : ℕ) (A T : ℝ≥0) :
    ∃ a : ℕ, 2 ≤ a ∧
    ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
      {p cEarly cLate P E : ℝ}, 0 ≤ p → 0 ≤ cEarly → cEarly ≤ cLate → 0 ≤ P → 0 ≤ E →
      dim ≤ m + 1 → (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
      (∀ j, (Fintype.card (I j) : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
      (allocatedCanonicalCoverParameter (G := G) B dim A₀ Kraw p cEarly cLate P
        (allocatedCommonSmoothingLog B dim A T p P E) E + Ksite) ^ Ksite ≤
        (p + cLate + P + E + a) ^ a := by
  obtain ⟨a, ha, hbound⟩ := exists_fixedRegularizedCommonCoverThreshold_bound m dim A₀ Kraw Ksite A T
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ p cEarly cLate P E hp hcEarly hc hP hE hdim hvars hI hn
  have he := allocatedCommonSmoothingLog_nonneg B dim A T hp hP hE
  have hparam := allocatedCanonicalCoverParameter_le_common (G := G) B dim A₀ Kraw hp hcEarly hc hP he hE
  have hparam0 : 0 ≤ allocatedCanonicalCoverParameter (G := G) B dim A₀ Kraw p cEarly cLate P
      (allocatedCommonSmoothingLog B dim A T p P E) E :=
    zero_le_one.trans (sourceCoverParameter_bounds dim Kraw hP).1
  exact (pow_le_pow_left₀ (add_nonneg hparam0 (Nat.cast_nonneg Ksite))
    (add_le_add hparam (le_refl (Ksite : ℝ))) Ksite).trans
      (hbound B hp (hcEarly.trans hc) hP hE hdim hvars hI hn)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedNormalizedSiteTwist
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

def normalizedSiteTwistProduct {X Y : Type*} (f : X → ℂ) (g : Y → ℂ) (v : X × Y) : ℂ :=
  f v.1 * g v.2

theorem normalizedSiteTwistProduct_bounds {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℂ) (g : Y → ℂ) {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hnf : ∀ x, ‖f x‖ ≤ 1) (hng : ∀ y, ‖g y‖ ≤ 1) :
    (∀ v, ‖normalizedSiteTwistProduct f g v‖ ≤ 1) ∧
      LipschitzWith (Lf + Lg) (normalizedSiteTwistProduct f g) := by
  have h1 : LipschitzWith Lf (fun v : X × Y => f v.1) := by
    simpa only [mul_one, Function.comp_def] using hf.comp LipschitzWith.prod_fst
  have h2 : LipschitzWith Lg (fun v : X × Y => g v.2) := by
    simpa only [mul_one, Function.comp_def] using hg.comp LipschitzWith.prod_snd
  refine ⟨?_, ?_⟩
  · intro v
    rw [normalizedSiteTwistProduct, norm_mul]
    exact (mul_le_mul (hnf _) (hng _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · have h := lipschitz_mul_of_bounds _ _ h1 h2 (Bf := 1) (Bg := 1)
      (fun v => hnf v.1) (fun v => hng v.2)
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [normalizedSiteTwistProduct, one_mul, add_comm] using h.dist_le_mul v w

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {A α : Type*} [Fintype A] [Fintype α] (e : A → ScalarSiteExpansion (Finset α))
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (r : ℝ≥0) (hr : 0 < r) (k : ∀ a, (e a).Term) (s : Finset α)
variable (f : (LayerSamplerAxis I n → ℝ) → ℂ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j a, coefficients (p j) a ∈ U j) (u : X → ℤ)

local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "base" => (fun w : MixedCoveredJetSource I single E n d =>
  fun j => mixedArrayRegroup (I j) (Fin (n j)) Unit ((Prod.fst w) j) ())

variable {Ksp : Type*} [Fintype Ksp]
variable (root : Ksp → ℤ) (spatialD : Matrix α Ksp ℤ) (spatialBase : X → ℤ)
variable [Fintype X] (spatialResidue : Option Ksp × X → ℤ) (q : X → ℕ)
variable (box : ℝ) (mesh : ℝ≥0) (H N : X → ℝ) {spatialModulus : ℕ}
variable (t : X → SpatialSiteLabel α spatialModulus box mesh)
variable [∀ a, NeZero ((e a).period (k a))]

theorem allocatedPhysicalSiteTwist_normalized
    (g : (((Σ j, J j) → UnitAddCircle) → ℂ))
    (hg : ∀ (u₀ : ∀ j, euclideanSubspace (U j)) (w₀ : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
      (∀ j, (QuotientAddGroup.mk (u₀ j) : euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w₀ j))) →
      (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w₀ j)) i| ≤ 1 / 4) →
      g (fun a => ((((u₀ a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
          (fun a => ((w₀ (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
          (allocatedFullMixedSiteValue (R := R) U b w₀) / 2)
    (period : ℕ) (label : (∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period))
    (w : MixedCoveredJetSource I (fun _ : Fin m => Unit) E n d)
    (hw : w ∈ mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)))
    (hphysical : chart w = physicalSingleSiteValue U d p hm (fun x => (u x : ℝ)))
    (hN : ∀ x, N x ≠ 0) :
    let gridResidue : ∀ a, ZMod ((e a).period (k a)) :=
      fun a => ((base w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a)))
    let coord := allocatedFullMixedSiteValue (R := R) U b (base w)
    let smooth := physicalResidueSpatialSmooth root spatialD spatialBase spatialResidue q box mesh H N t s
    (physicalResidueSpatialSiteFactor root spatialD spatialBase spatialResidue q box mesh H t s u *
      g (fun a => (((eval (fun x => (u x : ℝ)) (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle))) *
      allocatedMaskedSiteChartFactor B U b S o hb bW d r hr period label f
        (physicalSingleSiteValue U d p hm (fun x => (u x : ℝ))) =
      (physicalResidueSpatialMask root spatialD spatialBase spatialResidue q box mesh t s u *
        (if mixedCoveredSiteResidue d period w = label then (1 : ℂ) else 0)) *
        ∑ gridLabel : ∀ a, ZMod ((e a).period (k a)),
          (if gridResidue = gridLabel then (1 : ℂ) else 0) *
            normalizedSiteTwistProduct smooth
              (allocatedNormalizedGridIdealFactor B U b S e selected r hr k s gridLabel f)
              ((fun x => (u x : ℝ) / N x), coord) := by
  intro gridResidue coord smooth
  have hsum : (∑ gridLabel : ∀ a, ZMod ((e a).period (k a)),
      (if gridResidue = gridLabel then (1 : ℂ) else 0) *
        normalizedSiteTwistProduct smooth
          (allocatedNormalizedGridIdealFactor B U b S e selected r hr k s gridLabel f)
          ((fun x => (u x : ℝ) / N x), coord)) =
      normalizedSiteTwistProduct smooth
        (allocatedNormalizedGridIdealFactor B U b S e selected r hr k s gridResidue f)
        ((fun x => (u x : ℝ) / N x), coord) := by simp
  rw [hsum, mul_assoc]
  rw [allocatedNormalizedGridIdealFactor_physical B U b S e selected r hr k s f
    o hb bW d p hm (fun x => (u x : ℝ)) g hg period label w hw hphysical]
  rw [physicalResidueSpatialSiteFactor_normalized root spatialD spatialBase spatialResidue q
    box mesh H N t s hN u]
  dsimp only [normalizedSiteTwistProduct, smooth, coord, gridResidue]
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedGenuineKernelBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

def allocatedGenuineKernelErrorLog {A : Type*} [Semiring A] (m : ℕ) (D P : A) : A :=
  D * ((m * 2 ^ (m + 1) : ℕ) * P) + D ^ 3 * ((m + 1 : ℕ) * P)

theorem allocatedGenuineKernelErrorLog_nonneg (m : ℕ) {D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) :
    0 ≤ allocatedGenuineKernelErrorLog m D P := by
  unfold allocatedGenuineKernelErrorLog
  positivity

theorem allocatedGenuineKernelError_exp_bound {m : ℕ}
    (I : Fin m → Type*) [∀ j, Fintype (I j)] (n : Fin m → ℕ)
    (O K : Fin m → Type*) [∀ j, Fintype (O j)] [∀ j, Fintype (K j)]
    {M period : ℕ} {D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hM : (M : ℝ) ≤ Real.exp P) (hperiod : period ≤ M ^ (m + 1))
    (hm : (m : ℝ) ≤ D) (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D)
    (hO : ∀ j, (Fintype.card (O j) : ℝ) ≤ D)
    (hK : ∀ j, (Fintype.card (K j) : ℝ) ≤ D) :
    (layerKernelIndexBound m M : ℝ) ^ Fintype.card (LayerSamplerAxis I n) *
      coefficientDeckPeriodCap O K period ≤ Real.exp (allocatedGenuineKernelErrorLog m D P) := by
  have hindex := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg (layerKernelIndexBound m M))
    (layerKernelIndexBound_le_exp m hM) (by positivity) _ haxes
  have hperiodExp : (period : ℝ) ≤ Real.exp ((m + 1 : ℕ) * P) := by
    calc
      _ ≤ (M : ℝ) ^ (m + 1) := by exact_mod_cast hperiod
      _ ≤ (Real.exp P) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul _ _).symm
  have hdeck := coefficientDeckPeriodCap_exp_bound O K period hD (by positivity) hm hO hK hperiodExp
  exact (mul_le_mul hindex hdeck (coefficientDeckPeriodCap_nonneg O K period)
    (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm

end Erdos3.VectorPolynomial

end

end OAI
end

