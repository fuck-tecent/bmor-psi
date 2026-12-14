import Conjectures.Erdos.ProgressionsPort.G0030
import Conjectures.Erdos.ProgressionsPort.G0138
import Conjectures.Erdos.ProgressionsPort.G0145
import Conjectures.Erdos.ProgressionsPort.G0146

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.AllocatedPhysicalExpansionMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))

local notation "rowTypes" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowTypes j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rowTypes I n grid
local notation "baseVolume" => (allocatedFullGridNaturalVolume B U b S rowSets *
  coveredJetArrayScale (O := rowTypes) U * ∏ a, allocatedLongJetOutputScale B U b S (O := rowTypes) a)

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (q d period : ℕ) [NeZero d] [NeZero period]
variable (r : ℝ≥0) (hr : 0 < r)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
local notation "cutoff" => allocatedProductSiteCutoff B U b S rowSets o hb bW d r hr
local notation "mask" => allocatedClippedPrefactorSiteMask B U b S rowSets x y₀ q d period
local notation "residue" => (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q)
local notation "inverseNormalizer" => ((allocatedProductIdealNormalizer B U b S rowSets : ℝ) : ℂ)⁻¹

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] fullGridCoverAxisDecidableEq

variable (e : {a // allocatedGridAxis (I := I) U b S.value a} → ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

variable {T : Type*} [Fintype T] (a : T → ℂ)
variable (f : T → Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)
local notation "LongSpace" => ((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle))
local notation "GridSpace" => ((Σ j, J j) → UnitAddCircle)

variable {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j e, coefficients (p j) e ∈ U j)

theorem allocatedFiniteModelPhysicalCoefficientMass_le
    {A : ℝ} (hA : (∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)),
      ∑ i, ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤ A)
    {Nt V Cc Hs : {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {Lg : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) Lg (Hs a)) :
    (∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)),
      ∑ i, ∑ k, ‖((2 : ℂ) ^ Fintype.card (Finset (Fin dim)) *
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i) * coverSiteCoefficient e k‖) ≤
      (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * A *
        ((2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a) := by
  rw [finiteNestedSiteExpansion_mass]
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_pow, htwo]
  have hA0 : 0 ≤ A := (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))).trans hA
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity))
    (coverSiteCoefficient_bound e he) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    (mul_nonneg (by positivity) hA0)

include hb bW in

theorem allocatedFiniteModelPhysicalCoefficientMass_le_exp
    {M F A Pper Op : ℝ} (hM : 0 ≤ M)
    (hpref : ‖inverseNormalizer‖ *
      (M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period) ≤ Real.exp F)
    (hperiod : (period : ℝ) ≤ Real.exp Pper)
    (hA : (∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)),
      ∑ i, ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
      ‖inverseNormalizer‖ *
        ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^
          Fintype.card (Finset (Fin dim)) *
          (M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period) * Real.exp A))
    {Nt V Hs : {a // allocatedGridAxis (I := I) U b S.value a} → ℝ} {Lg : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Real.exp Op) Lg (Hs a)) :
    (∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)),
      ∑ i, ∑ k, ‖((2 : ℂ) ^ Fintype.card (Finset (Fin dim)) *
        allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i) * coverSiteCoefficient e k‖) ≤
      Real.exp (2 * Fintype.card (Finset (Fin dim)) + F +
        Fintype.card (Finset (Fin dim)) * ((∑ j, Fintype.card (J j) : ℕ) * Pper) + A +
        Fintype.card {a // allocatedGridAxis (I := I) U b S.value a} * Op) := by
  let sites := Fintype.card (Finset (Fin dim))
  let labelLog : ℝ := sites * ((∑ j, Fintype.card (J j) : ℕ) * Pper)
  have hlabels := allocatedResidueLabels_le_exp (S := Finset (Fin dim)) U b hb bW period hperiod
  have hlong : (∑ label : Finset (Fin dim) → ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)),
      ∑ i, ‖allocatedProductMaskedIdealCoefficient B U b S rowSets x y₀ q d period a label i‖) ≤
      Real.exp (F + labelLog + A) := by
    apply hA.trans
    calc
      _ = (‖inverseNormalizer‖ *
          (M ^ Fintype.card (LayerSamplerAxis I n) * coefficientDeckPeriodCap rowTypes E period)) *
          ((Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, E j → ZMod period)) : ℝ) ^ sites * Real.exp A) := by ring
      _ ≤ Real.exp F * (Real.exp labelLog * Real.exp A) :=
        mul_le_mul hpref (mul_le_mul_of_nonneg_right hlabels (Real.exp_nonneg _))
          (by positivity) ((mul_nonneg (norm_nonneg _)
            (mul_nonneg (pow_nonneg hM _) (coefficientDeckPeriodCap_nonneg rowTypes E period))).trans hpref)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, add_assoc]
  have htwo : (2 : ℝ) ^ sites ≤ Real.exp sites := by
    rw [show (sites : ℝ) = sites * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  apply (allocatedFiniteModelPhysicalCoefficientMass_le B U b S x y₀ q d period e a hlong he).trans
  simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  calc
    _ ≤ (Real.exp sites * Real.exp (F + labelLog + A)) *
        (Real.exp sites * Real.exp (Fintype.card {a // allocatedGridAxis (I := I) U b S.value a} * Op)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)) (by positivity) (by positivity)
    _ = _ := by simp only [← Real.exp_add]; congr 1; dsimp [sites, labelLog]; ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRecenteredL1Source
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

theorem finiteWeightedComplex_norm_sq_le {A : Type*} [Fintype A] (c f : A → ℂ) :
    ‖∑ a, c a * f a‖ ^ 2 ≤ (∑ a, ‖c a‖) * ∑ a, ‖c a‖ * ‖f a‖ ^ 2 := by
  have hn : ‖∑ a, c a * f a‖ ≤ ∑ a, ‖c a‖ * ‖f a‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun a => c a * f a)
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun a _ => norm_nonneg (c a))
    (fun a _ => mul_nonneg (norm_nonneg (c a)) (sq_nonneg ‖f a‖))
    (fun a _ => by ring_nf; exact le_refl _)

theorem finiteSource_real_le_of_square_perturbation {A : Type*} [Fintype A]
    (c f g : A → ℂ) {κ W E δ : ℝ}
    (hsource : κ ≤ (∑ a, c a * f a).re)
    (hmass : (∑ a, ‖c a‖) ≤ W)
    (herror : (∑ a, ‖c a‖ * ‖f a - g a‖ ^ 2) ≤ E)
    (hδ : 0 ≤ δ) (hcost : W * E ≤ δ ^ 2) :
    κ - δ ≤ (∑ a, c a * g a).re := by
  have hn := finiteWeightedComplex_norm_sq_le c (fun a => f a - g a)
  have hprod := mul_le_mul hmass herror
    (Finset.sum_nonneg (fun a _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))
    ((Finset.sum_nonneg (fun a _ => norm_nonneg _)).trans hmass)
  have hnorm : ‖∑ a, c a * (f a - g a)‖ ≤ δ :=
    (sq_le_sq₀ (norm_nonneg _) hδ).mp (hn.trans (hprod.trans hcost))
  simp only [mul_sub, Finset.sum_sub_distrib] at hnorm
  have hr := (Complex.re_le_norm ((∑ a, c a * f a) - ∑ a, c a * g a)).trans hnorm
  rw [Complex.sub_re] at hr
  linarith

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

variable {X K : Type*} [Fintype X] [Fintype K] {dim : ℕ}
variable (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
variable (root : K → ℤ) (D : Matrix (Fin dim) K ℤ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option K) X stride))
variable (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
variable (H T : X → ℝ) (hH : ∀ x, 0 < H x) (hT : ∀ x, 0 < T x)
variable {Wsp Lsp : ℝ} (hLsp : 0 < Lsp) (hsc : ∀ x, H x = (1 + Wsp) * T x)
variable (hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
variable (hprofile : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
local notation "Cube" => (X → (Unit ⊕ Fin dim) → ℤ)
local notation "window" => spatialWindow (α := Fin dim) H 4
local notation "scale" => ((∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (H x) (T x) Lsp i) : ℝ)
local notation "factor" => (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card X
local notation "reconstruct" => (fun a : cells => physicalResidueReconstruction root D base
  (boundedColumnResidueRepresentative stride (Subtype.val a)) stride)
local notation "target" a => columnResiduePattern stride
  (standardPhysicalCubeFrame (physicalCubeRootDifferences root D 0 (boundedColumnResidueRepresentative stride a)))
local notation "V₁" => referenceJetEnvelopeWidths (q := dim) stride H

include hs hV hZ hH hT hLsp hsc hrows hprofile in
theorem physicalReconstruction_weighted_sampled_error
    (ψ test : Cube → ℂ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ : ∀ w ∈ window, ‖ψ w‖ ≤ Cψ) (htest : ∀ w, ‖test w‖ ≤ 1)
    (error : Cube → ℝ) (he0 : ∀ w, 0 ≤ error w) {E : ℝ}
    (he : ∀ a : cells,
      (0 < ∑' z, selectedResidueSmoothWeight stride {target a.val} V₁ z) ∧
      selectedResidueDensityMass stride {target a.val} V₁
        (fun z => error (translatePhysicalCube base (standardPhysicalCubeOutput z))) ≤ E) :
    (∑ t : cells × window,
      ‖(selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
        test (reconstruct t.1 t.2.val)‖ * error (reconstruct t.1 t.2.val)) ≤ Cψ * (factor * E) := by
  have hscale : 0 < scale := Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hH x) (hT x) hLsp i))
  have hmass (a : cells) : (∑ w ∈ window, error (reconstruct a w)) ≤ (factor * E) * scale := by
    have hv := referenceJetEnvelopeWidths_pos (q := dim) stride hs H hH
    have hraw := physicalReconstruction_sum_le_sampled_mass stride hs root D a.val H hH hrows hprofile
      (fun w => error (translatePhysicalCube base w)) (fun w => he0 _) (he a).1
    have hvol := referenceJetEnvelope_anisotropic_volume (q := dim) stride hs H T hLsp.ne' hsc
    have hvol0 : 0 ≤ (3 / 2 : ℝ) ^ Fintype.card (Option (Fin dim) × X) *
        (∏ i, residueProfileWidth stride V₁ i) /
        (smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) :=
      div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
        (Finset.prod_nonneg (fun i _ => (residueProfileWidth_pos stride V₁ hs hv i).le)))
        (pow_pos smoothProbabilityProfile_pos_zero _).le
    have hh := hraw.trans (mul_le_mul_of_nonneg_left (he a).2 hvol0)
    rw [hvol] at hh
    simp_rw [← physicalResidueReconstruction_translate root D base] at hh
    exact hh.trans_eq (by ring)
  exact selectedResidue_coefficient_tail_of_window_mass stride cells V hV hZ window ψ
    (fun a w => test (reconstruct a w)) (fun a w => error (reconstruct a w))
    hscale hCψ hψ (fun _ w => htest _) (fun _ w => he0 _) hmass

include hs hV hZ hH hT hLsp hsc hrows hprofile in
theorem physicalReconstruction_source_of_sampled_square
    (ψ test f g : Cube → ℂ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ : ∀ w ∈ window, ‖ψ w‖ ≤ Cψ) (htest : ∀ w, ‖test w‖ ≤ 1)
    {E κ δ : ℝ}
    (he : ∀ a : cells,
      (0 < ∑' z, selectedResidueSmoothWeight stride {target a.val} V₁ z) ∧
      selectedResidueDensityMass stride {target a.val} V₁
        (fun z => ‖f (translatePhysicalCube base (standardPhysicalCubeOutput z)) -
          g (translatePhysicalCube base (standardPhysicalCubeOutput z))‖ ^ 2) ≤ E)
    (hsource : κ ≤ (∑ t : cells × window,
      (selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
        test (reconstruct t.1 t.2.val) * f (reconstruct t.1 t.2.val)).re)
    (hδ : 0 ≤ δ) (hcost : (Cψ * ((Finset.card window : ℝ) / scale)) * (Cψ * (factor * E)) ≤ δ ^ 2) :
    κ - δ ≤ (∑ t : cells × window,
      (selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
        test (reconstruct t.1 t.2.val) * g (reconstruct t.1 t.2.val)).re := by
  have herr := physicalReconstruction_weighted_sampled_error stride hs root D base cells V hV hZ
    H T hH hT hLsp hsc hrows hprofile ψ test hCψ hψ htest
    (fun w => ‖f w - g w‖ ^ 2) (fun _ => sq_nonneg _) he
  have hscale : 0 < scale := Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hH x) (hT x) hLsp i))
  have hmass := selectedResidue_coefficient_tail stride cells V hV hZ window ψ
    (fun a w => test (reconstruct a w)) (fun _ _ => (1 : ℝ)) hscale hCψ zero_le_one
    hψ (fun _ w => htest _) (fun _ _ => le_rfl)
    (show (Finset.card window : ℝ) ≤ ((Finset.card window : ℝ) / scale) * scale by
      rw [div_mul_cancel₀ _ hscale.ne'])
  simp only [mul_one] at hmass
  exact finiteSource_real_le_of_square_perturbation _ _ _ hsource hmass herr hδ hcost

include hs hV hZ hH hT hLsp hsc hrows hprofile in
theorem physicalReconstruction_source_of_sampled_square_geometric
    (ψ test f g : Cube → ℂ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ : ∀ w ∈ window, ‖ψ w‖ ≤ Cψ) (htest : ∀ w, ‖test w‖ ≤ 1)
    {E κ δ : ℝ}
    (he : ∀ a : cells,
      (0 < ∑' z, selectedResidueSmoothWeight stride {target a.val} V₁ z) ∧
      selectedResidueDensityMass stride {target a.val} V₁
        (fun z => ‖f (translatePhysicalCube base (standardPhysicalCubeOutput z)) -
          g (translatePhysicalCube base (standardPhysicalCubeOutput z))‖ ^ 2) ≤ E)
    (hsource : κ ≤ (∑ t : cells × window,
      (selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
        test (reconstruct t.1 t.2.val) * f (reconstruct t.1 t.2.val)).re)
    (hδ : 0 ≤ δ) (hH1 : ∀ x, 1 ≤ H x)
    (hcost : (Cψ * ((9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin dim)) *
      (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card X)) * (Cψ * (factor * E)) ≤ δ ^ 2) :
    κ - δ ≤ (∑ t : cells × window,
      (selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
        test (reconstruct t.1 t.2.val) * g (reconstruct t.1 t.2.val)).re := by
  have herr := physicalReconstruction_weighted_sampled_error stride hs root D base cells V hV hZ
    H T hH hT hLsp hsc hrows hprofile ψ test hCψ hψ htest
    (fun w => ‖f w - g w‖ ^ 2) (fun _ => sq_nonneg _) he
  have hscale : 0 < scale := Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hH x) (hT x) hLsp i))
  have hmass := selectedResidue_coefficient_tail stride cells V hV hZ window ψ
    (fun a w => test (reconstruct a w)) (fun _ _ => (1 : ℝ)) hscale hCψ zero_le_one
    hψ (fun _ w => htest _) (fun _ _ => le_rfl)
    (show (Finset.card window : ℝ) ≤
      ((9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin dim)) *
        (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card X) * scale by
      simpa only [Fintype.card_fin, show (2 * (4 : ℝ) + 1) = 9 by norm_num] using
        spatialWindow_card_anisotropic (α := Fin dim) H T hH1 (by norm_num : (0 : ℝ) ≤ 4) hLsp.ne' hsc)
  simp only [mul_one] at hmass
  exact finiteSource_real_le_of_square_perturbation _ _ _ hsource hmass herr hδ hcost

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

variable {X K : Type*} [Fintype X] [Fintype K] {dim : ℕ}
variable (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
variable (root : K → ℤ) (D : Matrix (Fin dim) K ℤ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option K) X stride))
variable (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
variable (H T : X → ℝ) (hH : ∀ x, 0 < H x) (hT : ∀ x, 0 < T x)
variable {Wsp Lsp : ℝ} (hLsp : 0 < Lsp) (hsc : ∀ x, H x = (1 + Wsp) * T x)
variable (hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
variable (hprofile : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
local notation "Cube" => (X → (Unit ⊕ Fin dim) → ℤ)
local notation "window" => spatialWindow (α := Fin dim) H 4
local notation "scale" => ((∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (H x) (T x) Lsp i) : ℝ)
local notation "factor" => (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card X
local notation "reconstruct" => (fun a : cells => physicalResidueReconstruction root D base
  (boundedColumnResidueRepresentative stride (Subtype.val a)) stride)
local notation "target" a => columnResiduePattern stride
  (standardPhysicalCubeFrame (physicalCubeRootDifferences root D 0 (boundedColumnResidueRepresentative stride a)))
local notation "V₁" => referenceJetEnvelopeWidths (q := dim) stride H

include hs hV hZ hH hT hLsp hsc hrows hprofile in
theorem physicalReconstruction_source_of_sampled_l1_and_uniform
    (ψ test f ideal model : Cube → ℂ) {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ : ∀ w ∈ window, ‖ψ w‖ ≤ Cψ) (htest : ∀ w, ‖test w‖ ≤ 1)
    {E κ ε : ℝ} (hε : 0 ≤ ε) (hH1 : ∀ x, 1 ≤ H x)
    (he : ∀ a : cells,
      (0 < ∑' z, selectedResidueSmoothWeight stride {target a.val} V₁ z) ∧
      selectedResidueDensityMass stride {target a.val} V₁
        (fun z => ‖f (translatePhysicalCube base (standardPhysicalCubeOutput z)) -
          ideal (translatePhysicalCube base (standardPhysicalCubeOutput z))‖) ≤ E)
    (happrox : ∀ w, ‖ideal w - model w‖ ≤ ε)
    (hsource : κ ≤ (∑ t : cells × window,
      (selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
        test (reconstruct t.1 t.2.val) * f (reconstruct t.1 t.2.val)).re) :
    κ - Cψ * (factor * E + ((9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin dim)) *
      (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card X) * ε) ≤
      (∑ t : cells × window,
        (selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
          test (reconstruct t.1 t.2.val) * model (reconstruct t.1 t.2.val)).re := by
  let c := fun t : cells × window =>
    (selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
      test (reconstruct t.1 t.2.val)
  let W := (9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin dim)) *
    (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card X
  have herr := physicalReconstruction_weighted_sampled_error stride hs root D base cells V hV hZ
    H T hH hT hLsp hsc hrows hprofile ψ test hCψ hψ htest
    (fun w => ‖f w - ideal w‖) (fun _ => norm_nonneg _) he
  have hscale : 0 < scale := Finset.prod_pos (fun x _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hH x) (hT x) hLsp i))
  have hmass := selectedResidue_coefficient_tail stride cells V hV hZ window ψ
    (fun a w => test (reconstruct a w)) (fun _ _ => (1 : ℝ)) hscale hCψ zero_le_one
    hψ (fun _ w => htest _) (fun _ _ => le_rfl)
    (show (Finset.card window : ℝ) ≤ W * scale by
      simpa only [W, Fintype.card_fin, show (2 * (4 : ℝ) + 1) = 9 by norm_num] using
        spatialWindow_card_anisotropic (α := Fin dim) H T hH1 (by norm_num : (0 : ℝ) ≤ 4) hLsp.ne' hsc)
  simp only [mul_one] at hmass
  have herror : (∑ t : cells × window, ‖c t‖ *
      ‖f (reconstruct t.1 t.2.val) - model (reconstruct t.1 t.2.val)‖) ≤
      Cψ * (factor * E + W * ε) := by
    calc
      _ ≤ ∑ t : cells × window, ‖c t‖ *
          (‖f (reconstruct t.1 t.2.val) - ideal (reconstruct t.1 t.2.val)‖ + ε) := by
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le_norm_sub_add_norm_sub _ (ideal (reconstruct t.1 t.2.val)) _).trans
            (add_le_add le_rfl (happrox _))) (norm_nonneg _)
      _ = (∑ t : cells × window, ‖c t‖ *
          ‖f (reconstruct t.1 t.2.val) - ideal (reconstruct t.1 t.2.val)‖) +
          (∑ t : cells × window, ‖c t‖) * ε := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ Cψ * (factor * E) + (Cψ * W) * ε :=
        add_le_add herr (mul_le_mul_of_nonneg_right hmass hε)
      _ = _ := by ring
  have hn : ‖∑ t : cells × window, c t *
      (f (reconstruct t.1 t.2.val) - model (reconstruct t.1 t.2.val))‖ ≤
      Cψ * (factor * E + W * ε) := by
    exact (norm_sum_le _ _).trans (by simpa only [norm_mul] using herror)
  simp only [mul_sub, Finset.sum_sub_distrib] at hn
  have hr := (Complex.re_le_norm _).trans hn
  rw [Complex.sub_re] at hr
  change κ ≤ (∑ t : cells × window, c t * f (reconstruct t.1 t.2.val)).re at hsource
  change κ - Cψ * (factor * E + W * ε) ≤ _
  linarith only [hr, hsource]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory
open scoped BigOperators Classical

variable {X K : Type*} [Fintype X] [Fintype K] {dim : ℕ}
variable (stride : X → ℕ) (hs : ∀ x, 0 < stride x)
variable (root : K → ℤ) (D : Matrix (Fin dim) K ℤ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option K) X stride))
variable (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
variable (H T : X → ℝ) (hH : ∀ x, 0 < H x) (hT : ∀ x, 0 < T x)
variable {Wsp Lsp : ℝ} (hLsp : 0 < Lsp) (hsc : ∀ x, H x = (1 + Wsp) * T x)
variable (hrows : ∀ x i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H x)
variable (hprofile : ∀ x, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H x)
local notation "Cube" => (X → (Unit ⊕ Fin dim) → ℤ)
local notation "window" => spatialWindow (α := Fin dim) H 4
local notation "scale" => ((∏ x, ∏ i, physicalSpatialOutputScale (Fin dim) (H x) (T x) Lsp i) : ℝ)
local notation "factor" => (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
  (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card X
local notation "reconstruct" => (fun a : cells => physicalResidueReconstruction root D base
  (boundedColumnResidueRepresentative stride (Subtype.val a)) stride)
local notation "target" a => columnResiduePattern stride
  (standardPhysicalCubeFrame (physicalCubeRootDifferences root D 0 (boundedColumnResidueRepresentative stride a)))
local notation "V₁" => referenceJetEnvelopeWidths (q := dim) stride H

include hs hV hZ hH hT hLsp hsc hrows hprofile in

theorem physicalReconstruction_source_of_haar_l1_surrogate
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (s : Cube → Z) (f ideal surrogate : Z → ℂ) (model ψ test : Cube → ℂ)
    (hf : Measurable f) (hi : Measurable ideal) (hg : Measurable surrogate)
    {Cf Cg : ℝ} (hfb : ∀ z, ‖f z‖ ≤ Cf) (hgb : ∀ z, ‖surrogate z‖ ≤ Cg)
    {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ : ∀ w ∈ window, ‖ψ w‖ ≤ Cψ) (htest : ∀ w, ‖test w‖ ≤ 1)
    {E δ εsample κ ε : ℝ} (hε : 0 ≤ ε) (hH1 : ∀ x, 1 ≤ H x)
    (hmass : (∫ z, ‖f z - ideal z‖ ∂μ) ≤ E)
    (happrox : ∀ z, ‖ideal z - surrogate z‖ ≤ δ)
    (he : ∀ a : cells,
      (0 < ∑' z, selectedResidueSmoothWeight stride {target a.val} V₁ z) ∧
      selectedResidueDensityMass stride {target a.val} V₁
        (fun z => ‖f (s (translatePhysicalCube base (standardPhysicalCubeOutput z))) -
          surrogate (s (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤
        (∫ z, ‖f z - surrogate z‖ ∂μ) + εsample)
    (htrunc : ∀ w, ‖ideal (s w) - model w‖ ≤ ε)
    (hsource : κ ≤ (∑ t : cells × window,
      (selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
        test (reconstruct t.1 t.2.val) * f (s (reconstruct t.1 t.2.val))).re) :
    κ - Cψ * (factor * (E + 2 * δ + εsample) +
      ((9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin dim)) *
        (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card X) * ε) ≤
      (∑ t : cells × window,
        (selectedResidueCellWeight stride cells V t.1 : ℂ) * (ψ t.2.val / (scale : ℂ)) *
          test (reconstruct t.1 t.2.val) * model (reconstruct t.1 t.2.val)).re := by
  apply physicalReconstruction_source_of_sampled_l1_and_uniform stride hs root D base cells V hV hZ
    H T hH hT hLsp hsc hrows hprofile ψ test (fun w => f (s w)) (fun w => ideal (s w)) model
    hCψ hψ htest hε hH1 ?_ htrunc hsource
  intro a
  obtain ⟨hZa, hsample⟩ := he a
  refine ⟨hZa, ?_⟩
  exact selectedResidueDensityMass_l1_surrogate μ stride {target a.val} V₁
    (referenceJetEnvelopeWidths_pos stride hs H hH) hZa
    (fun z => s (translatePhysicalCube base (standardPhysicalCubeOutput z))) f ideal surrogate
    hf hi hg hfb hgb happrox hmass hsample

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_translated_physical_jet_l1_perturbation (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I : Type*}
    [Fintype I] [DecidableEq I]
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j t, (rows j t).card ≤ j.val + 1)
    {T : ℝ} (_hP : 0 ≤ T) (_hn : (Fintype.card I : ℝ) ≤ T)
    (_hd : (Fintype.card (Option (Fin dim) × I) : ℝ) ≤ T)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (base : I → ℤ) (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp T)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp T) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp T) (_hεP : 1 / ε ≤ Real.exp T)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((T + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((T + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option (Fin dim)) I stride)) (_hG : G.Nonempty)
    (V : Option (Fin dim) × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (f g : (JetAmbientIndex O J → UnitAddCircle) → ℂ)
    (Lf Lg Cf Cg : ℝ≥0) (_hf : LipschitzWith Lf f) (_hg : LipschitzWith Lg g)
    (_hfb : ∀ y, ‖f y‖ ≤ Cf) (_hgb : ∀ y, ‖g y‖ ≤ Cg)
    {η : ℝ} (_hη : 0 < η)
    (_hdim : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ T)
    (_hLf : (Lf : ℝ) ≤ Real.exp T) (_hLg : (Lg : ℝ) ≤ Real.exp T)
    (_hCf : (Cf : ℝ) ≤ Real.exp T) (_hCg : (Cg : ℝ) ≤ Real.exp T)
    (_hjet : (∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) ≤ Real.exp T)
    (_hηT : η⁻¹ ≤ Real.exp T)
    (ideal : EuclideanJetLayers U O → ℂ) (_hi : Measurable ideal)
    {δ : ℝ} (_happrox : ∀ y, ‖ideal y - g (coveredJetAmbientTorus U 1 y)‖ ≤ δ)
    {E : ℝ} (_hmass : (∫ y, ‖f (coveredJetAmbientTorus U 1 y) - ideal y‖
        ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) ≤ E),
    ∃ _hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
      selectedResidueDensityMass stride G V (fun z =>
        ‖f (coveredJetAmbientTorus U 1
          (physicalCubeRowSample U q rows p _hm (translatePhysicalCube base (standardPhysicalCubeOutput z)))) -
          ideal (physicalCubeRowSample U q rows p _hm (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ E + 2 * δ + (2 * η + ε) := by
  obtain ⟨A, hA, hsample⟩ := exists_physical_jet_l1_perturbation_budgeted m dim
  refine ⟨A, hA, ?_⟩
  intro I _ _ J O _ _ rows hinj hrows T hT hn hd U _ _ _ μ _ _ ν _ _ base p hp hm q hq hqT stride hs R S ρ ε
    hS hST hρ hε hρT hεT hstride H hsize hrank hR G hG V hV hwidth
    f g Lf Lg Cf Cg hf hg hfb hgb η hη hdim hLf hLg hCf hCg hjet hηT ideal hi δ happ E hmass
  let p' := fun j => translate (fun x => (base x : ℝ)) (p j)
  have hp' (j) : DegreeLE (1 : I → ℕ) (j.val + 1) (p' j) :=
    degreeLE_translate _ (fun _ => Nat.zero_lt_one) _ _ (hp j)
  have hm' (j) : ∀ ex, coefficients (p' j) ex ∈ U j :=
    coefficients_translate_mem (U j) _ (p j) (hm j)
  have hrank' (j) : HasLayerSamplingRank (j.val + 1) H R (U j) (p' j) :=
    (hasLayerSamplingRank_translate_iff _ _ H R (U j) (p j) (hp j)).mpr (hrank j)
  obtain ⟨hZ, he⟩ := hsample rows hinj hrows hT hn hd U μ ν p' hp' hm' q hq hqT stride hs
    hS hST hρ hε hρT hεT hstride H hsize hrank' hR G hG V hV hwidth
    f g Lf Lg Cf Cg hf hg hfb hgb hη hdim hLf hLg hCf hCg hjet hηT ideal hi happ hmass
  refine ⟨hZ, ?_⟩
  have hid (z : Option (Fin dim) × I → ℤ) :
      physicalCubeRowSample U q rows p' hm' (standardPhysicalCubeOutput z) =
        physicalCubeRowSample U q rows p hm (translatePhysicalCube base (standardPhysicalCubeOutput z)) :=
    physicalCubeRowSample_translate U q rows p hm base _
  simp only [hid] at he
  exact he

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_physical_rows_l1_source (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I : Type*}
    [Fintype I] [DecidableEq I]
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j t, (rows j t).card ≤ j.val + 1)
    {T : ℝ} (_hP : 0 ≤ T) (_hn : (Fintype.card I : ℝ) ≤ T)
    (_hd : (Fintype.card (Option (Fin dim) × I) : ℝ) ≤ T)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (base : I → ℤ) (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp T)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp T) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp T) (_hεP : 1 / ε ≤ Real.exp T)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((T + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((T + A) ^ A) ≤ R)
    (f g : (JetAmbientIndex O J → UnitAddCircle) → ℂ)
    (Lf Lg Cf Cg : ℝ≥0) (_hf : LipschitzWith Lf f) (_hg : LipschitzWith Lg g)
    (_hfb : ∀ y, ‖f y‖ ≤ Cf) (_hgb : ∀ y, ‖g y‖ ≤ Cg)
    {η : ℝ} (_hη : 0 < η)
    (_hdim : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ T)
    (_hLf : (Lf : ℝ) ≤ Real.exp T) (_hLg : (Lg : ℝ) ≤ Real.exp T)
    (_hCf : (Cf : ℝ) ≤ Real.exp T) (_hCg : (Cg : ℝ) ≤ Real.exp T)
    (_hjet : (∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) ≤ Real.exp T)
    (_hηT : η⁻¹ ≤ Real.exp T)
    (ideal : EuclideanJetLayers U O → ℂ) (_hi : Measurable ideal)
    {δ : ℝ} (_happrox : ∀ y, ‖ideal y - g (coveredJetAmbientTorus U 1 y)‖ ≤ δ)
    {E : ℝ} (_hmass : (∫ y, ‖f (coveredJetAmbientTorus U 1 y) - ideal y‖
        ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) ≤ E),
    ∀ {K : Type*} [Fintype K]
      (root : K → ℤ) (D : Matrix (Fin dim) K ℤ)
      (cells : Finset (ColumnResiduePattern (Option K) I stride))
      (V : Option K × I → ℝ) (_hV : ∀ z, 0 < V z)
      (_hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (Hsp Tsp : I → ℝ) (_hHsp : ∀ i, 0 < Hsp i) (_hTsp : ∀ i, 0 < Tsp i)
      {Wsp Lsp : ℝ} (_hLsp : 0 < Lsp) (_hsc : ∀ i, Hsp i = (1 + Wsp) * Tsp i)
      (_hrowsize : ∀ i a, (∑ k, |(physicalCubeCoefficient root D a k : ℝ)|) ≤ Hsp i)
      (_hprofile : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * Hsp i)
      (_hH1 : ∀ i, 1 ≤ Hsp i)
      (_hwidth : ∀ z, ρ * H z.2 ≤ referenceJetEnvelopeWidths (q := dim) stride Hsp z),
    let window := spatialWindow (α := Fin dim) Hsp 4
    let scale : ℝ := ∏ i, ∏ a, physicalSpatialOutputScale (Fin dim) (Hsp i) (Tsp i) Lsp a
    let reconstruct := fun a : cells => physicalResidueReconstruction root D base
      (boundedColumnResidueRepresentative stride a.val) stride
    let point := physicalCubeRowSample U q rows p _hm
    ∀ (ψ test : (I → (Unit ⊕ Fin dim) → ℤ) → ℂ) (model : EuclideanJetLayers U O → ℂ)
      {Cψ κ εtrunc : ℝ} (_hCψ : 0 ≤ Cψ)
      (_hψ : ∀ w ∈ window, ‖ψ w‖ ≤ Cψ) (_htest : ∀ w, ‖test w‖ ≤ 1)
      (_hεtrunc : 0 ≤ εtrunc) (_htrunc : ∀ y, ‖ideal y - model y‖ ≤ εtrunc),
      κ ≤ (∑ t : cells × window, (selectedResidueCellWeight stride cells V t.1 : ℂ) *
        (ψ t.2.val / (scale : ℂ)) * test (reconstruct t.1 t.2.val) *
        f (coveredJetAmbientTorus U 1 (point (reconstruct t.1 t.2.val)))).re →
      κ - Cψ * (((30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × I) *
        (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card I) * (E + 2 * δ + (2 * η + ε)) +
        ((9 : ℝ) ^ Fintype.card (I × (Unit ⊕ Fin dim)) *
          (((1 + Wsp) / Lsp) ^ dim) ^ Fintype.card I) * εtrunc) ≤
        (∑ t : cells × window, (selectedResidueCellWeight stride cells V t.1 : ℂ) *
          (ψ t.2.val / (scale : ℂ)) * test (reconstruct t.1 t.2.val) *
          model (point (reconstruct t.1 t.2.val))).re := by
  obtain ⟨A, hA, hsample⟩ := exists_translated_physical_jet_l1_perturbation m dim
  refine ⟨A, hA, ?_⟩
  intro I _ _ J O _ _ rows hinj hrows T hT hn hd U _ _ _ μ _ _ ν _ _ base p hp hm q hq hqT stride hs R S ρ ε
    hS hST hρ hε hρT hεT hstride H hsize hrank hR
    f g Lf Lg Cf Cg hf hg hfb hgb η hη hdim hLf hLg hCf hCg hjet hηT ideal hi δ happ E hmass
    K _ root D cells V hV hZ Hsp Tsp hHsp hTsp Wsp Lsp hLsp hsc hrowsize hprofile hH1 hwidth
    window scale reconstruct point ψ test model Cψ κ εtrunc hCψ hψ htest hεtrunc htrunc hsource
  apply physicalReconstruction_source_of_sampled_l1_and_uniform stride hs root D base cells V hV hZ
    Hsp Tsp hHsp hTsp hLsp hsc hrowsize hprofile ψ test
    (fun w => f (coveredJetAmbientTorus U 1 (point w))) (fun w => ideal (point w))
    (fun w => model (point w)) hCψ hψ htest hεtrunc hH1 ?_ (fun w => htrunc _) hsource
  intro a
  let target := columnResiduePattern stride (standardPhysicalCubeFrame
    (physicalCubeRootDifferences root D 0 (boundedColumnResidueRepresentative stride a.val)))
  obtain ⟨hZa, he⟩ := hsample rows hinj hrows hT hn hd U μ ν base p hp hm q hq hqT stride hs
    hS hST hρ hε hρT hεT hstride H hsize hrank hR {target} (Finset.singleton_nonempty _)
    (referenceJetEnvelopeWidths (q := dim) stride Hsp)
    (referenceJetEnvelopeWidths_pos stride hs Hsp hHsp) hwidth
    f g Lf Lg Cf Cg hf hg hfb hgb hη hdim hLf hLg hCf hCg hjet hηT ideal hi happ hmass
  exact ⟨hZa, he⟩

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type*) [Fintype X] (modulus : ℕ) (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))

local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable {O : Fin m → Type*}
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

theorem allocatedRecenteredSelectedMean_l1_source
    (law : FiniteProbabilityWeights fullTuple) (r : labels)
    (hlabel : ∀ y, law.weight y ≠ 0 → principalResidueLabel refined y = r)
    (hwhole : principalResidueLabel refined (wholeReference r) = r)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    (ideal model : EuclideanJetLayers U O → ℂ)
    (hq : ∀ t, 0 < q t) (hN : ∀ t, 0 < N t) (hτ : 0 < τ)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W) (hmesh : 0 < mesh)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (htest : ∀ w, ‖test w‖ ≤ 1) {κ δ Eerror ε : ℝ}
    (hsource : κ ≤ (law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile)).re)
    (hε : 0 ≤ ε) (htrunc : ∀ z, ‖ideal z - model z‖ ≤ ε) :
    let root := allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (wholeReference r)
    let D := allocatedPhysicalCubeDirections B U b S x (wholeReference r)
    let H := trimmedSpatialRootScale τ N q
    let T := trimmedSpatialSlopeScale W τ N q
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let V₁ := referenceJetEnvelopeWidths (q := dim) q H
    let _A := (∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t) (T t) S.value i : ℝ)
    let C := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let volumeFactor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / S.value) ^ dim) ^ Fintype.card X
    (∀ z, 0 < V z) → (0 < ∑' z, selectedResidueSmoothWeight q cells V z) →
    (∀ t i, (∑ k, |(physicalCubeCoefficient root D i k : ℝ)|) ≤ H t) →
    (∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * H t) →
    (∀ t, 1 ≤ H t) →
    (∀ a : cells,
      let target := columnResiduePattern q (standardPhysicalCubeFrame
        (physicalCubeRootDifferences root D 0 (boundedColumnResidueRepresentative q a.val)))
      (0 < ∑' z, selectedResidueSmoothWeight q {target} V₁ z) ∧
      selectedResidueDensityMass q {target} V₁ (fun z =>
        ‖law.complexMean (fun y => profile y (point (translatePhysicalCube base (standardPhysicalCubeOutput z)))) -
          ideal (point (translatePhysicalCube base (standardPhysicalCubeOutput z)))‖) ≤ Eerror) →
    C * (volumeFactor * Eerror + ((9 : ℝ) ^ Fintype.card (X × (Unit ⊕ Fin dim)) *
      (((1 + W) / S.value) ^ dim) ^ Fintype.card X) * ε) ≤ δ →
    κ - δ ≤
      (∑ t : cells × window, (selectedResidueCellWeight q cells V t.1 : ℂ) *
        allocatedRecenteredResidueWeight (τ := τ) B U b S X modulus q wholeReference x hM selection hx
          N hW mesh base cells test r t.1 t.2.val *
        model (point (allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base r
          t.1.val t.2.val))).re := by
  intro root D H T V V₁ A C volumeFactor hV hZ hrows hprofile hH1 he hcost
  have hH (t) : 0 < H t := (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).1
  have hT (t) : 0 < T t := (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).2
  let ψ := allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh
    (principalResidueLabel modulus (wholeReference r))
  have hC : 0 ≤ C := pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (anisotropicSpatialDensityCap_nonneg selection (one_div_nonneg.mpr (Nat.cast_nonneg _)))) _
  have hψ : ∀ v ∈ window, ‖ψ v‖ ≤ C :=
    allocatedResidueSpatialKernel_norm_le B U b S x X hM selection hx modulus H hW mesh
      hH hbudget hmesh hperiod (principalResidueLabel modulus (wholeReference r))
  have hid := allocatedRecenteredProfileTerm_selected_mean (τ := τ) (ξ := ξ)
    B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test
    law r hlabel hwhole profile
  have hsource' : κ ≤ (∑ t : cells × window,
      (selectedResidueCellWeight q cells V t.1 : ℂ) * (ψ t.2.val / (A : ℂ)) *
        test (physicalResidueReconstruction root D base (boundedColumnResidueRepresentative q t.1.val) q t.2.val) *
        law.complexMean (fun y => profile y (point
          (physicalResidueReconstruction root D base (boundedColumnResidueRepresentative q t.1.val) q t.2.val)))).re := by
    rw [hid] at hsource
    rw [Fintype.sum_prod_type]
    convert hsource using 1
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, ← Finset.sum_coe_sort window]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [allocatedRecenteredResidueWeight, allocatedWholeResidueReconstruction, ψ, A, root, D, H, T]
    ring
  have ht := physicalReconstruction_source_of_sampled_l1_and_uniform q hq root D base cells V hV hZ H T hH hT
    (Nat.cast_pos.mpr S.positive) (trimmedSpatial_scale_ratio hW N q) hrows hprofile
    ψ test (fun w => law.complexMean (fun y => profile y (point w)))
    (fun w => ideal (point w)) (fun w => model (point w))
    hC hψ htest hε hH1 he (fun w => htrunc _) hsource'
  have ht' := (sub_le_sub_left hcost κ).trans ht
  convert ht' using 1
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [allocatedRecenteredResidueWeight, allocatedWholeResidueReconstruction, ψ, A, root, D, H, T]
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSlicedSpatialToCoarse
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type*) [Fintype X] (modulus : ℕ) (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))

local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable {O : Fin m → Type*}
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable (hN : ∀ t, 0 < N t) (hq : ∀ t, 0 < q t) (hτ : 0 < τ)
variable {C₀ ρ δ : ℝ} (hρ : 0 < ρ)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
variable (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
variable (hsize : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
variable (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
variable (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
variable (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
  pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
    (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
variable (hδ : 0 ≤ δ)
variable (hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
variable (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ * ρ)
variable (hmeshpos : 0 < mesh)
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (htest : ∀ v, ‖test v‖ ≤ 1)

local notation "spatialError" => allocatedTupleSpatialError (Fintype.card X) selection
  (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus C₀ ρ ξ W δ mesh
local notation "boundaryError" => (24 * (probabilityProfileLipschitz : ℝ) *
  Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ)

include hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8 hperiod hδ hρshift hρmove hmeshpos htest in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedNarrowTrimmed_recentered_profile_error
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple)
    (hwhole : principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) =
      principalResidueLabel refined y)
    {Cg Z : ℝ} (hCg : 0 ≤ Cg) (hcap : ∀ v, ‖profile y (point v)‖ ≤ Cg) (hZ : 0 < Z) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let root := allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y
    let dirs := allocatedPhysicalCubeDirections B U b S x y
    ‖(∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences root dirs base z) *
          profile y (point (physicalCubeRootDifferences root dirs base z)))) / (Z : ℂ) -
      allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile y / (Z : ℂ)‖ ≤
      Cg * boundaryError / Z + spatialError * allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x N base cells point profile y / Z := by
  intro V hV root dirs
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hE : 0 ≤ spatialError := by
    have he := anisotropicSpatialError_nonneg selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M
      hκ.le (zero_le_one.trans hC₀) hρ.le hξ.le
    have hl := anisotropicSpatialDensityLip_nonneg selection hκ.le
    have hc := anisotropicSpatialDensityCap_nonneg selection hκ.le
    unfold allocatedTupleSpatialError
    dsimp only
    positivity
  have hA : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i := by
    apply Finset.prod_pos
    intro t _
    apply Finset.prod_pos
    intro i _
    have hp := trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)
    exact physicalSpatialOutputScale_pos (Fin dim) hp.1 hp.2 (Nat.cast_pos.mpr S.positive) i
  have he := allocatedNarrowTrimmed_whole_reference_mass_test B U b S (fun _ => 0) x y
    (wholeReference (principalResidueLabel refined y)) selection N q hN hq hW hτ hκ hρ hx
    hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8 modulus hperiod refined
    (stride_mul_dvd_residueRefinedPeriod modulus q) hwhole.symm hδ hρshift hρmove hmeshpos base cells hmass
    (fun v => test v * profile y (point v)) hCg
    (fun v => by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (htest v) (norm_nonneg _)).trans (by simpa using hcap v)) hZ
  dsimp only at he
  have hcoarse := principalResidueLabel_eq_of_dvd _ _
    (show modulus ∣ residueRefinedPeriod modulus q from ⟨∏ t, q t, rfl⟩) hwhole
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i
  let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    (principalResidueLabel refined y)
  have hcompare : ‖(∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences root dirs base z) *
          profile y (point (physicalCubeRootDifferences root dirs base z)))) / (Z : ℂ) -
      allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile y / (Z : ℂ)‖ ≤
      Cg * boundaryError / Z +
        (∑ a : cells, selectedResidueCellWeight q cells V a * ((spatialError / A) *
          ∑ v ∈ window, ‖test (reconstruct a.val v) * profile y (point (reconstruct a.val v))‖)) / Z := by
    simpa only [allocatedRecenteredProfileTerm, allocatedWholeResidueReconstruction,
      allocatedResidueSpatialKernel, principalSpatialColumns_residue, hcoarse,
      allocatedTupleSpatialError, mul_assoc, A, reconstruct] using he
  refine hcompare.trans (add_le_add le_rfl ?_)
  apply div_le_div_of_nonneg_right _ hZ.le
  unfold allocatedRecenteredProfileMass
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm spatialError]
  apply mul_le_mul_of_nonneg_left _ (selectedResidueCellWeight_nonneg _ _ _ _)
  change spatialError / _ * _ ≤ spatialError * (_ / _)
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hA.le
  apply mul_le_mul_of_nonneg_left _ hE
  apply Finset.sum_le_sum
  intro v _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (htest _) (norm_nonneg _)).trans_eq (one_mul _)

include hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8 hperiod hδ hρshift hρmove hmeshpos htest in
theorem allocatedNarrowTrimmed_recentered_profile_error_law
    (law : FiniteProbabilityWeights fullTuple)
    (hwhole : ∀ y, law.weight y ≠ 0 →
      principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) = principalResidueLabel refined y)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    {Cg Z : ℝ} (hCg : 0 ≤ Cg)
    (hcap : ∀ y, law.weight y ≠ 0 → ∀ v, ‖profile y (point v)‖ ≤ Cg) (hZ : 0 < Z) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let projected := fun y => ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) base z) *
          profile y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)))
    ‖law.complexMean projected / (Z : ℂ) -
      law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ)‖ ≤
      Cg * boundaryError / Z + spatialError * law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x N base cells point profile) / Z := by
  intro V hV projected
  let recentered := allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
    B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile
  let mass := allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
    B U b S X modulus q wholeReference x N base cells point profile
  have he := law.norm_complexMean_sub_le (fun y => projected y / (Z : ℂ))
    (fun y => recentered y / (Z : ℂ)) (fun y => Cg * boundaryError / Z + spatialError * mass y / Z)
    (fun y hy => allocatedNarrowTrimmed_recentered_profile_error B U b S X modulus q wholeReference
      x hM selection hx N hW mesh base cells point test hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1
      hsize hmesh hρ8 hperiod hδ hρshift hρmove hmeshpos hmass htest profile y (hwhole y hy) hCg (hcap y hy) hZ)
  rw [FiniteProbabilityWeights.complexMean_div_const, FiniteProbabilityWeights.complexMean_div_const,
    FiniteProbabilityWeights.mean_add, FiniteProbabilityWeights.mean_const] at he
  have hm : law.mean (fun y => spatialError * mass y / Z) = spatialError * law.mean mass / Z := by
    simp only [FiniteProbabilityWeights.mean, mul_div_assoc, Finset.sum_div]
    rw [Finset.mul_sum]
    congr 1
    funext y
    ring
  rw [hm] at he
  exact he

include hN hq hτ hξ hW hmass in
omit [DecidableEq G] [NeZero modulus] in
theorem allocatedRecenteredProfileMass_le_of_window_law
    (law : FiniteProbabilityWeights fullTuple)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    (hwindow : ∀ y, law.weight y ≠ 0 → ∀ a : cells,
      (∑ v ∈ window, ‖profile y (point (allocatedWholeResidueReconstruction B U b S X modulus q
        wholeReference x base (principalResidueLabel refined y) a.val v))‖) ≤
        (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X)) *
          (∏ t, ∏ _i : Unit ⊕ Fin dim, trimmedSpatialRootScale τ N q t)) :
    law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile) ≤
      coarseReferenceMassConstant dim X W S.value := by
  rw [← law.mean_const (coarseReferenceMassConstant dim X W S.value)]
  apply law.mean_mono_on_support
  intro y hy
  let y₀ := wholeReference (principalResidueLabel refined y)
  have hA : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i := by
    apply Finset.prod_pos
    intro t _
    apply Finset.prod_pos
    intro i _
    have hp := trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)
    exact physicalSpatialOutputScale_pos (Fin dim) hp.1 hp.2 (Nat.cast_pos.mpr S.positive) i
  have he := coarse_reference_density_spatial_error q cells
    (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
    (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
    (allocatedPhysicalCubeDirections B U b S x y₀) base
    (trimmedSpatialRootScale τ N q) (trimmedSpatialSlopeScale W τ N q)
    (Nat.cast_pos.mpr S.positive).ne' (trimmedSpatial_scale_ratio hW N q) hA
    point (fun z => ‖profile y z‖) (fun _ => norm_nonneg _) (fun _ => (1 : ℂ))
    (fun _ => by simp) (E := 1) (by norm_num) (hwindow y hy)
  simpa only [allocatedRecenteredProfileMass, allocatedWholeResidueReconstruction,
    norm_one, one_mul, one_div_mul_eq_div, y₀] using he

include hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8 hperiod hδ hρshift hρmove hmeshpos htest in
theorem allocatedNarrowTrimmed_recentered_source_law
    (law : FiniteProbabilityWeights fullTuple)
    (hwhole : ∀ y, law.weight y ≠ 0 →
      principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) = principalResidueLabel refined y)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    {Cg Z : ℝ} (hCg : 0 ≤ Cg)
    (hcap : ∀ y, law.weight y ≠ 0 → ∀ v, ‖profile y (point v)‖ ≤ Cg) (hZ : 1 / 2 ≤ Z) {target κ : ℝ}
    (hmassBound : law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile) ≤
        coarseReferenceMassConstant dim X W S.value)
    (hboundary : Cg * boundaryError ≤ normalizedSpatialShare target / 2)
    (hsite : spatialError * coarseReferenceMassConstant dim X W S.value ≤ normalizedSpatialShare target / 2) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let projected := fun y => ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) base z) *
          profile y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)))
    κ ≤ (law.complexMean projected / (Z : ℂ)).re →
    Z * (κ - Real.exp (-target)) ≤
      (law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile)).re := by
  intro V hV projected hsource
  have hZpos : 0 < Z := by linarith
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hE : 0 ≤ spatialError := by
    have he := anisotropicSpatialError_nonneg selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M
      hκ.le (zero_le_one.trans hC₀) hρ.le hξ.le
    have hl := anisotropicSpatialDensityLip_nonneg selection hκ.le
    have hc := anisotropicSpatialDensityCap_nonneg selection hκ.le
    unfold allocatedTupleSpatialError
    dsimp only
    positivity
  have he := allocatedNarrowTrimmed_recentered_profile_error_law B U b S X modulus q wholeReference
    x hM selection hx N hW mesh base cells point test hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1
    hsize hmesh hρ8 hperiod hδ hρshift hρmove hmeshpos hmass htest law hwhole profile hCg hcap hZpos
  have hb : Cg * boundaryError / Z ≤ normalizedSpatialShare target := by
    apply (div_le_iff₀ hZpos).mpr
    have hp : 0 < normalizedSpatialShare target := Real.exp_pos _
    nlinarith
  have hs : spatialError * law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile) / Z ≤ normalizedSpatialShare target := by
    apply (div_le_iff₀ hZpos).mpr
    have hp : 0 < normalizedSpatialShare target := Real.exp_pos _
    have hh := (mul_le_mul_of_nonneg_left hmassBound hE).trans hsite
    nlinarith
  have hsmall : 2 * normalizedSpatialShare target ≤ Real.exp (-target) := by
    calc
      _ ≤ Real.exp 2 * Real.exp (-(target + 2)) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hnorm := he.trans (show _ ≤ Real.exp (-target) by linarith only [hb, hs, hsmall])
  have hre := (Complex.re_le_norm _).trans hnorm
  rw [Complex.sub_re] at hre
  have hout : κ - Real.exp (-target) ≤
      (law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ)).re := by
    linarith only [hsource, hre]
  rw [Complex.div_ofReal_re] at hout
  exact (mul_comm Z _).le.trans ((le_div_iff₀ hZpos).mp hout)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type*) [Fintype X] (modulus : ℕ) (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))

local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable {O : Fin m → Type*}
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable (hN : ∀ t, 0 < N t) (hq : ∀ t, 0 < q t) (hτ : 0 < τ)
variable {C₀ ρ δ : ℝ} (hρ : 0 < ρ)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
variable (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
variable (hsize : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
variable (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
variable (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
variable (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
  pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
    (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
variable (hδ : 0 ≤ δ)
variable (hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
variable (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ * ρ)
variable (hmeshpos : 0 < mesh)
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (htest : ∀ v, ‖test v‖ ≤ 1)

local notation "spatialError" => allocatedTupleSpatialError (Fintype.card X) selection
  (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus C₀ ρ ξ W δ mesh
local notation "boundaryError" => (24 * (probabilityProfileLipschitz : ℝ) *
  Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ)

include hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8 hperiod hδ hρshift hρmove hmeshpos htest in
theorem allocatedNarrowTrimmed_early_coarse_source_law
    (law : FiniteProbabilityWeights fullTuple)
    (hwhole : ∀ y, law.weight y ≠ 0 →
      principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) = principalResidueLabel refined y)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    {Cg Z : ℝ} (hCg : 0 ≤ Cg)
    (hcap : ∀ y, law.weight y ≠ 0 → ∀ v, ‖profile y (point v)‖ ≤ Cg) (hZ : 1 / 2 ≤ Z) {target κ : ℝ}
    (hmassBound : law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile) ≤
        coarseReferenceMassConstant dim X W S.value)
    (hboundary : Cg * boundaryError ≤ normalizedSpatialShare target / 2)
    (hsite : spatialError * coarseReferenceMassConstant dim X W S.value ≤ normalizedSpatialShare target / 2)
    {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hMP : (M : ℝ) ≤ Real.exp p) (hmodulus : modulus ≤ M ^ (m + 1))
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p)
    (hWscale : W ≤ Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ))
    (hmeshCoarse : mesh ≤ allocatedEarlyRecenteredMesh X selection M modulus p E) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let projected := fun y => ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) base z) *
          profile y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)))
    κ ≤ (law.complexMean projected / (Z : ℂ)).re →
    Z * (κ - Real.exp (-target)) - Real.exp (-E) ≤
      (law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW
          (allocatedEarlyRecenteredMesh X selection M modulus p E) base cells point test profile)).re := by
  intro V hV projected hsource
  have hfine := allocatedNarrowTrimmed_recentered_source_law B U b S X modulus q wholeReference
    x hM selection hx N hW mesh base cells point test hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1
    hsize hmesh hρ8 hperiod hδ hρshift hρmove hmeshpos hmass htest law hwhole profile hCg hcap
    hZ hmassBound hboundary hsite hsource
  obtain ⟨_, _, _, _, htransfer⟩ := allocatedRecentered_early_coarse_source_law (ξ := ξ)
    B U b S X modulus q wholeReference x hM selection hx N hW base cells point hq hN hτ law profile
    hp hE hG hX hdim hMP hmodulus hvars hbudget hWscale hperiod hmassBound
  exact htransfer mesh hmeshpos hmeshCoarse test htest (Z * (κ - Real.exp (-target))) hfine

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PhysicalRowsProbabilityMassSampling
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_translated_physical_jet_probability_mass (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I : Type*}
    [Fintype I] [DecidableEq I]
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j t, (rows j t).card ≤ j.val + 1)
    {T : ℝ} (_hP : 0 ≤ T) (_hn : (Fintype.card I : ℝ) ≤ T)
    (_hd : (Fintype.card (Option (Fin dim) × I) : ℝ) ≤ T)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (base : I → ℤ) (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp T)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp T) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp T) (_hεP : 1 / ε ≤ Real.exp T)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((T + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((T + A) ^ A) ≤ R)
    (G : Finset (ColumnResiduePattern (Option (Fin dim)) I stride)) (_hG : G.Nonempty)
    (V : Option (Fin dim) × I → ℝ) (_hV : ∀ z, 0 < V z) (_hwidth : ∀ z, ρ * H z.2 ≤ V z)
    {Y : Type*} [Fintype Y] (law : FiniteProbabilityWeights Y)
    (g : Y → EuclideanJetLayers U O → ℝ)
    (_hg0 : ∀ a z, 0 ≤ g a z)
    (_hgi : ∀ a, Integrable (g a) (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))))
    (_hgmass : ∀ a, (∫ z, g a z ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) = 1)
    (f : (JetAmbientIndex O J → UnitAddCircle) → ℂ)
    (Lf Cf : ℝ≥0) (_hf : LipschitzWith Lf f) (_hfb : ∀ z, ‖f z‖ ≤ Cf)
    (_hactual : ∀ z, law.complexMean (fun a => (g a z : ℂ)) = f (coveredJetAmbientTorus U 1 z))
    {η : ℝ} (_hη : 0 < η)
    (_hdim : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ T)
    (_hLf : (Lf : ℝ) ≤ Real.exp T) (_hCf : (Cf : ℝ) ≤ Real.exp T)
    (_hjet : (∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) ≤ Real.exp T)
    (_hηT : η⁻¹ ≤ Real.exp T),
    ∃ _hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
      selectedResidueDensityMass stride G V (fun z =>
        law.mean (fun a => g a (physicalCubeRowSample U q rows p _hm
          (translatePhysicalCube base (standardPhysicalCubeOutput z))))) ≤ 1 + (2 * η + ε) := by
  obtain ⟨A, hA, hsample⟩ := exists_translated_physical_jet_l1_perturbation m dim
  refine ⟨A, hA, ?_⟩
  intro I _ _ J O _ _ rows hinj hrows T hT hn hd U _ _ _ μ _ _ ν _ _ base p hp hm q hq hqT stride hs R S ρ ε
    hS hST hρ hε hρT hεT hstride H hsize hrank hR G hG V hV hwidth
    Y _ law g hg0 hgi hgmass f Lf Cf hf hfb hactual η hη hdim hLf hCf hjet hηT
  have hnorm (z) : ‖f (coveredJetAmbientTorus U 1 z)‖ = law.mean (fun a => g a z) := by
    rw [← hactual, FiniteProbabilityWeights.complexMean_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (law.mean_nonneg (fun a => hg0 a z))]
  have hmass : (∫ z, ‖f (coveredJetAmbientTorus U 1 z) - 0‖
      ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) ≤ 1 := by
    simp only [sub_zero, hnorm]
    rw [law.integral_mean _ _ hgi]
    simp only [hgmass, law.mean_const, le_refl]
  obtain ⟨hZ, he⟩ := hsample rows hinj hrows hT hn hd U μ ν base p hp hm q hq hqT stride hs
    hS hST hρ hε hρT hεT hstride H hsize hrank hR G hG V hV hwidth
    f (fun _ => 0) Lf 0 Cf 0 hf (LipschitzWith.const 0) hfb (fun _ => by simp)
    hη hdim hLf (by positivity) hCf (by positivity) hjet hηT (fun _ => 0) measurable_const
    (δ := 0) (fun _ => by simp) hmass
  refine ⟨hZ, ?_⟩
  simpa only [sub_zero, hnorm, mul_zero, add_zero] using he

theorem exists_translated_physical_jet_probability_window_mass (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I : Type*}
    [Fintype I] [DecidableEq I]
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j t, (rows j t).card ≤ j.val + 1)
    {T : ℝ} (_hP : 0 ≤ T) (_hn : (Fintype.card I : ℝ) ≤ T)
    (_hd : (Fintype.card (Option (Fin dim) × I) : ℝ) ≤ T)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (base : I → ℤ) (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp T)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp T) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp T) (_hεP : 1 / ε ≤ Real.exp T)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((T + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((T + A) ^ A) ≤ R)
    {K : Type*} [Fintype K] (root : K → ℤ) (D : Matrix (Fin dim) K ℤ)
    (residue : ColumnResiduePattern (Option K) I stride)
    (Hwindow : I → ℝ) (_hHwindow : ∀ i, 0 < Hwindow i)
    (_hcoef : ∀ i t, (∑ k, |(physicalCubeCoefficient root D t k : ℝ)|) ≤ Hwindow i)
    (_hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * Hwindow i)
    (_hwidth : ∀ z : Option (Fin dim) × I, ρ * H z.2 ≤ referenceJetEnvelopeWidths stride Hwindow z)
    {Y : Type*} [Fintype Y] (law : FiniteProbabilityWeights Y)
    (g : Y → EuclideanJetLayers U O → ℝ)
    (_hg0 : ∀ a z, 0 ≤ g a z)
    (_hgi : ∀ a, Integrable (g a) (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))))
    (_hgmass : ∀ a, (∫ z, g a z ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) = 1)
    (f : (JetAmbientIndex O J → UnitAddCircle) → ℂ)
    (Lf Cf : ℝ≥0) (_hf : LipschitzWith Lf f) (_hfb : ∀ z, ‖f z‖ ≤ Cf)
    (_hactual : ∀ z, law.complexMean (fun a => (g a z : ℂ)) = f (coveredJetAmbientTorus U 1 z))
    {η : ℝ} (_hη : 0 < η)
    (_hdim : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ T)
    (_hLf : (Lf : ℝ) ≤ Real.exp T) (_hCf : (Cf : ℝ) ≤ Real.exp T)
    (_hjet : (∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) ≤ Real.exp T)
    (_hηT : η⁻¹ ≤ Real.exp T) (_hsmall : 2 * η + ε ≤ 3),
    (∑ v ∈ spatialWindow Hwindow 4, law.mean (fun a => g a (physicalCubeRowSample U q rows p _hm
      (physicalResidueReconstruction root D base (boundedColumnResidueRepresentative stride residue) stride v)))) ≤
      (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × I)) *
        (∏ i, ∏ _t : Unit ⊕ Fin dim, Hwindow i) := by
  obtain ⟨A, hA, hsample⟩ := exists_translated_physical_jet_probability_mass m dim
  refine ⟨A, hA, ?_⟩
  intro I _ _ J O _ _ rows hinj hrows T hT hn hd U _ _ _ μ _ _ ν _ _ base p hp hm q hq hqT stride hs R S ρ ε
    hS hST hρ hε hρT hεT hstride H hsize hrank hR K _ root D residue Hwindow hHwindow hcoef hscale hwidth
    Y _ law g hg0 hgi hgmass f Lf Cf hf hfb hactual η hη hdim hLf hCf hjet hηT hsmall
  let target := columnResiduePattern stride (standardPhysicalCubeFrame
    (physicalCubeRootDifferences root D 0 (boundedColumnResidueRepresentative stride residue)))
  let V := referenceJetEnvelopeWidths (q := dim) stride Hwindow
  obtain ⟨hZ, he⟩ := hsample rows hinj hrows hT hn hd U μ ν base p hp hm q hq hqT stride hs
    hS hST hρ hε hρT hεT hstride H hsize hrank hR {target} (Finset.singleton_nonempty _)
    V (referenceJetEnvelopeWidths_pos stride hs Hwindow hHwindow) hwidth law g hg0 hgi hgmass
    f Lf Cf hf hfb hactual hη hdim hLf hCf hjet hηT
  have hraw := physicalReconstruction_sum_le_sampled_mass stride hs root D residue Hwindow hHwindow hcoef hscale
    (fun v => law.mean (fun a => g a (physicalCubeRowSample U q rows p hm (translatePhysicalCube base v))))
    (fun v => law.mean_nonneg (fun a => hg0 a _)) hZ
  rw [referenceJetEnvelope_volume stride hs Hwindow] at hraw
  have hvol : 0 ≤ (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × I) *
      (∏ i, ∏ _t : Unit ⊕ Fin dim, Hwindow i) := by
    apply mul_nonneg (pow_nonneg (div_nonneg (by norm_num) smoothProbabilityProfile_pos_zero.le) _)
    exact Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun _ _ => (hHwindow i).le))
  have hfour := he.trans (show 1 + (2 * η + ε) ≤ 4 by linarith)
  have hout := hraw.trans (mul_le_mul_of_nonneg_left hfour hvol)
  simp_rw [← physicalResidueReconstruction_translate] at hout
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hout

theorem exists_translated_physical_jet_density_window_mass (m dim : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I : Type*}
    [Fintype I] [DecidableEq I]
    {J O : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin dim))
    (_hinj : ∀ j, Function.Injective (rows j))
    (_hrows : ∀ j t, (rows j t).card ≤ j.val + 1)
    {T : ℝ} (_hP : 0 ≤ T) (_hn : (Fintype.card I : ℝ) ≤ T)
    (_hd : (Fintype.card (Option (Fin dim) × I) : ℝ) ≤ T)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (base : I → ℤ) (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (q : ℕ) (_hq : 0 < q) (_hqP : (q : ℝ) ≤ Real.exp T)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp T) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp T) (_hεP : 1 / ε ≤ Real.exp T)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (_hsize : ∀ k, Real.exp ((T + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((T + A) ^ A) ≤ R)
    {K : Type*} [Fintype K] (root : K → ℤ) (D : Matrix (Fin dim) K ℤ)
    (residue : ColumnResiduePattern (Option K) I stride)
    (Hwindow : I → ℝ) (_hHwindow : ∀ i, 0 < Hwindow i)
    (_hcoef : ∀ i t, (∑ k, |(physicalCubeCoefficient root D t k : ℝ)|) ≤ Hwindow i)
    (_hscale : ∀ i, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * Hwindow i)
    (_hwidth : ∀ z : Option (Fin dim) × I, ρ * H z.2 ≤ referenceJetEnvelopeWidths stride Hwindow z)
    (g : EuclideanJetLayers U O → ℝ)
    (_hg0 : ∀ z, 0 ≤ g z)
    (_hgi : Integrable g (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))))
    (_hgmass : (∫ z, g z ∂Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) = 1)
    (f : (JetAmbientIndex O J → UnitAddCircle) → ℂ)
    (Lf Cf : ℝ≥0) (_hf : LipschitzWith Lf f) (_hfb : ∀ z, ‖f z‖ ≤ Cf)
    (_hactual : ∀ z, (g z : ℂ) = f (coveredJetAmbientTorus U 1 z))
    {η : ℝ} (_hη : 0 < η)
    (_hdim : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ T)
    (_hLf : (Lf : ℝ) ≤ Real.exp T) (_hCf : (Cf : ℝ) ≤ Real.exp T)
    (_hjet : (∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) ≤ Real.exp T)
    (_hηT : η⁻¹ ≤ Real.exp T) (_hsmall : 2 * η + ε ≤ 3),
    (∑ v ∈ spatialWindow Hwindow 4, g (physicalCubeRowSample U q rows p _hm
      (physicalResidueReconstruction root D base (boundedColumnResidueRepresentative stride residue) stride v))) ≤
      (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × I)) *
        (∏ i, ∏ _t : Unit ⊕ Fin dim, Hwindow i) := by
  obtain ⟨A, hA, hsample⟩ := exists_translated_physical_jet_probability_window_mass m dim
  refine ⟨A, hA, ?_⟩
  intro I _ _ J O _ _ rows hinj hrows T hT hn hd U _ _ _ μ _ _ ν _ _ base p hp hm q hq hqT stride hs R S ρ ε
    hS hST hρ hε hρT hεT hstride H hsize hrank hR K _ root D residue Hwindow hHwindow hcoef hscale hwidth
    g hg0 hgi hgmass f Lf Cf hf hfb hactual η hη hdim hLf hCf hjet hηT hsmall
  let law : FiniteProbabilityWeights Unit := {
    weight := fun _ => 1
    nonneg := fun _ => zero_le_one
    total := by simp }
  have he := hsample rows hinj hrows hT hn hd U μ ν base p hp hm q hq hqT stride hs
    hS hST hρ hε hρT hεT hstride H hsize hrank hR root D residue Hwindow hHwindow hcoef hscale hwidth
    law (fun _ => g) (fun _ => hg0) (fun _ => hgi) (fun _ => hgmass) f Lf Cf hf hfb
    (fun z => by simpa only [law.complexMean_const] using hactual z)
    hη hdim hLf hCf hjet hηT hsmall
  simpa only [law.mean_const] using he

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedCanonicalSlicedProbabilitySource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
universe uX uJ uO uG uI uB

open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))

local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable {O : Fin m → Type uO} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))
variable (hinj : ∀ j, Function.Injective (rows j)) (hcard : ∀ j a, (rows j a).card ≤ j.val + 1)
variable (cover : ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
variable (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
local notation "point" => physicalCubeRowSample U cover rows poly hm
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable [CompactSpace (CoefficientTorus (K := Fin dim) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin dim) U)]
variable [BorelSpace (CoefficientTorus (K := Fin dim) U)]
variable (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "jetHaar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

include hinj hcard hp μ hW in
omit [DecidableEq G] [NeZero modulus] in
theorem allocatedRecentered_probability_mass_of_rank [DecidableEq G] [NeZero modulus]
    (law : FiniteProbabilityWeights fullTuple)
    (g : fullTuple → EuclideanJetLayers U O → ℝ)
    (hg0 : ∀ y z, 0 ≤ g y z) (hgi : ∀ y, Integrable (g y) jetHaar)
    (hgmass : ∀ y, (∫ z, g y z ∂jetHaar) = 1)
    (Lf Cf : ℝ≥0)
    (hambient : ∀ y, ∃ f : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
      LipschitzWith Lf f ∧ (∀ z, ‖f z‖ ≤ Cf) ∧
      ∀ z, (g y z : ℂ) = f (coveredJetAmbientTorus U 1 z))
    (hq : ∀ t, 0 < q t) (hN : ∀ t, 0 < N t) (hτ : 0 < τ) (hξ : 0 < ξ)
    {P Rrank Sstride εsample η : ℝ}
    (hP : 0 ≤ P) (hX : (Fintype.card X : ℝ) ≤ P)
    (hframe : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (hcover : 0 < cover) (hcoverP : (cover : ℝ) ≤ Real.exp P)
    (hSstride : 0 ≤ Sstride) (hSstrideP : Sstride ≤ Real.exp P)
    (hstride : ∀ i, (q i : ℝ) ≤ Sstride)
    (hε : 0 < εsample) (hτP : 1 / τ ≤ Real.exp P) (hεP : 1 / εsample ≤ Real.exp P)
    (hsize : ∀ i, Real.exp ((P + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRrank : Real.exp ((P + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ≤ Rrank)
    (hη : 0 < η) (hamb : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ P)
    (hLf : (Lf : ℝ) ≤ Real.exp P) (hCf : (Cf : ℝ) ≤ Real.exp P)
    (hjet : ((∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp P)
    (hηP : η⁻¹ ≤ Real.exp P) (hsmall : 2 * η + εsample ≤ 3)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (hrowsize : ∀ y : fullTuple, ∀ t i,
      (∑ k, |(physicalCubeCoefficient (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U b S x y) i k : ℝ)|) ≤ trimmedSpatialRootScale τ N q t)
    (hscale : ∀ t, 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * trimmedSpatialRootScale τ N q t) :
    law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point (fun y z => (g y z : ℂ))) ≤
      coarseReferenceMassConstant dim X W S.value := by
  apply allocatedRecenteredProfileMass_le_of_window_law B U b S X modulus q wholeReference
    x N hW base cells point hN hq hτ hξ hmass law (fun y z => (g y z : ℂ))
  intro y _ a
  obtain ⟨f, hf, hfb, hactual⟩ := hambient y
  let y₀ := wholeReference (principalResidueLabel refined y)
  have hwidth (z : Option (Fin dim) × X) : τ * (N z.2 : ℝ) ≤
      referenceJetEnvelopeWidths q (trimmedSpatialRootScale τ N q) z := by
    rw [referenceJetEnvelopeWidths_trimmed q N hq τ z]
    nlinarith [mul_pos hτ (Nat.cast_pos.mpr (hN z.2))]
  have hsample := (Classical.choose_spec
    (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)).2
      (I := X) (J := J) (O := O)
  have he := hsample rows hinj hcard hP hX hframe U μ ν base poly hp hm cover hcover hcoverP q hq
    hSstride hSstrideP hτ hε hτP hεP hstride (fun i => (N i : ℝ)) hsize hrank hRrank
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y₀)
    (allocatedPhysicalCubeDirections B U b S x y₀) a.val (trimmedSpatialRootScale τ N q)
    (fun t => (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).1)
    (hrowsize y₀) hscale hwidth (g y) (hg0 y) (hgi y) (hgmass y)
    f Lf Cf hf hfb hactual hη hamb hLf hCf hjet hηP hsmall
  simpa only [Complex.norm_real, Real.norm_of_nonneg (hg0 y _),
    allocatedWholeResidueReconstruction, y₀] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uX uJ uO uG uI uB
open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) (q : X → ℕ)
variable (wholeReference :
  (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))

local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable {O : Fin m → Type uO} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))
variable (hinj : ∀ j, Function.Injective (rows j)) (hcard : ∀ j a, (rows j a).card ≤ j.val + 1)
variable (cover : ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
variable (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
local notation "point" => physicalCubeRowSample U cover rows poly hm
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable (hN : ∀ t, 0 < N t) (hq : ∀ t, 0 < q t) (hτ : 0 < τ)
variable {C₀ ρ δ : ℝ} (hρ : 0 < ρ)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
variable (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
variable (hsize : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
variable (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
variable (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
variable (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
  pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
    (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
variable (hδ : 0 ≤ δ)
variable (hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
variable (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ * ρ)
variable (hmeshpos : 0 < mesh)
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (htest : ∀ v, ‖test v‖ ≤ 1)

local notation "spatialError" => allocatedTupleSpatialError (Fintype.card X) selection
  (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus C₀ ρ ξ W δ mesh
local notation "boundaryError" => (24 * (probabilityProfileLipschitz : ℝ) *
  Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ)

variable [CompactSpace (CoefficientTorus (K := Fin dim) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin dim) U)]
variable [BorelSpace (CoefficientTorus (K := Fin dim) U)]
variable (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "jetHaar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

include hinj hcard hp μ hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8 hperiod hδ hρshift hρmove hmeshpos htest in
theorem allocatedNarrowTrimmed_probability_coarse_source
    (law : FiniteProbabilityWeights fullTuple)
    (hwhole : ∀ y, law.weight y ≠ 0 →
      principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) = principalResidueLabel refined y)
    (g : fullTuple → EuclideanJetLayers U O → ℝ)
    (hg0 : ∀ y z, 0 ≤ g y z) (hgi : ∀ y, Integrable (g y) jetHaar)
    (hgmass : ∀ y, (∫ z, g y z ∂jetHaar) = 1)
    (Lf Cf : ℝ≥0)
    (hambient : ∀ y, ∃ f : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
      LipschitzWith Lf f ∧ (∀ z, ‖f z‖ ≤ Cf) ∧
      ∀ z, (g y z : ℂ) = f (coveredJetAmbientTorus U 1 z))
    {Pmass Rrank : ℝ} (hPmass : 0 ≤ Pmass)
    (hXmass : (Fintype.card X : ℝ) ≤ Pmass)
    (hframe : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
    (hcover : 0 < cover) (hcoverP : (cover : ℝ) ≤ Real.exp Pmass)
    (hstrideP : ∀ i, (q i : ℝ) ≤ Real.exp Pmass)
    (hτP : 1 / τ ≤ Real.exp Pmass)
    (hsizeMass : ∀ i, Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRrank : Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ≤ Rrank)
    (hamb : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ Pmass)
    (hLf : (Lf : ℝ) ≤ Real.exp Pmass) (hCf : (Cf : ℝ) ≤ Real.exp Pmass)
    (hjet : ((∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp Pmass)
    {Cg Z : ℝ} (hCg : 0 ≤ Cg)
    (hcap : ∀ y, law.weight y ≠ 0 → ∀ v, ‖(g y (point v) : ℂ)‖ ≤ Cg) (hZ : 1 / 2 ≤ Z) {target κ : ℝ}
    (hboundary : Cg * boundaryError ≤ normalizedSpatialShare target / 2)
    (hsite : spatialError * coarseReferenceMassConstant dim X W S.value ≤ normalizedSpatialShare target / 2)
    {p E : ℝ} (hpBudget : 0 ≤ p) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hMP : (M : ℝ) ≤ Real.exp p) (hmodulus : modulus ≤ M ^ (m + 1))
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p)
    (hWscale : W ≤ Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ))
    (hmeshCoarse : mesh ≤ allocatedEarlyRecenteredMesh X selection M modulus p E) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let projected := fun y => ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) base z) *
          (g y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)) : ℂ))
    κ ≤ (law.complexMean projected / (Z : ℂ)).re →
    Z * (κ - Real.exp (-target)) - Real.exp (-E) ≤
      (law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW
          (allocatedEarlyRecenteredMesh X selection M modulus p E) base cells point test (fun y z => (g y z : ℂ)))).re := by
  intro V hV projected hsource
  have hgeom (y : fullTuple) (t : X) := allocatedNarrow_reference_jet_geometry B U b S (fun _ => 0) x y
    N q hN hq hW hτ hξ1 hρ hsize hρ8 hρshift t
  have hscale (t : X) : 8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * trimmedSpatialRootScale τ N q t := by
    obtain ⟨y, _⟩ := law.exists_weight_pos
    exact (hgeom y t).2.2.2
  have hmassBound := allocatedRecentered_probability_mass_of_rank B U b S X modulus q wholeReference
    x N hW base cells rows hinj hcard cover poly hp hm μ ν law g hg0 hgi hgmass Lf Cf hambient
    hq hN hτ hξ hPmass hXmass hframe hcover hcoverP (Real.exp_nonneg Pmass) le_rfl hstrideP
    (by norm_num : (0 : ℝ) < 1) hτP (by simpa using Real.one_le_exp hPmass)
    hsizeMass hrank hRrank (by norm_num : (0 : ℝ) < 1) hamb hLf hCf hjet
    (by simpa using Real.one_le_exp hPmass) (by norm_num : (2 : ℝ) * 1 + 1 ≤ 3)
    hmass (fun y t => (hgeom y t).2.1) hscale
  exact allocatedNarrowTrimmed_early_coarse_source_law B U b S X modulus q wholeReference
    x hM selection hx N hW mesh base cells point test hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1
    hsize hmesh hρ8 hperiod hδ hρshift hρmove hmeshpos hmass htest law hwhole
    (fun y z => (g y z : ℂ)) hCg hcap hZ hmassBound hboundary hsite
    hpBudget hE hG hX hdim hMP hmodulus hvars hWscale hmeshCoarse hsource

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uX uJ uO uG uI uB
open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) (q : X → ℕ)
local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (label₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) →
  ZMod (residueRefinedPeriod modulus q))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel (residueRefinedPeriod modulus q) y = label₀)))
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hy₀ : 0 < (containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset (residueRefinedPeriod modulus q) label₀ hcell).weight y₀)
local notation "law" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset refined label₀ hcell
local notation "wholeReference" => (fun _ : labels => y₀)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (hcanonical : modulus = kernelPeriodCandidate (m + 1) (goodKernelUniformCandidate selection x hx m))
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable {O : Fin m → Type uO} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))
variable (hinj : ∀ j, Function.Injective (rows j)) (hcard : ∀ j a, (rows j a).card ≤ j.val + 1)
variable (cover : ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
variable (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
local notation "point" => physicalCubeRowSample U cover rows poly hm
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable (hN : ∀ t, 0 < N t) (hq : ∀ t, 0 < q t) (hτ : 0 < τ)
variable {C₀ ρ δ : ℝ} (hρ : 0 < ρ)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
variable (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
variable (hsize : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
variable (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
variable (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
variable (hδ : 0 ≤ δ)
variable (hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
variable (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ * ρ)
variable (hmeshpos : 0 < mesh)
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (htest : ∀ v, ‖test v‖ ≤ 1)

local notation "spatialError" => allocatedTupleSpatialError (Fintype.card X) selection
  (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus C₀ ρ ξ W δ mesh
local notation "boundaryError" => (24 * (probabilityProfileLipschitz : ℝ) *
  Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ)

variable [CompactSpace (CoefficientTorus (K := Fin dim) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin dim) U)]
variable [BorelSpace (CoefficientTorus (K := Fin dim) U)]
variable (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "jetHaar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

include hinj hcard hp μ hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8
  hcanonical hδ hρshift hρmove hmeshpos htest hy₀ in
theorem allocatedCanonicalSlice_probability_coarse_source
    (g : fullTuple → EuclideanJetLayers U O → ℝ)
    (hg0 : ∀ y z, 0 ≤ g y z) (hgi : ∀ y, Integrable (g y) jetHaar)
    (hgmass : ∀ y, (∫ z, g y z ∂jetHaar) = 1)
    (Lf Cf : ℝ≥0)
    (hambient : ∀ y, ∃ f : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
      LipschitzWith Lf f ∧ (∀ z, ‖f z‖ ≤ Cf) ∧
      ∀ z, (g y z : ℂ) = f (coveredJetAmbientTorus U 1 z))
    {Pmass Rrank : ℝ} (hPmass : 0 ≤ Pmass)
    (hXmass : (Fintype.card X : ℝ) ≤ Pmass)
    (hframe : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
    (hcover : 0 < cover) (hcoverP : (cover : ℝ) ≤ Real.exp Pmass)
    (hstrideP : ∀ i, (q i : ℝ) ≤ Real.exp Pmass)
    (hτP : 1 / τ ≤ Real.exp Pmass)
    (hsizeMass : ∀ i, Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRrank : Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,uO,max uG uI uB} m dim)) ≤ Rrank)
    (hamb : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ Pmass)
    (hLf : (Lf : ℝ) ≤ Real.exp Pmass) (hCf : (Cf : ℝ) ≤ Real.exp Pmass)
    (hjet : ((∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp Pmass)
    {Cg Z : ℝ} (hCg : 0 ≤ Cg)
    (hcap : ∀ y, (law).weight y ≠ 0 → ∀ v, ‖(g y (point v) : ℂ)‖ ≤ Cg) (hZ : 1 / 2 ≤ Z) {target κ : ℝ}
    (hboundary : Cg * boundaryError ≤ normalizedSpatialShare target / 2)
    (hsite : spatialError * coarseReferenceMassConstant dim X W S.value ≤ normalizedSpatialShare target / 2)
    {p E : ℝ} (hpBudget : 0 ≤ p) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hMP : (M : ℝ) ≤ Real.exp p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p)
    (hWscale : W ≤ Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ))
    (hmeshCoarse : mesh ≤ allocatedEarlyRecenteredMesh X selection M modulus p E) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let hV := narrowTrimmedSpatialWidths_pos hW hτ hξ N hN
    let projected := fun y => ∑' z, ((selectedResidueSmoothPMF q cells V hV hmass z).toReal : ℂ) *
        (test (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) base z) *
          (g y (point (physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) base z)) : ℂ))
    κ ≤ ((law).complexMean projected / (Z : ℂ)).re →
    Z * (κ - Real.exp (-target)) - Real.exp (-E) ≤
      ((law).complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW
          (allocatedEarlyRecenteredMesh X selection M modulus p E) base cells point test (fun y z => (g y z : ℂ)))).re := by
  have hmodulus : modulus ≤ M ^ (m + 1) := by
    rw [hcanonical]
    exact kernelPeriodCandidate_le _ _
  have hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection) := by
    rw [hcanonical]
    exact (goodKernelUniformCandidate_spec.{0,uG,0} selection x hx m).1 _
  have hwhole : ∀ y, (law).weight y ≠ 0 →
      principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) =
        principalResidueLabel refined y := by
    intro y hy
    exact containedSupportedProgressionLaw_residue_eq B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
      hH hsubset refined label₀ hcell y₀ y hy₀.ne' hy
  exact allocatedNarrowTrimmed_probability_coarse_source B U b S X modulus q wholeReference
    x hM selection hx N hW mesh base cells rows hinj hcard cover poly hp hm test
    hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8 hperiod hδ hρshift hρmove
    hmeshpos hmass htest μ ν (law) hwhole g hg0 hgi hgmass Lf Cf hambient
    hPmass hXmass hframe hcover hcoverP hstrideP hτP hsizeMass hrank hRrank hamb hLf hCf hjet
    hCg hcap hZ hboundary hsite hpBudget hE hG hX hdim hMP hmodulus hvars hWscale hmeshCoarse

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCanonicalUniformCoarseSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

universe uX uJ uO uG uI uB
open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal
attribute [local instance 2000] fullBooleanRowSetFintype

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (Cproj Vproj : Fin m → ℝ≥0)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) (q : X → ℕ)
local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (label₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) →
  ZMod (residueRefinedPeriod modulus q))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel (residueRefinedPeriod modulus q) y = label₀)))
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hy₀ : 0 < (containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset (residueRefinedPeriod modulus q) label₀ hcell).weight y₀)
local notation "law" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset refined label₀ hcell
local notation "wholeReference" => (fun _ : labels => y₀)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (hcanonical : modulus = kernelPeriodCandidate (m + 1) (goodKernelUniformCandidate selection x hx m))
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
local notation "O" => (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (Fin.val j + 1) : Type))
local notation "rows" => (fun j => (Subtype.val : O j → Finset (Fin dim)))
variable (cover : ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
variable (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
local notation "point" => physicalCubeRowSample U cover rows poly hm
variable (signal : (X → ℤ) → ℂ) (hsignal : ∀ u, ‖signal u‖ ≤ 1)
local notation "test" => physicalCubeSiteTest (integerSelfSiteTest dim signal)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable (hN : ∀ t, 0 < N t) (hq : ∀ t, 0 < q t) (hτ : 0 < τ)
variable {C₀ ρ δ : ℝ} (hρ : 0 < ρ)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
variable (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
variable (hsize : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
variable (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
variable (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
variable (hδ : 0 ≤ δ)
variable (hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
variable (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ * ρ)
variable (hmeshpos : 0 < mesh)
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)

local notation "spatialError" => allocatedTupleSpatialError (Fintype.card X) selection
  (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus C₀ ρ ξ W δ mesh
local notation "boundaryError" => (24 * (probabilityProfileLipschitz : ℝ) *
  Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ)

variable [CompactSpace (CoefficientTorus (K := Fin dim) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin dim) U)]
variable [BorelSpace (CoefficientTorus (K := Fin dim) U)]
variable (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "jetHaar" => Measure.pi (fun j => @Measure.pi (O j) _
  (fullBooleanRowSetFintype dim (Fin.val j + 1)) _ (fun _ : O j => ν j))

include hp μ hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8
  hcanonical hδ hρshift hρmove hmeshpos hy₀ hsignal in
theorem AllocatedSlicedSourceProjection.canonical_coarse_source
    (g : fullTuple → EuclideanJetLayers U O → ℝ)
    (hg0 : ∀ y z, 0 ≤ g y z) (hgi : ∀ y, Integrable (g y) jetHaar)
    (hgmass : ∀ y, (∫ z, g y z ∂jetHaar) = 1)
    (Lf Cf : ℝ≥0)
    (hambient : ∀ y, ∃ f : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
      LipschitzWith Lf f ∧ (∀ z, ‖f z‖ ≤ Cf) ∧
      ∀ z, (g y z : ℂ) = f (coveredJetAmbientTorus U 1 z))
    {Pmass Rrank : ℝ} (hPmass : 0 ≤ Pmass)
    (hXmass : (Fintype.card X : ℝ) ≤ Pmass)
    (hframe : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
    (hcover : 0 < cover) (hcoverP : (cover : ℝ) ≤ Real.exp Pmass)
    (hstrideP : ∀ i, (q i : ℝ) ≤ Real.exp Pmass)
    (hτP : 1 / τ ≤ Real.exp Pmass)
    (hsizeMass : ∀ i, Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRrank : Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ≤ Rrank)
    (hamb : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ Pmass)
    (hLf : (Lf : ℝ) ≤ Real.exp Pmass) (hCf : (Cf : ℝ) ≤ Real.exp Pmass)
    (hjet : ((∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp Pmass)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hcap : ∀ y, (law).weight y ≠ 0 → ∀ v, ‖(g y (point v) : ℂ)‖ ≤ Cg) {target κ : ℝ}
    (hboundary : Cg * boundaryError ≤ normalizedSpatialShare target / 2)
    (hsite : spatialError * coarseReferenceMassConstant dim X W S.value ≤ normalizedSpatialShare target / 2)
    {p E : ℝ} (hpBudget : 0 ≤ p) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hMP : (M : ℝ) ≤ Real.exp p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p)
    (hWscale : W ≤ Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ))
    (hmeshCoarse : mesh ≤ allocatedEarlyRecenteredMesh X selection M modulus p E)
    {Asample : ℕ} {Pproj : ℝ}
    (hprojection : AllocatedSlicedSourceProjection.{uX} B U b S x hb o hR hσ Cproj Vproj cover g Asample Pproj)
    (hPproj : 1 ≤ Pproj) (hmProj : (m : ℝ) ≤ Pproj)
    (hKproj : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pproj)
    (hWproj : W ≤ Real.exp Pproj)
    (hRproj : ∀ j, (R j)⁻¹ ≤ Real.exp Pproj) (hσproj : ∀ j, (σ j)⁻¹ ≤ Real.exp Pproj)
    (hcountProj : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Pproj)
    (hIproj : ∀ j, (Fintype.card (I j) : ℝ) ≤ Pproj) (hnProj : ∀ j, (n j : ℝ) ≤ Pproj)
    (hJproj : ∀ j, (Fintype.card (J j) : ℝ) ≤ Pproj)
    (hProfileProj : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pproj)
    (hCproj : ∀ j, (Cproj j : ℝ) ≤ Real.exp Pproj) (hVproj : ∀ j, (Vproj j : ℝ) ≤ Real.exp Pproj)
    (hXproj : (Fintype.card X : ℝ) ≤ Pproj)
    (hFrameProj : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Pproj)
    (hStrideProj : ∀ i, (q i : ℝ) ≤ Real.exp Pproj)
    (hτProj : τ⁻¹ ≤ Real.exp Pproj) (hξProj : ξ⁻¹ ≤ Real.exp Pproj)
    (hSizeProj : ∀ i, Real.exp ((Pproj + Asample) ^ Asample) ≤ (N i : ℝ))
    (hRankProj : Real.exp ((Pproj + Asample) ^ Asample) ≤ Rrank)
    (hCells : cells.Nonempty) (bases : Finset (X → ℤ)) (hbases : bases.Nonempty) :
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hm)
    κ ≤ ((law).complexMean (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hm
      N hN hW hτ hξ q cells hmass bases x y signal)).re →
    ∃ base ∈ bases, Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      Z * (κ - Real.exp (-Pproj) - Real.exp (-target)) - Real.exp (-E) ≤
        ((law).complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW
          (allocatedEarlyRecenteredMesh X selection M modulus p E) base cells point test
          (fun y z => (g y z : ℂ)))).re := by
  intro V Z hsource
  have hinj : ∀ j, Function.Injective (rows j) := fun j => Subtype.val_injective
  have hcard : ∀ j (a : O j), (rows j a).card ≤ j.val + 1 := by
    intro j a
    simpa only [boundedBooleanJetRows, Finset.mem_filter, Finset.mem_univ, true_and] using a.property
  have htest : ∀ v, ‖test v‖ ≤ 1 :=
    physicalCubeSiteTest_norm_le _ (integerSelfSiteTest_norm_le dim signal hsignal)
  have hcoarse (base : X → ℤ) (hZ : 1 / 2 ≤ Z) :=
    allocatedCanonicalSlice_probability_coarse_source (κ := κ - Real.exp (-Pproj)) B U b S X modulus q
    H step c hH hsubset label₀ hcell y₀ hy₀ x hM selection hx hcanonical N hW mesh base cells
    rows hinj hcard cover poly hp hm test hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8
    hδ hρshift hρmove hmeshpos hmass htest μ ν g hg0 hgi hgmass Lf Cf hambient
    hPmass hXmass hframe hcover hcoverP hstrideP hτP hsizeMass hrank hRrank hamb hLf hCf hjet
    hCg hcap hZ hboundary hsite hpBudget hE hG hX hdim hMP hvars hWscale hmeshCoarse

  generalize hlaweq : (law) = law₀ at hsource hcoarse ⊢
  obtain ⟨hmass', hnormal, hproject⟩ := hprojection hPproj hmProj hKproj hW hbudget hWproj
    hRproj hσproj hcountProj hIproj hnProj hJproj hProfileProj hCproj hVproj hXproj hFrameProj
    poly hp hm q hq hStrideProj hτ hτProj hξ hξ1 hξProj N hN hSizeProj hrank hRankProj cells hCells bases hbases
  obtain ⟨base, hbase, hbaseSource⟩ := hproject law₀ signal hsignal hsource
  exact ⟨base, hbase, hnormal.2.1, hcoarse base hnormal.2.1.1 hbaseSource⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uX uJ uO uG uI uB
open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal
attribute [local instance 2000] fullBooleanRowSetFintype

private theorem canonical_rows_ambient_reinstance
    {m dim : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) {Y : Type*}
    (v : Y → EuclideanJetLayers U
      (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)) → ℂ)
    (L : ℝ≥0) (C : ℝ) (L' : ℝ≥0) (C' : ℝ) (hL : L ≤ L') (hC : C ≤ C')
    (h : letI : ∀ j : Fin m, Fintype (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type) :=
          fun j => Subtype.fintype (fun t : Finset (Fin dim) => t ∈ boundedBooleanJetRows (Fin dim) (j.val + 1))
        ∀ y, ∃ f : (JetAmbientIndex
          (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)) J → UnitAddCircle) → ℂ,
          LipschitzWith L f ∧ (∀ z, ‖f z‖ ≤ C) ∧
          ∀ z, v y z = f (coveredJetAmbientTorus U 1 z)) :
    ∀ y, ∃ f : (JetAmbientIndex
      (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)) J → UnitAddCircle) → ℂ,
      LipschitzWith L' f ∧ (∀ z, ‖f z‖ ≤ C') ∧
      ∀ z, v y z = f (coveredJetAmbientTorus U 1 z) := by
  let property (inst : ∀ j : Fin m, Fintype (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)) : Prop :=
    letI := inst
    ∀ y, ∃ f : (JetAmbientIndex
      (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (j.val + 1) : Type)) J → UnitAddCircle) → ℂ,
      LipschitzWith L f ∧ (∀ z, ‖f z‖ ≤ C) ∧
      ∀ z, v y z = f (coveredJetAmbientTorus U 1 z)
  have hinst : (fun j : Fin m =>
      Subtype.fintype (fun t : Finset (Fin dim) => t ∈ boundedBooleanJetRows (Fin dim) (j.val + 1))) =
      (fun j : Fin m => fullBooleanRowSetFintype dim (j.val + 1)) := Subsingleton.elim _ _
  have hsame : property (fun j : Fin m => fullBooleanRowSetFintype dim (j.val + 1)) :=
    Eq.mp (congrArg property hinst) h
  intro y
  obtain ⟨f, hf, hbound, heq⟩ := hsame y
  exact ⟨f, hf.weaken hL, fun z => (hbound z).trans hC, heq⟩

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (Cproj Vproj : Fin m → ℝ≥0)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) (q : X → ℕ)
local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (label₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) →
  ZMod (residueRefinedPeriod modulus q))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel (residueRefinedPeriod modulus q) y = label₀)))
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hy₀ : 0 < (containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset (residueRefinedPeriod modulus q) label₀ hcell).weight y₀)
local notation "law" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset refined label₀ hcell
local notation "wholeReference" => (fun _ : labels => y₀)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (hcanonical : modulus = kernelPeriodCandidate (m + 1) (goodKernelUniformCandidate selection x hx m))
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
local notation "O" => (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (Fin.val j + 1) : Type))
local notation "rows" => (fun j => (Subtype.val : O j → Finset (Fin dim)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
variable (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
local notation "point" d => physicalCubeRowSample U d rows poly hm
variable (signal : (X → ℤ) → ℂ) (hsignal : ∀ u, ‖signal u‖ ≤ 1)
local notation "test" => physicalCubeSiteTest (integerSelfSiteTest dim signal)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable (hN : ∀ t, 0 < N t) (hq : ∀ t, 0 < q t) (hτ : 0 < τ)
variable {C₀ ρ δ : ℝ} (hρ : 0 < ρ)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
variable (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
variable (hsize : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
variable (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
variable (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
variable (hδ : 0 ≤ δ)
variable (hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
variable (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ * ρ)
variable (hmeshpos : 0 < mesh)
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)

local notation "spatialError" => allocatedTupleSpatialError (Fintype.card X) selection
  (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus C₀ ρ ξ W δ mesh
local notation "boundaryError" => (24 * (probabilityProfileLipschitz : ℝ) *
  Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ)

variable [CompactSpace (CoefficientTorus (K := Fin dim) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin dim) U)]
variable [BorelSpace (CoefficientTorus (K := Fin dim) U)]
variable (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "jetHaar" => Measure.pi (fun j => @Measure.pi (O j) _
  (fullBooleanRowSetFintype dim (Fin.val j + 1)) _ (fun _ : O j => ν j))

variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)]
variable [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
variable (μcoeff : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μcoeff.IsAddLeftInvariant] [IsProbabilityMeasure μcoeff]

include μ in
set_option maxHeartbeats 725000 in
theorem exists_allocatedCanonicalSlice_projection_data
    {Pproj Pk : ℝ} (hPproj0 : 0 ≤ Pproj) (hGproj : (Fintype.card G : ℝ) ≤ Pproj)
    (hLproj : (S.value : ℝ) ≤ Real.exp Pproj)
    (hMkPk : (M : ℝ) ≤ Real.exp Pk) (hperiodP : ((m + 1 : ℕ) : ℝ) * Pk ≤ Pproj)
    (hCactual : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ Cproj j * ‖z‖)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vproj j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (Lf Cf : ℝ≥0)
    :
    let Acover := Classical.choose (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim)
    let coverLog := (Pproj + (dim + 2 : ℕ) + Acover) ^ Acover
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value Vproj : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let densityLip := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) Cproj Vproj *
      allocatedAmbientFactorCap (G := G) B R σ S.value Vproj ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let sectionLip := (Fintype.card (Finset (Fin dim)) : ℝ≥0) * Real.toNNReal (Real.exp coverLog)
    let reconstructionLip := ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1)) : ℝ≥0)
    densityLip * sectionLip * reconstructionLip ≤ Lf → cap ≤ Cf →

    ∃ cover : ℕ, kernelPeriodCandidate (m + 1) (goodKernelUniformCandidate selection x hx m) ∣ cover ∧ 0 < cover ∧ (cover : ℝ) ≤ Real.exp coverLog ∧
    ∃ g : fullTuple → EuclideanJetLayers U O → ℝ,
      (∀ y, Continuous (g y)) ∧
      (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) jetHaar) ∧
      (∀ y, (∫ z, g y z ∂jetHaar) = 1) ∧
      (∀ y, (realDensityMeasure μcoeff (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
        (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) cover z))).map
          (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) rows) = realDensityMeasure jetHaar (g y)) ∧
      (∀ y, ∃ f : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
        LipschitzWith Lf f ∧ (∀ z, ‖f z‖ ≤ Cf) ∧
        ∀ z, (g y z : ℂ) = f (coveredJetAmbientTorus U 1 z)) ∧
      (∀ law₁ : FiniteProbabilityWeights fullTuple,
        ∃ F : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
          LipschitzWith Lf F ∧ (∀ z, ‖F z‖ ≤ Cf) ∧
          ∀ z, law₁.complexMean (fun y => (g y z : ℂ)) = F (coveredJetAmbientTorus U 1 z)) ∧
      AllocatedSlicedSourceProjection.{uX} B U b S x hb o hR hσ Cproj Vproj cover g
        (Classical.choose (Classical.choose_spec
          (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) Pproj := by
  intro Acover coverLog cap densityLip sectionLip reconstructionLip hLipBudget hCfBudget
  obtain ⟨cover, hdiv, hcover, hcoverBound, hdata⟩ :=
    (Classical.choose_spec (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))).2.2
      (G := G) (I := I) (n := n) (J := J) B U b S x
    hPproj0 hGproj hLproj selection hx hMkPk hperiodP
  obtain ⟨g, hcontinuous, hcap, hgi, hgmass, hglaw, hphysical, hambient, hmean, hprojection⟩ :=
    hdata hb o hR hσ Cproj Vproj hCactual hVactual hσ1 Cinv hCinv hchart hsmall μcoeff ν μ
  have hrowInst (j : Fin m) :
      Subtype.fintype (fun s : Finset (Fin dim) => s ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)) =
        fullBooleanRowSetFintype dim (j.val + 1) := Subsingleton.elim _ _
  have hHaar :
      Measure.pi (fun j : Fin m => @Measure.pi (O j) _
        (Subtype.fintype (fun t : Finset (Fin dim) => t ∈ boundedBooleanJetRows (Fin dim) (j.val + 1)))
        _ (fun _ : O j => ν j)) = jetHaar := by
    refine congrArg Measure.pi ?_
    funext j
    exact congrArg (fun inst => @Measure.pi (O j) _ inst _ (fun _ : O j => ν j)) (hrowInst j)
  rw [hHaar] at hgi hgmass hglaw
  have hambient' := canonical_rows_ambient_reinstance (m := m) (dim := dim) (J := J) U
    (fun y z => (g y z : ℂ)) (densityLip * sectionLip * reconstructionLip) cap Lf Cf
    hLipBudget hCfBudget hambient
  have hmean' := canonical_rows_ambient_reinstance (m := m) (dim := dim) (J := J) U
    (fun (law₁ : FiniteProbabilityWeights fullTuple) z => law₁.complexMean (fun y => (g y z : ℂ)))
    (densityLip * sectionLip * reconstructionLip) cap Lf Cf hLipBudget hCfBudget hmean
  with_reducible exact ⟨cover, hdiv, hcover, hcoverBound, g, hcontinuous, hcap, hgi, hgmass, hglaw, hambient', hmean', hprojection⟩

include hp μ hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8
  hcanonical hδ hρshift hρmove hmeshpos hy₀ hsignal in

theorem exists_allocatedCanonicalSlice_projected_coarse_source
    {Pproj Pk : ℝ} (hGproj : (Fintype.card G : ℝ) ≤ Pproj)
    (hLproj : (S.value : ℝ) ≤ Real.exp Pproj)
    (hMkPk : (M : ℝ) ≤ Real.exp Pk) (hperiodP : ((m + 1 : ℕ) : ℝ) * Pk ≤ Pproj)
    (hCactual : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ Cproj j * ‖z‖)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vproj j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (Lf Cf : ℝ≥0)
    {Pmass Rrank : ℝ} (hPmass : 0 ≤ Pmass)
    (hXmass : (Fintype.card X : ℝ) ≤ Pmass)
    (hframe : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
    (hstrideP : ∀ i, (q i : ℝ) ≤ Real.exp Pmass)
    (hτP : 1 / τ ≤ Real.exp Pmass)
    (hsizeMass : ∀ i, Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRrank : Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ≤ Rrank)
    (hamb : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ Pmass)
    (hLf : (Lf : ℝ) ≤ Real.exp Pmass) (hCf : (Cf : ℝ) ≤ Real.exp Pmass)
    (hjet : ((∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp Pmass)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hcapBudget : (allocatedAmbientFactorCap (G := G) B R σ S.value Vproj : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) ≤ Cg)
    {target κ : ℝ}
    (hboundary : Cg * boundaryError ≤ normalizedSpatialShare target / 2)
    (hsite : spatialError * coarseReferenceMassConstant dim X W S.value ≤ normalizedSpatialShare target / 2)
    {p E : ℝ} (hpBudget : 0 ≤ p) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hMP : (M : ℝ) ≤ Real.exp p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p)
    (hWscale : W ≤ Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ))
    (hmeshCoarse : mesh ≤ allocatedEarlyRecenteredMesh X selection M modulus p E)
    (hPproj : 1 ≤ Pproj) (hmProj : (m : ℝ) ≤ Pproj)
    (hKproj : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pproj)
    (hWproj : W ≤ Real.exp Pproj)
    (hRproj : ∀ j, (R j)⁻¹ ≤ Real.exp Pproj) (hσproj : ∀ j, (σ j)⁻¹ ≤ Real.exp Pproj)
    (hcountProj : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Pproj)
    (hIproj : ∀ j, (Fintype.card (I j) : ℝ) ≤ Pproj) (hnProj : ∀ j, (n j : ℝ) ≤ Pproj)
    (hJproj : ∀ j, (Fintype.card (J j) : ℝ) ≤ Pproj)
    (hProfileProj : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pproj)
    (hCproj : ∀ j, (Cproj j : ℝ) ≤ Real.exp Pproj) (hVproj : ∀ j, (Vproj j : ℝ) ≤ Real.exp Pproj)
    (hXproj : (Fintype.card X : ℝ) ≤ Pproj)
    (hFrameProj : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Pproj)
    (hStrideProj : ∀ i, (q i : ℝ) ≤ Real.exp Pproj)
    (hτProj : τ⁻¹ ≤ Real.exp Pproj) (hξProj : ξ⁻¹ ≤ Real.exp Pproj)
    (hSizeProj : ∀ i, Real.exp ((Pproj + Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ^ Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ≤ (N i : ℝ))
    (hRankProj : Real.exp ((Pproj + Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ^ Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ≤ Rrank)
    (hCells : cells.Nonempty) (bases : Finset (X → ℤ)) (hbases : bases.Nonempty) :
    let Acover := Classical.choose (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim)
    let coverLog := (Pproj + (dim + 2 : ℕ) + Acover) ^ Acover
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value Vproj : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let densityLip := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) Cproj Vproj *
      allocatedAmbientFactorCap (G := G) B R σ S.value Vproj ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let sectionLip := (Fintype.card (Finset (Fin dim)) : ℝ≥0) * Real.toNNReal (Real.exp coverLog)
    let reconstructionLip := ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1)) : ℝ≥0)
    coverLog ≤ Pmass → densityLip * sectionLip * reconstructionLip ≤ Lf → cap ≤ Cf →

    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hm)
    κ ≤ ((law).complexMean (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hm
      N hN hW hτ hξ q cells hmass bases x y signal)).re →
    ∃ cover : ℕ, modulus ∣ cover ∧ 0 < cover ∧ (cover : ℝ) ≤ Real.exp coverLog ∧
    ∃ g : fullTuple → EuclideanJetLayers U O → ℝ,
      (∀ y, Continuous (g y)) ∧
      (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) jetHaar) ∧
      (∀ y, (∫ z, g y z ∂jetHaar) = 1) ∧
      (∀ y, (realDensityMeasure μcoeff (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
        (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) cover z))).map
          (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) rows) = realDensityMeasure jetHaar (g y)) ∧
      (∀ law₁ : FiniteProbabilityWeights fullTuple,
        ∃ F : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
          LipschitzWith Lf F ∧ (∀ z, ‖F z‖ ≤ Cf) ∧
          ∀ z, law₁.complexMean (fun y => (g y z : ℂ)) = F (coveredJetAmbientTorus U 1 z)) ∧
    ∃ base ∈ bases, Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      Z * (κ - Real.exp (-Pproj) - Real.exp (-target)) - Real.exp (-E) ≤
        ((law).complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW
          (allocatedEarlyRecenteredMesh X selection M modulus p E) base cells (point cover) test
          (fun y z => (g y z : ℂ)))).re := by
  intro Acover coverLog cap densityLip sectionLip reconstructionLip hcoverLog hLipBudget hCfBudget V Z hsource
  have hPproj0 : 0 ≤ Pproj := zero_le_one.trans hPproj
  obtain ⟨cover, hdiv, hcover, hcoverBound, g, hcontinuous, hcap, hgi, hgmass,
      hglaw, hambient', hmean', hprojection⟩ :=
    exists_allocatedCanonicalSlice_projection_data B U b S hb o hR hσ Cproj Vproj x selection hx
      μ ν μcoeff hPproj0 hGproj hLproj hMkPk hperiodP
      hCactual hVactual hσ1 Cinv hCinv hchart hsmall Lf Cf hLipBudget hCfBudget
  have hcap' (y) (_hy : (law).weight y ≠ 0) (v) : ‖(g y ((point cover) v) : ℂ)‖ ≤ Cg := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcap y _).1]
    exact (hcap y _).2.trans hcapBudget
  refine ⟨cover, ?_, hcover, hcoverBound, g, hcontinuous, hcap, hgi, hgmass, hglaw, hmean', ?_⟩
  · rwa [hcanonical]
  · with_reducible
      exact AllocatedSlicedSourceProjection.canonical_coarse_source
        (B := B)
        (U := U)
        (b := b)
        (S := S)
        (hb := hb)
        (o := o)
        (hR := hR)
        (hσ := hσ)
        (Cproj := Cproj)
        (Vproj := Vproj)
        (X := X)
        (modulus := modulus)
        (q := q)
        (H := H)
        (step := step)
        (c := c)
        (hH := hH)
        (hsubset := hsubset)
        (label₀ := label₀)
        (hcell := hcell)
        (y₀ := y₀)
        (hy₀ := hy₀)
        (x := x)
        (hM := hM)
        (selection := selection)
        (hx := hx)
        (hcanonical := hcanonical)
        (N := N)
        (hW := hW)
        (mesh := mesh)
        (cells := cells)
        (poly := poly)
        (hp := hp)
        (hm := hm)
        (signal := signal)
        (hsignal := hsignal)
        (hN := hN)
        (hq := hq)
        (hτ := hτ)
        (hρ := hρ)
        (hbudget := hbudget)
        (hC₀ := hC₀)
        (hLC := hLC)
        (hWC := hWC)
        (hξ := hξ)
        (hξ1 := hξ1)
        (hsize := hsize)
        (hmesh := hmesh)
        (hρ8 := hρ8)
        (hδ := hδ)
        (hρshift := hρshift)
        (hρmove := hρmove)
        (hmeshpos := hmeshpos)
        (hmass := hmass)
        (μ := μ)
        (ν := ν)
        (Lf := Lf)
        (Cf := Cf)
        (hPmass := hPmass)
        (hXmass := hXmass)
        (hframe := hframe)
        (hstrideP := hstrideP)
        (hτP := hτP)
        (hsizeMass := hsizeMass)
        (hrank := hrank)
        (hRrank := hRrank)
        (hamb := hamb)
        (hLf := hLf)
        (hCf := hCf)
        (hjet := hjet)
        (hCg := hCg)
        (hboundary := hboundary)
        (hsite := hsite)
        (hpBudget := hpBudget)
        (hE := hE)
        (hG := hG)
        (hX := hX)
        (hdim := hdim)
        (hMP := hMP)
        (hvars := hvars)
        (hWscale := hWscale)
        (hmeshCoarse := hmeshCoarse)
        (hPproj := hPproj)
        (hmProj := hmProj)
        (hKproj := hKproj)
        (hWproj := hWproj)
        (hRproj := hRproj)
        (hσproj := hσproj)
        (hcountProj := hcountProj)
        (hIproj := hIproj)
        (hnProj := hnProj)
        (hJproj := hJproj)
        (hProfileProj := hProfileProj)
        (hCproj := hCproj)
        (hVproj := hVproj)
        (hXproj := hXproj)
        (hFrameProj := hFrameProj)
        (hStrideProj := hStrideProj)
        (hτProj := hτProj)
        (hξProj := hξProj)
        (hSizeProj := hSizeProj)
        (hRankProj := hRankProj)
        (hCells := hCells)
        (bases := bases)
        (hbases := hbases)
        (cover := cover) (g := g) (hg0 := fun y z => (Set.mem_Icc.mp (hcap y z)).1) (hgi := hgi)
        (hgmass := hgmass) (hambient := hambient') (hcover := hcover)
        (hcoverP := hcoverBound.trans (Real.exp_le_exp.mpr hcoverLog))
        (hcap := hcap') (hprojection := hprojection) hsource

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uX uJ uO uG uI uB
open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal
attribute [local instance 2000] fullBooleanRowSetFintype

private noncomputable abbrev canonicalCoverExponentUnit5
    (m dim : ℕ) (_X : Type uX) (_G : Type uG) (I : Fin m → Type uI)
    (n : Fin m → ℕ) (_B : LayerSamplerAxis I n → Type uB) (_J : Fin m → Type uJ) : ℕ :=
  Classical.choose (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim)

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (Cproj Vproj : Fin m → ℝ≥0)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) (q : X → ℕ)
local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (label₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) →
  ZMod (residueRefinedPeriod modulus q))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel (residueRefinedPeriod modulus q) y = label₀)))
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hy₀ : 0 < (containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset (residueRefinedPeriod modulus q) label₀ hcell).weight y₀)
local notation "law" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset refined label₀ hcell
local notation "wholeReference" => (fun _ : labels => y₀)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (hcanonical : modulus = kernelPeriodCandidate (m + 1) (goodKernelUniformCandidate selection x hx m))
variable (N : X → ℕ) {W τ ξ : ℝ} (hW : 0 ≤ W) (mesh : ℝ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
local notation "O" => (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (Fin.val j + 1) : Type))
local notation "rows" => (fun j => (Subtype.val : O j → Finset (Fin dim)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
variable (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
local notation "point" d => physicalCubeRowSample U d rows poly hm
variable (signal : (X → ℤ) → ℂ) (hsignal : ∀ u, ‖signal u‖ ≤ 1)
local notation "test" => physicalCubeSiteTest (integerSelfSiteTest dim signal)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable (hN : ∀ t, 0 < N t) (hq : ∀ t, 0 < q t) (hτ : 0 < τ)
variable {C₀ ρ δ : ℝ} (hρ : 0 < ρ)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀) (hWC : W ≤ C₀)
variable (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
variable (hsize : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
variable (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ)
variable (hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
variable (hδ : 0 ≤ δ)
variable (hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
variable (hρmove : Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ δ * ρ)
variable (hmeshpos : 0 < mesh)
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)

local notation "spatialError" => allocatedTupleSpatialError (Fintype.card X) selection
  (PrincipalTupleIndex B (layerSamplerDegree I n)) M modulus C₀ ρ ξ W δ mesh
local notation "boundaryError" => (24 * (probabilityProfileLipschitz : ℝ) *
  Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ)

variable [CompactSpace (CoefficientTorus (K := Fin dim) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin dim) U)]
variable [BorelSpace (CoefficientTorus (K := Fin dim) U)]
variable (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "jetHaar" => Measure.pi (fun j => @Measure.pi (O j) _
  (fullBooleanRowSetFintype dim (Fin.val j + 1)) _ (fun _ : O j => ν j))

variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)]
variable [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
variable (μcoeff : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μcoeff.IsAddLeftInvariant] [IsProbabilityMeasure μcoeff]

variable {Pproj Pk : ℝ}
local notation "coverExponent" => canonicalCoverExponentUnit5 m dim X G I n B J
local notation "samplingExponent" => Classical.choose
  (exists_allocatedCanonicalProjection_composed_budget m dim coverExponent)
local notation "Pmass" => (Pproj + samplingExponent) ^ samplingExponent
local notation "projectionLip" => (Subtype.mk (Real.exp Pmass) (Real.exp_nonneg _) : ℝ≥0)
local notation "projectionCapNN" => (Subtype.mk (Real.exp Pmass) (Real.exp_nonneg _) : ℝ≥0)
local notation "projectionCap" => Real.exp Pmass

include hp μ hN hq hτ hρ hbudget hC₀ hLC hWC hξ hξ1 hsize hmesh hρ8
  hcanonical hδ hρshift hρmove hmeshpos hy₀ hsignal in

theorem exists_allocatedCanonicalSlice_uniform_projected_coarse_source
    (hGproj : (Fintype.card G : ℝ) ≤ Pproj)
    (hLproj : (S.value : ℝ) ≤ Real.exp Pproj)
    (hMkPk : (M : ℝ) ≤ Real.exp Pk) (hperiodP : ((m + 1 : ℕ) : ℝ) * Pk ≤ Pproj)
    (hCactual : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ Cproj j * ‖z‖)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vproj j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {Rrank : ℝ}
    (hXmass : (Fintype.card X : ℝ) ≤ Pmass)
    (hframe : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
    (hstrideP : ∀ i, (q i : ℝ) ≤ Real.exp Pmass)
    (hτP : 1 / τ ≤ Real.exp Pmass)
    (hsizeMass : ∀ i, Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRrank : Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ≤ Rrank)
    (hamb : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ Pmass)
    (hjet : ((∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp Pmass)
    {target κ : ℝ}
    (hboundary : projectionCap * boundaryError ≤ normalizedSpatialShare target / 2)
    (hsite : spatialError * coarseReferenceMassConstant dim X W S.value ≤ normalizedSpatialShare target / 2)
    {p E : ℝ} (hpBudget : 0 ≤ p) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hMP : (M : ℝ) ≤ Real.exp p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p)
    (hWscale : W ≤ Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ))
    (hmeshCoarse : mesh ≤ allocatedEarlyRecenteredMesh X selection M modulus p E)
    (hPproj : 1 ≤ Pproj) (hmProj : (m : ℝ) ≤ Pproj)
    (hKproj : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pproj)
    (hWproj : W ≤ Real.exp Pproj)
    (hRproj : ∀ j, (R j)⁻¹ ≤ Real.exp Pproj) (hσproj : ∀ j, (σ j)⁻¹ ≤ Real.exp Pproj)
    (hcountProj : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Pproj)
    (hIproj : ∀ j, (Fintype.card (I j) : ℝ) ≤ Pproj) (hnProj : ∀ j, (n j : ℝ) ≤ Pproj)
    (hJproj : ∀ j, (Fintype.card (J j) : ℝ) ≤ Pproj)
    (hProfileProj : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pproj)
    (hCproj : ∀ j, (Cproj j : ℝ) ≤ Real.exp Pproj) (hVproj : ∀ j, (Vproj j : ℝ) ≤ Real.exp Pproj)
    (hXproj : (Fintype.card X : ℝ) ≤ Pproj)
    (hFrameProj : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Pproj)
    (hStrideProj : ∀ i, (q i : ℝ) ≤ Real.exp Pproj)
    (hτProj : τ⁻¹ ≤ Real.exp Pproj) (hξProj : ξ⁻¹ ≤ Real.exp Pproj)
    (hSizeProj : ∀ i, Real.exp ((Pproj + Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ^ Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ≤ (N i : ℝ))
    (hRankProj : Real.exp ((Pproj + Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ^ Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ≤ Rrank)
    (hCells : cells.Nonempty) (bases : Finset (X → ℤ)) (hbases : bases.Nonempty) :
    let Acover := Classical.choose (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim)
    let coverLog := (Pproj + (dim + 2 : ℕ) + Acover) ^ Acover
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value Vproj : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hm)
    κ ≤ ((law).complexMean (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hm
      N hN hW hτ hξ q cells hmass bases x y signal)).re →
    ∃ cover : ℕ, modulus ∣ cover ∧ 0 < cover ∧ (cover : ℝ) ≤ Real.exp coverLog ∧
    ∃ g : fullTuple → EuclideanJetLayers U O → ℝ,
      (∀ y, Continuous (g y)) ∧
      (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) jetHaar) ∧
      (∀ y, (∫ z, g y z ∂jetHaar) = 1) ∧
      (∀ y, (realDensityMeasure μcoeff (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
        (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) cover z))).map
          (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) rows) = realDensityMeasure jetHaar (g y)) ∧
      (∀ law₁ : FiniteProbabilityWeights fullTuple,
        ∃ F : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
          LipschitzWith projectionLip F ∧ (∀ z, ‖F z‖ ≤ projectionCapNN) ∧
          ∀ z, law₁.complexMean (fun y => (g y z : ℂ)) = F (coveredJetAmbientTorus U 1 z)) ∧
    ∃ base ∈ bases, Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      Z * (κ - Real.exp (-Pproj) - Real.exp (-target)) - Real.exp (-E) ≤
        ((law).complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW
          (allocatedEarlyRecenteredMesh X selection M modulus p E) base cells (point cover) test
          (fun y z => (g y z : ℂ)))).re := by
  intro Acover coverLog cap V Z hsource
  have hPproj0 : 0 ≤ Pproj := zero_le_one.trans hPproj
  have hPmass : 0 ≤ Pmass := by positivity
  have hnum : AllocatedSourceNumerics B U b S Cproj Vproj Pproj :=
    ⟨hPproj0, hmProj, hKproj, hLproj, hRproj, hσproj, hcountProj, hIproj, hnProj,
      hJproj, hProfileProj, hCproj, hVproj, hbudget.trans hWproj⟩
  have hcover0 : 0 ≤ coverLog := by dsimp [coverLog]; positivity
  have hcompose := (Classical.choose_spec
    (exists_allocatedCanonicalProjection_composed_budget m dim coverExponent)).2 Pproj hPproj0
  have hbounds := hnum.canonical_projection_bounds B U b S Cproj Vproj hR hσ dim hcover0
  have hCap : cap ≤ Real.exp Pmass :=
    hbounds.1.trans (Real.exp_le_exp.mpr hcompose.2)
  have hLip :
      (Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
        allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) Cproj Vproj *
        allocatedAmbientFactorCap (G := G) B R σ S.value Vproj ^
          Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)) *
      ((Fintype.card (Finset (Fin dim)) : ℝ≥0) * Real.toNNReal (Real.exp coverLog)) *
      (∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin dim) (j.val + 1)) : ℝ≥0)) ≤ projectionLip :=
    hbounds.2.trans (Real.exp_le_exp.mpr hcompose.2)
  exact exists_allocatedCanonicalSlice_projected_coarse_source
    (B := B)
    (U := U)
    (b := b)
    (S := S)
    (hb := hb)
    (o := o)
    (hR := hR)
    (hσ := hσ)
    (Cproj := Cproj)
    (Vproj := Vproj)
    (X := X)
    (modulus := modulus)
    (q := q)
    (H := H)
    (step := step)
    (c := c)
    (hH := hH)
    (hsubset := hsubset)
    (label₀ := label₀)
    (hcell := hcell)
    (y₀ := y₀)
    (hy₀ := hy₀)
    (x := x)
    (hM := hM)
    (selection := selection)
    (hx := hx)
    (hcanonical := hcanonical)
    (N := N)
    (hW := hW)
    (mesh := mesh)
    (cells := cells)
    (poly := poly)
    (hp := hp)
    (hm := hm)
    (signal := signal)
    (hsignal := hsignal)
    (hN := hN)
    (hq := hq)
    (hτ := hτ)
    (hρ := hρ)
    (hbudget := hbudget)
    (hC₀ := hC₀)
    (hLC := hLC)
    (hWC := hWC)
    (hξ := hξ)
    (hξ1 := hξ1)
    (hsize := hsize)
    (hmesh := hmesh)
    (hρ8 := hρ8)
    (hδ := hδ)
    (hρshift := hρshift)
    (hρmove := hρmove)
    (hmeshpos := hmeshpos)
    (hmass := hmass)
    (μ := μ)
    (ν := ν)
    (Lf := projectionLip)
    (Cf := projectionCapNN)
    (hPmass := hPmass)
    (hXmass := hXmass)
    (hframe := hframe)
    (hstrideP := hstrideP)
    (hτP := hτP)
    (hsizeMass := hsizeMass)
    (hrank := hrank)
    (hRrank := hRrank)
    (hamb := hamb)
    (hLf := le_rfl)
    (hCf := le_rfl)
    (hjet := hjet)
    (hCg := Real.exp_nonneg _)
    (hboundary := hboundary)
    (hsite := hsite)
    (hpBudget := hpBudget)
    (hE := hE)
    (hG := hG)
    (hX := hX)
    (hdim := hdim)
    (hMP := hMP)
    (hvars := hvars)
    (hWscale := hWscale)
    (hmeshCoarse := hmeshCoarse)
    (hPproj := hPproj)
    (hmProj := hmProj)
    (hKproj := hKproj)
    (hWproj := hWproj)
    (hRproj := hRproj)
    (hσproj := hσproj)
    (hcountProj := hcountProj)
    (hIproj := hIproj)
    (hnProj := hnProj)
    (hJproj := hJproj)
    (hProfileProj := hProfileProj)
    (hCproj := hCproj)
    (hVproj := hVproj)
    (hXproj := hXproj)
    (hFrameProj := hFrameProj)
    (hStrideProj := hStrideProj)
    (hτProj := hτProj)
    (hξProj := hξProj)
    (hSizeProj := hSizeProj)
    (hRankProj := hRankProj)
    (hCells := hCells)
    (bases := bases)
    (hbases := hbases)
    (μcoeff := μcoeff)
    (hGproj := hGproj)
    (hLproj := hLproj)
    (hMkPk := hMkPk)
    (hperiodP := hperiodP)
    (hCactual := hCactual)
    (hVactual := hVactual)
    (hσ1 := hσ1)
    (Cinv := Cinv)
    (hCinv := hCinv)
    (hchart := hchart)
    (hsmall := hsmall)
    (hcapBudget := hCap)
    hcompose.1 hLip hCap hsource

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedCanonicalSpatialCoarseSource
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)

theorem AllocatedSourceNumerics.canonical_spatial_size
    {P : ℝ} (hnum : AllocatedSourceNumerics B U b S C V P)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {X : Type*} [Fintype X] {dim M : ℕ} (selection : Fin dim ↪ G)
    {p target Ecap Qstride Etau : ℝ}
    (hp : 0 ≤ p) (htarget : 0 ≤ target)
    (hEcap : 0 ≤ Ecap) (hQstride : 0 ≤ Qstride) (hEtau : 0 ≤ Etau)
    (hM : 0 < M) (hm : ((m + 1 : ℕ) : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hMp : (M : ℝ) ≤ Real.exp p)
    (stride N : X → ℕ) (hstride : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    {τ : ℝ} (hτ : 0 < τ) (hτinv : τ⁻¹ ≤ Real.exp Etau)
    (hside : ∀ i, Real.exp (normalizedTupleSideLog X
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection p target
      (allocatedSpatialLateLog (G := G) B P P + Ecap + Qstride + Etau)) ≤ (N i : ℝ)) :
    let W := allocatedPhysicalRootBudget B U b S (fun _ => 0)
    let C₀ := 1 + (S.value : ℝ) + W
    let Centry := allocatedPhysicalEntryBudget B U b S (fun _ => 0)
    ∀ i, 8 * (1 + W) * (stride i : ℝ) * normalizedTupleResolution X
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection M p target
      C₀ W (Real.exp Ecap) Centry ≤
        (normalizedTupleNarrowWidth X (PrincipalTupleIndex B (layerSamplerDegree I n))
          selection M p target * τ) * (N i : ℝ) := by
  intro W C₀ Centry i
  obtain ⟨hW, hl₀, _, hC₀, _, _, hC₀l, _, hCentryl, hWl, hprofile⟩ :=
    hnum.late_bounds B U b S C V hR hσ
  let l := allocatedSpatialLateLog (G := G) B P P + Ecap + Qstride + Etau
  have hl : 0 ≤ l := by dsimp [l]; linarith only [hl₀, hEcap, hQstride, hEtau]
  have hl₀l : allocatedSpatialLateLog (G := G) B P P ≤ l := by
    dsimp [l]; linarith only [hEcap, hQstride, hEtau]
  have hEcapl : Ecap ≤ l := by dsimp [l]; linarith only [hl₀, hQstride, hEtau]
  have hQstridel : Qstride ≤ l := by dsimp [l]; linarith only [hl₀, hEcap, hEtau]
  have hEtaul : Etau ≤ l := by dsimp [l]; linarith only [hl₀, hEcap, hQstride]
  exact normalizedTupleSpatialSize X (PrincipalTupleIndex B (layerSamplerDegree I n))
    (m := m) selection hp htarget hl hM hm hdim hG hX hMp
    (zero_le_one.trans hC₀) hW (Real.exp_pos _).le
    (zero_le_one.trans (allocatedPhysicalEntryBudget_one_le B U b S (fun _ => 0)))
    (hC₀l.trans (Real.exp_le_exp.mpr hl₀l)) (hWl.trans (Real.exp_le_exp.mpr hl₀l))
    (Real.exp_le_exp.mpr hEcapl) (hCentryl.trans (Real.exp_le_exp.mpr hl₀l))
    (hprofile.trans (Real.exp_le_exp.mpr hl₀l)) (Nat.cast_nonneg _)
    ((hstride i).trans (Real.exp_le_exp.mpr hQstridel)) hτ
    (hτinv.trans (Real.exp_le_exp.mpr hEtaul)) (hside i)

theorem AllocatedSourceNumerics.canonical_spatial_choices
    {P : ℝ} (hnum : AllocatedSourceNumerics B U b S C V P)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {X : Type*} [Fintype X] {dim M : ℕ} (selection : Fin dim ↪ G)
    {p target Ecap Qstride Etau earlyMesh : ℝ}
    (hp : 0 ≤ p) (htarget : 0 ≤ target)
    (hEcap : 0 ≤ Ecap) (hQstride : 0 ≤ Qstride) (hEtau : 0 ≤ Etau)
    (hM : 0 < M) (hm : ((m + 1 : ℕ) : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hMp : (M : ℝ) ≤ Real.exp p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p)
    (hearlyMesh : 0 < earlyMesh)
    (stride N : X → ℕ) (hstridepos : ∀ i, 0 < stride i)
    (hstride : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    {τ : ℝ} (hτ : 0 < τ) (hτinv : τ⁻¹ ≤ Real.exp Etau)
    (hside : ∀ i, Real.exp (normalizedTupleSideLog X
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection p target
      (allocatedSpatialLateLog (G := G) B P P + Ecap + Qstride + Etau)) ≤ (N i : ℝ)) :
    let W := allocatedPhysicalRootBudget B U b S (fun _ => 0)
    let C₀ := 1 + (S.value : ℝ) + W
    let Centry := allocatedPhysicalEntryBudget B U b S (fun _ => 0)
    let ξ := normalizedTupleNarrowWidth X (PrincipalTupleIndex B (layerSamplerDegree I n))
      selection M p target
    let δ := normalizedTupleRadius X selection M p target W
    let ρ := normalizedTupleResolution X (PrincipalTupleIndex B (layerSamplerDegree I n))
      selection M p target C₀ W (Real.exp Ecap) Centry
    let mesh := min (δ / 4) earlyMesh
    0 ≤ W ∧ 1 ≤ C₀ ∧ (S.value : ℝ) ≤ C₀ ∧ W ≤ C₀ ∧
    W ≤ Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ) ∧
    0 < ξ ∧ ξ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < ρ ∧
    0 < mesh ∧ mesh ≤ earlyMesh ∧ mesh ≤ δ / 4 ∧
    (∀ i, 8 * (1 + W) * (stride i : ℝ) * ρ ≤ (ξ * τ) * (N i : ℝ)) ∧
    anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ ∧
    8 * probabilityProfileLipschitz ≤ ρ ∧
    2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) * (2 * Centry)) ≤ ρ ∧
    Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) * (2 * Centry) ≤ δ * ρ ∧
    Real.exp Ecap * (24 * probabilityProfileLipschitz *
      Fintype.card (Option (LayerSamplerVariables G I n B) × X) / ρ) ≤ normalizedSpatialShare target / 2 ∧
    (∀ period : ℕ, period ≤ M ^ (m + 1) →
      allocatedTupleSpatialError (Fintype.card X) selection
        (PrincipalTupleIndex B (layerSamplerDegree I n)) M period C₀ ρ ξ W δ mesh *
        coarseReferenceMassConstant dim X W S.value ≤ normalizedSpatialShare target / 2) ∧
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    (∀ i, 0 < N i) ∧ (∀ z, 0 < widths z) ∧
    ∀ cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride),
      cells.Nonempty → 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z := by
  intro W C₀ Centry ξ δ ρ mesh
  obtain ⟨hW, _, _, hC₀, hLC, hWC, _⟩ := hnum.late_bounds B U b S C V hR hσ
  have hWscale : W ≤ Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ) := by
    simp only [W, allocatedPhysicalRootBudget, Int.cast_zero, abs_zero, Finset.sum_const_zero,
      zero_add, le_refl]
  have hL : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  obtain ⟨hξ, hξ1, _, hchoices⟩ := canonicalSlicedSpatialChoices
    (N := PrincipalTupleIndex B (layerSamplerDegree I n)) (X := X) (m := m)
    selection hM hp htarget hm hdim hG hX hMp
  obtain ⟨hδ, hδ1, hρ, hmesh, hmeshEarly, hmeshFine, hthreshold, hρ8,
    hshift, hmove, hboundary, hsite⟩ :=
    hchoices (C₀ := C₀) (W := W) (L := S.value) (Cg := Real.exp Ecap)
      (Centry := Centry) (growth := Fintype.card (LayerSamplerVariables G I n B))
      (zero_le_one.trans hC₀) hW hL (Real.exp_pos _).le
      (zero_le_one.trans (allocatedPhysicalEntryBudget_one_le B U b S (fun _ => 0)))
      hvars hWscale hearlyMesh
  have hphysical := hnum.canonical_spatial_size B U b S C V hR hσ selection hp htarget
    hEcap hQstride hEtau hM hm hdim hG hX hMp stride N hstride hτ hτinv hside
  have hN (i) : 0 < N i := by
    exact_mod_cast (Real.exp_pos _).trans_le (hside i)
  have hwidth := narrowTrimmedSpatialWidths_pos (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτ hξ N hN
  refine ⟨hW, hC₀, hLC, hWC, hWscale, hξ, hξ1, hδ, hδ1, hρ,
    hmesh, hmeshEarly, hmeshFine, hphysical, hthreshold, hρ8, ?_, hmove, hboundary, hsite,
    hN, hwidth, ?_⟩
  · simpa only [mul_assoc] using hshift
  · intro cells hcells
    exact (exists_selectedResidue_physical_cap (fun _ : LayerSamplerVariables G I n B => 0)
      stride hstridepos cells hcells _ hwidth (fun z => hρ8.trans
        (narrowTrimmedSpatial_residue_width_lower hW hτ hξ1 hρ.le N stride hN hstridepos
          hphysical z))).choose

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_allocatedCanonicalSpatial_cutoff (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G : Type*} [Fintype G]
      {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
      {X : Type*} [Fintype X] {dim : ℕ} (selection : Fin dim ↪ G)
      {P p target Ecap Qstride Etau : ℝ},
      0 ≤ P → p ∈ Set.Icc 0 P → target ∈ Set.Icc 0 P →
      Ecap ∈ Set.Icc 0 P → Qstride ∈ Set.Icc 0 P → Etau ∈ Set.Icc 0 P →
      ((dim + 1 : ℕ) : ℝ) ≤ P →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P →
      (Fintype.card X : ℝ) ≤ P →
      let l := allocatedSpatialLateLog (G := G) B P P + Ecap + Qstride + Etau
      normalizedTupleSideLog X (PrincipalTupleIndex B (layerSamplerDegree I n))
        selection p target l ≤ (P + C) ^ C := by
  obtain ⟨a, _, hlate⟩ := exists_allocatedSpatialLateLog_bound m
  let Xpoly : Polynomial ℕ := Polynomial.X
  let latePoly := (Xpoly + Polynomial.C a) ^ a + 3 * Xpoly
  let poly := tupleSideLogEnvelope Xpoly Xpoly latePoly
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro G _ I _ n B _ X _ dim selection P p target Ecap Qstride Etau
    hP hp htarget hEcap hQstride hEtau hdim hvars hX l
  have hl₀ := allocatedSpatialLateLog_nonneg (G := G) B hP hP
  have hl : 0 ≤ l := by dsimp [l]; linarith only [hl₀, hEcap.1, hQstride.1, hEtau.1]
  have hlbound : l ≤ (P + a) ^ a + 3 * P := by
    have hb := hlate B hP hP le_rfl le_rfl hvars
    dsimp only [l]
    linarith only [hb, hEcap.2, hQstride.2, hEtau.2]
  have hG : (Fintype.card G : ℝ) ≤ P := by
    change (Fintype.card (G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ P at hvars
    simp only [Fintype.card_sum, Nat.cast_add] at hvars
    linarith only [hvars, Nat.cast_nonneg (α := ℝ)
      (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)))]
  have hindices : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ P := by
    change (Fintype.card (G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ P at hvars
    simp only [Fintype.card_sum, Nat.cast_add] at hvars
    linarith only [hvars, Nat.cast_nonneg (α := ℝ) (Fintype.card G)]
  have hqdim : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ P := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      Nat.add_comm 1] using hdim
  have hs := (normalizedTuple_log_envelopes_of_le X
    (PrincipalTupleIndex B (layerSamplerDegree I n)) selection hp.1 htarget.1 hl
    hp.2 hqdim hG hindices hX).2
  apply (hs.trans (tupleSideLogEnvelope_mono hP htarget.1 hl le_rfl htarget.2 hlbound)).trans
  simpa [poly, Xpoly, latePoly, tupleSideLogEnvelope, tupleLateLogEnvelope,
    tupleWidthLogEnvelope, tupleEarlyLogEnvelope, spatialTupleToleranceLog,
    spatialDiscretizationEnvelope, spatialMeshEnvelope, spatialLipschitzCostEnvelope,
    spatialLipschitzEnvelope, spatialDisplacementEnvelope, spatialFixedProfileEnvelope,
    anisotropicSpatialCapLog, coefficientErrorVolumeLog, Polynomial.eval₂_pow] using hbound P hP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
universe uX uJ uO uG uI uB
open BooleanCubeKernel MeasureTheory
open scoped BigOperators Classical NNReal
attribute [local instance 2000] fullBooleanRowSetFintype

private noncomputable abbrev canonicalCoverExponentUnit6
    (m dim : ℕ) (_X : Type uX) (_G : Type uG) (I : Fin m → Type uI)
    (n : Fin m → ℕ) (_B : LayerSamplerAxis I n → Type uB) (_J : Fin m → Type uJ) : ℕ :=
  Classical.choose (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim)

variable {m : ℕ} {G : Type uG} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type uI} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type uB)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type uJ} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (Cproj Vproj : Fin m → ℝ≥0)
variable {dim : ℕ}

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides

variable (X : Type uX) [Fintype X] [DecidableEq X] (modulus : ℕ) (q : X → ℕ)
local notation "refined" => residueRefinedPeriod modulus q
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod refined)

variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ))
variable (label₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) →
  ZMod (residueRefinedPeriod modulus q))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel (residueRefinedPeriod modulus q) y = label₀)))
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hy₀ : 0 < (containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset (residueRefinedPeriod modulus q) label₀ hcell).weight y₀)
local notation "law" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S)
  hH hsubset refined label₀ hcell
local notation "wholeReference" => (fun _ : labels => y₀)

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable [NeZero modulus] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (hcanonical : modulus = kernelPeriodCandidate (m + 1) (goodKernelUniformCandidate selection x hx m))
variable (N : X → ℕ) {τ p target E : ℝ}
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
local notation "O" => (fun j : Fin m => (boundedBooleanJetRows (Fin dim) (Fin.val j + 1) : Type))
local notation "rows" => (fun j => (Subtype.val : O j → Finset (Fin dim)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
variable (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
local notation "point" d => physicalCubeRowSample U d rows poly hm
variable (signal : (X → ℤ) → ℂ) (hsignal : ∀ u, ‖signal u‖ ≤ 1)
local notation "test" => physicalCubeSiteTest (integerSelfSiteTest dim signal)

local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable (hN : ∀ t, 0 < N t) (hq : ∀ t, 0 < q t) (hτ : 0 < τ)
variable [CompactSpace (CoefficientTorus (K := Fin dim) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin dim) U)]
variable [BorelSpace (CoefficientTorus (K := Fin dim) U)]
variable (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "jetHaar" => Measure.pi (fun j => @Measure.pi (O j) _
  (fullBooleanRowSetFintype dim (Fin.val j + 1)) _ (fun _ : O j => ν j))

variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)]
variable [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
variable (μcoeff : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μcoeff.IsAddLeftInvariant] [IsProbabilityMeasure μcoeff]

variable {Pproj Pk : ℝ}
local notation "coverExponent" => canonicalCoverExponentUnit6 m dim X G I n B J
local notation "samplingExponent" => Classical.choose
  (exists_allocatedCanonicalProjection_composed_budget m dim coverExponent)
local notation "Pmass" => (Pproj + samplingExponent) ^ samplingExponent
local notation "projectionLip" => (Subtype.mk (Real.exp Pmass) (Real.exp_nonneg _) : ℝ≥0)
local notation "projectionCapNN" => (Subtype.mk (Real.exp Pmass) (Real.exp_nonneg _) : ℝ≥0)
local notation "projectionCap" => Real.exp Pmass

local notation "W" => allocatedPhysicalRootBudget B U b S (fun _ => 0)
local notation "C₀" => 1 + (S.value : ℝ) + W
local notation "Centry" => allocatedPhysicalEntryBudget B U b S (fun _ => 0)
local notation "ξ" => normalizedTupleNarrowWidth X
  (PrincipalTupleIndex B (layerSamplerDegree I n)) selection M p target
local notation "δ" => normalizedTupleRadius X selection M p target W
local notation "ρ" => normalizedTupleResolution X
  (PrincipalTupleIndex B (layerSamplerDegree I n)) selection M p target C₀ W projectionCap Centry
local notation "mesh" => min (δ / 4) (allocatedEarlyRecenteredMesh X selection M modulus p E)

include hp μ hN hq hτ hcanonical hy₀ hsignal in
theorem exists_allocatedCanonicalSlice_spatial_projected_coarse_source
    (hGproj : (Fintype.card G : ℝ) ≤ Pproj)
    (hLproj : (S.value : ℝ) ≤ Real.exp Pproj)
    (hMkPk : (M : ℝ) ≤ Real.exp Pk) (hperiodP : ((m + 1 : ℕ) : ℝ) * Pk ≤ Pproj)
    (hCactual : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ Cproj j * ‖z‖)
    (hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Vproj j)
    (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {Rrank : ℝ}
    (hXmass : (Fintype.card X : ℝ) ≤ Pmass)
    (hframe : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ Pmass)
    (hstrideP : ∀ i, (q i : ℝ) ≤ Real.exp Pmass)
    (hτP : 1 / τ ≤ Real.exp Pmass)
    (hsizeMass : ∀ i, Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ≤ (N i : ℝ))
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (hRrank : Real.exp ((Pmass + Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ^ Classical.choose
      (exists_translated_physical_jet_density_window_mass.{uX,uJ,0,max uG uI uB} m dim)) ≤ Rrank)
    (hamb : (Fintype.card (CoefficientAmbientIndex (Fin dim) J) : ℝ) ≤ Pmass)
    (hjet : ((∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin dim) (j.val + 1)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Real.exp Pmass)
    {κ : ℝ}
    (hpBudget : 0 ≤ p) (hE : 0 ≤ E) (htarget : 0 ≤ target)
    (hmGeometry : ((m + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hMP : (M : ℝ) ≤ Real.exp p)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p)
    (hPproj : 1 ≤ Pproj) (hmProj : (m : ℝ) ≤ Pproj)
    (hKproj : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pproj)
    (hWproj : W ≤ Real.exp Pproj)
    (hRproj : ∀ j, (R j)⁻¹ ≤ Real.exp Pproj) (hσproj : ∀ j, (σ j)⁻¹ ≤ Real.exp Pproj)
    (hcountProj : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Pproj)
    (hIproj : ∀ j, (Fintype.card (I j) : ℝ) ≤ Pproj) (hnProj : ∀ j, (n j : ℝ) ≤ Pproj)
    (hJproj : ∀ j, (Fintype.card (J j) : ℝ) ≤ Pproj)
    (hProfileProj : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pproj)
    (hCproj : ∀ j, (Cproj j : ℝ) ≤ Real.exp Pproj) (hVproj : ∀ j, (Vproj j : ℝ) ≤ Real.exp Pproj)
    (hXproj : (Fintype.card X : ℝ) ≤ Pproj)
    (hFrameProj : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Pproj)
    (hStrideProj : ∀ i, (q i : ℝ) ≤ Real.exp Pproj)
    (hτProj : τ⁻¹ ≤ Real.exp Pproj) (hξProj : ξ⁻¹ ≤ Real.exp Pproj)
    (hSizeProj : ∀ i, Real.exp ((Pproj + Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ^ Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ≤ (N i : ℝ))
    (hRankProj : Real.exp ((Pproj + Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ^ Classical.choose (Classical.choose_spec
      (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim))) ≤ Rrank)
    {Pside : ℝ} (hProjSide : Pproj ≤ Pside) (hCapSide : Pmass ≤ Pside)
    (hpSide : p ≤ Pside) (htargetSide : target ≤ Pside)
    (hside : ∀ i, Real.exp ((Pside + Classical.choose (exists_allocatedCanonicalSpatial_cutoff.{uG,uI,uB,uX} m)) ^
      Classical.choose (exists_allocatedCanonicalSpatial_cutoff.{uG,uI,uB,uX} m)) ≤ (N i : ℝ))
    (hCells : cells.Nonempty) (bases : Finset (X → ℤ)) (hbases : bases.Nonempty) :
    let Acover := Classical.choose (exists_allocated_canonical_constructed_projection.{uX,uG,uI,uB,uJ} m dim)
    let coverLog := (Pproj + (dim + 2 : ℕ) + Acover) ^ Acover
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value Vproj : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let Z := selectedJointDensityMass bases q cells V
      (allocatedJointBaseDensity B U b hb o hR hσ S X poly hm)
    let hW := allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
    let hξ := (canonicalSlicedSpatialChoices
      (N := PrincipalTupleIndex B (layerSamplerDegree I n)) (X := X) (m := m)
      selection hM hpBudget htarget hmGeometry hdim hG hX hMP).1
    ∀ (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells V z),
    κ ≤ ((law).complexMean (fun y => allocatedSlicedTupleValue B U b hb o hR hσ S X poly hm
      N hN hW hτ hξ q cells hmass bases x y signal)).re →
    ∃ cover : ℕ, modulus ∣ cover ∧ 0 < cover ∧ (cover : ℝ) ≤ Real.exp coverLog ∧
    ∃ g : fullTuple → EuclideanJetLayers U O → ℝ,
      (∀ y, Continuous (g y)) ∧
      (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) jetHaar) ∧
      (∀ y, (∫ z, g y z ∂jetHaar) = 1) ∧
      (∀ y, (realDensityMeasure μcoeff (fun z => allocatedCoefficientDensity B U b hb o hR hσ S
        (quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) cover z))).map
          (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
            (allocatedPhysicalCubeDirections B U b S x y) rows) = realDensityMeasure jetHaar (g y)) ∧
      (∀ law₁ : FiniteProbabilityWeights fullTuple,
        ∃ F : (JetAmbientIndex O J → UnitAddCircle) → ℂ,
          LipschitzWith projectionLip F ∧ (∀ z, ‖F z‖ ≤ projectionCapNN) ∧
          ∀ z, law₁.complexMean (fun y => (g y z : ℂ)) = F (coveredJetAmbientTorus U 1 z)) ∧
    ∃ base ∈ bases, Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      Z * (κ - Real.exp (-Pproj) - Real.exp (-target)) - Real.exp (-E) ≤
        ((law).complexMean (allocatedRecenteredProfileTerm (τ := τ) («ξ» := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW
          (allocatedEarlyRecenteredMesh X selection M modulus p E) base cells (point cover) test
          (fun y z => (g y z : ℂ)))).re := by
  intro Acover coverLog cap V Z hW hξ hmass hsource
  have hPproj0 : 0 ≤ Pproj := zero_le_one.trans hPproj
  have hPmass : 0 ≤ Pmass := by positivity
  have hPside0 : 0 ≤ Pside := hPproj0.trans hProjSide
  have hexp := Real.exp_le_exp.mpr hProjSide
  have hnumSide : AllocatedSourceNumerics B U b S Cproj Vproj Pside :=
    ⟨hPside0, hmProj.trans hProjSide, hKproj.trans hProjSide, hLproj.trans hexp,
      fun j => (hRproj j).trans hexp, fun j => (hσproj j).trans hexp,
      fun j => (hcountProj j).trans hProjSide, fun j => (hIproj j).trans hProjSide,
      fun j => (hnProj j).trans hProjSide, fun j => (hJproj j).trans hProjSide,
      hProfileProj.trans hexp, fun j => (hCproj j).trans hexp, fun j => (hVproj j).trans hexp,
      hWproj.trans hexp⟩
  have hperiod : modulus ≤ M ^ (m + 1) := by
    rw [hcanonical]
    exact kernelPeriodCandidate_le _ _
  have hearly := (allocatedEarlyRecenteredMesh_partition_budget m X selection
    hpBudget hE hG hX hM hMP hperiod).1
  have hcutoff := (Classical.choose_spec (exists_allocatedCanonicalSpatial_cutoff.{uG,uI,uB,uX} m)).2
    (X := X) B selection hPside0 ⟨hpBudget, hpSide⟩ ⟨htarget, htargetSide⟩ ⟨hPmass, hCapSide⟩
    ⟨hPproj0, hProjSide⟩ ⟨hPproj0, hProjSide⟩ (hdim.trans hpSide)
    (hKproj.trans hProjSide) (hX.trans hpSide)
  have hactualSide (i) := (Real.exp_le_exp.mpr hcutoff).trans (hside i)
  obtain ⟨hW', hC₀, hLC, hWC, hWscale, hξ', hξ1, hδpos, hδ1, hρ, hmeshpos,
      hmeshCoarse, hmeshFine, hsize, hmesh, hρ8, hρshift, hρmove, hboundary, hsite,
      hN', hwidths, hselectedMass⟩ :=
    hnumSide.canonical_spatial_choices B U b S Cproj Vproj hR hσ selection
      hpBudget htarget hPmass hPproj0 hPproj0 hM hmGeometry hdim hG hX hMP hvars hearly
      q N hq hStrideProj hτ hτProj hactualSide
  have hmass' := hselectedMass cells hCells
  exact exists_allocatedCanonicalSlice_uniform_projected_coarse_source
    (B := B)
    (U := U)
    (b := b)
    (S := S)
    (hb := hb)
    (o := o)
    (hR := hR)
    (hσ := hσ)
    (Cproj := Cproj)
    (Vproj := Vproj)
    (X := X)
    (modulus := modulus)
    (q := q)
    (H := H)
    (step := step)
    (c := c)
    (hH := hH)
    (hsubset := hsubset)
    (label₀ := label₀)
    (hcell := hcell)
    (y₀ := y₀)
    (hy₀ := hy₀)
    (x := x)
    (hM := hM)
    (selection := selection)
    (hx := hx)
    (hcanonical := hcanonical)
    (N := N)
    (hW := hW)
    («mesh» := mesh)
    (cells := cells)
    (poly := poly)
    (hp := hp)
    (hm := hm)
    (signal := signal)
    (hsignal := hsignal)
    (hN := hN')
    (hq := hq)
    (hτ := hτ)
    (hρ := hρ)
    (hbudget := le_rfl)
    (hC₀ := hC₀)
    (hLC := hLC)
    (hWC := hWC)
    (hξ := hξ')
    (hξ1 := hξ1)
    (hsize := hsize)
    (hmesh := hmesh)
    (hρ8 := hρ8)
    (hδ := hδpos.le)
    (hρshift := hρshift)
    (hρmove := hρmove)
    (hmeshpos := hmeshpos)
    (hmass := hmass')
    (μ := μ)
    (ν := ν)
    (hXmass := hXmass)
    (hframe := hframe)
    (hstrideP := hstrideP)
    (hτP := hτP)
    (hsizeMass := hsizeMass)
    (hrank := hrank)
    (hRrank := hRrank)
    (hamb := hamb)
    (hjet := hjet)
    (hboundary := hboundary)
    (hsite := hsite modulus hperiod)
    (hpBudget := hpBudget)
    (hE := hE)
    (hG := hG)
    (hX := hX)
    (hdim := hdim)
    (hMP := hMP)
    (hvars := hvars)
    (hWscale := hWscale)
    (hmeshCoarse := hmeshCoarse)
    (hPproj := hPproj)
    (hmProj := hmProj)
    (hKproj := hKproj)
    (hWproj := hWproj)
    (hRproj := hRproj)
    (hσproj := hσproj)
    (hcountProj := hcountProj)
    (hIproj := hIproj)
    (hnProj := hnProj)
    (hJproj := hJproj)
    (hProfileProj := hProfileProj)
    (hCproj := hCproj)
    (hVproj := hVproj)
    (hXproj := hXproj)
    (hFrameProj := hFrameProj)
    (hStrideProj := hStrideProj)
    (hτProj := hτProj)
    (hξProj := hξProj)
    (hSizeProj := hSizeProj)
    (hRankProj := hRankProj)
    (hCells := hCells)
    (bases := bases)
    (hbases := hbases)
    (μcoeff := μcoeff)
    (hGproj := hGproj)
    (hLproj := hLproj)
    (hMkPk := hMkPk)
    (hperiodP := hperiodP)
    (hCactual := hCactual)
    (hVactual := hVactual)
    (hσ1 := hσ1)
    (Cinv := Cinv)
    (hCinv := hCinv)
    (hchart := hchart)
    (hsmall := hsmall)
    hsource

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CertifiedFullChartAffineTerminal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

noncomputable def retainedTagProjection {T : Type*} [Fintype T]
    (U : Submodule ℝ (T → ℝ)) : (T → ℝ) →ₗ[ℝ] (T → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : T => ℝ)).toLinearMap.comp
    ((euclideanSubspace U).starProjection.toLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : T => ℝ)).symm.toLinearMap)

theorem retainedTagProjection_mem {T : Type*} [Fintype T]
    (U : Submodule ℝ (T → ℝ)) (x : T → ℝ) : retainedTagProjection U x ∈ U :=
  (euclideanSubspace U).starProjection_apply_mem _

theorem retainedTagProjection_eq {T : Type*} [Fintype T]
    (U : Submodule ℝ (T → ℝ)) {x : T → ℝ} (hx : x ∈ U) :
    retainedTagProjection U x = x := by
  have he : (euclideanSubspace U).starProjection (WithLp.toLp 2 x) = WithLp.toLp 2 x :=
    Submodule.starProjection_eq_self_iff.mpr hx
  exact congrArg WithLp.ofLp he

theorem retainedTagProjection_entry_le_one {T : Type*} [Fintype T]
    (U : Submodule ℝ (T → ℝ)) (a i : T) :
    |retainedTagProjection U (Pi.single a 1) i| ≤ 1 := by
  have h := (PiLp.norm_apply_le
    ((euclideanSubspace U).starProjection (WithLp.toLp 2 (Pi.single a (1 : ℝ)))) i).trans
      ((euclideanSubspace U).norm_starProjection_apply_le _)
  change |((euclideanSubspace U).starProjection
    (WithLp.toLp 2 (Pi.single a (1 : ℝ)))) i| ≤ 1
  simpa only [Real.norm_eq_abs, PiLp.toLp_single, PiLp.norm_single, norm_one] using h

variable {m : ℕ} {X : Type*} (J : Fin m → Type*) [∀ j, Fintype (J j)]

noncomputable def fullTaggedLinearMapChart
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) :
    X ⊕ (Σ j, J j) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ
  | Sum.inl x => MvPolynomial.X (Sum.inl x)
  | Sum.inr ⟨j, i⟩ => ∑ a : J j,
      (P j (Pi.single a 1) i) • MvPolynomial.X (Sum.inr ⟨j, a⟩)

noncomputable def fullTaggedAffineMapChart
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (c : ∀ j, J j → ℝ) :
    X ⊕ (Σ j, J j) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ
  | Sum.inl x => MvPolynomial.X (Sum.inl x)
  | Sum.inr ⟨j, i⟩ => C (c j i - P j (c j) i) +
      fullTaggedLinearMapChart J P (Sum.inr ⟨j, i⟩)

theorem fullTaggedLinearMapChart_homogeneous
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (v : X ⊕ (Σ j, J j)) :
    (fullTaggedLinearMapChart J P v).IsWeightedHomogeneous
      (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v) := by
  cases v with
  | inl x => exact isWeightedHomogeneous_X (R := ℝ) _ _
  | inr v =>
    apply (weightedHomogeneousSubmodule ℝ _ _).sum_mem
    intro a _
    exact (weightedHomogeneousSubmodule ℝ _ _).smul_mem _
      (isWeightedHomogeneous_X (R := ℝ) (fullTaggedVariableWeight J) (Sum.inr ⟨v.1, a⟩))

theorem fullTaggedAffineMapChart_support
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (v : X ⊕ (Σ j, J j)) :
    fullTaggedAffineMapChart J P c v ∈
      weightedSupportLE (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v) := by
  cases v with
  | inl x => exact weightedSupportLE_X _ _
  | inr v =>
    apply (weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _)
    apply (weightedSupportLE _ _).sum_mem
    intro a _
    exact (weightedSupportLE _ _).smul_mem _
      (weightedSupportLE_X (R := ℝ) (fullTaggedVariableWeight J) (Sum.inr ⟨v.1, a⟩))

theorem fullTaggedAffineMapChart_top
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (v : X ⊕ (Σ j, J j)) :
    weightedHomogeneousComponent (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v)
      (fullTaggedAffineMapChart J P c v) = fullTaggedLinearMapChart J P v := by
  cases v with
  | inl x => exact weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_X (R := ℝ) _ _)
  | inr v =>
    change weightedHomogeneousComponent _ _ (C _ + _) = _
    rw [map_add, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_C (R := ℝ) _ _)]
    simp only [fullTaggedVariableWeight, Sum.elim_inr, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
    exact weightedHomogeneousComponent_eq_self (fullTaggedLinearMapChart_homogeneous J P _)

theorem fullTaggedLinearMapChart_eval_tag
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (x : X ⊕ (Σ j, J j) → ℝ)
    (j : Fin m) (i : J j) :
    MvPolynomial.eval x (fullTaggedLinearMapChart J P (Sum.inr ⟨j, i⟩)) =
      P j (fun a => x (Sum.inr ⟨j, a⟩)) i := by
  have hsum : ∑ a : J j, x (Sum.inr ⟨j, a⟩) • Pi.single a (1 : ℝ) =
      (fun a => x (Sum.inr ⟨j, a⟩)) := by
    ext a
    simp [Pi.smul_apply, Pi.single_apply]
  rw [fullTaggedLinearMapChart]
  simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, eval_X]
  rw [← hsum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem fullTaggedAffineMapChart_eval_tag
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (x : X ⊕ (Σ j, J j) → ℝ) (j : Fin m) (i : J j) :
    MvPolynomial.eval x (fullTaggedAffineMapChart J P c (Sum.inr ⟨j, i⟩)) =
      c j i + P j ((fun a => x (Sum.inr ⟨j, a⟩)) - c j) i := by
  rw [fullTaggedAffineMapChart, map_add, eval_C, fullTaggedLinearMapChart_eval_tag,
    map_sub, Pi.sub_apply]
  ring

theorem fullTaggedAffineMapChart_top_mem_set
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (hP : ∀ j x, P j x ∈ U j)
    (K : Set ((X ⊕ (Σ j, J j)) → ℝ))
    (hK : ∀ y, (∀ j, (fun i => y (Sum.inr ⟨j, i⟩)) ∈ U j) → y ∈ K)
    (x : X ⊕ (Σ j, J j) → ℝ) :
    (fun v => MvPolynomial.eval x
      (weightedHomogeneousComponent (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v)
        (fullTaggedAffineMapChart J P c v))) ∈ K := by
  apply hK
  intro j
  simp_rw [fullTaggedAffineMapChart_top, fullTaggedLinearMapChart_eval_tag]
  exact hP j _

theorem fullTaggedAffineMapChart_eval_eq
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (hP : ∀ j y, y ∈ U j → P j y = y)
    (x : X ⊕ (Σ j, J j) → ℝ)
    (hx : ∀ j, (fun a => x (Sum.inr ⟨j, a⟩)) - c j ∈ U j) :
    (fun v => MvPolynomial.eval x (fullTaggedAffineMapChart J P c v)) = x := by
  funext v
  cases v with
  | inl a => exact MvPolynomial.eval_X _
  | inr v =>
    rw [fullTaggedAffineMapChart_eval_tag, hP _ _ (hx _), Pi.sub_apply]
    ring

theorem fullTaggedAffineMapChart_eval_eq_of_quotient
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (hP : ∀ j y, y ∈ U j → P j y = y)
    {D : Fin m → Type*} [∀ j, AddCommGroup (D j)] [∀ j, Module ℝ (D j)]
    (Q : ∀ j, (J j → ℝ) →ₗ[ℝ] D j) (hQ : ∀ j, LinearMap.ker (Q j) = U j)
    (x : X ⊕ (Σ j, J j) → ℝ)
    (hx : ∀ j, Q j (fun a => x (Sum.inr ⟨j, a⟩)) = Q j (c j)) :
    (fun v => MvPolynomial.eval x (fullTaggedAffineMapChart J P c v)) = x := by
  apply fullTaggedAffineMapChart_eval_eq J P c U hP x
  intro j
  rw [← hQ j, LinearMap.mem_ker, map_sub, hx j, sub_self]

noncomputable def fullTaggedLinearRetraction
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    X ⊕ (Σ j, J j) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ
  | Sum.inl x => MvPolynomial.X (Sum.inl x)
  | Sum.inr ⟨j, i⟩ => ∑ a : J j,
      (retainedTagProjection (U j) (Pi.single a 1) i) • MvPolynomial.X (Sum.inr ⟨j, a⟩)

noncomputable def fullTaggedAffineRetraction
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ) :
    X ⊕ (Σ j, J j) → MvPolynomial (X ⊕ (Σ j, J j)) ℝ
  | Sum.inl x => MvPolynomial.X (Sum.inl x)
  | Sum.inr ⟨j, i⟩ =>
      C (c j i - retainedTagProjection (U j) (c j) i) +
        fullTaggedLinearRetraction J U (Sum.inr ⟨j, i⟩)

theorem fullTaggedLinearRetraction_homogeneous
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (v : X ⊕ (Σ j, J j)) :
    (fullTaggedLinearRetraction J U v).IsWeightedHomogeneous
      (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v) := by
  classical
  cases v with
  | inl x => exact isWeightedHomogeneous_X (R := ℝ) _ _
  | inr v =>
    apply (weightedHomogeneousSubmodule ℝ _ _).sum_mem
    intro a _
    exact (weightedHomogeneousSubmodule ℝ _ _).smul_mem _
      (isWeightedHomogeneous_X (R := ℝ) (fullTaggedVariableWeight J) (Sum.inr ⟨v.1, a⟩))

theorem fullTaggedAffineRetraction_support
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (v : X ⊕ (Σ j, J j)) :
    fullTaggedAffineRetraction J U c v ∈
      weightedSupportLE (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v) := by
  classical
  cases v with
  | inl x => exact weightedSupportLE_X _ _
  | inr v =>
    apply (weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _)
    apply (weightedSupportLE _ _).sum_mem
    intro a _
    exact (weightedSupportLE _ _).smul_mem _
      (weightedSupportLE_X (R := ℝ) (fullTaggedVariableWeight J) (Sum.inr ⟨v.1, a⟩))

theorem fullTaggedAffineRetraction_top
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (v : X ⊕ (Σ j, J j)) :
    weightedHomogeneousComponent (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v)
      (fullTaggedAffineRetraction J U c v) = fullTaggedLinearRetraction J U v := by
  cases v with
  | inl x => exact weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_X (R := ℝ) _ _)
  | inr v =>
    change weightedHomogeneousComponent _ _ (C _ + _) = _
    rw [map_add, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_C (R := ℝ) _ _)]
    simp only [fullTaggedVariableWeight, Sum.elim_inr, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceIte, zero_add]
    exact weightedHomogeneousComponent_eq_self (fullTaggedLinearRetraction_homogeneous J U _)

theorem fullTaggedLinearRetraction_eval_tag
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (x : X ⊕ (Σ j, J j) → ℝ)
    (j : Fin m) (i : J j) :
    MvPolynomial.eval x (fullTaggedLinearRetraction J U (Sum.inr ⟨j, i⟩)) =
      retainedTagProjection (U j) (fun a => x (Sum.inr ⟨j, a⟩)) i := by
  classical
  have hsum : ∑ a : J j, x (Sum.inr ⟨j, a⟩) • Pi.single a (1 : ℝ) =
      (fun a => x (Sum.inr ⟨j, a⟩)) := by
    ext a
    simp [Pi.smul_apply, Pi.single_apply]
  rw [fullTaggedLinearRetraction]
  simp only [map_sum, smul_eq_C_mul, map_mul, eval_C, eval_X]
  rw [← hsum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem fullTaggedAffineRetraction_eval_tag
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (x : X ⊕ (Σ j, J j) → ℝ) (j : Fin m) (i : J j) :
    MvPolynomial.eval x (fullTaggedAffineRetraction J U c (Sum.inr ⟨j, i⟩)) =
      c j i + retainedTagProjection (U j) ((fun a => x (Sum.inr ⟨j, a⟩)) - c j) i := by
  rw [fullTaggedAffineRetraction, map_add, eval_C, fullTaggedLinearRetraction_eval_tag,
    map_sub, Pi.sub_apply]
  ring

theorem fullTaggedAffineRetraction_top_mem
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (x : X ⊕ (Σ j, J j) → ℝ) (j : Fin m) :
    (fun i => MvPolynomial.eval x (weightedHomogeneousComponent (fullTaggedVariableWeight J)
      (fullTaggedVariableWeight (X := X) J (Sum.inr ⟨j, i⟩))
      (fullTaggedAffineRetraction J U c (Sum.inr ⟨j, i⟩)))) ∈ U j := by
  simp_rw [fullTaggedAffineRetraction_top, fullTaggedLinearRetraction_eval_tag]
  exact retainedTagProjection_mem _ _

theorem fullTaggedAffineRetraction_top_mem_set
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (K : Set ((X ⊕ (Σ j, J j)) → ℝ))
    (hK : ∀ y, (∀ j, (fun i => y (Sum.inr ⟨j, i⟩)) ∈ U j) → y ∈ K)
    (x : X ⊕ (Σ j, J j) → ℝ) :
    (fun v => MvPolynomial.eval x
      (weightedHomogeneousComponent (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v)
        (fullTaggedAffineRetraction J U c v))) ∈ K :=
  hK _ (fun j => fullTaggedAffineRetraction_top_mem J U c x j)

theorem fullTaggedAffineRetraction_eval_eq
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    (x : X ⊕ (Σ j, J j) → ℝ)
    (hx : ∀ j, (fun a => x (Sum.inr ⟨j, a⟩)) - c j ∈ U j) :
    (fun v => MvPolynomial.eval x (fullTaggedAffineRetraction J U c v)) = x := by
  funext v
  cases v with
  | inl a => exact MvPolynomial.eval_X _
  | inr v =>
    rw [fullTaggedAffineRetraction_eval_tag, retainedTagProjection_eq _ (hx _), Pi.sub_apply]
    ring

theorem fullTaggedAffineRetraction_eval_eq_of_quotient
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)
    {D : Fin m → Type*} [∀ j, AddCommGroup (D j)] [∀ j, Module ℝ (D j)]
    (Q : ∀ j, (J j → ℝ) →ₗ[ℝ] D j) (hQ : ∀ j, LinearMap.ker (Q j) = U j)
    (x : X ⊕ (Σ j, J j) → ℝ)
    (hx : ∀ j, Q j (fun a => x (Sum.inr ⟨j, a⟩)) = Q j (c j)) :
    (fun v => MvPolynomial.eval x (fullTaggedAffineRetraction J U c v)) = x := by
  apply fullTaggedAffineRetraction_eval_eq J U c x
  intro j
  rw [← hQ j, LinearMap.mem_ker, map_sub, hx j, sub_self]

theorem RationalTaggedConstraintCertificate.exists_affineRetraction
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p : ℝ} {Cblocks : ℕ}
    (hcert : RationalTaggedConstraintCertificate J Set.univ K p Cblocks)
    (hp : 0 ≤ p) (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hblocks : (Cblocks : ℝ) ≤ p) :
    ∃ U : ∀ j, Submodule ℝ (J j → ℝ),
      K = {x | ∀ j, (fun i => x (Sum.inr ⟨j, i⟩)) ∈ U j} ∧
      ∀ (c : ∀ j, J j → ℝ) (x : X ⊕ (Σ j, J j) → ℝ),
        (fun v => MvPolynomial.eval x
          (weightedHomogeneousComponent (fullTaggedVariableWeight J)
            (fullTaggedVariableWeight J v) (fullTaggedAffineRetraction J U c v))) ∈ K := by
  obtain ⟨W, n, b, _, _, hK⟩ := hcert.exists_bounded_tag_bases_univ hp hdim hblocks
  let U := fun j => Submodule.span ℝ
    (Set.range (fun a i => ((b j a : J j → ℚ) i : ℝ)))
  refine ⟨U, hK, ?_⟩
  intro c x
  apply fullTaggedAffineRetraction_top_mem_set J U c K _ x
  intro y hy
  rw [hK]
  exact hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

namespace CertifiedFullChartFiniteHistory

variable {m s : ℕ} {X ι η L : Type} [Fintype ι] [Fintype η]
  [LieRing L] [LieAlgebra ℚ L]
  {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
  {J : Fin m → Type} [∀ j, Fintype (J j)]
  {W : LieSubalgebra ℚ F.AssociatedGraded}
  {basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ W.toSubmodule))}
  {lift : (F.AssociatedGraded ⧸ W.toSubmodule) →ₗ[ℚ] F.AssociatedGraded}
  {Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)}
  {Utag : ∀ j, Submodule ℝ (J j → ℝ)}
  {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)} {N : X → ℕ} {Bphase : ℝ}

local notation "wt" => fullTaggedVariableWeight (X := X) J

theorem exists_affine_globalMarkedNativeFactors
    (history : CertifiedFullChartFiniteHistory F b ω hF J W.toSubmodule basis lift
      Z Set.univ Utag poly N Bphase s)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule)
    (g : (F.realification.adaptedPolynomialFiltration wt).Group)
    (hZ : F.realPolynomialSymbolHom b ω hF wt g = Z)
    {p : ℝ} {blocks : ℕ}
    (hcert : RationalTaggedConstraintCertificate J Set.univ history.K p blocks)
    (hp : 0 ≤ p) (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hblocks : (blocks : ℝ) ≤ p) :
    ∃ (V : ∀ j, Submodule ℚ (J j → ℚ)) (n : Fin m → ℕ)
      (v : ∀ j, Basis (Fin (n j)) ℚ (V j)),
      (∀ j, n j ≤ Fintype.card (J j)) ∧
      (∀ j a i, rationalLogHeight ((v j a : J j → ℚ) i) ≤ ((p + 2) ^ 2 + 2) ^ 63) ∧
      let Ktag := fun j => Submodule.span ℝ
        (Set.range (fun a i => ((v j a : J j → ℚ) i : ℝ)))
      history.K = {t | ∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ Ktag j} ∧
      ∀ c : ∀ j, J j → ℝ,
        let β := fullTaggedAffineRetraction (X := X) J Ktag c
        let pull := F.realSymbolHomogeneousPullbackHom b ω hF wt wt
          (fun i => weightedHomogeneousComponent wt (wt i) (β i))
          (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        Nonempty (GlobalMarkedNativeFactors F b ω hF wt W
          (F.weightedAdaptedRealChartHom wt wt β
            (fullTaggedAffineRetraction_support J Ktag c) g)
          (pull history.outer.1) (pull history.outer.2)) := by
  obtain ⟨V, n, v, hn, hv, hK⟩ := hcert.exists_bounded_tag_bases_univ hp hdim hblocks
  refine ⟨V, n, v, hn, hv, hK, ?_⟩
  intro c
  apply history.nonempty_globalMarkedNativeFactors hW _ _ g hZ
  intro t
  rw [hK]
  exact fun j => fullTaggedAffineRetraction_top_mem J
    (fun j => Submodule.span ℝ (Set.range (fun a i => ((v j a : J j → ℚ) i : ℝ)))) c t j

end CertifiedFullChartFiniteHistory

namespace GlobalMarkedNativeFactors

variable {m s : ℕ} {X ι L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {F : NilpotentLieFiltration L s} {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
  {J : Fin m → Type*} [∀ j, Fintype (J j)]
  {W : LieSubalgebra ℚ F.AssociatedGraded}
  {Ktag : ∀ j, Submodule ℝ (J j → ℝ)} {c : ∀ j, J j → ℝ}

local notation "wt" => fullTaggedVariableWeight (X := X) J
local notation "β" => fullTaggedAffineRetraction (X := X) J Ktag c

theorem affine_product_values
    {g : (F.realification.adaptedPolynomialFiltration wt).Group}
    {E R : F.RealPolynomialSymbolGroup wt}
    (A : GlobalMarkedNativeFactors F b ω hF wt W
      (F.weightedAdaptedRealChartHom wt wt β
        (fullTaggedAffineRetraction_support J Ktag c) g) E R)
    (t : X ⊕ (Σ j, J j) → ℝ)
    (ht : ∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) - c j ∈ Ktag j) :
    F.adaptedPolynomialRealValueHom wt t A.left *
        NilpotentLieBCHGroup.realificationMap
          (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
          ((F.gradedRefiltration W).realification.polynomialOrbitRealEval wt t A.markedMiddle) *
        F.adaptedPolynomialRealValueHom wt t A.right =
      F.adaptedPolynomialRealValueHom wt t g := by
  rw [A.product_values, F.adaptedPolynomialRealValueHom_weightedChart]
  rw [fullTaggedAffineRetraction_eval_eq J Ktag c t ht]

end GlobalMarkedNativeFactors
end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CertifiedFullChartBudgetedTreeBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeQuotientPolynomial realSymbolGradeEvaluation restrictedMajorCorrection
  fullChartStageCountConstant

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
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

local notation "Point" => (X ⊕ (Σ j, J j) → ℝ)
local notation "VP" => VectorPolynomial (X ⊕ (Σ j, J j)) ℚ
  (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)
local notation "Good" => FullChartAdmissibleStageCorrection F b ω hF J k fast basis lift
  Z left right K₀ Utag poly N budget

private theorem stage_branch_numeric {p budget : ℝ} {r a : ℕ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) (hb : budget ≤ p) (ha : 254 ≤ a) :
    (r : ℝ) * budget ≤ (p + a) ^ a ∧ budget ≤ (p + a) ^ a := by
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
  have hbase : 1 ≤ p + a := by linarith
  have hshift : p ≤ p + a := le_add_of_nonneg_right (Nat.cast_nonneg a)
  have hpower : p ^ 2 ≤ (p + a) ^ a :=
    (pow_le_pow_left₀ hp hshift 2).trans (pow_le_pow_right₀ hbase (by omega))
  have hprod : (r : ℝ) * budget ≤ p * p :=
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r)).trans
      (mul_le_mul_of_nonneg_right hr hp)
  refine ⟨hprod.trans (by simpa only [pow_two] using hpower), ?_⟩
  exact hb.trans (hshift.trans (by simpa only [pow_one] using
    (pow_le_pow_right₀ hbase (show 1 ≤ a by omega))))

private theorem exists_full_chart_optional_stage_branch
    (q : ℕ) (K' : Set Point) (p : ℝ) (blocks a : ℕ) (ha : 254 ≤ a)
    (hcert : RationalTaggedConstraintCertificate J Set.univ K' p blocks)
    (hp : 0 ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p) (hblocks : (blocks : ℝ) ≤ p)
    (hretained : ∀ point, (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ Utag j) → point ∈ K₀)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) (hq : 0 < q)
    (hqcap : (q : ℝ) ≤ Real.exp ((p + a) ^ a)) (hbudget : budget ≤ (p + a) ^ a) :
    ∃ c : ℕ, (c : ℝ) ≤ Real.exp
        ((p + fullChartStageCountConstant k a) ^ fullChartStageCountConstant k a) ∧
      ∃ candidate : Fin c → VP × VP, (∀ j, Good q K' (candidate j)) ∧
        ∀ pair, Good q K' pair → ∃ j, ∀ t ∈ K',
          eval₂ t (candidate j).1 = eval₂ t pair.1 ∧
          eval₂ t (candidate j).2 = eval₂ t pair.2 ∧
          eval₂ t (realChartSubstitute chart (candidate j).1) =
            eval₂ t (realChartSubstitute chart pair.1) := by
  by_cases hex : ∃ pair, Good q K' pair
  · obtain ⟨pair, hpair⟩ := hex
    have hret : ∀ point, (∀ j, (fun z => point (Sum.inr ⟨j, z⟩)) ∈ Utag j) →
        point ∈ K' := by
      unfold FullChartAdmissibleStageCorrection at hpair
      rcases hpair with ⟨_, _, _, _, _, _, _, _, hretain, _⟩
      intro point hpoint
      exact hretain point (hretained point hpoint) hpoint
    exact exists_full_chart_finite_stage_representatives F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget q K' p blocks a ha hcert hp hX hJ hη hblocks
      hret hpoly hN hq hqcap hbudget
  · refine ⟨0, by simpa using Real.exp_nonneg _, Fin.elim0, ?_, ?_⟩
    · intro j; exact Fin.elim0 j
    · intro pair hpair; exact (hex ⟨pair, hpair⟩).elim

theorem exists_full_chart_finite_stage_branches
    {past p : ℝ} {blocks : ℕ}
    (a : ℕ) (ha : 254 ≤ a)
    (hprevious : RationalTaggedConstraintCertificate J Set.univ K₀ past blocks)
    (hp : 0 ≤ p) (hpast : past ≤ p) (hbudget : budget ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p)
    (hblocks : ((blocks + Fintype.card η * m : ℕ) : ℝ) ≤ p)
    (hretained : ∀ point, (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ Utag j) → point ∈ K₀)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) :
    ∃ count : ℕ, (count : ℝ) ≤ Real.exp
        ((Fintype.card η : ℝ) * budget + (p + 8) ^ 8 +
          (p + fullChartStageCountConstant k a) ^ fullChartStageCountConstant k a) ∧
      ∃ candidate : Fin count → (ℕ × Set Point) × (VP × VP),
        (∀ i, Good (candidate i).1.1 (candidate i).1.2 (candidate i).2) ∧
        ∀ q K' pair, Good q K' pair → ∃ i,
          (candidate i).1 = (q, K') ∧ ∀ t ∈ K',
            eval₂ t (candidate i).2.1 = eval₂ t pair.1 ∧
            eval₂ t (candidate i).2.2 = eval₂ t pair.2 ∧
            eval₂ t (realChartSubstitute chart (candidate i).2.1) =
              eval₂ t (realChartSubstitute chart pair.1) := by
  obtain ⟨n, hn, branches, hbranches, hcover⟩ :=
    exists_fullChart_admissible_stage_branches F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget hprevious hp hpast hbudget hm hJ hblocks
  let validLabel := fun (l : ℕ × Set Point) (pair : VP × VP) => Good l.1 l.2 pair
  let relLabel := fun (l : ℕ × Set Point) (pair pair' : VP × VP) => ∀ t ∈ l.2,
    eval₂ t pair.1 = eval₂ t pair'.1 ∧ eval₂ t pair.2 = eval₂ t pair'.2 ∧
    eval₂ t (realChartSubstitute chart pair.1) = eval₂ t (realChartSubstitute chart pair'.1)
  let valid := fun i => validLabel (branches i)
  let rel := fun i => relLabel (branches i)
  have hnum := stage_branch_numeric hp hη hbudget ha
  have hbranch : ∀ i : Fin n, ∃ c : ℕ,
      (c : ℝ) ≤ Real.exp ((p + fullChartStageCountConstant k a) ^ fullChartStageCountConstant k a) ∧
      ∃ candidate : Fin c → VP × VP, (∀ j, valid i (candidate j)) ∧
        ∀ pair, valid i pair → ∃ j, rel i (candidate j) pair := by
    intro i
    dsimp only [valid, rel, validLabel, relLabel]
    exact exists_full_chart_optional_stage_branch F b ω hF J k fast basis lift
      Z left right K₀ Utag poly N budget (branches i).1 (branches i).2
      p (blocks + Fintype.card η * m) a ha (hbranches i).2.2 hp hX hJ hη hblocks
      hretained hpoly hN (hbranches i).1
      (((Nat.cast_le.mpr (hbranches i).2.1).trans (Nat.floor_le (Real.exp_nonneg _))).trans
        (Real.exp_le_exp.mpr hnum.1)) hnum.2
  obtain ⟨count, hcount, candidate, hvalid, hcomplete⟩ :=
    exists_finite_classified_representatives branches validLabel relLabel
      (fun l pair => hcover l.1 l.2 pair) hbranch
  refine ⟨count, ?_, candidate, hvalid, fun q K' pair => hcomplete (q, K') pair⟩
  exact (hcount.trans (mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _))).trans_eq
    (Real.exp_add _ _).symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteStageTreeLogBound (depth : ℕ) (Cstage : ℕ → ℕ) (p : ℝ) : ℝ :=
  p ^ 2 + (p + 8) ^ 8 +
    ∑ n ∈ Finset.range depth, (p + Cstage (n + 1)) ^ Cstage (n + 1)

theorem finiteStageTreeLogBound_nonneg (depth : ℕ) (Cstage : ℕ → ℕ)
    {p : ℝ} (hp : 0 ≤ p) : 0 ≤ finiteStageTreeLogBound depth Cstage p := by
  unfold finiteStageTreeLogBound
  exact add_nonneg (add_nonneg (sq_nonneg _) (by positivity))
    (Finset.sum_nonneg (fun _ _ => pow_nonneg (by positivity) _))

theorem finiteStageTree_stage_log_le (depth : ℕ) (Cstage : ℕ → ℕ)
    {p budget : ℝ} {r n : ℕ} (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p)
    (hbudget : budget ≤ p) (hn : n < depth) :
    (r : ℝ) * budget + (p + 8) ^ 8 +
        (p + Cstage (n + 1)) ^ Cstage (n + 1) ≤
      finiteStageTreeLogBound depth Cstage p := by
  have hprod : (r : ℝ) * budget ≤ p ^ 2 := by
    simpa only [pow_two] using
      (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg r)).trans
        (mul_le_mul_of_nonneg_right hr hp)
  have hterm : (p + Cstage (n + 1)) ^ Cstage (n + 1) ≤
      ∑ j ∈ Finset.range depth, (p + Cstage (j + 1)) ^ Cstage (j + 1) :=
    Finset.single_le_sum (f := fun j => (p + Cstage (j + 1)) ^ Cstage (j + 1))
      (fun _ _ => pow_nonneg (by positivity) _) (Finset.mem_range.mpr hn)
  exact add_le_add (add_le_add hprod le_rfl) hterm

theorem exists_finite_stage_tree_budget (depth : ℕ) (Cstage : ℕ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      finiteStageTreeLogBound depth Cstage p ≤ (p + C) ^ C ∧
      ((((depth + 1) * (max 1 ⌈Real.exp (finiteStageTreeLogBound depth Cstage p)⌉₊) ^ depth : ℕ) : ℝ)) ≤
        Real.exp ((p + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let P := X ^ 2 + (X + 8) ^ 8 +
    ∑ n ∈ Finset.range depth,
      (X + Polynomial.C (Cstage (n + 1))) ^ Cstage (n + 1)
  let Q := P + Polynomial.C (depth + 1) + Polynomial.C depth * (P + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro p hp
  let b := finiteStageTreeLogBound depth Cstage p
  have hb : 0 ≤ b := finiteStageTreeLogBound_nonneg depth Cstage hp
  have hsum : b + ((depth : ℝ) + 1) + (depth : ℝ) * (b + 1) ≤ (p + C) ^ C := by
    simpa [Q, P, X, b, finiteStageTreeLogBound, Polynomial.eval₂_pow, Polynomial.eval₂_finsetSum] using hbudget p hp
  have hrest : 0 ≤ ((depth : ℝ) + 1) + (depth : ℝ) * (b + 1) := by positivity
  refine ⟨by dsimp only [b] at *; linarith, ?_⟩
  exact (ceiling_exp_tree_vertices_le depth hb).trans
    (Real.exp_le_exp.mpr (by linarith))

namespace NilpotentLieFiltration

noncomputable def fullChartFiniteTreeLogBound (depth : ℕ) (p : ℝ) : ℝ :=
  finiteStageTreeLogBound depth (fun k => fullChartStageCountConstant k 254) p

noncomputable def fullChartFiniteTreeBranching (depth : ℕ) (p : ℝ) : ℕ :=
  ⌈Real.exp (fullChartFiniteTreeLogBound depth p)⌉₊

theorem fullChartFiniteTree_branch_count_le (depth : ℕ)
    {p budget : ℝ} {r n count : ℕ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) (hbudget : budget ≤ p) (hn : n < depth)
    (hcount : (count : ℝ) ≤ Real.exp
      ((r : ℝ) * budget + (p + 8) ^ 8 +
        (p + fullChartStageCountConstant (n + 1) 254) ^
          fullChartStageCountConstant (n + 1) 254)) :
    count ≤ fullChartFiniteTreeBranching depth p := by
  apply ceil_exp_branch_count
  exact hcount.trans (Real.exp_le_exp.mpr
    (finiteStageTree_stage_log_le depth (fun k => fullChartStageCountConstant k 254)
      hp hr hbudget hn))

theorem exists_fullChartFiniteTree_budget (depth : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      fullChartFiniteTreeLogBound depth p ≤ (p + C) ^ C ∧
      ((((depth + 1) * (max 1 (fullChartFiniteTreeBranching depth p)) ^ depth : ℕ) : ℝ)) ≤
        Real.exp ((p + C) ^ C) :=
  exists_finite_stage_tree_budget depth (fun k => fullChartStageCountConstant k 254)

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (J : Fin m → Type) [∀ j, Fintype (J j)]
  (fast : Submodule ℚ F.AssociatedGraded)
  (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
  (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ) (Bphase : ℝ)

local notation "Point" => (X ⊕ (Σ j, J j) → ℝ)
local notation "VP" => VectorPolynomial (X ⊕ (Σ j, J j)) ℚ
  (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))
local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
  Set.univ Utag poly N Bphase
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)

def AdmissibleChild {n : ℕ} (H : State n) (Hnext : State (n + 1)) : Prop :=
  FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
    Z H.outer.1 H.outer.2 H.K Utag poly N Bphase (Hnext.q n) Hnext.K
      (Hnext.slow n, Hnext.rat n) ∧
  ∀ j < n, Hnext.slow j = H.slow j ∧ Hnext.rat j = H.rat j ∧ Hnext.q j = H.q j

def RepresentsCorrection {n : ℕ} (Hnext : State (n + 1)) (q : ℕ)
    (K' : Set Point) (pair : VP × VP) : Prop :=
  Hnext.q n = q ∧ Hnext.K = K' ∧ ∀ t ∈ K',
    eval₂ t (Hnext.slow n) = eval₂ t pair.1 ∧
    eval₂ t (Hnext.rat n) = eval₂ t pair.2 ∧
    eval₂ t (realChartSubstitute chart (Hnext.slow n)) =
      eval₂ t (realChartSubstitute chart pair.1)

variable {F b ω hF J fast basis lift Z Utag poly N Bphase}

omit [Fintype X] in
theorem append_admissible_is_child {n : ℕ} (H : State n) (q : ℕ)
    (K' : Set Point) (pair : VP × VP)
    (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N Bphase q K' pair) :
    AdmissibleChild F b ω hF J fast basis lift Z Utag poly N Bphase H
      (H.append_admissible Bphase le_rfl q K' pair hpair) := by
  refine ⟨?_, fun j hj => append_admissible_prefix H Bphase le_rfl q K' pair hpair j hj⟩
  rw [append_admissible_K, (append_admissible_entry H Bphase le_rfl q K' pair hpair).1,
    (append_admissible_entry H Bphase le_rfl q K' pair hpair).2.1,
    (append_admissible_entry H Bphase le_rfl q K' pair hpair).2.2]
  exact hpair

theorem exists_finite_children {n : ℕ} (H : State n)
    {p : ℝ} (hp : 0 ≤ p) (hbudget : Bphase ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p)
    (hblocks : (((n + 1) * (Fintype.card η * m) : ℕ) : ℝ) ≤ p)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) :
    ∃ children : Finset (State (n + 1)),
      (children.card : ℝ) ≤ Real.exp
        ((Fintype.card η : ℝ) * Bphase + (p + 8) ^ 8 +
          (p + fullChartStageCountConstant (n + 1) 254) ^
            fullChartStageCountConstant (n + 1) 254) ∧
      (∀ Hnext ∈ children, AdmissibleChild F b ω hF J fast basis lift Z
        Utag poly N Bphase H Hnext) ∧
      ∀ q K' pair, FullChartAdmissibleStageCorrection F b ω hF J (n + 1)
        fast basis lift Z H.outer.1 H.outer.2 H.K Utag poly N Bphase q K' pair →
        ∃ Hnext ∈ children, RepresentsCorrection F b ω hF J fast basis lift Z
          Utag poly N Bphase Hnext q K' pair := by
  obtain ⟨count, hcount, candidate, hgood, hcover⟩ :=
    exists_full_chart_finite_stage_branches F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N Bphase 254 (by omega)
      H.certificate hp hbudget hbudget hX hm hJ hη
      (by simpa only [Nat.succ_mul] using hblocks)
      (fun point hpoint => H.retained point (Set.mem_univ _) hpoint) hpoly hN
  let next (i : Fin count) : State (n + 1) :=
    H.append_admissible Bphase le_rfl (candidate i).1.1 (candidate i).1.2
      (candidate i).2 (hgood i)
  refine ⟨Finset.univ.image next, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr ((Finset.card_image_le).trans_eq
      (Finset.card_fin count))).trans hcount
  · intro Hnext hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    exact append_admissible_is_child H _ _ _ (hgood i)
  · intro q K' pair hpair
    obtain ⟨i, hlabel, heval⟩ := hcover q K' pair hpair
    refine ⟨next i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    have hentry := append_admissible_entry H Bphase le_rfl
      (candidate i).1.1 (candidate i).1.2 (candidate i).2 (hgood i)
    refine ⟨hentry.2.2.trans (congrArg Prod.fst hlabel), ?_, ?_⟩
    · exact (append_admissible_K H Bphase le_rfl _ _ _ (hgood i)).trans
        (congrArg Prod.snd hlabel)
    · intro t ht
      change eval₂ t ((next i).slow n) = _ ∧ _
      dsimp only [next]
      rw [hentry.1, hentry.2.1]
      with_reducible exact heval t ht

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (J : Fin m → Type) [∀ j, Fintype (J j)]
  (fast : Submodule ℚ F.AssociatedGraded)
  (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
  (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ) (Bphase : ℝ)

local notation "Point" => (X ⊕ (Σ j, J j) → ℝ)
local notation "VP" => VectorPolynomial (X ⊕ (Σ j, J j)) ℚ
  (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))
local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
  Set.univ Utag poly N Bphase
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)

structure FiniteBranchTree (depth : ℕ) (p : ℝ) where
  children : ∀ n, State n → Finset (State (n + 1))
  card : ∀ n, n < depth → ∀ H, (children n H).card ≤
    ⌈Real.exp ((Fintype.card η : ℝ) * Bphase + (p + 8) ^ 8 +
      (p + fullChartStageCountConstant (n + 1) 254) ^
        fullChartStageCountConstant (n + 1) 254)⌉₊
  admissible : ∀ n, n < depth → ∀ H Hnext, Hnext ∈ children n H →
    AdmissibleChild F b ω hF J fast basis lift Z Utag poly N Bphase H Hnext
  complete : ∀ n, n < depth → ∀ H q K' pair,
    FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N Bphase q K' pair →
    ∃ Hnext ∈ children n H, RepresentsCorrection F b ω hF J fast basis lift Z
      Utag poly N Bphase Hnext q K' pair

variable {F b ω hF J fast basis lift Z Utag poly N Bphase}

theorem exists_finite_branch_tree (depth : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hbudget : Bphase ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p)
    (hblocks : ((depth * (Fintype.card η * m) : ℕ) : ℝ) ≤ p)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) :
    Nonempty (FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p) := by
  have hstage (n : ℕ) (hn : n < depth) (H : State n) :=
    exists_finite_children H hp hbudget hX hm hJ hη
      ((Nat.cast_le.mpr (Nat.mul_le_mul_right (Fintype.card η * m)
        (Nat.succ_le_of_lt hn))).trans hblocks) hpoly hN
  let children : ∀ n, State n → Finset (State (n + 1)) := fun n H =>
    if hn : n < depth then Classical.choose (hstage n hn H) else ∅
  refine ⟨{ children := children, card := ?_, admissible := ?_, complete := ?_ }⟩
  · intro n hn H
    dsimp only [children]
    rw [dite_eq_left hn]
    exact_mod_cast (Classical.choose_spec (hstage n hn H)).1.trans (Nat.le_ceil _)
  · intro n hn H Hnext hmem
    have hm' : Hnext ∈ Classical.choose (hstage n hn H) := by
      simpa only [children, dite_eq_left hn] using hmem
    exact (Classical.choose_spec (hstage n hn H)).2.1 Hnext hm'
  · intro n hn H q K' pair hpair
    obtain ⟨Hnext, hmem, hrep⟩ := (Classical.choose_spec (hstage n hn H)).2.2 q K' pair hpair
    exact ⟨Hnext, by simpa only [children, dite_eq_left hn] using hmem, hrep⟩

variable (F b ω hF J fast basis lift Z Utag poly N Bphase)

noncomputable def univInitialHistory : State 0 :=
  initial F b ω hF J fast basis lift Z Set.univ Utag poly N Bphase
    (fun _ _ _ => Set.mem_univ _)

variable {F b ω hF J fast basis lift Z Utag poly N Bphase}
variable {depth : ℕ} {p : ℝ}

noncomputable def FiniteBranchTree.level
    (T : FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p)
    (n : ℕ) : Finset (State n) :=
  finiteGradedBranchLevel (univInitialHistory F b ω hF J fast basis lift Z Utag poly N Bphase)
    T.children n

noncomputable def FiniteBranchTree.vertices
    (T : FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p) :
    Finset (Σ n : Fin (depth + 1), State n.val) :=
  finiteGradedBranchVertices (univInitialHistory F b ω hF J fast basis lift Z Utag poly N Bphase)
    T.children depth

noncomputable def fullChartTreeBranchCap (depth : ℕ) (dim : ℕ) (Bphase p : ℝ) : ℕ :=
  (Finset.range depth).sup (fun n =>
    ⌈Real.exp ((dim : ℝ) * Bphase + (p + 8) ^ 8 +
      (p + fullChartStageCountConstant (n + 1) 254) ^
        fullChartStageCountConstant (n + 1) 254)⌉₊)

omit [Fintype X] in
theorem FiniteBranchTree.card_children_le
    (T : FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p)
    (n : ℕ) (hn : n < depth) (H : State n) :
    (T.children n H).card ≤ fullChartTreeBranchCap depth (Fintype.card η) Bphase p :=
by
  apply (T.card n hn H).trans
  exact Finset.le_sup (f := fun n => ⌈Real.exp ((Fintype.card η : ℝ) * Bphase + (p + 8) ^ 8 +
    (p + fullChartStageCountConstant (n + 1) 254) ^
      fullChartStageCountConstant (n + 1) 254)⌉₊) (Finset.mem_range.mpr hn)

omit [Fintype X] in
theorem FiniteBranchTree.card_level_le
    (T : FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p)
    (n : ℕ) (hn : n ≤ depth) :
    (T.level n).card ≤ (fullChartTreeBranchCap depth (Fintype.card η) Bphase p) ^ n :=
  finiteGradedBranchLevel_card_le_pow _ T.children depth _
    (fun n hn H _ => T.card_children_le n hn H) n hn

omit [Fintype X] in
theorem FiniteBranchTree.card_vertices_le
    (T : FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p) :
    T.vertices.card ≤ (depth + 1) *
      (max 1 (fullChartTreeBranchCap depth (Fintype.card η) Bphase p)) ^ depth :=
  finiteGradedBranchVertices_card_le _ T.children depth _
    (fun n hn H _ => T.card_children_le n hn H)

omit [Fintype X] in

theorem FiniteBranchTree.exists_representative_child
    (T : FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p)
    {n : ℕ} (hn : n < depth) {H : State n} (hH : H ∈ T.level n)
    (q : ℕ) (K' : Set Point) (pair : VP × VP)
    (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N Bphase q K' pair) :
    ∃ Hnext ∈ T.level (n + 1),
      AdmissibleChild F b ω hF J fast basis lift Z Utag poly N Bphase H Hnext ∧
      RepresentsCorrection F b ω hF J fast basis lift Z Utag poly N Bphase Hnext q K' pair := by
  obtain ⟨Hnext, hmem, hrep⟩ := T.complete n hn H q K' pair hpair
  exact ⟨Hnext, finiteGradedBranchLevel_child_mem _ T.children hH hmem,
    T.admissible n hn H Hnext hmem, hrep⟩

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (J : Fin m → Type) [∀ j, Fintype (J j)]
  (fast : Submodule ℚ F.AssociatedGraded)
  (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
  (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ) (Bphase : ℝ)

local notation "Point" => (X ⊕ (Σ j, J j) → ℝ)
local notation "VP" => VectorPolynomial (X ⊕ (Σ j, J j)) ℚ
  (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))
local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
  Set.univ Utag poly N Bphase
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)

def AdmissibleChildAt (budget : ℝ) {n : ℕ} (H : State n) (Hnext : State (n + 1)) : Prop :=
  FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
    Z H.outer.1 H.outer.2 H.K Utag poly N budget (Hnext.q n) Hnext.K
      (Hnext.slow n, Hnext.rat n) ∧
  ∀ j < n, Hnext.slow j = H.slow j ∧ Hnext.rat j = H.rat j ∧ Hnext.q j = H.q j

variable {F b ω hF J fast basis lift Z Utag poly N Bphase}

omit [Fintype X] in
theorem append_admissible_is_child_at {n : ℕ} (H : State n)
    (budget : ℝ) (hcap : budget ≤ Bphase) (q : ℕ)
    (K' : Set Point) (pair : VP × VP)
    (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair) :
    AdmissibleChildAt F b ω hF J fast basis lift Z Utag poly N Bphase budget H
      (H.append_admissible budget hcap q K' pair hpair) := by
  refine ⟨?_, fun j hj => append_admissible_prefix H budget hcap q K' pair hpair j hj⟩
  rw [append_admissible_K, (append_admissible_entry H budget hcap q K' pair hpair).1,
    (append_admissible_entry H budget hcap q K' pair hpair).2.1,
    (append_admissible_entry H budget hcap q K' pair hpair).2.2]
  exact hpair

theorem exists_finite_children_at_budget {n : ℕ} (H : State n)
    (budget : ℝ) (hcap : budget ≤ Bphase)
    {p : ℝ} (hp : 0 ≤ p) (hpast : Bphase ≤ p) (hbudget : budget ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p)
    (hblocks : (((n + 1) * (Fintype.card η * m) : ℕ) : ℝ) ≤ p)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) :
    ∃ children : Finset (State (n + 1)),
      (children.card : ℝ) ≤ Real.exp
        ((Fintype.card η : ℝ) * budget + (p + 8) ^ 8 +
          (p + fullChartStageCountConstant (n + 1) 254) ^
            fullChartStageCountConstant (n + 1) 254) ∧
      (∀ Hnext ∈ children, AdmissibleChildAt F b ω hF J fast basis lift Z
        Utag poly N Bphase budget H Hnext) ∧
      ∀ q K' pair, FullChartAdmissibleStageCorrection F b ω hF J (n + 1)
        fast basis lift Z H.outer.1 H.outer.2 H.K Utag poly N budget q K' pair →
        ∃ Hnext ∈ children, RepresentsCorrection F b ω hF J fast basis lift Z
          Utag poly N Bphase Hnext q K' pair := by
  obtain ⟨count, hcount, candidate, hgood, hcover⟩ :=
    exists_full_chart_finite_stage_branches F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N budget 254 (by omega)
      H.certificate hp hpast hbudget hX hm hJ hη
      (by simpa only [Nat.succ_mul] using hblocks)
      (fun point hpoint => H.retained point (Set.mem_univ _) hpoint) hpoly hN
  let next (i : Fin count) : State (n + 1) :=
    H.append_admissible budget hcap (candidate i).1.1 (candidate i).1.2
      (candidate i).2 (hgood i)
  refine ⟨Finset.univ.image next, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr ((Finset.card_image_le).trans_eq
      (Finset.card_fin count))).trans hcount
  · intro Hnext hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    exact append_admissible_is_child_at H budget hcap _ _ _ (hgood i)
  · intro q K' pair hpair
    obtain ⟨i, hlabel, heval⟩ := hcover q K' pair hpair
    refine ⟨next i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    have hentry := append_admissible_entry H budget hcap
      (candidate i).1.1 (candidate i).1.2 (candidate i).2 (hgood i)
    refine ⟨hentry.2.2.trans (congrArg Prod.fst hlabel), ?_, ?_⟩
    · exact (append_admissible_K H budget hcap _ _ _ (hgood i)).trans
        (congrArg Prod.snd hlabel)
    · intro t ht
      change eval₂ t ((next i).slow n) = _ ∧ _
      dsimp only [next]
      rw [hentry.1, hentry.2.1]
      with_reducible exact heval t ht

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (J : Fin m → Type) [∀ j, Fintype (J j)]
  (fast : Submodule ℚ F.AssociatedGraded)
  (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
  (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ) (Bphase : ℝ)

local notation "Point" => (X ⊕ (Σ j, J j) → ℝ)
local notation "VP" => VectorPolynomial (X ⊕ (Σ j, J j)) ℚ
  (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))
local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
  Set.univ Utag poly N Bphase
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)

noncomputable def fullChartTreeExponent (depth : ℕ) : ℕ :=
  Classical.choose (exists_fullChartFiniteTree_budget depth)

theorem fullChartTreeExponent_ge_two (depth : ℕ) : 2 ≤ fullChartTreeExponent depth :=
  (Classical.choose_spec (exists_fullChartFiniteTree_budget depth)).1

variable {F b ω hF J fast basis lift Z Utag poly N Bphase}
variable {depth : ℕ} {p : ℝ}

omit [Fintype X] in
theorem FiniteBranchTree.card_children_le_uniform
    (T : FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p)
    (hp : 0 ≤ p) (hη : (Fintype.card η : ℝ) ≤ p) (hbudget : Bphase ≤ p)
    (n : ℕ) (hn : n < depth) (H : State n) :
    (T.children n H).card ≤ fullChartFiniteTreeBranching depth p := by
  apply (T.card n hn H).trans
  apply Nat.ceil_mono
  exact Real.exp_le_exp.mpr (finiteStageTree_stage_log_le depth
    (fun k => fullChartStageCountConstant k 254) hp hη hbudget hn)

omit [Fintype X] in
theorem FiniteBranchTree.card_vertices_le_exp
    (T : FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p)
    (hp : 0 ≤ p) (hη : (Fintype.card η : ℝ) ≤ p) (hbudget : Bphase ≤ p) :
    (T.vertices.card : ℝ) ≤ Real.exp ((p + fullChartTreeExponent depth) ^ fullChartTreeExponent depth) := by
  have hcard := finiteGradedBranchVertices_card_le
    (univInitialHistory F b ω hF J fast basis lift Z Utag poly N Bphase)
    T.children depth (fullChartFiniteTreeBranching depth p)
    (fun n hn H _ => T.card_children_le_uniform hp hη hbudget n hn H)
  exact (Nat.cast_le.mpr hcard).trans
    ((Classical.choose_spec (exists_fullChartFiniteTree_budget depth)).2 p hp).2

theorem exists_bounded_finite_branch_tree (depth : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hbudget : Bphase ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p)
    (hblocks : ((depth * (Fintype.card η * m) : ℕ) : ℝ) ≤ p)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) :
    ∃ T : FiniteBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase depth p,
      (T.vertices.card : ℝ) ≤
        Real.exp ((p + fullChartTreeExponent depth) ^ fullChartTreeExponent depth) := by
  obtain ⟨T⟩ := exists_finite_branch_tree (F := F) (b := b) (ω := ω) (hF := hF)
    (J := J) (fast := fast) (basis := basis) (lift := lift) (Z := Z)
    depth hp hbudget hX hm hJ hη hblocks hpoly hN
  exact ⟨T, T.card_vertices_le_exp hp hη hbudget⟩

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer

theorem exists_reached_child_of_major_correlation_witness (m n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {X L ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
        [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
        (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
        (J : Fin m → Type) [∀ j, Fintype (J j)]
        (fast : Submodule ℚ F.AssociatedGraded)
        (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
        (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast →
      (∀ y, fast.mkQ (lift y) = y) →
      ∀ (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
        (Bphase pTree pPhase Rrank : ℝ) (depth : ℕ)
        (T : FiniteBranchTree F b ω hF J fast basis lift Z U poly N Bphase depth pTree)
        (H : CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
          Set.univ U poly N Bphase n),
      n < depth → H ∈ T.level n → (pPhase + C) ^ C ≤ Bphase →
      Nonempty (FullChartMajorCorrelationWitness F b ω hF J (n + 1) fast basis
        Z H.outer.1 H.outer.2 N poly U pPhase Rrank C) →
      ∃ (q : ℕ) (K : Set ((X ⊕ (Σ j, J j)) → ℝ))
        (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
          VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))),
        FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
          Z H.outer.1 H.outer.2 H.K U poly N ((pPhase + C) ^ C) q K pair ∧
        ∃ Hnext ∈ T.level (n + 1),
          AdmissibleChild F b ω hF J fast basis lift Z U poly N Bphase H Hnext ∧
          RepresentsCorrection F b ω hF J fast basis lift Z U poly N Bphase Hnext q K pair := by
  obtain ⟨C, hC, hsource⟩ :=
    exists_certified_full_chart_decomposition_of_major_correlation_witness m (n + 1) (by omega)
  refine ⟨C, hC, ?_⟩
  intro X L ι η _ _ _ _ _ s F b ω hF J _ fast basis lift hfast hsection
    Z U poly N Bphase pTree pPhase Rrank depth T H hn hH hbudget hcorrelation
  have hlower : ∀ t ∈ H.K, ∀ j < n + 1,
      F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) j t
        (H.outer.1⁻¹ * Z * H.outer.2⁻¹).coord ∈ fast.baseChange ℝ := by
    intro t ht j hj
    exact H.invariant_outer t ht j (by omega)
  have hdecomposition := hsource F b ω hF J fast basis lift hfast hsection
    Z H.outer.1 H.outer.2 H.K H.dilation hlower N poly U pPhase Rrank hcorrelation
  obtain ⟨q, K, pair, hpair⟩ :=
    CertifiedFullChartDetectedDecomposition.exists_admissible_stage
      F b ω hF J (n + 1) fast basis lift Z H.outer.1 H.outer.2 H.K U poly N
      ((pPhase + C) ^ C) hdecomposition
  refine ⟨q, K, pair, hpair, ?_⟩
  have hpairB := FullChartAdmissibleStageCorrection.mono_budget hpair hbudget
  exact T.exists_representative_child hn hH q K pair hpairB

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (J : Fin m → Type) [∀ j, Fintype (J j)]
  (fast : Submodule ℚ F.AssociatedGraded)
  (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
  (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ) (Bphase : ℝ)

local notation "Point" => (X ⊕ (Σ j, J j) → ℝ)
local notation "VP" => VectorPolynomial (X ⊕ (Σ j, J j)) ℚ
  (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))
local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
  Set.univ Utag poly N Bphase
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)

variable (stageBudget : ℕ → ℝ)

structure BudgetedBranchTree (depth : ℕ) (p : ℝ) where
  children : ∀ n, State n → Finset (State (n + 1))
  card : ∀ n, n < depth → ∀ H, (children n H).card ≤
    ⌈Real.exp ((Fintype.card η : ℝ) * stageBudget n + (p + 8) ^ 8 +
      (p + fullChartStageCountConstant (n + 1) 254) ^
        fullChartStageCountConstant (n + 1) 254)⌉₊
  admissible : ∀ n, n < depth → ∀ H Hnext, Hnext ∈ children n H →
    AdmissibleChildAt F b ω hF J fast basis lift Z Utag poly N Bphase (stageBudget n) H Hnext
  complete : ∀ n, n < depth → ∀ H q K' pair,
    FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N (stageBudget n) q K' pair →
    ∃ Hnext ∈ children n H, RepresentsCorrection F b ω hF J fast basis lift Z
      Utag poly N Bphase Hnext q K' pair

variable {F b ω hF J fast basis lift Z Utag poly N Bphase stageBudget}

theorem exists_budgeted_branch_tree (depth : ℕ)
    (hcaps : ∀ n, n < depth → stageBudget n ≤ Bphase)
    {p : ℝ} (hp : 0 ≤ p) (hbudget : Bphase ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) (hm : (m : ℝ) ≤ p)
    (hJ : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p)
    (hblocks : ((depth * (Fintype.card η * m) : ℕ) : ℝ) ≤ p)
    (hpoly : ∀ j ex, ex ≠ 0 → coefficients (poly j) ex ∈ Utag j)
    (hN : ∀ i, 1 ≤ N i) :
    Nonempty (BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase stageBudget depth p) := by
  have hstage (n : ℕ) (hn : n < depth) (H : State n) :=
    exists_finite_children_at_budget H (stageBudget n) (hcaps n hn) hp hbudget
      ((hcaps n hn).trans hbudget) hX hm hJ hη
      ((Nat.cast_le.mpr (Nat.mul_le_mul_right (Fintype.card η * m)
        (Nat.succ_le_of_lt hn))).trans hblocks) hpoly hN
  let children : ∀ n, State n → Finset (State (n + 1)) := fun n H =>
    if hn : n < depth then Classical.choose (hstage n hn H) else ∅
  refine ⟨{ children := children, card := ?_, admissible := ?_, complete := ?_ }⟩
  · intro n hn H
    dsimp only [children]
    rw [dite_eq_left hn]
    exact_mod_cast (Classical.choose_spec (hstage n hn H)).1.trans (Nat.le_ceil _)
  · intro n hn H Hnext hmem
    have hm' : Hnext ∈ Classical.choose (hstage n hn H) := by
      simpa only [children, dite_eq_left hn] using hmem
    exact (Classical.choose_spec (hstage n hn H)).2.1 Hnext hm'
  · intro n hn H q K' pair hpair
    obtain ⟨Hnext, hmem, hrep⟩ := (Classical.choose_spec (hstage n hn H)).2.2 q K' pair hpair
    exact ⟨Hnext, by simpa only [children, dite_eq_left hn] using hmem, hrep⟩

variable {depth : ℕ} {p : ℝ}

noncomputable def BudgetedBranchTree.level
    (T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase stageBudget depth p)
    (n : ℕ) : Finset (State n) :=
  finiteGradedBranchLevel (univInitialHistory F b ω hF J fast basis lift Z Utag poly N Bphase)
    T.children n

noncomputable def BudgetedBranchTree.vertices
    (T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase stageBudget depth p) :
    Finset (Σ n : Fin (depth + 1), State n.val) :=
  finiteGradedBranchVertices (univInitialHistory F b ω hF J fast basis lift Z Utag poly N Bphase)
    T.children depth

omit [Fintype X] in

theorem BudgetedBranchTree.exists_representative_child
    (T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase stageBudget depth p)
    {n : ℕ} (hn : n < depth) {H : State n} (hH : H ∈ T.level n)
    (q : ℕ) (K' : Set Point) (pair : VP × VP)
    (hpair : FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
      Z H.outer.1 H.outer.2 H.K Utag poly N (stageBudget n) q K' pair) :
    ∃ Hnext ∈ T.level (n + 1),
      AdmissibleChildAt F b ω hF J fast basis lift Z Utag poly N Bphase (stageBudget n) H Hnext ∧
      RepresentsCorrection F b ω hF J fast basis lift Z Utag poly N Bphase Hnext q K' pair := by
  obtain ⟨Hnext, hmem, hrep⟩ := T.complete n hn H q K' pair hpair
  exact ⟨Hnext, finiteGradedBranchLevel_child_mem _ T.children hH hmem,
    T.admissible n hn H Hnext hmem, hrep⟩

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer fullChartStageCountConstant

variable {m : ℕ} {X : Type} [Fintype X] {ι L η : Type*}
  [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (J : Fin m → Type) [∀ j, Fintype (J j)]
  (fast : Submodule ℚ F.AssociatedGraded)
  (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
  (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
  (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
  (Utag : ∀ j, Submodule ℝ (J j → ℝ))
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ) (Bphase : ℝ)

local notation "Point" => (X ⊕ (Σ j, J j) → ℝ)
local notation "VP" => VectorPolynomial (X ⊕ (Σ j, J j)) ℚ
  (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))
local notation "State" => CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
  Set.univ Utag poly N Bphase
local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (fullTaggedMajorTopCoordinates J poly)

variable {F b ω hF J fast basis lift Z Utag poly N Bphase}
variable {stageBudget cumulative : ℕ → ℝ} {depth : ℕ} {p : ℝ}

omit [Fintype X] in

theorem BudgetedBranchTree.stage_bounds
    (T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase stageBudget depth p)
    (hmono : ∀ n < depth, cumulative n ≤ cumulative (n + 1))
    (hcap : ∀ n < depth, stageBudget n ≤ cumulative (n + 1)) :
    ∀ n, n ≤ depth → ∀ H ∈ T.level n, StageBounds stageBudget cumulative H := by
  apply finiteGradedBranchLevel_all_valid
    (univInitialHistory F b ω hF J fast basis lift Z Utag poly N Bphase)
    T.children depth (fun _ H => StageBounds stageBudget cumulative H)
  · unfold univInitialHistory
    exact StageBounds.initial stageBudget cumulative (fun _ _ _ => Set.mem_univ _)
  · intro n hn H _ hH Hnext hnext
    have hadmissible := T.admissible n hn H Hnext hnext
    exact hH.of_admissible_child Hnext hadmissible.2 hadmissible.1
      (hmono n hn) (hcap n hn)

omit [Fintype X] in

theorem BudgetedBranchTree.exists_reached_smaller_budget
    (T : BudgetedBranchTree F b ω hF J fast basis lift Z Utag poly N Bphase stageBudget depth p)
    (hmono : ∀ n < depth, cumulative n ≤ cumulative (n + 1))
    (hcap : ∀ n < depth, stageBudget n ≤ cumulative (n + 1))
    {n : ℕ} (hn : n ≤ depth) {H : State n} (hH : H ∈ T.level n)
    (hprefix : ∀ j < n, stageBudget j ≤ cumulative n) :
    ∃ Hsmall : CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
        Set.univ Utag poly N (cumulative n) n,
      Hsmall.K = H.K ∧
      outer F b ω hF J fast basis lift Z Set.univ Utag poly N (cumulative n) Hsmall = H.outer := by
  have hbounds := T.stage_bounds hmono hcap n hn H hH
  exact ⟨hbounds.to_budget hprefix, hbounds.to_budget_K hprefix, hbounds.to_budget_outer hprefix⟩

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.GlobalMarkedNativeChartResetConditions
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

attribute [local irreducible] realChartSubstitute weightedAdaptedRealChartHom
  polynomialOrbitRealChart

variable {m s : ℕ} {X τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L]
  (F : NilpotentLieFiltration L s)
  (J : Fin m → Type*) [∀ j, Fintype (J j)]
  (Ktag : ∀ j, Submodule ℝ (J j → ℝ)) (c : ∀ j, J j → ℝ)

local notation "wt" => fullTaggedVariableWeight (X := X) J

theorem weightedAdaptedRealChartHom_affineRetraction_eq
    (v : τ → ℕ) (γ : X ⊕ (Σ j, J j) → MvPolynomial τ ℝ)
    (hγ : ∀ i, γ i ∈ weightedSupportLE v (wt i))
    (hretained : ∀ t : τ → ℝ, ∀ j,
      (fun i => MvPolynomial.eval t (γ (Sum.inr ⟨j, i⟩))) - c j ∈ Ktag j)
    (g : (F.realification.adaptedPolynomialFiltration wt).Group) :
    F.weightedAdaptedRealChartHom wt v γ hγ
      (F.weightedAdaptedRealChartHom wt wt (fullTaggedAffineRetraction J Ktag c)
        (fullTaggedAffineRetraction_support J Ktag c) g) =
      F.weightedAdaptedRealChartHom wt v γ hγ g := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  simp only [F.weightedAdaptedRealChartHom_coord]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro t
  rw [map_sub, eval₂_realChartSubstitute, eval₂_realChartSubstitute,
    eval₂_realChartSubstitute,
    fullTaggedAffineRetraction_eval_eq J Ktag c _ (hretained t), sub_self]

theorem weightedAdaptedRealChartHom_affineMap_eq
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ))
    (hP : ∀ j x, x ∈ Ktag j → P j x = x)
    (v : τ → ℕ) (γ : X ⊕ (Σ j, J j) → MvPolynomial τ ℝ)
    (hγ : ∀ i, γ i ∈ weightedSupportLE v (wt i))
    (hretained : ∀ t : τ → ℝ, ∀ j,
      (fun i => MvPolynomial.eval t (γ (Sum.inr ⟨j, i⟩))) - c j ∈ Ktag j)
    (g : (F.realification.adaptedPolynomialFiltration wt).Group) :
    F.weightedAdaptedRealChartHom wt v γ hγ
      (F.weightedAdaptedRealChartHom wt wt (fullTaggedAffineMapChart J P c)
        (fullTaggedAffineMapChart_support J P c) g) =
      F.weightedAdaptedRealChartHom wt v γ hγ g := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  simp only [F.weightedAdaptedRealChartHom_coord]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro t
  rw [map_sub, eval₂_realChartSubstitute, eval₂_realChartSubstitute,
    eval₂_realChartSubstitute,
    fullTaggedAffineMapChart_eval_eq J P c Ktag hP _ (hretained t), sub_self]

namespace GlobalMarkedNativeFactors

variable {F J Ktag c}
  {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
  {W : LieSubalgebra ℚ F.AssociatedGraded}

theorem affine_chart_product
    {g : (F.realification.adaptedPolynomialFiltration wt).Group}
    {E R : F.RealPolynomialSymbolGroup wt}
    (A : GlobalMarkedNativeFactors F b ω hF wt W
      (F.weightedAdaptedRealChartHom wt wt (fullTaggedAffineRetraction J Ktag c)
        (fullTaggedAffineRetraction_support J Ktag c) g) E R)
    (v : τ → ℕ) (γ : X ⊕ (Σ j, J j) → MvPolynomial τ ℝ)
    (hγ : ∀ i, γ i ∈ weightedSupportLE v (wt i))
    (hretained : ∀ t : τ → ℝ, ∀ j,
      (fun i => MvPolynomial.eval t (γ (Sum.inr ⟨j, i⟩))) - c j ∈ Ktag j) :
    F.weightedAdaptedRealChartHom wt v γ hγ A.left *
        F.weightedAdaptedRealChartHom wt v γ hγ A.middle *
        F.weightedAdaptedRealChartHom wt v γ hγ A.right =
      F.weightedAdaptedRealChartHom wt v γ hγ g := by
  rw [← map_mul, ← map_mul, A.product,
    F.weightedAdaptedRealChartHom_affineRetraction_eq J Ktag c v γ hγ hretained g]

theorem affine_map_chart_product
    (P : ∀ j, (J j → ℝ) →ₗ[ℝ] (J j → ℝ))
    (hP : ∀ j x, x ∈ Ktag j → P j x = x)
    {g : (F.realification.adaptedPolynomialFiltration wt).Group}
    {E R : F.RealPolynomialSymbolGroup wt}
    (A : GlobalMarkedNativeFactors F b ω hF wt W
      (F.weightedAdaptedRealChartHom wt wt (fullTaggedAffineMapChart J P c)
        (fullTaggedAffineMapChart_support J P c) g) E R)
    (v : τ → ℕ) (γ : X ⊕ (Σ j, J j) → MvPolynomial τ ℝ)
    (hγ : ∀ i, γ i ∈ weightedSupportLE v (wt i))
    (hretained : ∀ t : τ → ℝ, ∀ j,
      (fun i => MvPolynomial.eval t (γ (Sum.inr ⟨j, i⟩))) - c j ∈ Ktag j) :
    F.weightedAdaptedRealChartHom wt v γ hγ A.left *
        F.weightedAdaptedRealChartHom wt v γ hγ A.middle *
        F.weightedAdaptedRealChartHom wt v γ hγ A.right =
      F.weightedAdaptedRealChartHom wt v γ hγ g := by
  rw [← map_mul, ← map_mul, A.product,
    F.weightedAdaptedRealChartHom_affineMap_eq J Ktag c P hP v γ hγ hretained g]

variable {σ : Type*} {w : σ → ℕ}
  {g : (F.realification.adaptedPolynomialFiltration w).Group}
  {E R : F.RealPolynomialSymbolGroup w}

theorem chart_middle_log
    (A : GlobalMarkedNativeFactors F b ω hF w W g E R)
    (v : τ → ℕ) (γ : σ → MvPolynomial τ ℝ)
    (hγ : ∀ i, γ i ∈ weightedSupportLE v (w i)) :
    VectorPolynomial.map
      (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
      ((F.gradedRefiltration W).polynomialOrbitRealChart w v γ hγ A.markedMiddle).log =
      (F.weightedAdaptedRealChartHom w v γ hγ A.middle).coord.val := by
  rw [polynomialOrbitRealChart_log, F.weightedAdaptedRealChartHom_coord, ← A.middle_log]
  exact (realChartSubstitute_map γ
    (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl).toLinearMap A.markedMiddle.log).symm

end GlobalMarkedNativeFactors
end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

attribute [local irreducible] weightedAdaptedRealChartHom realChartSubstitute
  realPolynomialSymbolHom polynomialOrbitRealChart

variable {α σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem weightedAdaptedRealChartHom_eq_of_fixed_chart
    (w : α → ℕ) (v : σ → ℕ) (β : α → MvPolynomial α ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE w (w i))
    (γ : α → MvPolynomial σ ℝ) (hγ : ∀ i, γ i ∈ weightedSupportLE v (w i))
    (hfixed : ∀ t : σ → ℝ,
      (fun i => MvPolynomial.eval (fun j => MvPolynomial.eval t (γ j)) (β i)) =
        (fun i => MvPolynomial.eval t (γ i)))
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    F.weightedAdaptedRealChartHom w v γ hγ
      (F.weightedAdaptedRealChartHom w w β hβ g) =
      F.weightedAdaptedRealChartHom w v γ hγ g := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  simp only [F.weightedAdaptedRealChartHom_coord]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro t
  rw [map_sub, eval₂_realChartSubstitute, eval₂_realChartSubstitute,
    eval₂_realChartSubstitute, hfixed t, sub_self]

namespace GlobalMarkedNativeFactors

variable {F} {b : Basis ι ℚ L} {ω : ι → ℕ}
  {hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})}
  {w : α → ℕ} {v : σ → ℕ}
  {W : LieSubalgebra ℚ F.AssociatedGraded}
  {β : α → MvPolynomial α ℝ}
  {hβ : ∀ i, β i ∈ weightedSupportLE w (w i)}
  {g : (F.realification.adaptedPolynomialFiltration w).Group}
  {E R : F.RealPolynomialSymbolGroup w}
  (A : GlobalMarkedNativeFactors F b ω hF w W
    (F.weightedAdaptedRealChartHom w w β hβ g) E R)
  (γ : α → MvPolynomial σ ℝ) (hγ : ∀ i, γ i ∈ weightedSupportLE v (w i))
  (hfixed : ∀ t : σ → ℝ,
    (fun i => MvPolynomial.eval (fun j => MvPolynomial.eval t (γ j)) (β i)) =
      (fun i => MvPolynomial.eval t (γ i)))

include hfixed

theorem fixed_chart_residual_eq :
    (F.weightedAdaptedRealChartHom w v γ hγ A.left)⁻¹ *
      F.weightedAdaptedRealChartHom w v γ hγ g *
      (F.weightedAdaptedRealChartHom w v γ hγ A.right)⁻¹ =
        F.weightedAdaptedRealChartHom w v γ hγ A.middle := by
  have hprod : F.weightedAdaptedRealChartHom w v γ hγ A.left *
      F.weightedAdaptedRealChartHom w v γ hγ A.middle *
      F.weightedAdaptedRealChartHom w v γ hγ A.right =
        F.weightedAdaptedRealChartHom w v γ hγ g := by
    rw [← map_mul, ← map_mul, A.product,
      F.weightedAdaptedRealChartHom_eq_of_fixed_chart w v β hβ γ hγ hfixed]
  rw [← hprod]
  group

theorem fixed_chart_native_conditions :
    let residual := (F.weightedAdaptedRealChartHom w v γ hγ A.left)⁻¹ *
      F.weightedAdaptedRealChartHom w v γ hγ g *
      (F.weightedAdaptedRealChartHom w v γ hγ A.right)⁻¹
    (F.realPolynomialSymbolHom b ω hF v residual).coord ∈
      realificationLieSubalgebra (F.symbolPointwiseSubalgebra b ω hF v W) ∧
    coefficients (residual.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈
      F.realGradedRefiltrationLayer W 1 := by
  dsimp only
  rw [A.fixed_chart_residual_eq γ hγ hfixed]
  exact F.native_refiltered_symbol_conditions W b ω hF v
    ((F.gradedRefiltration W).polynomialOrbitRealChart w v γ hγ A.markedMiddle)
    (F.weightedAdaptedRealChartHom w v γ hγ A.middle) (A.chart_middle_log v γ hγ)

end GlobalMarkedNativeFactors
end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FullTaggedRationalRetraction
noncomputable section
namespace OAI

section

namespace Erdos3

variable {T S : Type*} [Fintype T] [Fintype S]

theorem rationalMatrix_real_range_eq_coordinateSpan (P : Matrix T S ℚ) :
    LinearMap.range (Matrix.mulVecLin (fun i j => (P i j : ℝ))) =
      realRationalCoordinateSpan (LinearMap.range P.mulVecLin) := by
  rw [Matrix.range_mulVecLin P]
  exact (Matrix.range_mulVecLin (Matrix.of (fun i j => (P i j : ℝ)))).trans
    (realRationalCoordinateSpan_span P.col).symm

theorem rationalMatrix_real_fixes_coordinateSpan
    (P : Matrix T T ℚ) (W : Submodule ℚ (T → ℚ))
    (hfix : ∀ x ∈ W, P.mulVecLin x = x)
    (x : T → ℝ) (hx : x ∈ realRationalCoordinateSpan W) :
    Matrix.mulVecLin (fun i j => (P i j : ℝ)) x = x := by
  have hspan : Submodule.span ℚ (Set.range (fun w : W => (w : T → ℚ))) = W := by
    have he : Set.range (fun w : W => (w : T → ℚ)) = (W : Set (T → ℚ)) := by
      ext y
      simp
    rw [he, Submodule.span_eq]
  rw [← hspan, realRationalCoordinateSpan_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      funext i
      have he := congrArg (fun z : T → ℚ => (z i : ℝ)) (hfix w w.property)
      change (∑ j, (P i j : ℝ) * ((w : T → ℚ) j : ℝ)) = ((w : T → ℚ) i : ℝ)
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Rat.cast_sum, Rat.cast_mul] using he
  | zero => exact map_zero _
  | add y z _ _ hey hez => rw [map_add, hey, hez]
  | smul a y _ hey => rw [map_smul, hey]

theorem rationalMatrix_real_retraction
    (P : Matrix T T ℚ) (W : Submodule ℚ (T → ℚ))
    (hrange : LinearMap.range P.mulVecLin = W)
    (hfix : ∀ x ∈ W, P.mulVecLin x = x) :
    LinearMap.range (Matrix.mulVecLin (fun i j => (P i j : ℝ))) =
        realRationalCoordinateSpan W ∧
      ∀ x ∈ realRationalCoordinateSpan W,
        Matrix.mulVecLin (fun i j => (P i j : ℝ)) x = x := by
  refine ⟨?_, rationalMatrix_real_fixes_coordinateSpan P W hfix⟩
  rw [rationalMatrix_real_range_eq_coordinateSpan, hrange]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem exists_bounded_rational_tag_retraction
    {T I : Type*} [Fintype T] [Fintype I]
    (W : Submodule ℚ (T → ℚ)) (b : Basis I ℚ W)
    {p : ℝ} (hp : 0 ≤ p) (hI : (Fintype.card I : ℝ) ≤ p)
    (hb : ∀ a t, rationalLogHeight ((b a : T → ℚ) t) ≤ p) :
    ∃ P : Matrix T T ℚ,
      LinearMap.range P.mulVecLin = W ∧
      (∀ x ∈ W, P *ᵥ x = x) ∧
      P * P = P ∧
      ∀ i j, rationalLogHeight (P i j) ≤ (p + 2) ^ 8 := by
  classical
  let B : Matrix T I ℚ := fun t a => (b a : T → ℚ) t
  let H := ⌊Real.exp p⌋₊
  have hH : 1 ≤ H := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hp)
  have hHp : (H : ℝ) ≤ Real.exp p := Nat.floor_le (Real.exp_nonneg p)
  have hB : ∀ t a, RationalHeightLE (B t a) H := by
    intro t a
    obtain ⟨hn, hd⟩ := (rationalLogHeight_le_iff _ _).mp (hb a t)
    exact ⟨Nat.le_floor hn, Nat.le_floor hd⟩
  have hli : LinearIndependent ℚ B.col :=
    b.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨C, hCB, hC⟩ := exists_bounded_rational_left_inverse B hli hH hB
  have hBrange : LinearMap.range B.mulVecLin = W := by
    rw [Matrix.range_mulVecLin]
    change Submodule.span ℚ (Set.range (W.subtype ∘ b)) = W
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hfix : ∀ x ∈ W, (B * C) *ᵥ x = x := by
    intro x hx
    rw [← hBrange] at hx
    obtain ⟨y, rfl⟩ := hx
    change (B * C) *ᵥ (B *ᵥ y) = B *ᵥ y
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hCB, Matrix.mul_one]
  have hmem : ∀ x, (B * C) *ᵥ x ∈ W := by
    intro x
    rw [← hBrange, ← Matrix.mulVec_mulVec]
    exact ⟨C *ᵥ x, rfl⟩
  refine ⟨B * C, ?_, hfix, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact hmem y
    · intro hx
      exact ⟨x, hfix x hx⟩
  · calc
      B * C * (B * C) = B * (C * B) * C := by simp only [Matrix.mul_assoc]
      _ = B * C := by rw [hCB, Matrix.mul_one]
  · have hsolve := rationalSolveHeight_le_budget (Fintype.card I) H hp hI hHp
    have hprod : ((H * rationalSolveHeight (Fintype.card I) H : ℕ) : ℝ) ≤
        Real.exp ((p + 2) ^ 6) := by
      rw [Nat.cast_mul]
      calc
        _ ≤ Real.exp p * Real.exp ((p + 2) ^ 5) :=
          mul_le_mul hHp hsolve (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (p + (p + 2) ^ 5) := (Real.exp_add _ _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have hp5 := le_power_budget hp (by decide : 1 ≤ 5)
          calc
            _ ≤ 2 * (p + 2) ^ 5 := by linarith
            _ ≤ (p + 2) * (p + 2) ^ 5 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (p + 2) ^ 6 := by ring
    intro i j
    apply rationalLogHeight_le_of_height (rationalHeightLE_matrix_mul B C hB hC i j)
    exact rational_sum_cost_le_exp (Fintype.card I)
      (H * rationalSolveHeight (Fintype.card I) H) hp 6 1 hprod
      (by simpa using hI.trans (show p ≤ p + 2 by linarith))

theorem exists_bounded_real_rational_tag_retraction
    {T I : Type*} [Fintype T] [Fintype I]
    (W : Submodule ℚ (T → ℚ)) (b : Basis I ℚ W)
    {p : ℝ} (hp : 0 ≤ p) (hI : (Fintype.card I : ℝ) ≤ p)
    (hb : ∀ a t, rationalLogHeight ((b a : T → ℚ) t) ≤ p) :
    ∃ P : Matrix T T ℚ,
      LinearMap.range (Matrix.mulVecLin (fun i j => (P i j : ℝ))) =
        realRationalCoordinateSpan W ∧
      (∀ x ∈ realRationalCoordinateSpan W, (fun i j => (P i j : ℝ)) *ᵥ x = x) ∧
      ∀ i j, rationalLogHeight (P i j) ≤ (p + 2) ^ 8 := by
  obtain ⟨P, hrange, hfix, _, hheight⟩ :=
    exists_bounded_rational_tag_retraction W b hp hI hb
  obtain ⟨hrangeR, hfixR⟩ := rationalMatrix_real_retraction P W hrange hfix
  exact ⟨P, hrangeR, hfixR, hheight⟩

theorem exists_bounded_real_rational_tag_retraction_grid
    {T I : Type*} [Fintype T] [Fintype I]
    (W : Submodule ℚ (T → ℚ)) (b : Basis I ℚ W)
    {p : ℝ} (hp : 0 ≤ p) (hT : (Fintype.card T : ℝ) ≤ p)
    (hI : (Fintype.card I : ℝ) ≤ p)
    (hb : ∀ a t, rationalLogHeight ((b a : T → ℚ) t) ≤ p) :
    ∃ (P : Matrix T T ℚ) (D : ℕ),
      LinearMap.range (Matrix.mulVecLin (fun i j => (P i j : ℝ))) =
        realRationalCoordinateSpan W ∧
      (∀ x ∈ realRationalCoordinateSpan W, (fun i j => (P i j : ℝ)) *ᵥ x = x) ∧
      (∀ i j, rationalLogHeight (P i j) ≤ (p + 2) ^ 8) ∧
      0 < D ∧ (D : ℝ) ≤ Real.exp ((p + 2) ^ 10) ∧
      (∀ i j, ∃ z : ℤ, (D : ℝ) * (P i j : ℝ) = (z : ℝ)) ∧
      ∀ (l : ℕ) (x : T → ℝ), x ∈ realDenominatorGrid l →
        (fun i j => (P i j : ℝ)) *ᵥ x ∈ realDenominatorGrid (D * l) := by
  obtain ⟨P, hrange, hfix, hheight⟩ :=
    exists_bounded_real_rational_tag_retraction W b hp hI hb
  obtain ⟨_, hpos, hden, hint⟩ := rational_matrix_entry_budget P hp 8 hT hT
    (fun i j => (rationalLogHeight_le_iff _ _).mp (hheight i j))
  exact ⟨P, matrixDenominator P, hrange, hfix, hheight, hpos, hden, hint,
    fun l x hx => real_matrix_denominator_grid P l x hx⟩

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical Matrix

variable {m : ℕ} {X : Type*} (J : Fin m → Type*) [∀ j, Fintype (J j)]

noncomputable def fullTaggedRationalLinearChart
    (P : ∀ j, Matrix (J j) (J j) ℚ) :
    X ⊕ (Σ j, J j) → MvPolynomial (X ⊕ (Σ j, J j)) ℚ
  | Sum.inl x => MvPolynomial.X (Sum.inl x)
  | Sum.inr ⟨j, i⟩ => ∑ a : J j, P j i a • MvPolynomial.X (Sum.inr ⟨j, a⟩)

noncomputable def fullTaggedRealMatrixProjection
    (P : ∀ j, Matrix (J j) (J j) ℚ) (j : Fin m) :
    (J j → ℝ) →ₗ[ℝ] (J j → ℝ) :=
  Matrix.mulVecLin (fun i a => (P j i a : ℝ))

theorem fullTaggedRationalLinearChart_map
    (P : ∀ j, Matrix (J j) (J j) ℚ) (v : X ⊕ (Σ j, J j)) :
    MvPolynomial.map (Rat.castHom ℝ) (fullTaggedRationalLinearChart J P v) =
      fullTaggedLinearMapChart J (fullTaggedRealMatrixProjection J P) v := by
  have hentry (j : Fin m) (a i : J j) :
      fullTaggedRealMatrixProjection J P j (Pi.single a 1) i = (P j i a : ℝ) := by
    exact congrFun (Matrix.mulVec_single_one (Matrix.of fun s t => (P j s t : ℝ)) a) i
  cases v with
  | inl x => simp [fullTaggedRationalLinearChart, fullTaggedLinearMapChart]
  | inr v =>
    simp [fullTaggedRationalLinearChart, fullTaggedLinearMapChart,
      hentry, smul_eq_C_mul]

theorem fullTaggedAffineMatrixChart_top_eq_map
    (P : ∀ j, Matrix (J j) (J j) ℚ) (c : ∀ j, J j → ℝ)
    (v : X ⊕ (Σ j, J j)) :
    weightedHomogeneousComponent (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v)
      (fullTaggedAffineMapChart J (fullTaggedRealMatrixProjection J P) c v) =
        MvPolynomial.map (Rat.castHom ℝ) (fullTaggedRationalLinearChart J P v) := by
  rw [fullTaggedAffineMapChart_top, fullTaggedRationalLinearChart_map]

theorem fullTaggedRationalLinearChart_homogeneous
    (P : ∀ j, Matrix (J j) (J j) ℚ) (v : X ⊕ (Σ j, J j)) :
    (fullTaggedRationalLinearChart J P v).IsWeightedHomogeneous
      (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v) := by
  cases v with
  | inl x => exact isWeightedHomogeneous_X (R := ℚ) _ _
  | inr v =>
    apply (weightedHomogeneousSubmodule ℚ _ _).sum_mem
    intro a _
    exact (weightedHomogeneousSubmodule ℚ _ _).smul_mem _
      (isWeightedHomogeneous_X (R := ℚ) (fullTaggedVariableWeight J) (Sum.inr ⟨v.1, a⟩))

theorem fullTaggedRationalLinearChart_support
    (P : ∀ j, Matrix (J j) (J j) ℚ) (v : X ⊕ (Σ j, J j)) :
    fullTaggedRationalLinearChart J P v ∈
      weightedSupportLE (fullTaggedVariableWeight J) (fullTaggedVariableWeight J v) := by
  intro α hα
  exact le_of_eq (fullTaggedRationalLinearChart_homogeneous J P v
    (MvPolynomial.mem_support_iff.mp hα))

theorem RationalTaggedConstraintCertificate.exists_bounded_rational_retractions
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p : ℝ} {Cblocks : ℕ}
    (hcert : RationalTaggedConstraintCertificate J Set.univ K p Cblocks)
    (hp : 0 ≤ p) (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hblocks : (Cblocks : ℝ) ≤ p) :
    let q := p + ((p + 2) ^ 2 + 2) ^ 63
    ∃ (W : ∀ j, Submodule ℚ (J j → ℚ))
      (P : ∀ j, Matrix (J j) (J j) ℚ) (D : Fin m → ℕ),
      K = {x | ∀ j, (fun i => x (Sum.inr ⟨j, i⟩)) ∈ realRationalCoordinateSpan (W j)} ∧
      ∀ j,
        LinearMap.range (fullTaggedRealMatrixProjection J P j) = realRationalCoordinateSpan (W j) ∧
        (∀ x ∈ realRationalCoordinateSpan (W j), fullTaggedRealMatrixProjection J P j x = x) ∧
        (∀ i a, rationalLogHeight (P j i a) ≤ (q + 2) ^ 8) ∧
        0 < D j ∧ (D j : ℝ) ≤ Real.exp ((q + 2) ^ 10) ∧
        (∀ i a, ∃ z : ℤ, (D j : ℝ) * (P j i a : ℝ) = (z : ℝ)) ∧
        ∀ (l : ℕ) (x : J j → ℝ), x ∈ realDenominatorGrid l →
          fullTaggedRealMatrixProjection J P j x ∈ realDenominatorGrid (D j * l) := by
  intro q
  obtain ⟨W, n, b, hn, hb, hK⟩ := hcert.exists_bounded_tag_bases_univ hp hdim hblocks
  have hpq : p ≤ q := by
    dsimp [q]
    exact le_add_of_nonneg_right (by positivity)
  have hq : 0 ≤ q := hp.trans hpq
  have hheight : ((p + 2) ^ 2 + 2) ^ 63 ≤ q := by dsimp [q]; linarith
  choose P D hP using fun j => exists_bounded_real_rational_tag_retraction_grid
    (W j) (b j) hq ((hdim j).trans hpq)
    (by simpa only [Fintype.card_fin] using ((Nat.cast_le.mpr (hn j)).trans (hdim j)).trans hpq)
    (fun a i => (hb j a i).trans hheight)
  refine ⟨W, P, D, ?_, hP⟩
  rw [hK]
  ext x
  simp only [Set.mem_ofPred_eq]
  simp_rw [realRationalCoordinateSpan_basis (W _) (b _)]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CertifiedFullChartBudgetedTreeTerminal
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory
open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection outer

theorem exists_budgeted_reached_child_of_major_correlation_witness (m n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {X L ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
        [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
        (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
        (J : Fin m → Type) [∀ j, Fintype (J j)]
        (fast : Submodule ℚ F.AssociatedGraded)
        (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
        (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast →
      (∀ y, fast.mkQ (lift y) = y) →
      ∀ (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
        (Bphase pTree pPhase Rrank : ℝ) (stageBudget : ℕ → ℝ) (depth : ℕ)
        (T : BudgetedBranchTree F b ω hF J fast basis lift Z U poly N Bphase stageBudget depth pTree)
        (H : CertifiedFullChartFiniteHistory F b ω hF J fast basis lift Z
          Set.univ U poly N Bphase n),
      n < depth → H ∈ T.level n → (pPhase + C) ^ C ≤ stageBudget n →
      Nonempty (FullChartMajorCorrelationWitness F b ω hF J (n + 1) fast basis
        Z H.outer.1 H.outer.2 N poly U pPhase Rrank C) →
      ∃ (q : ℕ) (K : Set ((X ⊕ (Σ j, J j)) → ℝ))
        (pair : VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) ×
          VectorPolynomial (X ⊕ (Σ j, J j)) ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))),
        FullChartAdmissibleStageCorrection F b ω hF J (n + 1) fast basis lift
          Z H.outer.1 H.outer.2 H.K U poly N ((pPhase + C) ^ C) q K pair ∧
        ∃ Hnext ∈ T.level (n + 1),
          AdmissibleChildAt F b ω hF J fast basis lift Z U poly N Bphase (stageBudget n) H Hnext ∧
          RepresentsCorrection F b ω hF J fast basis lift Z U poly N Bphase Hnext q K pair := by
  obtain ⟨C, hC, hsource⟩ :=
    exists_certified_full_chart_decomposition_of_major_correlation_witness m (n + 1) (by omega)
  refine ⟨C, hC, ?_⟩
  intro X L ι η _ _ _ _ _ s F b ω hF J _ fast basis lift hfast hsection
    Z U poly N Bphase pTree pPhase Rrank stageBudget depth T H hn hH hbudget hcorrelation
  have hlower : ∀ t ∈ H.K, ∀ j < n + 1,
      F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) j t
        (H.outer.1⁻¹ * Z * H.outer.2⁻¹).coord ∈ fast.baseChange ℝ := by
    intro t ht j hj
    exact H.invariant_outer t ht j (by omega)
  have hdecomposition := hsource F b ω hF J fast basis lift hfast hsection
    Z H.outer.1 H.outer.2 H.K H.dilation hlower N poly U pPhase Rrank hcorrelation
  obtain ⟨q, K, pair, hpair⟩ :=
    CertifiedFullChartDetectedDecomposition.exists_admissible_stage
      F b ω hF J (n + 1) fast basis lift Z H.outer.1 H.outer.2 H.K U poly N
      ((pPhase + C) ^ C) hdecomposition
  refine ⟨q, K, pair, hpair, ?_⟩
  have hpairB := FullChartAdmissibleStageCorrection.mono_budget hpair hbudget
  exact T.exists_representative_child hn hH q K pair hpairB

end Erdos3.NilpotentLieFiltration.CertifiedFullChartFiniteHistory

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct Classical

attribute [local irreducible] FullChartAdmissibleStageCorrection
  realSymbolGradeEvaluation restrictedMajorCorrection
  CertifiedFullChartFiniteHistory.outer

theorem exists_certified_budgeted_tree_terminal_constants (s m a : ℕ) :
    ∃ Ccontrol : ℕ, 2 ≤ Ccontrol ∧ ∃ Cphase : ℕ → ℕ,
      (∀ n, 2 ≤ Cphase n) ∧
    ∀ {X L ι η : Type} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
      (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded),
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast →
      (∀ y, fast.mkQ (lift y) = y) →
    ∀ (Z : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
      (Utag : ∀ j, Submodule ℝ (J j → ℝ))
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (N : X → ℕ)
      (Bphase B pTree Rrank : ℝ) (H qS : ℕ)
      (cap cumulative pControl pPhase : ℕ → ℝ)
      (T : CertifiedFullChartFiniteHistory.BudgetedBranchTree F b ω hF J fast basis lift
        Z Utag poly N Bphase cap s pTree),
      1 ≤ H → 0 < qS →
      (∀ n ≤ s, 0 ≤ pControl n) →
      (∀ n ≤ s, 0 ≤ cumulative n) →
      (∀ n < s, cumulative n ≤ cumulative (n + 1)) →
      (∀ n < s, cap n ≤ cumulative (n + 1)) →
      (∀ n ≤ s, ∀ j < n, cap j ≤ cumulative n) →
      (∀ n < s, (pPhase n + Cphase n) ^ Cphase n ≤ cap n) →
      (∀ n ≤ s, (Fintype.card ι : ℝ) ≤ pControl n) →
      (∀ n ≤ s, (Fintype.card (X ⊕ (Σ j, J j)) : ℝ) ≤ pControl n) →
      (∀ n ≤ s, (H : ℝ) ≤ Real.exp (pControl n)) →
      (∀ i j z, RationalHeightLE ((F.associatedGradedBasis b ω hF).repr
        ⁅F.associatedGradedBasis b ω hF i, F.associatedGradedBasis b ω hF j⁆ z) H) →
      (∀ n ≤ s, (qS : ℝ) * Real.exp ((s : ℝ) * (Fintype.card η : ℝ) * cumulative n) ≤
        Real.exp (pControl n)) →
      (∀ n ≤ s, (Fintype.card η : ℝ) * B * Real.exp (cumulative n) ≤
        Real.exp ((pControl n + 2) ^ a)) →
      (∀ i j, |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (lift.baseChange ℝ (basis j)) i| ≤ B) →
      (∀ j, (fun i => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (lift.baseChange ℝ (basis j)) i) ∈ realDenominatorGrid qS) →
      (∀ n, n ≤ s → ∀ history ∈ T.level n,
        FullChartControlledFactors F b ω hF J poly N history.outer.1 history.outer.2
          ((pControl n + Ccontrol) ^ Ccontrol)) ∧
      ((∀ n, n < s → ∀ history ∈ T.level n,
        Nonempty (FullChartMajorCorrelationWitness F b ω hF J (n + 1) fast basis
          Z history.outer.1 history.outer.2 N poly Utag (pPhase n) Rrank (Cphase n))) →
    ∃ history ∈ T.level s,
      FullChartControlledFactors F b ω hF J poly N history.outer.1 history.outer.2
        ((pControl s + Ccontrol) ^ Ccontrol) ∧
      RationalTaggedConstraintCertificate J Set.univ history.K (cumulative s)
        (s * (Fintype.card η * m)) ∧
      ∀ point ∈ history.K,
        eval₂ point (F.realGradedSymbolPolynomial b ω hF (fullTaggedVariableWeight J)
          (history.outer.1⁻¹ * Z * history.outer.2⁻¹).coord) ∈ fast.baseChange ℝ) := by
  obtain ⟨Ccontrol, hCcontrol, hcontrol⟩ := exists_certified_full_chart_history_control s a
  let Cphase : ℕ → ℕ := fun n => Classical.choose
    (CertifiedFullChartFiniteHistory.exists_budgeted_reached_child_of_major_correlation_witness m n)
  have hphase (n : ℕ) := Classical.choose_spec
    (CertifiedFullChartFiniteHistory.exists_budgeted_reached_child_of_major_correlation_witness m n)
  refine ⟨Ccontrol, hCcontrol, Cphase, fun n => (hphase n).1, ?_⟩
  intro X L ι η _ _ _ _ _ _ F b ω hF J _ fast basis lift hfast hsection
    Z Utag poly N Bphase B pTree Rrank H qS cap cumulative pControl pPhase T hH hqS
    hp hcumulative hmono hcap hprefix hdetect hι hσ hHp hstructure hden hcost hentry hgrid
  have hbounds := T.stage_bounds hmono hcap
  have hcontrolled (n : ℕ) (hn : n ≤ s)
      (history : CertifiedFullChartFiniteHistory F b ω hF J fast basis lift
        Z Set.univ Utag poly N Bphase n) (hmem : history ∈ T.level n) :
      FullChartControlledFactors F b ω hF J poly N history.outer.1 history.outer.2
        ((pControl n + Ccontrol) ^ Ccontrol) := by
    let hsmall := (hbounds n hn history hmem).to_budget (hprefix n hn)
    have hactual := hcontrol F b ω hF J fast basis lift Z Set.univ Utag poly N
      (cumulative n) B (pControl n) H qS n hH (hp n hn) (hcumulative n hn) hqS hn
      (hι n hn) (hσ n hn) (hHp n hn) hstructure (hden n hn) (hcost n hn)
      hentry hgrid hsmall
    dsimp only [hsmall] at hactual
    rw [(hbounds n hn history hmem).to_budget_outer (hprefix n hn)] at hactual
    exact hactual
  refine ⟨hcontrolled, ?_⟩
  intro hsource
  have hreached : ∀ n, n ≤ s → (T.level n).Nonempty := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨CertifiedFullChartFiniteHistory.univInitialHistory F b ω hF J fast basis lift
        Z Utag poly N Bphase, by
          change _ ∈ finiteGradedBranchLevel _ _ 0
          exact (finiteGradedBranchLevel_mem_zero _ _ _).mpr rfl⟩
    | succ n ih =>
      intro hn
      have hns : n < s := Nat.lt_of_succ_le hn
      obtain ⟨history, hmem⟩ := ih (Nat.le_of_succ_le hn)
      have hcorr := hsource n hns history hmem
      obtain ⟨q, K, pair, _, next, hnext, _, _⟩ := (hphase n).2
        F b ω hF J fast basis lift hfast hsection Z Utag poly N Bphase pTree
        (pPhase n) Rrank cap s T history hns hmem (hdetect n hns) hcorr
      exact ⟨next, hnext⟩
  obtain ⟨history, hmem⟩ := hreached s le_rfl
  exact ⟨history, hmem, hcontrolled s le_rfl history hmem,
    (hbounds s le_rfl history hmem).certificate, history.terminal_mem_fast hfast⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonRefilteredFactorsNestedFreeze
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)

attribute [local irreducible] weightedAdaptedRealChartHom realChartSubstitute
  realPolynomialSymbolHom

theorem polynomialSlowBound_reindex
    (e : τ ≃ σ) (side : σ → ℝ) (M : ℝ)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (hg : F.PolynomialSlowBound b (fun _ : σ => 1) side M g) :
    F.PolynomialSlowBound b (fun _ : τ => 1) (fun i => side (e i)) M
      (F.weightedAdaptedRealChartHom (fun _ : σ => 1) (fun _ : τ => 1)
        (fun i => MvPolynomial.X (e.symm i))
        (fun i => weightedSupportLE_X (fun _ : τ => 1) (e.symm i)) g) := by
  intro α i
  rw [F.weightedAdaptedRealChartHom_coord,
    coefficients_realChartSubstitute_reindex]
  have hscale : monomialScale side (α.mapDomain e) =
      monomialScale (fun i => side (e i)) α :=
    Finsupp.prod_mapDomain_index_inj e.injective
  simpa only [hscale] using hg (α.mapDomain e) i

theorem HasCommonRefilteredOrbitFactors.reindex [Fintype σ] [Fintype τ] [Fintype ι]
    (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (e : τ ≃ σ) (side : σ → ℝ) (q : ℝ) (l : ℕ)
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group)
    (h : F.HasCommonRefilteredOrbitFactors b ω hF side q l W g) :
    F.HasCommonRefilteredOrbitFactors b ω hF (fun i => side (e i)) q l W
      (F.weightedAdaptedRealChartHom (fun _ : σ => 1) (fun _ : τ => 1)
        (fun i => MvPolynomial.X (e.symm i))
        (fun i => weightedSupportLE_X (fun _ : τ => 1) (e.symm i)) g) := by
  classical
  obtain ⟨left, middle, right, hprod, hmid, hleft, hright, hleft0, hright0, hmiddle0⟩ := h
  let pull := F.weightedAdaptedRealChartHom (fun _ : σ => 1) (fun _ : τ => 1)
    (fun i => MvPolynomial.X (e.symm i))
    (fun i => weightedSupportLE_X (fun _ : τ => 1) (e.symm i))
  have hzero (a : (F.realification.adaptedPolynomialFiltration
      (fun _ : σ => 1)).Group) :
      coefficients ((pull a).coord : VectorPolynomial τ ℚ (ℝ ⊗[ℚ] L)) 0 =
        coefficients (a.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 := by
    dsimp only [pull]
    rw [F.weightedAdaptedRealChartHom_coord, coefficients_realChartSubstitute_reindex]
    simp only [Finsupp.mapDomain_zero]
  refine ⟨pull left, pull middle, pull right, ?_, ?_, ?_, ?_,
    (hzero left).trans hleft0, (hzero right).trans hright0, ?_⟩
  · rw [← map_mul, ← map_mul, hprod]
  · apply (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF
      (fun _ : τ => 1) W _).mp
    dsimp only [pull]
    rw [F.realPolynomialSymbolHom_weightedAdaptedRealChart]
    apply F.realSymbolHomogeneousPullback_mem_pointwise b ω hF
    exact (F.mem_real_symbolPointwiseSubalgebra_iff_values b ω hF
      (fun _ : σ => 1) W _).mpr hmid
  · exact F.polynomialSlowBound_reindex b e side (Real.exp q) left hleft
  · have hgrid := F.polynomialRationalGrid_integerChart b
      (fun _ : σ => 1) (fun _ : τ => 1)
      (fun i => (MvPolynomial.X (e.symm i) : MvPolynomial τ ℤ))
      (fun i => by simpa only [MvPolynomial.map_X] using
        weightedSupportLE_X (R := ℝ) (fun _ : τ => 1) (e.symm i)) l right hright
    simpa only [MvPolynomial.map_X] using hgrid
  · exact (hzero middle).trans (hmiddle0.trans (hzero g).symm)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped Classical

variable {σ ι L : Type*} [Fintype σ] [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom

theorem HasCommonRefilteredOrbitFactors.nested_freeze
    (keepLong keepLater : σ → Prop) (hsub : ∀ i, keepLater i → keepLong i)
    (fixed : {i : {i // keepLong i} // ¬keepLater i.val} → ℝ)
    (side : σ → ℝ) (q : ℝ) (l : ℕ) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (g : (F.realification.adaptedPolynomialFiltration (fun _ : {i // keepLong i} => 1)).Group)
    (h : F.HasCommonRefilteredOrbitFactors b ω hF
      (fun i : {i // keepLong i} => side i.val) q l W g) :
    F.HasCommonRefilteredOrbitFactors b ω hF
      (fun i : {i // keepLater i} => side i.val) q l W
      (F.weightedAdaptedRealChartHom (fun _ : {i // keepLong i} => 1)
        (fun _ : {i // keepLater i} => 1) (nestedFrozenCoordinate keepLong keepLater fixed)
        (nestedFrozenCoordinate_support keepLong keepLater fixed) g) := by
  classical
  let localKeep : {i // keepLong i} → Prop := fun i => keepLater i.val
  let β := frozenCoordinate localKeep fixed
  let e := nestedFrozenVariableEquiv keepLong keepLater hsub
  let γ : {i : {i // keepLong i} // localKeep i} → MvPolynomial {i // keepLater i} ℝ :=
    fun i => X (e.symm i)
  have hβ := frozenCoordinate_support localKeep fixed
  have hγ : ∀ i, γ i ∈ weightedSupportLE (fun _ : {i // keepLater i} => 1) 1 :=
    fun i => weightedSupportLE_X (fun _ : {i // keepLater i} => 1) (e.symm i)
  have hf := HasCommonRefilteredOrbitFactors.freeze F b ω hF localKeep fixed
    (fun i : {i // keepLong i} => side i.val) q l W g h
  have hr := HasCommonRefilteredOrbitFactors.reindex F b ω hF e
    (fun i : {i : {i // keepLong i} // localKeep i} => side i.val.val) q l W
    (F.weightedAdaptedRealChartHom (fun _ : {i // keepLong i} => 1)
      (fun _ : {i : {i // keepLong i} // localKeep i} => 1) β hβ g) hf
  have hcomp : (fun i => aeval γ (β i)) = nestedFrozenCoordinate keepLong keepLater fixed :=
    nestedFrozenCoordinate_eq_freeze_reindex keepLong keepLater hsub fixed
  have hcompose := F.weightedAdaptedRealChartHom_comp
    (fun _ : {i // keepLong i} => 1)
    (fun _ : {i : {i // keepLong i} // localKeep i} => 1)
    (fun _ : {i // keepLater i} => 1) β γ hβ hγ
    (weightedRealChart_comp_support _ _ _ β γ hβ hγ) g
  rw [← hcompose] at hr
  simpa only [hcomp, e, nestedFrozenVariableEquiv, Equiv.coe_fn_mk] using hr

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RationalTagProjectionComplement
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix Classical

variable {T : Type*} [Fintype T]

noncomputable def rationalTagProjectionComplement (P : Matrix T T ℚ) :
    (T → ℝ) →ₗ[ℝ] (T → ℝ) :=
  LinearMap.id - Matrix.mulVecLin (fun i j => (P i j : ℝ))

@[simp] theorem rationalTagProjectionComplement_apply (P : Matrix T T ℚ) (x : T → ℝ) :
    rationalTagProjectionComplement P x = x - (fun i j => (P i j : ℝ)) *ᵥ x := rfl

theorem rationalTagProjectionComplement_eq_zero_of_mem
    (P : Matrix T T ℚ) (V : Submodule ℚ (T → ℚ))
    (hfix : ∀ x ∈ realRationalCoordinateSpan V,
      Matrix.mulVecLin (fun i j => (P i j : ℝ)) x = x)
    (U : Submodule ℝ (T → ℝ)) (hU : U ≤ realRationalCoordinateSpan V)
    {x : T → ℝ} (hx : x ∈ U) : rationalTagProjectionComplement P x = 0 := by
  change x - Matrix.mulVecLin (fun i j => (P i j : ℝ)) x = 0
  rw [hfix x (hU hx), sub_self]

theorem rationalTagProjectionComplement_ker
    (P : Matrix T T ℚ) (V : Submodule ℚ (T → ℚ))
    (hrange : LinearMap.range (Matrix.mulVecLin (fun i j => (P i j : ℝ))) =
      realRationalCoordinateSpan V)
    (hfix : ∀ x ∈ realRationalCoordinateSpan V,
      Matrix.mulVecLin (fun i j => (P i j : ℝ)) x = x) :
    LinearMap.ker (rationalTagProjectionComplement P) = realRationalCoordinateSpan V := by
  ext x
  change x - Matrix.mulVecLin (fun i j => (P i j : ℝ)) x = 0 ↔
    x ∈ realRationalCoordinateSpan V
  constructor
  · intro hx
    rw [sub_eq_zero] at hx
    rw [hx, ← hrange]
    exact ⟨x, rfl⟩
  · intro hx
    rw [hfix x hx, sub_self]

theorem rationalTagProjectionComplement_idempotent
    (P : Matrix T T ℚ) (V : Submodule ℚ (T → ℚ))
    (hrange : LinearMap.range (Matrix.mulVecLin (fun i j => (P i j : ℝ))) =
      realRationalCoordinateSpan V)
    (hfix : ∀ x ∈ realRationalCoordinateSpan V,
      Matrix.mulVecLin (fun i j => (P i j : ℝ)) x = x)
    (x : T → ℝ) :
    rationalTagProjectionComplement P (rationalTagProjectionComplement P x) =
      rationalTagProjectionComplement P x := by
  let L := Matrix.mulVecLin (fun i j => (P i j : ℝ))
  have hmem : L x ∈ realRationalCoordinateSpan V := by
    rw [← hrange]
    exact ⟨x, rfl⟩
  have hLL : L (L x) = L x := hfix _ hmem
  change x - L x - L (x - L x) = x - L x
  rw [map_sub, hLL, sub_self, sub_zero]

theorem rationalTagProjectionComplement_entry_bound
    (P : Matrix T T ℚ) {H : ℝ} (hH : 0 ≤ H)
    (hP : ∀ i j, |(P i j : ℝ)| ≤ H) (a i : T) :
    |rationalTagProjectionComplement P (Pi.single a 1) i| ≤ 1 + H := by
  classical
  have he : ((fun i j => (P i j : ℝ)) *ᵥ Pi.single a 1) i = (P i a : ℝ) :=
    congrFun (Matrix.mulVec_single_one (Matrix.of fun i j => (P i j : ℝ)) a) i
  rw [rationalTagProjectionComplement_apply, Pi.sub_apply, he]
  have hsingle : |(Pi.single a (1 : ℝ) : T → ℝ) i| ≤ (1 : ℝ) := by
    by_cases hai : a = i
    · subst i; simp
    · simp [hai]
  calc
    _ ≤ |(Pi.single a (1 : ℝ) : T → ℝ) i| + |(P i a : ℝ)| := abs_sub _ _
    _ ≤ 1 + |H| := add_le_add hsingle ((hP i a).trans (le_abs_self H))
    _ = 1 + H := by rw [abs_of_nonneg hH]

theorem rationalTagProjectionComplement_coordinate_bound
    (P : Matrix T T ℚ) {H : ℝ} (hH : 0 ≤ H)
    (hP : ∀ i j, |(P i j : ℝ)| ≤ H) (x : T → ℝ) (i : T) :
    |rationalTagProjectionComplement P x i| ≤
      (1 + (Fintype.card T : ℝ) * H) * ‖x‖ := by
  classical
  have hx (j : T) : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
  have hrow : |((fun i j => (P i j : ℝ)) *ᵥ x) i| ≤
      (Fintype.card T : ℝ) * H * ‖x‖ := by
    calc
      _ ≤ ∑ j, |(P i j : ℝ) * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : T, H * ‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hP i j) (hx j) (abs_nonneg _) hH
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [rationalTagProjectionComplement_apply, Pi.sub_apply]
  calc
    _ ≤ |x i| + |((fun i j => (P i j : ℝ)) *ᵥ x) i| := abs_sub _ _
    _ ≤ ‖x‖ + (Fintype.card T : ℝ) * H * ‖x‖ := add_le_add (hx i) hrow
    _ = _ := by ring

theorem rationalTagProjectionComplement_coordinate_exp_bound
    (P : Matrix T T ℚ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hdim : (Fintype.card T : ℝ) ≤ p)
    (hP : ∀ i j, rationalLogHeight (P i j) ≤ h) (x : T → ℝ) (i : T) :
    |rationalTagProjectionComplement P x i| ≤ Real.exp (p + h + 1) * ‖x‖ := by
  have hentry : ∀ i j, |(P i j : ℝ)| ≤ Real.exp h := fun i j =>
    (rational_abs_real_le_numerator (P i j)).trans
      ((rationalLogHeight_le_iff _ _).mp (hP i j)).1
  apply (rationalTagProjectionComplement_coordinate_bound P (Real.exp_nonneg _) hentry x i).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hdimexp : (Fintype.card T : ℝ) ≤ Real.exp p :=
    hdim.trans (by linarith [Real.add_one_le_exp p])
  have h1 : 1 ≤ Real.exp (p + h) := Real.one_le_exp_iff.mpr (add_nonneg hp hh)
  calc
    1 + (Fintype.card T : ℝ) * Real.exp h ≤ 1 + Real.exp p * Real.exp h := by gcongr
    _ = 1 + Real.exp (p + h) := by rw [Real.exp_add]
    _ ≤ 2 * Real.exp (p + h) := by linarith
    _ ≤ Real.exp 1 * Real.exp (p + h) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (p + h + 1) := by rw [← Real.exp_add]; congr 1; ring

theorem rationalTagProjectionComplement_eq_iff_sub_mem
    (P : Matrix T T ℚ) (V : Submodule ℚ (T → ℚ))
    (hrange : LinearMap.range (Matrix.mulVecLin (fun i j => (P i j : ℝ))) =
      realRationalCoordinateSpan V)
    (hfix : ∀ x ∈ realRationalCoordinateSpan V,
      Matrix.mulVecLin (fun i j => (P i j : ℝ)) x = x) (x y : T → ℝ) :
    rationalTagProjectionComplement P x = rationalTagProjectionComplement P y ↔
      x - y ∈ realRationalCoordinateSpan V := by
  rw [← rationalTagProjectionComplement_ker P V hrange hfix,
    LinearMap.mem_ker, map_sub, sub_eq_zero]

theorem rationalTagProjectionComplement_denominator_grid
    (P : Matrix T T ℚ) (D l : ℕ)
    (hP : ∀ i j, ∃ z : ℤ, (D : ℝ) * (P i j : ℝ) = z)
    (x : T → ℝ) (hx : x ∈ realDenominatorGrid l) :
    rationalTagProjectionComplement P x ∈ realDenominatorGrid (D * l) :=
  real_matrix_complement_linearMap_specified_denominator_grid
    (fun i j => (P i j : ℝ)) D l hP x hx

theorem rationalTagProjectionComplement_integer_grid
    (P : Matrix T T ℚ) (D : ℕ)
    (hP : ∀ i j, ∃ z : ℤ, (D : ℝ) * (P i j : ℝ) = z)
    (x : T → ℤ) :
    ∃ z : T → ℤ, ∀ i,
      (D : ℝ) * rationalTagProjectionComplement P (fun j => (x j : ℝ)) i = (z i : ℝ) := by
  have hx : (fun j => (x j : ℝ)) ∈ realDenominatorGrid 1 :=
    ⟨x, by ext j; simp⟩
  obtain ⟨z, hz⟩ := rationalTagProjectionComplement_denominator_grid P D 1 hP _ hx
  refine ⟨z, fun i => ?_⟩
  have hi := congrFun hz i
  simpa only [mul_one, Pi.smul_apply, smul_eq_mul] using hi.symm

namespace VectorPolynomial

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]

theorem fullTaggedRealMatrixProjection_complement
    (P : ∀ j, Matrix (J j) (J j) ℚ) (j : Fin m) :
    LinearMap.id - fullTaggedRealMatrixProjection J P j =
      rationalTagProjectionComplement (P j) := rfl

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.PreparedCoefficientTorusCompact
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open Module Submodule VectorPolynomial

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

theorem PreparedHeights.euclideanLayerTorus_compact
    {p : ℝ} {R : ℕ} (hL : L.PreparedHeights p R)
    (hp : 0 ≤ p) (hR : 1 ≤ R) (j : Fin m) :
    CompactSpace (euclideanSubspace (L j).space ⧸
      (latticeSection (standardEuclideanLattice (L j).Coord)
        (euclideanSubspace (L j).space)).toAddSubgroup) := by
  let Λ := latticeSection (standardEuclideanLattice (L j).Coord)
    (euclideanSubspace (L j).space)
  let : IsZLattice ℝ Λ := hL.lattice_full L hp hR j
  have hc := IsZLattice.isCompact_range_of_periodic Λ
    (QuotientAddGroup.mk' Λ.toAddSubgroup)
    (QuotientAddGroup.isQuotientMap_mk Λ.toAddSubgroup).continuous (by
      intro x z hz
      rw [map_add]
      have hz0 : QuotientAddGroup.mk' Λ.toAddSubgroup z = 0 :=
        (QuotientAddGroup.eq_zero_iff z).mpr hz
      rw [hz0, add_zero])
  rw [Set.range_eq_univ.mpr (QuotientAddGroup.mk'_surjective Λ.toAddSubgroup)] at hc
  exact ⟨hc⟩

end Erdos3.RankPreparationFamily

end

end OAI
end

