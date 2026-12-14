import Conjectures.Erdos.ProgressionsPort.G0099
import Conjectures.Erdos.ProgressionsPort.G0103

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedPhysicalLongIdealCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} {I : Fin m → Type*} {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

noncomputable def allocatedSiteCoefficientRadius (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  max (allocatedNaturalSupportRadius (G := G) B α a.1 a.2)
    ((2 : ℝ) ^ (a.1.val + 1) *
      (allocatedNaturalSiteRadius (G := G) B a.1 a.2 (rowSets a.1) + 1 / 4))

theorem allocatedSiteCoefficientRadius_nonneg (a : Σ j : Fin m, Fin (n j)) :
    0 ≤ allocatedSiteCoefficientRadius (G := G) B rowSets a :=
  (allocatedNaturalSupportRadius_nonneg (G := G) B α a.1 a.2).trans (le_max_left _ _)

theorem allocatedSiteCoefficientRadius_physical (a : Σ j : Fin m, Fin (n j)) :
    allocatedNaturalSupportRadius (G := G) B α a.1 a.2 ≤
      allocatedSiteCoefficientRadius (G := G) B rowSets a := le_max_left _ _

theorem allocatedSiteCoefficientRadius_sites (a : Σ j : Fin m, Fin (n j)) :
    (2 : ℝ) ^ (a.1.val + 1) *
        (allocatedNaturalSiteRadius (G := G) B a.1 a.2 (rowSets a.1) + 1 / 4) ≤
      allocatedSiteCoefficientRadius (G := G) B rowSets a := le_max_right _ _

noncomputable def allocatedSiteAxisWindowVolume (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  (2 * allocatedSiteCoefficientRadius (G := G) B rowSets a + 3) ^ (rowSets a.1).card

theorem allocatedSiteAxisWindowVolume_nonneg (a : Σ j : Fin m, Fin (n j)) :
    0 ≤ allocatedSiteAxisWindowVolume (G := G) B rowSets a := by
  have h := allocatedSiteCoefficientRadius_nonneg (G := G) B rowSets a
  unfold allocatedSiteAxisWindowVolume
  positivity

noncomputable def allocatedSiteFamilyWindowVolume : ℝ :=
  (1 + ∑ a, allocatedSiteAxisWindowVolume (G := G) B rowSets a) ^
    Fintype.card (Σ j : Fin m, Fin (n j))

theorem allocatedSiteFamilyWindowVolume_nonneg :
    0 ≤ allocatedSiteFamilyWindowVolume (G := G) B rowSets := by
  have h : 0 ≤ ∑ a, allocatedSiteAxisWindowVolume (G := G) B rowSets a :=
    Finset.sum_nonneg (fun a _ => allocatedSiteAxisWindowVolume_nonneg (G := G) B rowSets a)
  unfold allocatedSiteFamilyWindowVolume
  positivity

noncomputable def allocatedSitePointTolerance (δ : ℝ) : ℝ :=
  δ / (allocatedSiteFamilyWindowVolume (G := G) B rowSets + 1)

theorem allocatedSitePointTolerance_spec {δ : ℝ} (hδ : 0 < δ) :
    0 < allocatedSitePointTolerance (G := G) B rowSets δ ∧
      allocatedSitePointTolerance (G := G) B rowSets δ *
        allocatedSiteFamilyWindowVolume (G := G) B rowSets ≤ δ := by
  have h := allocatedSiteFamilyWindowVolume_nonneg (G := G) B rowSets
  have hp : 0 < allocatedSiteFamilyWindowVolume (G := G) B rowSets + 1 := by linarith
  refine ⟨div_pos hδ hp, ?_⟩
  unfold allocatedSitePointTolerance
  calc
    _ ≤ (δ / (allocatedSiteFamilyWindowVolume (G := G) B rowSets + 1)) *
        (allocatedSiteFamilyWindowVolume (G := G) B rowSets + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hδ.le hp.le)
    _ = δ := div_mul_cancel₀ δ hp.ne'

variable [Fintype G] [∀ j, Fintype (I j)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "activeAxes" => {a : gridAxes // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})

noncomputable def allocatedGridSiteWindow (a : gridAxes) :
    Finset (CoefficientJetAxisRow (rowTypes) a.val) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact naturalScaleIntegerWindow (rowSets j)
      (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩)
      (allocatedPrincipalGridScale (G := G) B U b (R := R) j i)

theorem allocatedGridSiteWindow_mem (a : gridAxes)
    (z : CoefficientJetAxisRow (rowTypes) a.val)
    (hz : ∀ t, |(allocatedGridIntegerValues B U b S rowSets a z t : ℝ)| ≤
      allocatedSiteCoefficientRadius (G := G) B rowSets (ig a) * axisN a) :
    z ∈ allocatedGridSiteWindow B rowSets U b S a := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact mem_naturalScaleIntegerWindow_of_bound _ _ _ hz

theorem allocatedGridSiteWindow_integer (a : gridAxes)
    (z : CoefficientJetAxisRow (rowTypes) a.val) :
    z ∈ allocatedGridSiteWindow B rowSets U b S a ↔
      allocatedGridIntegerValues B U b S rowSets a z ∈ naturalScaleIntegerWindow
        (rowSets (ig a).1) (allocatedSiteCoefficientRadius (G := G) B rowSets (ig a)) (axisN a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · rfl

theorem allocatedGridSiteWindow_card_le (hR : ∀ j, 0 < R j) (a : gridAxes) :
    ((allocatedGridSiteWindow B rowSets U b S a).card : ℝ) ≤
      allocatedSiteAxisWindowVolume (G := G) B rowSets (ig a) *
        (axisN a : ℝ) ^ (rowSets (ig a).1).card := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · dsimp only [allocatedGridSiteWindow, allocatedSiteAxisWindowVolume,
      allocatedGridNaturalScale, allocatedGridIntegerAxis]
    convert naturalScaleIntegerWindow_card_le (rowSets j)
      (allocatedSiteCoefficientRadius_nonneg (G := G) B rowSets ⟨j, i⟩)
      (allocatedPrincipalGridScale_pos_of_radius (G := G) B U b hR j i) using 1
    · congr 2
    · simp only [Fintype.card_coe]

theorem allocatedActiveSiteWindow_volume (hR : ∀ j, 0 < R j) :
    (∏ a : gridAxes, if allocatedActiveGrid B U b S a then
      ((allocatedGridSiteWindow B rowSets U b S a).card : ℝ) else 1) ≤
      allocatedSiteFamilyWindowVolume (G := G) B rowSets *
        allocatedActiveNaturalVolume B U b S rowSets := by
  have heq := Fintype.prod_of_injective (fun a : activeAxes => a.val) Subtype.val_injective
    (fun a : activeAxes => ((allocatedGridSiteWindow B rowSets U b S a.val).card : ℝ))
    (fun a : gridAxes => if allocatedActiveGrid B U b S a then
      ((allocatedGridSiteWindow B rowSets U b S a).card : ℝ) else 1)
    (by intro a ha; exact ite_eq_right (fun h => ha ⟨⟨a, h⟩, rfl⟩))
    (by intro a; rw [ite_eq_left a.property])
  rw [← heq]
  calc
    _ ≤ ∏ a : activeAxes, allocatedSiteAxisWindowVolume (G := G) B rowSets (ig a.val) *
        (axisN a.val : ℝ) ^ (rowSets (ig a.val).1).card :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun a _ => allocatedGridSiteWindow_card_le B rowSets U b S hR a.val)
    _ = (∏ a : activeAxes, allocatedSiteAxisWindowVolume (G := G) B rowSets (ig a.val)) *
        allocatedActiveNaturalVolume B U b S rowSets := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (selected_nonnegative_product_le (allocatedSiteAxisWindowVolume (G := G) B rowSets)
        (allocatedSiteAxisWindowVolume_nonneg (G := G) B rowSets)
        (fun a : activeAxes => ig a.val)
        ((allocatedGridIntegerAxis_injective B U b S).comp Subtype.val_injective))
      (allocatedActiveNaturalVolume_pos B U b hR S rowSets).le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

noncomputable def allocatedIdealCoverSupport (j : Fin m) : ℝ :=
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
    ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) +
  (partitionedIdealRadius α m + 1) +
  ∑ i : Fin (n j), (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1)

theorem allocatedIdealCoverSupport_nonneg (j : Fin m) :
    0 ≤ allocatedIdealCoverSupport (G := G) B rowSets j := by
  have hi := partitionedIdealRadius_nonneg α m
  have hw : 0 ≤ ∑ i : Fin (n j), (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1) :=
    Finset.sum_nonneg (fun i _ => by linarith [allocatedSiteCoefficientRadius_nonneg (G := G) B rowSets ⟨j, i⟩])
  unfold allocatedIdealCoverSupport
  positivity

theorem allocatedIdealCoverSupport_inactive (j : Fin m) :
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤
        allocatedIdealCoverSupport (G := G) B rowSets j := by
  have hi := partitionedIdealRadius_nonneg α m
  have hw : 0 ≤ ∑ i : Fin (n j), (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1) :=
    Finset.sum_nonneg (fun i _ => by linarith [allocatedSiteCoefficientRadius_nonneg (G := G) B rowSets ⟨j, i⟩])
  unfold allocatedIdealCoverSupport
  linarith

theorem allocatedIdealCoverSupport_ideal (j : Fin m) :
    partitionedIdealRadius α m + 1 ≤ allocatedIdealCoverSupport (G := G) B rowSets j := by
  have hw : 0 ≤ ∑ i : Fin (n j), (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1) :=
    Finset.sum_nonneg (fun i _ => by linarith [allocatedSiteCoefficientRadius_nonneg (G := G) B rowSets ⟨j, i⟩])
  unfold allocatedIdealCoverSupport
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) hw

theorem allocatedIdealCoverSupport_window (j : Fin m) (i : Fin (n j)) :
    allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1 ≤
      allocatedIdealCoverSupport (G := G) B rowSets j := by
  have hi := partitionedIdealRadius_nonneg α m
  have hw := Finset.single_le_sum (s := Finset.univ)
    (f := fun k : Fin (n j) => allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, k⟩ + 1)
    (fun k _ => by linarith [allocatedSiteCoefficientRadius_nonneg (G := G) B rowSets ⟨j, k⟩])
    (Finset.mem_univ i)
  apply hw.trans
  unfold allocatedIdealCoverSupport
  exact le_add_of_nonneg_left (by positivity)

noncomputable def allocatedIdealCoverRadius (C : Fin m → ℝ) (j : Fin m) : ℝ :=
  finiteRowChartRadius (rowSets j).card (Fintype.card (I j)) (C j)
    (allocatedIdealCoverSupport (G := G) B rowSets j)

theorem allocatedIdealCoverRadius_pos (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (j : Fin m) :
    0 < allocatedIdealCoverRadius (G := G) B rowSets C j :=
  finiteRowChartRadius_pos _ _ (hC j) (allocatedIdealCoverSupport_nonneg B rowSets j)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

include hR in
theorem allocatedActiveWindow_scaled_bound (j : Fin m) (i : Fin (n j))
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (b j) i)
    (z : rowSets j → ℤ)
    (hz : z ∈ naturalScaleIntegerWindow (rowSets j)
      (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩)
      (allocatedPrincipalGridScale (G := G) B U b (R := R) j i)) (t : rowSets j) :
    |(z t : ℝ) / basisAxisScale (b j) i| ≤
      (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1) * R j := by
  have hN := allocatedPrincipalGridScale_pos B U b hR S j i hactive
  have hH := allocatedSiteCoefficientRadius_nonneg (G := G) B rowSets ⟨j, i⟩
  have hzt := naturalScaleIntegerWindow_coordinate_bound hH hN hz t
  have hscale := (allocatedPrincipalGridScale_bounds B U b hR S j i hactive).2
  have hl : (0 : ℝ) < basisAxisScale (b j) i := Nat.cast_pos.mpr (basisAxisScale_pos (b j) i)
  have hγ : 2 * principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)) ≤ R j := by
    unfold principalProfileSize
    have hd : (0 : ℝ) < 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    nlinarith [hR j, Nat.cast_nonneg (α := ℝ) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))]
  rw [abs_div, abs_of_pos hl]
  apply (div_le_iff₀ hl).mpr
  calc
    _ ≤ (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1) *
        (2 * principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)) *
          basisAxisScale (b j) i) := hzt.trans (mul_le_mul_of_nonneg_left hscale (by linarith))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hγ hl.le]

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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "rowTypes" => (fun j => {t : Finset α // t ∈ rowSets j})
local notation "output" => (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a)))

noncomputable def allocatedPhysicalLongIdeal (δ : ℝ≥0) : (output → ℝ) → ℝ :=
  physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) (layerSamplerDegree I n) grid
    (fun a => (Subtype.val : rowTypes a.val.1 → Finset α))
    (fun a => R a.1) (fun a => hR a.1) δ

theorem allocatedPhysicalLongIdeal_measurable (δ : ℝ≥0) :
    Measurable (allocatedPhysicalLongIdeal B U b hR S rowSets δ) :=
  physicalActiveProfileIdeal_measurable (G × Option α) (layerSamplerDegree I n) grid
    (fun a => (Subtype.val : rowTypes a.val.1 → Finset α))
    (fun a => R a.1) (fun a => hR a.1) δ

theorem allocatedPhysicalLongIdeal_relative_support (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (v : output → ℝ) (hv : allocatedPhysicalLongIdeal B U b hR S rowSets δ v ≠ 0)
    (a : {a // ¬grid a}) (t : rowTypes a.val.1) :
    |v ⟨a, t⟩| ≤ (partitionedIdealRadius α m + 1) * R a.val.1 :=
  physicalActiveProfileIdeal_relative_support (G × Option α) (layerSamplerDegree I n) grid
    (fun a => (Subtype.val : rowTypes a.val.1 → Finset α))
    (fun a => R a.1) (fun a => hR a.1) (fun a => Nat.succ_le_of_lt a.1.isLt)
    δ hδ hδ1 v hv ⟨a, t⟩

theorem allocatedPhysicalLongIdeal_cover_support (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (v : output → ℝ) (hv : allocatedPhysicalLongIdeal B U b hR S rowSets δ v ≠ 0)
    (a : {a // ¬grid a}) (t : rowTypes a.val.1) :
    |v ⟨a, t⟩| ≤ allocatedIdealCoverSupport (G := G) B rowSets a.val.1 * R a.val.1 :=
  (allocatedPhysicalLongIdeal_relative_support B U b hR S rowSets δ hδ hδ1 v hv a t).trans
    (mul_le_mul_of_nonneg_right (allocatedIdealCoverSupport_ideal B rowSets a.val.1)
      (hR a.val.1).le)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

noncomputable def allocatedIdealProfileLog {A : Type*} [Semiring A] (m : ℕ) (p e : A) : A :=
  allocatedComparisonDimension m p * (p + e)

theorem allocatedIdealProfileLog_nonneg (m : ℕ) {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) :
    0 ≤ allocatedIdealProfileLog m p e :=
  mul_nonneg (allocatedComparisonDimension_bounds m hp).1 (add_nonneg hp he)

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "rowTypes" => (fun j => {t : Finset α // t ∈ rowSets j})
local notation "output" => (Σ a : {a // ¬grid a}, rowTypes (Sigma.fst (Subtype.val a)))

theorem allocatedPhysicalLongIdeal_exp_bound {D p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e)
    (hcard : (Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) : ℝ) ≤ D)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδe : (δ : ℝ)⁻¹ ≤ Real.exp e) (v : output → ℝ) :
    |allocatedPhysicalLongIdeal B U b hR S rowSets δ v| ≤ Real.exp (D * (p + e)) := by
  have hc : Fintype.card output ≤ Fintype.card (Σ a : LayerSamplerAxis I n, rowTypes a.1) := by
    apply Fintype.card_le_of_injective (fun q : output => ⟨q.1.val, q.2⟩)
    rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨b, hb⟩, t⟩ h
    cases h
    rfl
  exact physicalActiveProfileIdeal_exp_bound (G × Option α) (layerSamplerDegree I n) grid
    (fun a => (Subtype.val : rowTypes a.val.1 → Finset α))
    (fun a => R a.1) (fun a => hR a.1) hp he ((Nat.cast_le.mpr hc).trans hcard)
    (fun a => hRi a.1) δ hδ hδe v

theorem allocatedPhysicalLongIdeal_primitive_bound {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e)
    (hdim : Fintype.card α ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδe : (δ : ℝ)⁻¹ ≤ Real.exp e) (v : output → ℝ) :
    |allocatedPhysicalLongIdeal B U b hR S rowSets δ v| ≤ Real.exp (allocatedIdealProfileLog m p e) := by
  have hd := allocatedComparisonDimensions_of_primitive B
    (fun j => (Subtype.val : rowTypes j → Finset α)) hdim
    (fun _ => Subtype.val_injective) hp hvars hI hn
  exact allocatedPhysicalLongIdeal_exp_bound B U b hR S rowSets hp he hd.outputs hRi δ hδ hδe v

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedIdealCoverRadiusBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

theorem allocatedIdealCoverSupport_le_exp {P : ℝ} (hP : 0 ≤ P) (j : Fin m)
    (hA : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ Real.exp P)
    (hI : partitionedIdealRadius α m + 1 ≤ Real.exp P)
    (hn : (n j : ℝ) ≤ Real.exp P)
    (hW : ∀ i : Fin (n j), allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1 ≤ Real.exp P) :
    allocatedIdealCoverSupport (G := G) B rowSets j ≤ Real.exp (2 * P + 2) := by
  have hs : (∑ i : Fin (n j), (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1)) ≤
      Real.exp (2 * P) := by
    calc
      _ ≤ ∑ _i : Fin (n j), Real.exp P := Finset.sum_le_sum (fun i _ => hW i)
      _ = (n j : ℝ) * Real.exp P := by simp
      _ ≤ Real.exp P * Real.exp P := mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hp : Real.exp P ≤ Real.exp (2 * P) := Real.exp_le_exp.mpr (by linarith)
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  unfold allocatedIdealCoverSupport
  calc
    _ ≤ Real.exp P + Real.exp P + Real.exp (2 * P) := add_le_add (add_le_add hA hI) hs
    _ ≤ 3 * Real.exp (2 * P) := by linarith
    _ ≤ Real.exp 2 * Real.exp (2 * P) := mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem allocatedIdealCoverRadius_inv_le_exp {P : ℝ} (hP : 0 ≤ P)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (j : Fin m)
    (hA : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ Real.exp P)
    (hI : partitionedIdealRadius α m + 1 ≤ Real.exp P)
    (hn : (n j : ℝ) ≤ Real.exp P)
    (hW : ∀ i : Fin (n j), allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1 ≤ Real.exp P)
    (hr : ((rowSets j).card : ℝ) ≤ Real.exp P)
    (hd : (Fintype.card (I j) : ℝ) ≤ Real.exp P) (hCP : C j ≤ Real.exp P) :
    (allocatedIdealCoverRadius (G := G) B rowSets C j)⁻¹ ≤ Real.exp (8 * P + 14) := by
  have hp : Real.exp P ≤ Real.exp (2 * P + 2) := Real.exp_le_exp.mpr (by linarith)
  have h := finiteRowChartRadius_inv_le_exp (rowSets j).card (Fintype.card (I j))
    (hC j) (allocatedIdealCoverSupport_nonneg B rowSets j) (by positivity : 0 ≤ 2 * P + 2)
    (hr.trans hp) (hd.trans hp) (hCP.trans hp)
    (allocatedIdealCoverSupport_le_exp B rowSets hP j hA hI hn hW)
  have he : 4 * (2 * P + 2) + 6 = 8 * P + 14 := by ring
  simpa only [allocatedIdealCoverRadius, he] using h

theorem allocatedIdealCoverRadius_le_one (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (j : Fin m) :
    allocatedIdealCoverRadius (G := G) B rowSets C j ≤ 1 := by
  have ht := allocatedIdealCoverSupport_nonneg (G := G) B rowSets j
  have hc := hC j
  unfold allocatedIdealCoverRadius finiteRowChartRadius
  apply (div_le_one (by positivity)).mpr
  calc
    (1 : ℝ) ≤ 4 * 1 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> linarith [hC j]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedInactiveSupportBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem two_mul_add_three_exp_bound {x P : ℝ} (hP : 0 ≤ P) (hx : x ≤ Real.exp P) :
    2 * x + 3 ≤ Real.exp (P + 4) := by
  have h1 := Real.one_le_exp_iff.mpr hP
  have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ 5 * Real.exp P := by linarith
    _ ≤ Real.exp 4 * Real.exp P := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem blockJetScaleBound_four_exp (q h b : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hq : (q : ℝ) ≤ D) (hh : (h : ℝ) ≤ D) (hb : (b : ℝ) ≤ D) :
    blockJetScaleBound q h b 4 ≤ Real.exp (D ^ 2 + 2 * D + 4) := by
  have hbexp : (b : ℝ) ≤ Real.exp D := hb.trans (by linarith [Real.add_one_le_exp D])
  have hqexp : ((q + 1 : ℕ) : ℝ) ≤ Real.exp D := by
    push_cast
    linarith [Real.add_one_le_exp D]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpowtwo : (2 : ℝ) ^ h ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo (by norm_num) h hh
  have hpowq := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg (q + 1)) hqexp hD h hh
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  unfold blockJetScaleBound
  calc
    _ ≤ Real.exp D * Real.exp D * Real.exp (D * D) * Real.exp 4 := by
      gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

namespace VectorPolynomial

def allocatedNaturalSupportLog {A : Type*} [Semiring A] (D : A) : A := D ^ 2 + 3 * D + 7

def allocatedNaturalSiteLog {A : Type*} [Semiring A] (D : A) : A := D ^ 2 + 4 * D + 8

def allocatedSiteCoefficientLog {A : Type*} [Semiring A] (D : A) : A := D ^ 2 + 5 * D + 8

theorem allocatedNaturalSupportLog_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ allocatedNaturalSupportLog D := by unfold allocatedNaturalSupportLog; positivity

theorem allocatedNaturalSiteLog_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ allocatedNaturalSiteLog D := by unfold allocatedNaturalSiteLog; positivity

theorem allocatedSiteCoefficientLog_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ allocatedSiteCoefficientLog D := by unfold allocatedSiteCoefficientLog; positivity

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)

include h

theorem allocatedIntegerBlock_card_le (j : Fin m) (i : Fin (n j)) :
    (Fintype.card (B ⟨j, Sum.inr i⟩) : ℝ) ≤ D := by
  have hs : ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (h.coefficients j)
  simpa only [layerIntegerPrincipalSlots_card] using hs

theorem allocatedGridTorusFactor_exp_bound (j : Fin m) (i : Fin (n j)) :
    (allocatedGridTorusFactor B α ⟨j, i⟩ : ℝ) ≤ Real.exp (D ^ 2 + 2 * D + 8) := by
  have hb := blockJetScaleBound_four_exp (Fintype.card α) (j.val + 1)
    (Fintype.card (B ⟨j, Sum.inr i⟩)) h.nonneg h.cube (h.layer_degree B j)
    (allocatedIntegerBlock_card_le B rowSets h j i)
  have ht := (blockTorusFactor_upper (Fintype.card α) (j.val + 1)
    (Fintype.card (B ⟨j, Sum.inr i⟩)) (by norm_num : (0 : ℝ) ≤ 4)).trans
      (two_mul_add_three_exp_bound (by have hD := h.nonneg; positivity) hb)
  calc
    _ = (blockTorusFactor (Fintype.card α) (j.val + 1)
        (Fintype.card (B ⟨j, Sum.inr i⟩)) 4 : ℝ) := rfl
    _ ≤ Real.exp (D ^ 2 + 2 * D + 4 + 4) := ht
    _ = _ := by congr 1; ring

theorem allocatedNaturalSupportRadius_exp_bound (j : Fin m) (i : Fin (n j)) :
    allocatedNaturalSupportRadius (G := G) B α j i ≤ Real.exp (allocatedNaturalSupportLog D) := by
  have hb := allocatedIntegerBlock_card_le B rowSets h j i
  have hs : ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ D := by
    simpa only [layerIntegerPrincipalSlots_card] using hb
  have hblock := blockJetScaleBound_four_exp (Fintype.card α) (j.val + 1)
    (Fintype.card (B ⟨j, Sum.inr i⟩)) h.nonneg h.cube (h.layer_degree B j) hb
  have hD := h.nonneg
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hc : allocatedNaturalConstantRadius (G := G) B j i ≤ Real.exp (D + 1) := by
    unfold allocatedNaturalConstantRadius
    calc
      _ ≤ Real.exp 1 * Real.exp D := mul_le_mul htwo
        (by linarith [Real.add_one_le_exp D]) (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  have ha := add_le_exp_add_one (by positivity : 0 ≤ D ^ 2 + 2 * D + 4)
    (by norm_num : (0 : ℝ) ≤ 0) hblock (by norm_num : (1 / 4 : ℝ) ≤ Real.exp 0)
  have ht := add_le_exp_add_one (by positivity : 0 ≤ (D ^ 2 + 2 * D + 4) + 0 + 1)
    (by positivity : 0 ≤ D + 1) ha hc
  exact ht.trans_eq (by
    congr 1
    unfold allocatedNaturalSupportLog
    ring)

theorem allocatedNaturalSiteRadius_exp_bound (j : Fin m) (i : Fin (n j)) :
    allocatedNaturalSiteRadius (G := G) B j i (rowSets j) + 1 / 4 ≤
      Real.exp (allocatedNaturalSiteLog D) := by
  have hD := h.nonneg
  have hrow : ((rowSets j).card : ℝ) ≤ D := by
    simpa only [Fintype.card_coe] using h.rows j
  have hr : ((rowSets j).card : ℝ) ≤ Real.exp D :=
    hrow.trans (show D ≤ Real.exp D by linarith [Real.add_one_le_exp D])
  have hs := allocatedNaturalSupportRadius_exp_bound B rowSets h j i
  have hm : allocatedNaturalSiteRadius (G := G) B j i (rowSets j) ≤
      Real.exp (D + allocatedNaturalSupportLog D) := by
    unfold allocatedNaturalSiteRadius
    exact (mul_le_mul hr hs (allocatedNaturalSupportRadius_nonneg B α j i)
      (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  have ht := add_le_exp_add_one (add_nonneg hD (allocatedNaturalSupportLog_nonneg hD))
    (by norm_num : (0 : ℝ) ≤ 0) hm (by norm_num : (1 / 4 : ℝ) ≤ Real.exp 0)
  exact ht.trans_eq (by
    congr 1
    unfold allocatedNaturalSiteLog allocatedNaturalSupportLog
    ring)

theorem allocatedSiteCoefficientRadius_exp_bound (a : Σ j : Fin m, Fin (n j)) :
    allocatedSiteCoefficientRadius (G := G) B rowSets a ≤ Real.exp (allocatedSiteCoefficientLog D) := by
  have hD := h.nonneg
  have hs := allocatedNaturalSupportRadius_exp_bound B rowSets h a.1 a.2
  have ht := allocatedNaturalSiteRadius_exp_bound B rowSets h a.1 a.2
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ (a.1.val + 1) ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (a.1.val + 1) (h.layer_degree B a.1)
  unfold allocatedSiteCoefficientRadius
  refine max_le (hs.trans (Real.exp_le_exp.mpr ?_)) ?_
  · unfold allocatedNaturalSupportLog allocatedSiteCoefficientLog
    linarith
  · have hh := (mul_le_mul hp ht
      (by have hn := allocatedNaturalSiteRadius_nonneg (G := G) B a.1 a.2 (rowSets a.1); positivity)
      (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
    exact hh.trans_eq (by
      congr 1
      unfold allocatedSiteCoefficientLog allocatedNaturalSiteLog
      ring)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

def allocatedInactiveSupportLog {A : Type*} [Semiring A] (D : A) : A := D ^ 2 + 4 * D + 9

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

noncomputable def allocatedInactiveLongRadius (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  (rowSets a.1).card * (blockJetScaleBound (Fintype.card α) (a.1.val + 1)
    (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 1 + allocatedNaturalConstantRadius (G := G) B a.1 a.2)

noncomputable def allocatedInactiveShortRadius (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  (rowSets a.1).card *
    ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (a.1.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (a.1.val + 1)) *
      (8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B a.1 a.2) : ℝ) + 1)))

noncomputable def allocatedInactiveSiteRadius (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  max (allocatedInactiveLongRadius (G := G) B rowSets a)
    (allocatedInactiveShortRadius (G := G) B rowSets a) + 1 / 4

omit [Fintype G] [∀ j, Fintype (I j)] in
theorem allocatedInactiveLongRadius_le_natural (a : Σ j : Fin m, Fin (n j)) :
    allocatedInactiveLongRadius (G := G) B rowSets a ≤
      allocatedNaturalSiteRadius (G := G) B a.1 a.2 (rowSets a.1) := by
  have h14 : blockJetScaleBound (Fintype.card α) (a.1.val + 1)
      (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 1 ≤
      blockJetScaleBound (Fintype.card α) (a.1.val + 1)
        (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 4 := by
    unfold blockJetScaleBound
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  unfold allocatedInactiveLongRadius allocatedNaturalSiteRadius allocatedNaturalSupportRadius
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [h14]

variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)

include h

theorem allocatedInactiveShortRadius_exp_bound (a : Σ j : Fin m, Fin (n j)) :
    allocatedInactiveShortRadius (G := G) B rowSets a ≤ Real.exp (D ^ 2 + 4 * D + 8) := by
  have hD := h.nonneg
  have hrow : ((rowSets a.1).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using h.rows a.1
  have hrowexp : ((rowSets a.1).card : ℝ) ≤ Real.exp D :=
    hrow.trans (by linarith [Real.add_one_le_exp D])
  have hslots : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      (a.1.val + 1)) : ℝ) ≤ Real.exp D :=
    (h.coefficients a.1).trans (by linarith [Real.add_one_le_exp D])
  have hprincipal : ((Finset.card (layerIntegerPrincipalSlots (G := G) B a.1 a.2) : ℝ) + 1) ≤
      Real.exp D := by
    have hb := allocatedIntegerBlock_card_le B rowSets h a.1 a.2
    rw [layerIntegerPrincipalSlots_card]
    linarith [Real.add_one_le_exp D]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have htwoc : (2 : ℝ) ^ Fintype.card α ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (Fintype.card α) h.cube
  have hc : (Fintype.card α : ℝ) + 1 ≤ Real.exp D := by
    have hc' := h.cube
    linarith [Real.add_one_le_exp D]
  have hcpow := pow_le_exp_mul_of_le_exp (by positivity) hc hD (a.1.val + 1) (h.layer_degree B a.1)
  have height : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hconstant := (mul_le_mul height hprincipal (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  unfold allocatedInactiveShortRadius
  calc
    _ ≤ Real.exp D * (Real.exp D * (Real.exp D * Real.exp (D * D)) * Real.exp (8 + D)) := by
      gcongr
    _ = _ := by
      simp only [← Real.exp_add]
      congr 1
      ring

theorem allocatedInactiveSiteRadius_exp_bound (a : Σ j : Fin m, Fin (n j)) :
    allocatedInactiveSiteRadius (G := G) B rowSets a ≤ Real.exp (allocatedInactiveSupportLog D) := by
  have hD := h.nonneg
  have hlong := (add_le_add (allocatedInactiveLongRadius_le_natural B rowSets a)
    (le_refl (1 / 4 : ℝ))).trans (allocatedNaturalSiteRadius_exp_bound B rowSets h a.1 a.2)
  have hlong' : allocatedInactiveLongRadius (G := G) B rowSets a + 1 / 4 ≤
      Real.exp (allocatedInactiveSupportLog D) := hlong.trans (Real.exp_le_exp.mpr (by
        unfold allocatedNaturalSiteLog allocatedInactiveSupportLog
        linarith))
  have hshort := add_le_exp_add_one (by positivity : 0 ≤ D ^ 2 + 4 * D + 8)
    (le_refl (0 : ℝ)) (allocatedInactiveShortRadius_exp_bound B rowSets h a)
    (by norm_num : (1 / 4 : ℝ) ≤ Real.exp 0)
  have hshort' : allocatedInactiveShortRadius (G := G) B rowSets a + 1 / 4 ≤
      Real.exp (allocatedInactiveSupportLog D) :=
    hshort.trans_eq (by unfold allocatedInactiveSupportLog; congr 1; ring)
  rcases le_total (allocatedInactiveLongRadius (G := G) B rowSets a)
    (allocatedInactiveShortRadius (G := G) B rowSets a) with hls | hsl
  · simpa only [allocatedInactiveSiteRadius, max_eq_right hls] using hshort'
  · simpa only [allocatedInactiveSiteRadius, max_eq_left hsl] using hlong'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.OneCubeSlicedSourceLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {D : Type*} [Fintype D] {B : D → Type*} [∀ d, Fintype (B d)]
variable (h : D → ℕ) (P : D → Prop) [DecidablePred P]

noncomputable def oneCubeEndpointReindex : OneCubeActiveEndpoint (B := B) h P ≃
    Fin 2 × PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) where
  toFun j := (finTwoEquiv.symm j.1.1, ⟨j.1.2, j.2⟩)
  invFun j := ⟨(finTwoEquiv j.1, j.2.1), j.2.2⟩
  left_inv j := by rcases j with ⟨⟨β, d⟩, b, i⟩; simp
  right_inv j := by rcases j with ⟨β, d, b, i⟩; simp

theorem oneCubeEndpointBox_pair_law :
    (unitBoxMeasure (OneCubeActiveEndpoint (B := B) h P)).map
      (fun x => ((fun j => x ⟨(false, j.1), j.2⟩), (fun j => x ⟨(true, j.1), j.2⟩))) =
    (unitBoxMeasure (PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val))).prod
      (unitBoxMeasure (PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val))) := by
  have h₁ := unitBoxMeasure_reindex (oneCubeEndpointReindex (B := B) h P)
  have h₂ := unitBoxMeasure_curry (Fin 2)
    (PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val))
  have h₃ := measurePreserving_finTwoArrow
    (unitBoxMeasure (PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)))
  exact (h₃.comp (h₂.comp h₁)).map_eq

def scalarOneCubeFromEndpoints {I : Type*} (p : (I → ℝ) × (I → ℝ)) (j : I) : Option (Fin 1) → ℝ
  | none => p.1 j
  | some _ => p.2 j - p.1 j

theorem scalarOneCubeFromEndpoints_law (I : Type*) [Fintype I] :
    ((unitBoxMeasure I).prod (unitBoxMeasure I)).map scalarOneCubeFromEndpoints =
      scalarCubeProductMeasure I (Fin 1) := by
  have hi : Measurable (scalarOneCubeFromEndpoints (I := I)) := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    cases i <;> dsimp only [scalarOneCubeFromEndpoints] <;> fun_prop
  have he : Measurable (fun a : I → Option (Fin 1) → ℝ =>
      ((fun j => a j none), (fun j => a j none + a j (some 0)))) := by fun_prop
  rw [← scalarOneCube_product_endpoints I, Measure.map_map hi he]
  have hid : scalarOneCubeFromEndpoints ∘ (fun a : I → Option (Fin 1) → ℝ =>
      ((fun j => a j none), (fun j => a j none + a j (some 0)))) = id := by
    funext x j i
    cases i with
    | none => rfl
    | some i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [scalarOneCubeFromEndpoints]
  rw [hid, Measure.map_id]

def oneCubeJointShiftScale
    (lower width : ∀ d : {d // ¬P d}, B d.val × Fin (h d.val) → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := h) (α := Fin 1) (fun d => ¬P d) → ℝ)
    (j : PrincipalAxisParameter (B := B) (h := h) (α := Fin 1) (fun d => ¬P d)) : ℝ :=
  match j.2.2.2 with
  | none => lower j.1 (j.2.1, j.2.2.1) + width j.1 (j.2.1, j.2.2.1) * x j
  | some _ => width j.1 (j.2.1, j.2.2.1) * x j

omit [Fintype D] [∀ index, Fintype (B index)] [DecidablePred P] in
theorem oneCubeSlicedParameter_measurable
    [Fintype D] [∀ index, Fintype (B index)] [DecidablePred P]
    (lower width : ∀ d : {d // ¬P d}, B d.val × Fin (h d.val) → ℝ) :
    Measurable (oneCubeSlicedParameter h P lower width) := by
  apply Measurable.of_eval
  intro j
  unfold oneCubeSlicedParameter
  split <;> fun_prop

theorem oneCubeSlicedParameter_source_law
    (lower width : ∀ d : {d // ¬P d}, B d.val × Fin (h d.val) → ℝ) :
    (unitBoxMeasure (OneCubeActiveEndpoint (B := B) h P)).map (oneCubeSlicedParameter h P lower width) =
      (jointBooleanSource (B := fun d : {d // ¬P d} => B d.val) (α := Fin 1) (fun d => h d.val)).map
        (oneCubeJointShiftScale h P lower width) := by
  let pair : (OneCubeActiveEndpoint (B := B) h P → ℝ) →
      ((PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) → ℝ) ×
        (PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) → ℝ)) :=
    fun x => ((fun j => x ⟨(false, j.1), j.2⟩), (fun j => x ⟨(true, j.1), j.2⟩))
  let F := principalTupleFlatten (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) (Fin 1)
  have hp : Measurable pair := by fun_prop
  have hi : Measurable (scalarOneCubeFromEndpoints
      (I := PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val))) := by
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro i
    cases i <;> dsimp only [scalarOneCubeFromEndpoints] <;> fun_prop
  have hs : Measurable (oneCubeJointShiftScale h P lower width) := by
    apply Measurable.of_eval
    intro j
    unfold oneCubeJointShiftScale
    split <;> fun_prop
  rw [jointBooleanSource_eq_principalTuple_map, ← scalarOneCubeFromEndpoints_law,
    ← oneCubeEndpointBox_pair_law h P]
  rw [Measure.map_map hi hp, Measure.map_map F.continuous.measurable (hi.comp hp),
    Measure.map_map hs (F.continuous.measurable.comp (hi.comp hp))]
  congr 1
  funext x j
  rcases j with ⟨d, b, i, r⟩
  cases r <;> rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedEndpointComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "Output" => (Σ _e : Row, Unit)
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))
local notation "extra" => (fun g a => (g, a) : G → Option (Fin 1) → G × Option (Fin 1))

noncomputable def allocatedSlicedOneCubeIdeal
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (r : Coeff → ℝ) (y : Endpoint → ℝ) (o : Output) : ℝ :=
  R o.1.2.val.1 *
    (jointSlicedProfileShift degree axis (fun _ => 1 / 4) (fun e j => r ⟨e.2, j⟩) o +
      jointSlicedPrincipal
        (jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B)) (fun e j => r ⟨e.2, j⟩))
        (fun e => lower e.2) (fun e => width e.2) y o)

variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

theorem allocatedSlicedOneCubeIdeal_measurable
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ) :
    Measurable (fun p : (Coeff → ℝ) × (Endpoint → ℝ) =>
      allocatedSlicedOneCubeIdeal B U basis S lower width p.1 p.2) := by
  let _ : ∀ axisIndex, DecidableEq (B axisIndex) := inferInstance
  unfold allocatedSlicedOneCubeIdeal jointSlicedProfileShift jointSlicedPrincipal sigmaAxisSampler
    principalSliceSingleton principalSliceValue jointSlicedProfilePrincipal
  fun_prop

theorem allocatedSlicedOneCubeEndpointMap_measurable
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ) :
    Measurable (fun p : (Coeff → ℝ) × (Endpoint → ℝ) =>
      allocatedSlicedOneCubeEndpointMap B U basis S x u lower width p.1 p.2) := by
  let _ : ∀ axisIndex, DecidableEq (B axisIndex) := inferInstance
  have hj := allocatedNormalizedLongJetMap_measurable B U basis S x u
    (O := fun _ => Finset (Fin 1)) (fun _ => id)
  have hinput : Measurable (fun p : (Coeff → ℝ) × (Endpoint → ℝ) =>
      (oneCubeSlicedParameter degree grid lower width p.2, p.1)) :=
    ((oneCubeSlicedParameter_measurable degree grid lower width).comp measurable_snd).prodMk measurable_fst
  have hjet := hj.comp hinput
  have hout := (oneCubeJointJetEndpoints_measurable grid).comp hjet
  exact hout

theorem allocatedSlicedOneCubeEndpointMap_test_law
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (r : Coeff → ℝ) (φ : (Output → ℝ) → ℝ) (hφ : Measurable φ) :
    mappedTest (unitBoxMeasure Endpoint)
        (allocatedSlicedOneCubeEndpointMap B U basis S x u lower width r) φ =
      mappedTest
        ((jointBooleanSource (B := fun a : {a // ¬grid a} => B a.val) (α := Fin 1)
          (fun a => degree a.val)).map (oneCubeJointShiftScale degree grid lower width))
        (fun y => oneCubeJointJetEndpoints grid (allocatedNormalizedLongJetMap B U basis S x u (fun _ => id) y r)) φ := by
  let _ : ∀ axisIndex, DecidableEq (B axisIndex) := inferInstance
  have hj := allocatedNormalizedLongJetMap_measurable B U basis S x u
    (O := fun _ => Finset (Fin 1)) (fun _ => id)
  have hr : Measurable (fun y : PrincipalAxisParameter (B := B) (h := degree) (α := Fin 1)
      (fun a => ¬grid a) → ℝ => allocatedNormalizedLongJetMap B U basis S x u (fun _ => id) y r) :=
    hj.comp (f := fun y => (y, r)) (measurable_id.prodMk measurable_const)
  have hm := (oneCubeJointJetEndpoints_measurable grid).comp hr
  rw [← oneCubeSlicedParameter_source_law degree grid lower width]
  symm
  exact integral_map (oneCubeSlicedParameter_measurable degree grid lower width).aemeasurable
    (hφ.comp hm).aestronglyMeasurable

theorem allocatedSlicedProfileFrozenEndpoints_abs_le
    (hx : ∀ g, IntegerScalarCube S.value (fun j => (x g j : ℤ)))
    (hu : ∀ j, IntegerScalarCube (principalAxisLength grid (allocatedPrincipalSides B U basis S) j)
      (fun a => (u j a : ℤ))) :
    ∀ β k, |oneCubeProfileFrozenEndpoints degree grid extra
      (allocatedProfileFrozenNoise B U basis S x u) β k| ≤ 1 := by
  let _ : ∀ axisIndex, DecidableEq (B axisIndex) := inferInstance
  intro β k
  rcases k with g | ⟨d, b, v⟩
  · have hb := (integerScalarCube_iff_normalized S.positive _).mp (hx g) (oneCubeVertex β)
    change |scalarCubeValue (fun j => ((x g j : ℤ) : ℝ) / S.value) (oneCubeVertex β)| ≤ 1
    rw [abs_of_nonneg hb.1]
    exact hb.2.le
  · by_cases hd : grid d
    · have hb := (integerScalarCube_iff_normalized
        (allocatedPrincipalSides_pos B U basis S ⟨d, b, v⟩) _).mp
          (hu ⟨⟨d, hd⟩, b, v⟩) (oneCubeVertex β)
      have hb' : |scalarCubeValue
          (fun j => ((u ⟨⟨d, hd⟩, b, v⟩ j : ℤ) : ℝ) /
            allocatedPrincipalSides B U basis S ⟨d, b, v⟩) (oneCubeVertex β)| ≤ 1 := by
        rw [abs_of_nonneg hb.1]
        exact hb.2.le
      simpa only [oneCubeProfileFrozenEndpoints, allocatedProfileFrozenNoise, normalizedCubeTuple,
        partitionedPrincipalInput, hd, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr,
        principalTupleNormalized, principalTupleIntegers, principalAxisLength, scalarCubeValue] using hb'
    · simp only [oneCubeProfileFrozenEndpoints, allocatedProfileFrozenNoise, normalizedCubeTuple,
        partitionedPrincipalInput, hd, ↓reduceDIte, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
        abs_zero, zero_le_one]

theorem allocatedSlicedOneCubeEndpoint_comparison
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hfrozen : ∀ β k, |oneCubeProfileFrozenEndpoints degree grid extra
      (allocatedProfileFrozenNoise B U basis S x u) β k| ≤ 1)
    (b : ∀ a : {a // ¬grid a}, B a.val)
    {a δ η : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j l, δ ≤ width j (b j, l)) (hlower : ∀ j l, 0 ≤ lower j (b j, l))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    {t : ℝ} (ht : 0 < t) (hσ : ∀ j, |σ j| ≤ t)
    (hsmall : |t| * polynomialMassC2Budget (Fintype.card Endpoint) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Endpoint) (Fintype.card Row) m 1 a δ A η)
    (r : Coeff → ℝ) (hr : ∀ j, |r j| ≤ 1)
    (φ : (Output → ℝ) → ℝ) (hφ : Measurable φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    |mappedTest (unitBoxMeasure Endpoint) (allocatedSlicedOneCubeIdeal B U basis S lower width r) φ -
      mappedTest (unitBoxMeasure Endpoint)
        (allocatedSlicedOneCubeEndpointMap B U basis S x u lower width r) φ| ≤ η := by
  let z := allocatedSlicedEndpointNoise B U basis S x u t r
  let coeff := oneCubeProfileEndpointNoise degree grid z
  let ξ := oneCubeProfileSubstitution degree grid lower width (oneCubeProfileFrozenEndpoints degree grid extra z)
  have hz : ∀ j, |z j| ≤ 1 := profileNoiseWithActive_abs_le degree grid _ _
    (allocatedProfileFrozenNoise_abs_le B U basis S x u)
    (activeTailRescale_abs_le degree grid _ (allocatedTailRatio_abs_le ht hσ) r hr)
  have hcoeff : ∀ e j, |coeff e j| ≤ 1 := fun e j => hz (.inr ⟨e.2.val, j⟩)
  have hfrozen' : ∀ β k, |oneCubeProfileFrozenEndpoints degree grid extra z β k| ≤ 1 := hfrozen
  let Φ : (Output → ℝ) → ℝ := fun v => φ (fun o => R o.1.2.val.1 * v o)
  have hΦ : Measurable Φ := hφ.comp (Measurable.of_eval (fun o => measurable_const.mul (measurable_pi_apply o)))
  have hcomp := jointSlicedProfileValue_unit_comparison degree axis
    (fun _ => Nat.zero_lt_succ _) (fun e => Nat.succ_le_of_lt e.2.val.1.isLt)
    (fun _ => 1 / 4) coeff hcoeff ξ
    (oneCubeProfileSubstitution_degree degree grid lower width _)
    (oneCubeProfileSubstitution_mass degree grid lower width hwidth _ hfrozen')
    (fun e => lower e.2) (fun e => width e.2)
    (oneCubeProfileSubstitution_principal degree grid lower width _)
    (fun e => hwidth e.2) (fun e => b e.2) (fun e => ⟨0, Nat.zero_lt_succ _⟩)
    ha hδ hδone hη (fun e => hprincipal e.2) (fun e => hw e.2)
    (fun e j _ => hlower e.2 j) A hA t hsmall Φ hΦ (fun v => hφone _)
  have hc : jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B)) coeff =
      jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B)) (fun e j => r ⟨e.2, j⟩) := by
    funext e j
    simp only [jointSlicedProfilePrincipal, coeff, oneCubeProfileEndpointNoise, z,
      allocatedSlicedEndpointNoise, profileNoiseWithActive_active, activeTailRescale_principal]
  have hs : jointSlicedProfileShift degree axis (fun _ => 1 / 4) coeff =
      jointSlicedProfileShift degree axis (fun _ => 1 / 4) (fun e j => r ⟨e.2, j⟩) := by
    funext o
    simp only [jointSlicedProfileShift, coeff, oneCubeProfileEndpointNoise, z,
      allocatedSlicedEndpointNoise, profileNoiseWithActive_active, activeTailRescale_constant]
  rw [hc, hs] at hcomp
  have hmap (y : Endpoint → ℝ) : allocatedSlicedOneCubeEndpointMap B U basis S x u lower width r y =
      fun o => R o.1.2.val.1 * jointSlicedProfileValue degree axis (fun _ => 1 / 4)
        (unitProfilePrincipalSize (B := B)) (unitProfileTailSize (G := G) (B := B) degree) coeff ξ t y o := by
    rw [allocatedSlicedOneCubeEndpointMap_eq B U basis S x u lower width r ht.ne']
    exact jointSlicedProfileValue_unit_scale degree axis (fun a => R a.1) coeff ξ t y
  simp_rw [mappedTest, hmap]
  exact hcomp

theorem allocatedSlicedOneCubeEndpoint_average_comparison
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hx : ∀ g, IntegerScalarCube S.value (fun j => (x g j : ℤ)))
    (hu : ∀ j, IntegerScalarCube (principalAxisLength grid (allocatedPrincipalSides B U basis S) j)
      (fun a => (u j a : ℤ)))
    (b : ∀ a : {a // ¬grid a}, B a.val)
    {a δ η : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j l, δ ≤ width j (b j, l)) (hlower : ∀ j l, 0 ≤ lower j (b j, l))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    {t : ℝ} (ht : 0 < t) (hσ : ∀ j, |σ j| ≤ t)
    (hsmall : |t| * polynomialMassC2Budget (Fintype.card Endpoint) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Endpoint) (Fintype.card Row) m 1 a δ A η)
    (φ : (Coeff → ℝ) × (Output → ℝ) → ℝ) (hφ : Measurable φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    |(∫ p, φ (p.1, allocatedSlicedOneCubeIdeal B U basis S lower width p.1 p.2)
        ∂(unitCoefficientSource Coeff).prod (unitBoxMeasure Endpoint)) -
      ∫ p, φ (p.1, allocatedSlicedOneCubeEndpointMap B U basis S x u lower width p.1 p.2)
        ∂(unitCoefficientSource Coeff).prod (unitBoxMeasure Endpoint)| ≤ η := by
  apply product_image_comparison_of_ae_fiber_bounds (unitCoefficientSource Coeff) (unitBoxMeasure Endpoint)
    _ _ (allocatedSlicedOneCubeIdeal_measurable B U basis S lower width)
    (allocatedSlicedOneCubeEndpointMap_measurable B U basis S x u lower width) _ φ hφ hφone
  filter_upwards [unitCoefficientSource_abs_le Coeff] with r hr
  intro f hf hfbound
  exact allocatedSlicedOneCubeEndpoint_comparison B U basis S x u lower width hwidth
    (allocatedSlicedProfileFrozenEndpoints_abs_le B U basis S x u hx hu) b ha hδ hδone hη
    hprincipal hw hlower A hA ht hσ hsmall r hr f hf hfbound

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedSlicedIdealDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {D : Type*} [Fintype D] {B F : D → Type*}
variable [∀ d, Fintype (B d)] [∀ d, Fintype (F d)]
variable [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (F d)]
variable (hB : ∀ d, 4 ≤ Fintype.card (B d)) (i : ∀ d, F d)

noncomputable def jointSlicedPrincipalDensity (c : ∀ d, B d → ℝ)
    (lower width : ∀ d, B d × F d → ℝ) (shift : D → ℝ) : ((Σ _d : D, Unit) → ℝ) → ℝ :=
  sigmaAxisWeight (fun d (v : Unit → ℝ) => canonicalSlicedPrincipalDensity (hB d) (i d)
    (c d) (lower d) (width d) (v () - shift d))

theorem jointSlicedPrincipalDensity_image_probability
    (c : ∀ d, B d → ℝ) (lower width : ∀ d, B d × F d → ℝ) (shift : D → ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hc : ∀ d b, a ≤ |c d b|) (hw : ∀ d p, δ ≤ width d p) (hl : ∀ d p, 0 ≤ lower d p) :
    (unitBoxMeasure (Σ d, B d × F d)).map
      (fun x => (fun o : Σ _d : D, Unit => shift o.1) + jointSlicedPrincipal c lower width x) =
        realDensityMeasure volume (jointSlicedPrincipalDensity hB i c lower width shift) ∧
      (∀ y, 0 ≤ jointSlicedPrincipalDensity hB i c lower width shift y) ∧
      Integrable (jointSlicedPrincipalDensity hB i c lower width shift) ∧
      (∫ y, jointSlicedPrincipalDensity hB i c lower width shift y) = 1 := by
  have hs (d) := canonicalSlicedPrincipalDensity_law_bounds (hB d) (i d) (c d) (lower d) (width d)
    ha hδ (hc d) (hw d) (hl d)
  have hmass : (∫ y, jointSlicedPrincipalDensity hB i c lower width shift y) = 1 := by
    rw [jointSlicedPrincipalDensity, sigmaAxisWeight_integral]
    apply Finset.prod_eq_one
    intro d _
    rw [unit_lift_integral (fun y => canonicalSlicedPrincipalDensity (hB d) (i d)
      (c d) (lower d) (width d) (y - shift d)), integral_sub_right_eq_self]
    exact (hs d).2.2.2.2
  refine ⟨?_, sigmaAxisWeight_nonneg _ (fun d y => ((hs d).2.1 _).1),
    Integrable.of_integral_ne_zero (hmass.trans_ne one_ne_zero), hmass⟩
  exact scalarJoint_image_density (fun d => principalSliceValue (c d) (lower d) (width d))
    (fun d => principalSliceValue_measurable _ _ _)
    (fun d => canonicalSlicedPrincipalDensity (hB d) (i d) (c d) (lower d) (width d))
    (fun d => (hs d).2.2.2.1) (fun d y => ((hs d).2.1 y).1) (fun d => (hs d).2.2.2.2)
    (fun d => (hs d).1) shift

theorem jointSlicedPrincipalDensity_measurable_family
    {P : Type*} [MeasurableSpace P]
    (c : P → ∀ d, B d → ℝ) (lower width : P → ∀ d, B d × F d → ℝ) (shift : P → D → ℝ)
    (hc : ∀ d b, Measurable (fun p => c p d b))
    (hl : ∀ d j, Measurable (fun p => lower p d j))
    (hw : ∀ d j, Measurable (fun p => width p d j))
    (hs : ∀ d, Measurable (fun p => shift p d)) :
    Measurable (fun p : P × ((Σ _d : D, Unit) → ℝ) =>
      jointSlicedPrincipalDensity hB i (c p.1) (lower p.1) (width p.1) (shift p.1) p.2) := by
  let _ : ∀ index, DecidableEq (B index) := inferInstance
  unfold jointSlicedPrincipalDensity sigmaAxisWeight tensorCutoffWeight
  apply Finset.measurable_prod
  intro d _
  have hf := canonicalSlicedPrincipalDensity_measurable_family (hB d) (i d)
    (fun p => c p d) (fun p => lower p d) (fun p => width p d) (hc d) (hl d) (hw d)
  have harg : Measurable (fun p : P × ((Σ _d : D, Unit) → ℝ) =>
      (p.1, p.2 ⟨d, ()⟩ - shift p.1 d)) := measurable_fst.prodMk
    (((measurable_pi_apply (⟨d, ()⟩ : Σ _d : D, Unit)).comp measurable_snd).sub
      ((hs d).comp measurable_fst))
  have he := hf.comp harg
  exact he

theorem jointSlicedPrincipalDensity_coordinate_product
    (c : ∀ d, B d → ℝ) (lower width : ∀ d, B d × F d → ℝ) (shift : D → ℝ) :
    jointSlicedPrincipalDensity hB i c lower width shift =
      independentCoordinateDensity (fun o : Σ _d : D, Unit =>
        fun y => canonicalSlicedPrincipalDensity (hB o.1) (i o.1) (c o.1) (lower o.1) (width o.1)
          (y - shift o.1)) := by
  let _ : ∀ index, DecidableEq (B index) := inferInstance
  funext y
  simp [jointSlicedPrincipalDensity, sigmaAxisWeight, tensorCutoffWeight,
    independentCoordinateDensity, Fintype.prod_sigma, sigmaAxisCoordinates]

theorem jointSlicedPrincipalDensity_cap_lipschitz
    (c : ∀ d, B d → ℝ) (lower width : ∀ d, B d × F d → ℝ) (shift : D → ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hc : ∀ d b, a ≤ |c d b|) (hw : ∀ d p, δ ≤ width d p) (hl : ∀ d p, 0 ≤ lower d p) :
    let K := fun d => SlicedProductBlock.uniformCap {j : F d // j ≠ i d}
      (a * δ ^ (Fintype.card {j : F d // j ≠ i d} + 1)) (mul_pos ha (pow_pos hδ _))
    (∀ y, jointSlicedPrincipalDensity hB i c lower width shift y ∈ Set.Icc (0 : ℝ) (∏ d, K d)) ∧
      LipschitzWith ((∏ d, (K d + 1)) * ∑ d, K d * (2 * K d))
        (jointSlicedPrincipalDensity hB i c lower width shift) := by
  intro K
  have hd (d) := canonicalSlicedPrincipalDensity_law_bounds (hB d) (i d) (c d) (lower d) (width d)
    ha hδ (hc d) (hw d) (hl d)
  let f := fun (o : Σ _d : D, Unit) (y : ℝ) =>
    canonicalSlicedPrincipalDensity (hB o.1) (i o.1) (c o.1) (lower o.1) (width o.1) (y - shift o.1)
  have hcap (o : Σ _d : D, Unit) (y : ℝ) : f o y ∈ Set.Icc (0 : ℝ) (K o.1) := (hd o.1).2.1 _
  have hLip (o : Σ _d : D, Unit) : LipschitzWith (K o.1 * (2 * K o.1)) (f o) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he := ((hd o.1).2.2.1).dist_le_mul (x - shift o.1) (y - shift o.1)
    simpa only [dist_sub_right] using he
  rw [jointSlicedPrincipalDensity_coordinate_product]
  have hcap' := independentCoordinateDensity_cap f (fun o => (K o.1 : ℝ)) hcap
  have hLip' := independentCoordinateDensity_lipschitz f (fun o => K o.1) (fun o => K o.1 * (2 * K o.1)) hcap hLip
  constructor
  · simpa only [Fintype.prod_sigma, Fintype.prod_unique, NNReal.coe_prod] using hcap'
  · simpa only [Fintype.prod_sigma, Fintype.prod_unique, Fintype.sum_sigma, Fintype.sum_unique] using hLip'

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem allocatedAxisProfilePolynomial_principal_coeff
    (R σ : Fin m → ℝ) (a : LayerSamplerAxis I n)
    (r : SamplerCoefficientSlot G B (layerSamplerDegree I n) a → ℝ) (b : B a) :
    (allocatedAxisProfilePolynomial B R σ a r).coeff
        (canonicalPrincipalExponent (layerSamplerDegree I n) a b) =
      3 * principalProfileSize (R a.1) (Fintype.card (B a)) / 2 +
        principalProfileSize (R a.1) (Fintype.card (B a)) / 2 *
          r (principalCoefficientSlot (layerSamplerDegree I n) a b) := by
  rw [allocatedAxisProfilePolynomial_eq]
  change (monomialArrayPolynomial Subtype.val _).coeff
    (principalCoefficientSlot (layerSamplerDegree I n) a b).val = _
  rw [monomialArrayPolynomial_coeff Subtype.val Subtype.val_injective]
  have hp : principalCoefficientSlot (layerSamplerDegree I n) a b ∈
      principalCoefficientSlots (G := G) (layerSamplerDegree I n) a :=
    (mem_principalCoefficientSlots _ _ _).mpr ⟨b, rfl⟩
  have hz : principalCoefficientSlot (G := G) (layerSamplerDegree I n) a b ≠
      constantCoefficientSlot _ _ := by
    intro hz
    exact constantCoefficientSlot_not_principal (layerSamplerDegree I n) a
      (Nat.zero_lt_succ _) (hz ▸ hp)
  simp only [coefficientProfileCenter, coefficientProfileWidth, hp, hz, ite_true, ite_false]

theorem allocatedAxisProfilePolynomial_constant_coeff
    (R σ : Fin m → ℝ) (a : LayerSamplerAxis I n)
    (r : SamplerCoefficientSlot G B (layerSamplerDegree I n) a → ℝ) :
    (allocatedAxisProfilePolynomial B R σ a r).coeff 0 =
      R a.1 / 4 * r (constantCoefficientSlot _ _) := by
  rw [allocatedAxisProfilePolynomial_eq]
  change (monomialArrayPolynomial Subtype.val _).coeff
    (constantCoefficientSlot (LayerSamplerVariables G I n B) (layerSamplerDegree I n a)).val = _
  rw [monomialArrayPolynomial_coeff Subtype.val Subtype.val_injective]
  simp only [coefficientProfileCenter, coefficientProfileWidth,
    constantCoefficientSlot_not_principal (layerSamplerDegree I n) a (Nat.zero_lt_succ _),
    ite_false, ite_true, zero_add]

variable [∀ a, DecidableEq (B a)]
variable (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
variable (R σ : Fin m → ℝ)

local notation "degree" => layerSamplerDegree I n
local notation "Active" => {a // ¬P a}
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree P
local notation "Input" => (Σ a : {a : LayerSamplerAxis I n // ¬P a},
  B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)

noncomputable def allocatedFixedPathPrincipal
    (r : Coeff → ℝ) (a : Active) (b : B a.val) : ℝ :=
  (allocatedAxisProfilePolynomial B R σ a.val (fun e => r ⟨a, e⟩)).coeff
    (canonicalPrincipalExponent degree a.val b) / R a.val.1

noncomputable def allocatedFixedPathShift (r : Coeff → ℝ) (a : Active) : ℝ :=
  (allocatedAxisProfilePolynomial B R σ a.val (fun e => r ⟨a, e⟩)).coeff 0 / R a.val.1

omit [∀ a, DecidableEq (B a)] [DecidablePred P] in
theorem allocatedFixedPathPrincipal_eq (hR : ∀ j, R j ≠ 0) (r : Coeff → ℝ) :
    allocatedFixedPathPrincipal B P R σ r =
      jointSlicedProfilePrincipal degree Subtype.val (unitProfilePrincipalSize (B := B))
        (fun a e => r ⟨a, e⟩) := by
  funext a b
  rw [allocatedFixedPathPrincipal, allocatedAxisProfilePolynomial_principal_coeff]
  have hs : principalProfileSize (R a.val.1) (Fintype.card (B a.val)) =
      R a.val.1 * unitProfilePrincipalSize (B := B) a.val := by
    simpa only [unitProfilePrincipalSize, mul_one] using
      principalProfileSize_mul (R a.val.1) 1 (Fintype.card (B a.val))
  rw [hs]
  unfold jointSlicedProfilePrincipal
  field_simp [hR]

omit [∀ a, DecidableEq (B a)] [DecidablePred P] in
theorem allocatedFixedPathShift_eq (hR : ∀ j, R j ≠ 0) (r : Coeff → ℝ) :
    allocatedFixedPathShift B P R σ r =
      fun a => (1 / 4 : ℝ) * r ⟨a, constantCoefficientSlot _ _⟩ := by
  funext a
  rw [allocatedFixedPathShift, allocatedAxisProfilePolynomial_constant_coeff]
  field_simp [hR]

noncomputable def allocatedFixedPathLiftMap
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (r : Coeff → ℝ) (x : Input → ℝ) : Output → ℝ :=
  (fun o => allocatedFixedPathShift B P R σ r o.1) +
    jointSlicedPrincipal (allocatedFixedPathPrincipal B P R σ r) lower width x

noncomputable def allocatedFixedPathLiftDensity
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (r : Coeff → ℝ) : (Output → ℝ) → ℝ :=
  jointSlicedPrincipalDensity hB (fun _ => ⟨0, Nat.zero_lt_succ _⟩)
    (allocatedFixedPathPrincipal B P R σ r) lower width (allocatedFixedPathShift B P R σ r)

theorem allocatedFixedPathPrincipal_bounds (hR : ∀ j, R j ≠ 0)
    (r : Coeff → ℝ) (hr : ∀ e, |r e| ≤ 1) (a : Active) (b : B a.val) :
    unitProfilePrincipalSize (B := B) a.val ≤ |allocatedFixedPathPrincipal B P R σ r a b| ∧
      |allocatedFixedPathPrincipal B P R σ r a b| ≤ 2 * unitProfilePrincipalSize (B := B) a.val := by
  let _ : ∀ axisIndex, DecidableEq (B axisIndex) := inferInstance
  let _ : DecidablePred P := inferInstance
  rw [allocatedFixedPathPrincipal_eq B P R σ hR]
  exact jointSlicedProfilePrincipal_unit_bounds degree Subtype.val
    (fun a e => r ⟨a, e⟩) (fun _ _ => hr _) a b

theorem allocatedFixedPathLiftDensity_law_probability
    (hR : ∀ j, R j ≠ 0) (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : Active, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (r : Coeff → ℝ) (hr : ∀ e, |r e| ≤ 1) :
    (unitBoxMeasure Input).map (allocatedFixedPathLiftMap B P R σ lower width r) =
        realDensityMeasure volume (allocatedFixedPathLiftDensity B P R σ hB lower width r) ∧
      (∀ y, 0 ≤ allocatedFixedPathLiftDensity B P R σ hB lower width r y) ∧
      Integrable (allocatedFixedPathLiftDensity B P R σ hB lower width r) ∧
      (∫ y, allocatedFixedPathLiftDensity B P R σ hB lower width r y) = 1 := by
  exact jointSlicedPrincipalDensity_image_probability
    (D := Active) (B := fun j => B j.val) (F := fun j => Fin (degree j.val))
    hB (fun _ => ⟨0, Nat.zero_lt_succ _⟩)
    (allocatedFixedPathPrincipal B P R σ r) lower width
    (allocatedFixedPathShift B P R σ r) ha hδ
    (fun j b => (hprincipal j).trans
      (allocatedFixedPathPrincipal_bounds B P R σ hR r hr j b).1) hw hl

noncomputable def allocatedFixedPathLiftRowCap {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (j : Active) : ℝ≥0 :=
  SlicedProductBlock.uniformCap
    {k : Fin (degree j.val) // k ≠ ⟨0, Nat.zero_lt_succ _⟩}
    (a * δ ^ (Fintype.card {k : Fin (degree j.val) // k ≠ ⟨0, Nat.zero_lt_succ _⟩} + 1))
    (mul_pos ha (pow_pos hδ _))

theorem allocatedFixedPathLiftDensity_cap_lipschitz
    (hR : ∀ j, R j ≠ 0) (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : Active, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (r : Coeff → ℝ) (hr : ∀ e, |r e| ≤ 1) :
    let K := allocatedFixedPathLiftRowCap P ha hδ
    (∀ y, allocatedFixedPathLiftDensity B P R σ hB lower width r y ∈
      Set.Icc (0 : ℝ) (∏ j, K j)) ∧
      LipschitzWith ((∏ j, (K j + 1)) * ∑ j, K j * (2 * K j))
        (allocatedFixedPathLiftDensity B P R σ hB lower width r) := by
  exact jointSlicedPrincipalDensity_cap_lipschitz
    (D := Active) (B := fun j => B j.val) (F := fun j => Fin (degree j.val))
    hB (fun _ => ⟨0, Nat.zero_lt_succ _⟩)
    (allocatedFixedPathPrincipal B P R σ r) lower width
    (allocatedFixedPathShift B P R σ r) ha hδ
    (fun j b => (hprincipal j).trans
      (allocatedFixedPathPrincipal_bounds B P R σ hR r hr j b).1) hw hl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "Output" => (Σ _e : Row, Unit)
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))

noncomputable def allocatedSlicedNormalizedIdeal
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (r : Coeff → ℝ) (y : Endpoint → ℝ) : Output → ℝ :=
  jointSlicedProfileShift degree axis (fun _ => 1 / 4) (fun e j => r ⟨e.2, j⟩) +
    jointSlicedPrincipal
      (jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B)) (fun e j => r ⟨e.2, j⟩))
      (fun e => lower e.2) (fun e => width e.2) y

noncomputable def allocatedSlicedConditionalIdealDensity
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (r : Coeff → ℝ) : (Output → ℝ) → ℝ :=
  jointSlicedPrincipalDensity (fun e : Row => hB e.2) (fun _row => ⟨0, Nat.zero_lt_succ _⟩)
    (jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B)) (fun e j => r ⟨e.2, j⟩))
    (fun e => lower e.2) (fun e => width e.2) (fun e => (1 / 4 : ℝ) * r ⟨e.2, constantCoefficientSlot _ _⟩)

noncomputable def allocatedSlicedAveragedIdealDensity
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ) : (Output → ℝ) → ℝ :=
  densityMixture (unitCoefficientSource Coeff) (allocatedSlicedConditionalIdealDensity B U basis S hB lower width)

theorem allocatedSlicedNormalizedIdeal_measurable
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ) :
    Measurable (fun p : (Coeff → ℝ) × (Endpoint → ℝ) =>
      allocatedSlicedNormalizedIdeal B U basis S lower width p.1 p.2) := by
  let _ : ∀ axisIndex, DecidableEq (B axisIndex) := inferInstance
  unfold allocatedSlicedNormalizedIdeal jointSlicedProfileShift jointSlicedPrincipal sigmaAxisSampler
    principalSliceSingleton principalSliceValue jointSlicedProfilePrincipal
  fun_prop

theorem allocatedSlicedConditionalIdealDensity_measurable
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ) :
    Measurable (Function.uncurry (allocatedSlicedConditionalIdealDensity B U basis S hB lower width)) := by
  have hc (e : Row) (b : B e.2.val) : Measurable (fun r : Coeff → ℝ =>
      jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B))
        (fun e j => r ⟨e.2, j⟩) e b) := by
    unfold jointSlicedProfilePrincipal
    fun_prop
  have hm := jointSlicedPrincipalDensity_measurable_family (fun e : Row => hB e.2)
    (fun e => (⟨0, Nat.zero_lt_succ _⟩ : Fin (degree e.2.val)))
    (fun r : Coeff → ℝ => jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B))
      (fun e j => r ⟨e.2, j⟩))
    (fun (_ : Coeff → ℝ) e => lower e.2) (fun (_ : Coeff → ℝ) e => width e.2)
    (fun (r : Coeff → ℝ) e => (1 / 4 : ℝ) * r ⟨e.2, constantCoefficientSlot _ _⟩)
    hc (fun _ _ => measurable_const) (fun _ _ => measurable_const)
    (fun e => measurable_const.mul (measurable_pi_apply _))
  exact hm

theorem allocatedSlicedConditionalIdealDensity_law_probability
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (r : Coeff → ℝ) (hr : ∀ j, |r j| ≤ 1) :
    (unitBoxMeasure Endpoint).map (allocatedSlicedNormalizedIdeal B U basis S lower width r) =
        realDensityMeasure volume (allocatedSlicedConditionalIdealDensity B U basis S hB lower width r) ∧
      (∀ y, 0 ≤ allocatedSlicedConditionalIdealDensity B U basis S hB lower width r y) ∧
      Integrable (allocatedSlicedConditionalIdealDensity B U basis S hB lower width r) ∧
      (∫ y, allocatedSlicedConditionalIdealDensity B U basis S hB lower width r y) = 1 := by
  have hc (e : Row) (b : B e.2.val) : a ≤
      |jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B))
        (fun e j => r ⟨e.2, j⟩) e b| :=
    (hprincipal e.2).trans (jointSlicedProfilePrincipal_unit_bounds degree axis
      (fun e j => r ⟨e.2, j⟩) (fun e j => hr _) e b).1
  exact jointSlicedPrincipalDensity_image_probability (fun e : Row => hB e.2)
    (fun e => ⟨0, Nat.zero_lt_succ _⟩) _ (fun e => lower e.2) (fun e => width e.2)
    (fun e => (1 / 4 : ℝ) * r ⟨e.2, constantCoefficientSlot _ _⟩) ha hδ hc (fun e => hw e.2) (fun e => hl e.2)

theorem allocatedSlicedAveragedIdealDensity_law_probability
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p) :
    ((unitCoefficientSource Coeff).prod (unitBoxMeasure Endpoint)).map
        (fun p => allocatedSlicedNormalizedIdeal B U basis S lower width p.1 p.2) =
        realDensityMeasure volume (allocatedSlicedAveragedIdealDensity B U basis S hB lower width) ∧
      (∀ y, 0 ≤ allocatedSlicedAveragedIdealDensity B U basis S hB lower width y) ∧
      Integrable (allocatedSlicedAveragedIdealDensity B U basis S hB lower width) ∧
      (∫ y, allocatedSlicedAveragedIdealDensity B U basis S hB lower width y) = 1 := by
  have hcond := allocatedSlicedConditionalIdealDensity_law_probability B U basis S hB lower width ha hδ hprincipal hw hl
  have hprob : ∀ᵐ r ∂unitCoefficientSource Coeff,
      (∀ y, 0 ≤ allocatedSlicedConditionalIdealDensity B U basis S hB lower width r y) ∧
      Integrable (allocatedSlicedConditionalIdealDensity B U basis S hB lower width r) ∧
      (∫ y, allocatedSlicedConditionalIdealDensity B U basis S hB lower width r y) = 1 :=
    (unitCoefficientSource_abs_le Coeff).mono (fun r hr => (hcond r hr).2)
  have hlaw := (unitCoefficientSource_abs_le Coeff).mono (fun r hr => (hcond r hr).1)
  have hm := allocatedSlicedConditionalIdealDensity_measurable B U basis S hB lower width
  refine ⟨?_, densityMixture_probability_density _ volume _ hm hprob⟩
  exact densityMixture_image_law_of_ae _ _ volume _
    (allocatedSlicedNormalizedIdeal_measurable B U basis S lower width) _ hm hprob hlaw

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OneCubePrincipalSliceRiemann
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ)

noncomputable def principalProgressionSliceCenter (L : PrincipalTupleIndex B h → ℕ)
    (c : PrincipalTupleIndex B h → ℤ) : JointBlockParameter B h α → ℝ :=
  principalTupleFlatten B h α (fun j i => if i = none then (c j : ℝ) / L j else 0)

noncomputable def principalProgressionSliceWidth (L H step : PrincipalTupleIndex B h → ℕ) :
    JointBlockParameter B h α → ℝ :=
  principalTupleFlatten B h α (fun j _ => (step j : ℝ) * ((H j : ℝ) - 1) / L j)

omit [DecidableEq α] in
theorem principalProgressionSlice_parameters [DecidableEq α]
    (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ)) :
    ∀ i, 0 < principalProgressionSliceWidth (α := α) B h L H step i ∧
      δ / 2 ≤ |principalProgressionSliceWidth (α := α) B h L H step i| ∧
      |principalProgressionSliceCenter (α := α) B h L c i| +
        |principalProgressionSliceWidth (α := α) B h L H step i| ≤ 1 := by
  intro i
  let j : PrincipalTupleIndex B h := ⟨i.1, i.2.1, i.2.2.1⟩
  have hg := progression_slice_endpoint_geometry (c j) (hL j) (hstep j) (hH j) hδ
    (hsubset j) (hdense j)
  have hp : 0 < (step j : ℝ) * ((H j : ℝ) - 1) / L j := (half_pos hδ).trans_le hg.2.1
  refine ⟨hp, ?_, ?_⟩
  · change δ / 2 ≤ |(step j : ℝ) * ((H j : ℝ) - 1) / L j|
    rw [abs_of_pos hp]
    exact hg.2.1
  · change |if i.2.2.2 = none then (c j : ℝ) / L j else 0| +
      |(step j : ℝ) * ((H j : ℝ) - 1) / L j| ≤ 1
    split_ifs
    · exact hg.2.2.1
    · simpa only [abs_zero, zero_add] using
        (le_add_of_nonneg_left (abs_nonneg ((c j : ℝ) / L j))).trans hg.2.2.1

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

theorem progressionTuple_residue_riemann_on_box
    (L step H M : J → ℕ) (c : J → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : J → Option I → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant I * ((M j : ℝ) / H j) < volume.real (scalarCubeDomain I))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
    (φ : (J → Option I → ℝ) → ℝ) {K : ℝ≥0} {A : ℝ}
    (hφ : LipschitzOnWith K φ (Metric.closedBall 0 1)) (hA : 0 ≤ A)
    (hb : ∀ x ∈ Metric.closedBall 0 1, ‖φ x‖ ≤ A) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (fun j i =>
          ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (z j i : ℝ)) / L j)) -
      ∫ x, φ (affineCubeTuple (fun j => (c j : ℝ) / L j)
        (fun j => (step j : ℝ) * ((H j : ℝ) - 1) / L j) x) ∂scalarCubeProductMeasure J I| ≤
      (2 * A * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε := by
  obtain ⟨g, hg, heq, hgb⟩ := exists_real_lipschitz_extension_interval φ (Metric.closedBall 0 1)
    K hφ (-A) A (neg_le_self hA)
    (fun x hx => abs_le.mp (by simpa only [Real.norm_eq_abs] using hb x hx))
  have hHp (j) : 0 < H j := by have := hH j; omega
  let p := FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (H j) (M j)
    (hHp j) (modulus j) (residue j) (hm j) (hmM j) (hsize j))
  let F := fun (z : ∀ j, IntegerScalarCubeBox I (H j)) j i =>
    ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (z j i : ℝ)) / L j
  let lower := fun j => (c j : ℝ) / L j
  let width := fun j => (step j : ℝ) * ((H j : ℝ) - 1) / L j
  have hw (j) : |lower j| + |width j| ≤ 1 :=
    (progression_slice_endpoint_geometry (c j) (hL j) (hstep j) (hH j) hδ
      (hsubset j) (hdense j)).2.2.1
  have hd (z) (hz : 0 < p.weight z) : F z ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply progressionTuple_norm_le L step H c hH hw z
    intro j
    exact scalarCubeResidueWeights_cube_support I (H j) (M j) (hHp j) (modulus j) (residue j)
      (hm j) (hmM j) (hsize j) (z j)
      (FiniteProbabilityWeights.pi_weight_pos_component _ z hz j)
  have hmean : p.mean (φ ∘ F) = p.mean (g ∘ F) := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : p.weight z = 0
    · simp only [hz, zero_mul]
    · rw [Function.comp_apply, Function.comp_apply,
        heq (hd z (lt_of_le_of_ne (p.nonneg z) (Ne.symm hz)))]
  have hint : (∫ x, φ (affineCubeTuple lower width x) ∂scalarCubeProductMeasure J I) =
      ∫ x, g (affineCubeTuple lower width x) ∂scalarCubeProductMeasure J I := by
    apply integral_congr_ae
    filter_upwards [scalarCubeProductMeasure_ae_closedBall J I] with x hx
    apply heq
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact affineCubeTuple_norm_le lower width hw x hx
  change |p.mean (φ ∘ F) - ∫ x, φ (affineCubeTuple lower width x) ∂scalarCubeProductMeasure J I| ≤ _
  rw [hmean, hint]
  exact progressionTuple_residue_riemann L step H M c hL hstep hH hδ hsubset hdense
    modulus residue hm hmM hsize hsmall hε hmesh g hg hA
    (fun x => by simpa only [Real.norm_eq_abs] using abs_le.mpr (hgb x))

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators NNReal

theorem principalProgressionSlice_residue_riemann
    {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ)
    (L step H M : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : PrincipalTupleIndex B h → Option α → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card α + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ) / H j) < volume.real (scalarCubeDomain α))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
    (φ : (JointBlockParameter B h α → ℝ) → ℝ)
    {K : ℝ≥0} {A : ℝ}
    (hφ : LipschitzOnWith K φ (Metric.closedBall 0 1)) (hA : 0 ≤ A)
    (hb : ∀ x ∈ Metric.closedBall 0 1, ‖φ x‖ ≤ A) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (principalTupleFlatten B h α
          (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (z j i : ℝ)) / L j))) -
      ∫ x, φ (fun i => principalProgressionSliceCenter (α := α) B h L c i +
          principalProgressionSliceWidth (α := α) B h L H step i * x i)
        ∂jointBooleanSource h| ≤
      (2 * A * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε := by
  let F := principalTupleFlatten B h α
  have hF : Set.MapsTo F (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (principalTupleFlatten_norm_apply_le _ _ _ x).trans hx
  have hlip : LipschitzOnWith K (φ ∘ F) (Metric.closedBall 0 1) := by
    simpa only [mul_one] using hφ.comp
      (principalTupleFlatten_lipschitz _ _ _).lipschitzOnWith hF
  rw [jointBooleanSource_principalTuple_integral]
  change |(FiniteProbabilityWeights.pi _).mean _ -
    ∫ x, (φ ∘ F) (affineCubeTuple (fun j => (c j : ℝ) / L j)
      (fun j => (step j : ℝ) * ((H j : ℝ) - 1) / L j) x)
      ∂scalarCubeProductMeasure (PrincipalTupleIndex B h) α| ≤ _
  exact progressionTuple_residue_riemann_on_box L step H M c hL hstep hH hδ hsubset hdense
    modulus residue hm hmM hsize hsmall hε hmesh (φ ∘ F) hlip hA (fun x hx => hb _ (hF hx))

end Erdos3

end

section

namespace Erdos3
open MeasureTheory

variable {D : Type*} [Fintype D] {B : D → Type*} [∀ d, Fintype (B d)]
variable (h : D → ℕ) (P : D → Prop) [DecidablePred P]

theorem oneCubeSlicedParameter_tuple_integral
    (lower width : ∀ d : {d // ¬P d}, B d.val × Fin (h d.val) → ℝ)
    (φ : (PrincipalAxisParameter (B := B) (h := h) (α := Fin 1) (fun d => ¬P d) → ℝ) → ℝ)
    (hφ : Measurable φ) :
    (∫ x, φ (oneCubeSlicedParameter h P lower width x)
      ∂unitBoxMeasure (OneCubeActiveEndpoint (B := B) h P)) =
    ∫ x, φ (principalTupleFlatten (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) (Fin 1)
      (affineCubeTuple (fun j => lower j.1 j.2) (fun j => width j.1 j.2) x))
      ∂scalarCubeProductMeasure
        (PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)) (Fin 1) := by
  have hs : Measurable (oneCubeJointShiftScale h P lower width) := by
    apply Measurable.of_eval
    intro j
    unfold oneCubeJointShiftScale
    split <;> fun_prop
  rw [← integral_map (oneCubeSlicedParameter_measurable h P lower width).aemeasurable
    hφ.aestronglyMeasurable, oneCubeSlicedParameter_source_law,
    integral_map hs.aemeasurable hφ.aestronglyMeasurable,
    jointBooleanSource_principalTuple_integral]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  apply congrArg φ
  funext j
  rcases j with ⟨d, b, i, r⟩
  cases r <;> simp [oneCubeJointShiftScale, affineCubeTuple, principalTupleFlatten_apply]

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators NNReal

theorem oneCubePrincipalSlice_residue_riemann
    {D : Type*} [Fintype D] [DecidableEq D]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (L step H M : PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) → ℕ) (c : PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) → Option (Fin 1) → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card (Fin 1) + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant (Fin 1) * ((M j : ℝ) / H j) < volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
    (φ : (PrincipalAxisParameter (B := B) (h := h) (α := Fin 1) (fun d => ¬P d) → ℝ) → ℝ)
    (hφm : Measurable φ) {K : ℝ≥0} {A : ℝ}
    (hφ : LipschitzOnWith K φ (Metric.closedBall 0 1)) (hA : 0 ≤ A)
    (hb : ∀ x ∈ Metric.closedBall 0 1, ‖φ x‖ ≤ A) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights (Fin 1) (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (principalTupleFlatten (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) (Fin 1)
          (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (z j i : ℝ)) / L j))) -
      ∫ x, φ (oneCubeSlicedParameter h P
        (fun d p => (c ⟨d,p⟩ : ℝ) / L ⟨d,p⟩)
        (fun d p => (step ⟨d,p⟩ : ℝ) * ((H ⟨d,p⟩ : ℝ) - 1) / L ⟨d,p⟩) x)
        ∂unitBoxMeasure (OneCubeActiveEndpoint (B := B) h P)| ≤
      (2 * A * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε := by
  let F := principalTupleFlatten (fun d : {d // ¬P d} => B d.val) (fun d => h d.val) (Fin 1)
  have hF : Set.MapsTo F (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (principalTupleFlatten_norm_apply_le _ _ _ x).trans hx
  have hlip : LipschitzOnWith K (φ ∘ F) (Metric.closedBall 0 1) := by
    simpa only [mul_one] using hφ.comp
      (principalTupleFlatten_lipschitz _ _ _).lipschitzOnWith hF
  rw [oneCubeSlicedParameter_tuple_integral h P _ _ φ hφm]
  exact progressionTuple_residue_riemann_on_box L step H M c hL hstep hH hδ hsubset hdense
    modulus residue hm hmM hsize hsmall hε hmesh (φ ∘ F) hlip hA (fun x hx => hb _ (hF hx))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRelativeChildSliceGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "degree" => layerSamplerDegree I n
local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "Sample" => CoefficientSamplerArrays (K := vars) I n

noncomputable def allocatedSampleNormalizedCoefficients (sample : Sample) :
    (a : LayerSamplerAxis I n) → SamplerCoefficientSlot G B degree a → ℝ
  | ⟨j, .inl i⟩, e => (sample j).1 i e / allocatedContinuousProfileScales B U basis S j e
  | ⟨j, .inr i⟩, e => ((sample j).2 i e : ℝ) / allocatedIntegerProfileScales B U basis S j i e

noncomputable def allocatedSampleProfileNoise (sample : Sample) :
    (a : LayerSamplerAxis I n) → SamplerCoefficientSlot G B degree a → ℝ
  | ⟨j, .inl i⟩, e =>
    (allocatedSampleNormalizedCoefficients B U basis S sample ⟨j, .inl i⟩ e -
      allocatedContinuousProfileCenters B R j i e) / allocatedContinuousProfileWidths B R σ j i e
  | ⟨j, .inr i⟩, e =>
    (allocatedSampleNormalizedCoefficients B U basis S sample ⟨j, .inr i⟩ e -
      allocatedIntegerProfileCenters B R j i e) / allocatedIntegerProfileWidths B R σ j i e

include hR hσ in
theorem allocatedSampleProfileNoise_polynomial (sample : Sample) (a : LayerSamplerAxis I n) :
    allocatedAxisProfilePolynomial B R σ a (allocatedSampleProfileNoise B U basis S sample a) =
      monomialArrayPolynomial Subtype.val (allocatedSampleNormalizedCoefficients B U basis S sample a) := by
  rcases a with ⟨j, i⟩
  cases i with
  | inl i =>
    unfold allocatedAxisProfilePolynomial
    apply congrArg (monomialArrayPolynomial Subtype.val)
    funext e
    dsimp only [allocatedSampleProfileNoise]
    field_simp [(allocatedContinuousProfileWidths_pos B hR hσ j i e).ne']
    ring
  | inr i =>
    unfold allocatedAxisProfilePolynomial
    apply congrArg (monomialArrayPolynomial Subtype.val)
    funext e
    dsimp only [allocatedSampleProfileNoise]
    field_simp [(allocatedIntegerProfileWidths_pos B hR hσ j i e).ne']
    ring

noncomputable def allocatedSampleActiveProfileNoise (sample : Sample) :
    ActiveProfileCoefficientIndex G B degree grid → ℝ :=
  fun e => allocatedSampleProfileNoise B U basis S sample e.1.val e.2

theorem allocatedSampleActiveProfileNoise_measurable :
    Measurable (allocatedSampleActiveProfileNoise B U basis S) := by
  apply Measurable.of_eval
  rintro ⟨⟨⟨j, i⟩, ha⟩, e⟩
  cases i with
  | inl i =>
    simp only [allocatedSampleActiveProfileNoise, allocatedSampleProfileNoise,
      allocatedSampleNormalizedCoefficients]
    fun_prop
  | inr i =>
    simp only [allocatedSampleActiveProfileNoise, allocatedSampleProfileNoise,
      allocatedSampleNormalizedCoefficients]
    fun_prop

include hR hσ in
theorem allocatedFixedPathPrincipal_of_sample (sample : Sample)
    (a : {a // ¬grid a}) (b : B a.val) :
    allocatedFixedPathPrincipal B grid R σ (allocatedSampleActiveProfileNoise B U basis S sample) a b =
      allocatedSampleNormalizedCoefficients B U basis S sample a.val
        (principalCoefficientSlot degree a.val b) / R a.val.1 := by
  unfold allocatedFixedPathPrincipal
  change (allocatedAxisProfilePolynomial B R σ a.val
    (allocatedSampleProfileNoise B U basis S sample a.val)).coeff _ / _ = _
  rw [allocatedSampleProfileNoise_polynomial B U basis hR hσ S]
  change (monomialArrayPolynomial Subtype.val _).coeff
    (principalCoefficientSlot degree a.val b).val / _ = _
  rw [monomialArrayPolynomial_coeff Subtype.val Subtype.val_injective]

include hR hσ in
theorem allocatedFixedPathShift_of_sample (sample : Sample) (a : {a // ¬grid a}) :
    allocatedFixedPathShift B grid R σ (allocatedSampleActiveProfileNoise B U basis S sample) a =
      allocatedSampleNormalizedCoefficients B U basis S sample a.val
        (constantCoefficientSlot vars (degree a.val)) / R a.val.1 := by
  unfold allocatedFixedPathShift
  change (allocatedAxisProfilePolynomial B R σ a.val
    (allocatedSampleProfileNoise B U basis S sample a.val)).coeff _ / _ = _
  rw [allocatedSampleProfileNoise_polynomial B U basis hR hσ S]
  change (monomialArrayPolynomial Subtype.val _).coeff
    (constantCoefficientSlot vars (degree a.val)).val / _ = _
  rw [monomialArrayPolynomial_coeff Subtype.val Subtype.val_injective]

private theorem normalized_profile_noise_abs_le {c w x : ℝ} (hw : 0 < w)
    (hx : affineProbabilityProfile c w x ≠ 0) : |(x - c) / w| ≤ 1 := by
  rw [abs_div, abs_of_pos hw]
  apply (div_le_one hw).mpr
  have hs := affineProbabilityProfile_support c hw hx
  linarith

include hR hσ in
theorem allocatedSampleProfileNoise_continuous_bound (sample : Sample) (j : Fin m) (i : I j)
    (hs : affineProductProfile (allocatedLayerCenters B U basis S j i)
      (allocatedLayerWidths B U basis S j i) ((sample j).1 i) ≠ 0)
    (e : BoundedCoefficientExponent vars (j.val + 1)) :
    |allocatedSampleProfileNoise B U basis S sample ⟨j, .inl i⟩ e| ≤ 1 := by
  have he := (Finset.prod_ne_zero_iff.mp hs) e (Finset.mem_univ e)
  rw [allocatedLayerCenters_scale, allocatedLayerWidths_scale] at he
  have hscale := allocatedContinuousProfileScales_pos B U basis S j e
  have hwidth := allocatedContinuousProfileWidths_pos B hR hσ j i e
  have hb := affineProbabilityProfile_support _ (mul_pos hscale hwidth) he
  have hn : |(sample j).1 i e / allocatedContinuousProfileScales B U basis S j e -
      allocatedContinuousProfileCenters B R j i e| ≤
      allocatedContinuousProfileWidths B R σ j i e := by
    have heq : (sample j).1 i e / allocatedContinuousProfileScales B U basis S j e -
        allocatedContinuousProfileCenters B R j i e =
        ((sample j).1 i e - allocatedContinuousProfileScales B U basis S j e *
          allocatedContinuousProfileCenters B R j i e) / allocatedContinuousProfileScales B U basis S j e := by
      field_simp
    rw [heq, abs_div, abs_of_pos hscale]
    apply (div_le_iff₀ hscale).mpr
    nlinarith
  dsimp only [allocatedSampleProfileNoise, allocatedSampleNormalizedCoefficients]
  rw [abs_div, abs_of_pos hwidth]
  exact (div_le_one hwidth).mpr hn

include hR hσ in
theorem allocatedSampleProfileNoise_integer_bound (sample : Sample) (j : Fin m) (i : Fin (n j))
    (hσ1 : σ j ≤ 1) (henormous : S.value ^ (layerTailDegree m + 1) < basisAxisScale (basis j) i)
    (hs : ∀ e, (sample j).2 i e ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i e).support)
    (e : BoundedCoefficientExponent vars (j.val + 1)) :
    |allocatedSampleProfileNoise B U basis S sample ⟨j, .inr i⟩ e| ≤ 1 := by
  have hp := allocatedEnormousProfile_support_of_coordinate_support
    B U basis hR hσ S j i hσ1 henormous ((sample j).2 i) hs
  exact normalized_profile_noise_abs_le (allocatedIntegerProfileWidths_pos B hR hσ j i e)
    ((Finset.prod_ne_zero_iff.mp hp) e (Finset.mem_univ e))

include hR hσ in
theorem allocatedSampleActiveProfileNoise_abs_le (hσ1 : ∀ j, σ j ≤ 1) (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j) (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (e : ActiveProfileCoefficientIndex G B degree grid) :
    |allocatedSampleActiveProfileNoise B U basis S sample e| ≤ 1 := by
  rcases e with ⟨⟨⟨j, i⟩, ha⟩, e⟩
  have hrows := (mixedArraySupported_iff_rows _ _ _ (sample j)).mp (hs j)
  cases i with
  | inl i =>
    exact allocatedSampleProfileNoise_continuous_bound B U basis hR hσ S sample j i (hrows.1 i) e
  | inr i =>
    exact allocatedSampleProfileNoise_integer_bound B U basis hR hσ S sample j i
      (hσ1 j) (Nat.lt_of_not_ge ha) (hrows.2 i) e

include hR hσ in
theorem allocatedSampleActiveProfileNoise_ae_abs_le (hσ1 : ∀ j, σ j ≤ 1) :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
      ∀ e, |allocatedSampleActiveProfileNoise B U basis S sample e| ≤ 1 := by
  let μ := fun j => mixedScalarArrayLaw (allocatedLayerCenters B U basis S j)
    (allocatedLayerWidths B U basis S j) (allocatedLayerIntegerPMFs B U basis hR hσ S j)
  let : ∀ j, IsProbabilityMeasure (μ j) := fun j =>
    mixedScalarArrayLaw_probability _ _ (allocatedLayerWidths_pos B U basis hR hσ S j) _
  have hs : ∀ᵐ sample ∂Measure.pi μ, ∀ j,
      mixedArraySupported (allocatedLayerCenters B U basis S j)
        (allocatedLayerWidths B U basis S j)
        (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j) :=
    ae_all_iff.mpr (fun j => (Measure.quasiMeasurePreserving_eval μ j).ae
      (mixedScalarArrayLaw_support _ _ (allocatedLayerWidths_pos B U basis hR hσ S j) _))
  exact hs.mono (fun sample hs =>
    allocatedSampleActiveProfileNoise_abs_le B U basis hR hσ S hσ1 sample hs)

theorem allocatedSampleNormalizedCoefficients_continuous (sample : Sample) (j : Fin m) (i : I j)
    (e : BoundedCoefficientExponent vars (j.val + 1)) :
    allocatedSampleNormalizedCoefficients B U basis S sample ⟨j, .inl i⟩ e =
      (sample j).1 i e * monomialScale (layerSamplerBox B U basis S) e.val := by
  simp [allocatedSampleNormalizedCoefficients, allocatedContinuousProfileScales]

theorem allocatedSampleNormalizedCoefficients_integer (sample : Sample) (j : Fin m) (i : Fin (n j))
    (e : BoundedCoefficientExponent vars (j.val + 1)) :
    allocatedSampleNormalizedCoefficients B U basis S sample ⟨j, .inr i⟩ e =
      ((sample j).2 i e : ℝ) * monomialScale (layerSamplerBox B U basis S) e.val /
        (basisAxisScale (basis j) i : ℝ) := by
  simp only [allocatedSampleNormalizedCoefficients, allocatedIntegerProfileScales, div_div_eq_mul_div]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "Sample" => CoefficientSamplerArrays (K := vars) I n

include hR hσ in
theorem allocatedSampleProfileNoise_active_integer_coordinate_bound
    (sample : Sample) (j : Fin m) (i : Fin (n j))
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (e : BoundedCoefficientExponent vars (j.val + 1))
    (he : (sample j).2 i e ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i e).support) :
    |allocatedSampleProfileNoise B U basis S sample ⟨j, .inr i⟩ e| ≤ 1 := by
  have hb := integerPolynomialCoordinatePMF_active_profile_bound
    (P := layerIntegerPrincipalSlots B j i) (j₀ := constantCoefficientSlot _ _)
    (h := j.val + 1) (K := basisAxisScale (basis j) i) (L := S.value) (s := layerTailDegree m)
    (hh := Nat.zero_lt_succ _) (hK := basisAxisScale_pos (basis j) i) (hL := S.positive)
    (T := layerSamplerBox B U basis S)
    (hT := fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S v))
    (hTL := layerSamplerBox_le B U basis S) (e := Subtype.val)
    (he := fun d => d.property.trans (layerDegree_le_tailDegree j))
    (ρ := R j / 4)
    (γ := principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)
    (ε := tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent vars (j.val + 1))))
    (hρ := div_pos (hR j) (by norm_num)) (hγ := principalProfileSize_pos (hR j) _)
    (hε := tailProfileSize_pos (hR j) (hσ j) _)
    (hgap := S.gap j i) (hεL := S.width j)
    (hj₀ := layerIntegerPrincipalSlots_not_constant B j i) (he₀ := rfl)
    (hprincipal := layerSamplerSides_integer_principal B U basis R S.value j i)
    hactive e he
  have hb' : |allocatedSampleNormalizedCoefficients B U basis S sample ⟨j, .inr i⟩ e -
      allocatedIntegerProfileCenters B R j i e| ≤ allocatedIntegerProfileWidths B R σ j i e := by
    simpa only [allocatedSampleNormalizedCoefficients, allocatedIntegerProfileScales,
      allocatedIntegerProfileCenters, allocatedIntegerProfileWidths,
      div_div_eq_mul_div, div_mul_eq_mul_div] using hb
  have hw := allocatedIntegerProfileWidths_pos B hR hσ j i e
  change |(allocatedSampleNormalizedCoefficients B U basis S sample ⟨j, .inr i⟩ e -
    allocatedIntegerProfileCenters B R j i e) / allocatedIntegerProfileWidths B R σ j i e| ≤ 1
  rw [abs_div, abs_of_pos hw]
  exact (div_le_one hw).mpr hb'

include hR hσ in
theorem allocatedSampleProfileNoise_active_integer_bound
    (sample : Sample) (j : Fin m) (i : Fin (n j))
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (hs : ∀ e, (sample j).2 i e ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i e).support)
    (e : BoundedCoefficientExponent vars (j.val + 1)) :
    |allocatedSampleProfileNoise B U basis S sample ⟨j, .inr i⟩ e| ≤ 1 :=
  allocatedSampleProfileNoise_active_integer_coordinate_bound B U basis hR hσ S sample j i hactive e (hs e)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := vars) I n

def allocatedShortAxis (L : ℕ) : LayerSamplerAxis I n → Prop
  | ⟨_, .inl _⟩ => False
  | ⟨j, .inr i⟩ => basisAxisScale (basis j) i ≤ L ^ (j.val + 1)

noncomputable instance allocatedShortAxisDecidable (L : ℕ) :
    DecidablePred (allocatedShortAxis (I := I) U basis L) := Classical.decPred _

theorem allocatedPrincipalSides_long_of_not_short (a : LayerSamplerAxis I n)
    (ha : ¬allocatedShortAxis (I := I) U basis S.value a) (b : B a) (v : Fin (degree a)) :
    allocatedPrincipalSides B U basis S ⟨a, b, v⟩ = S.value := by
  rcases a with ⟨j, i⟩
  cases i with
  | inl i => rfl
  | inr i =>
    have hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i := Nat.lt_of_not_ge ha
    simp only [allocatedPrincipalSides, layerSamplerSides, heterogeneousSamplerSides,
      layerSamplerDenominators, Sum.elim_inr, layerSamplerDegree,
      integerAxisSideLength, hactive, ↓reduceIte]

variable (P : LayerSamplerAxis I n → Prop)

noncomputable def allocatedSampleRestrictedProfileNoise (sample : Sample) :
    ActiveProfileCoefficientIndex G B degree P → ℝ :=
  fun e => allocatedSampleProfileNoise B U basis S sample e.1.val e.2

theorem allocatedSampleRestrictedProfileNoise_measurable :
    Measurable (allocatedSampleRestrictedProfileNoise B U basis S P) := by
  apply Measurable.of_eval
  rintro ⟨⟨⟨j, i⟩, ha⟩, e⟩
  cases i with
  | inl i =>
    simp only [allocatedSampleRestrictedProfileNoise, allocatedSampleProfileNoise,
      allocatedSampleNormalizedCoefficients]
    fun_prop
  | inr i =>
    simp only [allocatedSampleRestrictedProfileNoise, allocatedSampleProfileNoise,
      allocatedSampleNormalizedCoefficients]
    fun_prop

include hR hσ in
theorem allocatedFixedPathPrincipal_of_restricted_sample (sample : Sample)
    (a : {a // ¬P a}) (b : B a.val) :
    allocatedFixedPathPrincipal B P R σ (allocatedSampleRestrictedProfileNoise B U basis S P sample) a b =
      allocatedSampleNormalizedCoefficients B U basis S sample a.val
        (principalCoefficientSlot degree a.val b) / R a.val.1 := by
  unfold allocatedFixedPathPrincipal
  change (allocatedAxisProfilePolynomial B R σ a.val
    (allocatedSampleProfileNoise B U basis S sample a.val)).coeff _ / _ = _
  rw [allocatedSampleProfileNoise_polynomial B U basis hR hσ S]
  change (monomialArrayPolynomial Subtype.val _).coeff
    (principalCoefficientSlot degree a.val b).val / _ = _
  rw [monomialArrayPolynomial_coeff Subtype.val Subtype.val_injective]

include hR hσ in
theorem allocatedFixedPathShift_of_restricted_sample (sample : Sample) (a : {a // ¬P a}) :
    allocatedFixedPathShift B P R σ (allocatedSampleRestrictedProfileNoise B U basis S P sample) a =
      allocatedSampleNormalizedCoefficients B U basis S sample a.val
        (constantCoefficientSlot vars (degree a.val)) / R a.val.1 := by
  unfold allocatedFixedPathShift
  change (allocatedAxisProfilePolynomial B R σ a.val
    (allocatedSampleProfileNoise B U basis S sample a.val)).coeff _ / _ = _
  rw [allocatedSampleProfileNoise_polynomial B U basis hR hσ S]
  change (monomialArrayPolynomial Subtype.val _).coeff
    (constantCoefficientSlot vars (degree a.val)).val / _ = _
  rw [monomialArrayPolynomial_coeff Subtype.val Subtype.val_injective]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "degree" => layerSamplerDegree I n
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := vars) I n

noncomputable def allocatedOriginalSamplePrincipal (sample : Sample) (a : Active) (b : B a.val) : ℝ :=
  allocatedSampleNormalizedCoefficients B U basis S sample a.val
    (principalCoefficientSlot degree a.val b) / R a.val.1

noncomputable def allocatedOriginalSampleShift (sample : Sample) (a : Active) : ℝ :=
  allocatedSampleNormalizedCoefficients B U basis S sample a.val
    (constantCoefficientSlot vars (degree a.val)) / R a.val.1

variable (lower width : ∀ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis U basis S.value a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

noncomputable def allocatedOriginalSampleLiftMap (sample : Sample) (x : Input → ℝ) : Output → ℝ :=
  (fun o => allocatedOriginalSampleShift B U basis S sample o.1) +
    jointSlicedPrincipal (allocatedOriginalSamplePrincipal B U basis S sample) lower width x

theorem allocatedOriginalSampleLiftMap_apply (sample : Sample) (x : Input → ℝ) (o : Output) :
    allocatedOriginalSampleLiftMap B U basis S lower width sample x o =
      allocatedSampleNormalizedCoefficients B U basis S sample o.1.val
        (constantCoefficientSlot vars (degree o.1.val)) / R o.1.val.1 +
      ∑ b, (allocatedSampleNormalizedCoefficients B U basis S sample o.1.val
        (principalCoefficientSlot degree o.1.val b) / R o.1.val.1) *
        ∏ v, (lower o.1 (b, v) + width o.1 (b, v) * x ⟨o.1, b, v⟩) := rfl

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

include hR hσ in
theorem allocatedOriginalSamplePrincipal_eq_fixedPath (sample : Sample) :
    allocatedOriginalSamplePrincipal B U basis S sample =
      allocatedFixedPathPrincipal B short R σ
        (allocatedSampleRestrictedProfileNoise B U basis S short sample) := by
  funext a b
  exact (allocatedFixedPathPrincipal_of_restricted_sample B U basis hR hσ S short sample a b).symm

include hR hσ in
theorem allocatedOriginalSampleShift_eq_fixedPath (sample : Sample) :
    allocatedOriginalSampleShift B U basis S sample =
      allocatedFixedPathShift B short R σ
        (allocatedSampleRestrictedProfileNoise B U basis S short sample) := by
  funext a
  exact (allocatedFixedPathShift_of_restricted_sample B U basis hR hσ S short sample a).symm

include hR hσ in
theorem allocatedOriginalSampleLiftMap_eq_fixedPath (sample : Sample) :
    allocatedOriginalSampleLiftMap B U basis S lower width sample =
      allocatedFixedPathLiftMap B short R σ lower width
        (allocatedSampleRestrictedProfileNoise B U basis S short sample) := by
  funext x
  unfold allocatedOriginalSampleLiftMap allocatedFixedPathLiftMap
  rw [allocatedOriginalSamplePrincipal_eq_fixedPath B U basis S hR hσ sample,
    allocatedOriginalSampleShift_eq_fixedPath B U basis S hR hσ sample]

theorem allocatedOriginalSampleLiftMap_measurable :
    Measurable (fun p : Sample × (Input → ℝ) =>
      allocatedOriginalSampleLiftMap B U basis S lower width p.1 p.2) := by
  apply Measurable.of_eval
  rintro ⟨⟨⟨j, i⟩, ha⟩, u⟩
  cases i with
  | inl i =>
    simp only [allocatedOriginalSampleLiftMap_apply, allocatedSampleNormalizedCoefficients]
    fun_prop
  | inr i =>
    simp only [allocatedOriginalSampleLiftMap_apply, allocatedSampleNormalizedCoefficients]
    fun_prop

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "degree" => layerSamplerDegree I n
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))

variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))
variable (lower width : ∀ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

noncomputable def allocatedOriginalSampleSliceSubstitution : vars → MvPolynomial Input ℝ
  | .inl g => MvPolynomial.C ((x g none : ℝ) / S.value)
  | .inr ⟨a, b, i⟩ =>
      if ha : short a then
        MvPolynomial.C ((u ⟨⟨a, ha⟩, b, i⟩ none : ℝ) / sides ⟨a, b, i⟩)
      else MvPolynomial.C (lower ⟨a, ha⟩ (b, i)) +
        MvPolynomial.C (width ⟨a, ha⟩ (b, i)) * MvPolynomial.X ⟨⟨a, ha⟩, b, i⟩

theorem allocatedOriginalSampleSliceSubstitution_principal
    (a : Active) (b : B a.val) (i : Fin (degree a.val)) :
    allocatedOriginalSampleSliceSubstitution B U basis S x u lower width (.inr ⟨a.val, b, i⟩) =
      MvPolynomial.C (lower a (b, i)) +
        MvPolynomial.C (width a (b, i)) * MvPolynomial.X ⟨a, b, i⟩ := by
  simp only [allocatedOriginalSampleSliceSubstitution, a.property, ↓reduceDIte]

theorem allocatedOriginalSampleSliceSubstitution_degree (k : vars) :
    (allocatedOriginalSampleSliceSubstitution B U basis S x u lower width k).totalDegree ≤ 1 := by
  rcases k with g | ⟨a, b, i⟩
  · simp [allocatedOriginalSampleSliceSubstitution]
  · by_cases ha : short a
    · simp [allocatedOriginalSampleSliceSubstitution, ha]
    · simp only [allocatedOriginalSampleSliceSubstitution, ha, ↓reduceDIte]
      apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le (by simp)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem allocatedOriginalSampleSliceSubstitution_mass
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1) (k : vars) :
    realPolynomialMass (allocatedOriginalSampleSliceSubstitution B U basis S x u lower width k) ≤ 1 := by
  rcases k with g | ⟨a, b, i⟩
  · have hb := (norm_le_pi_norm (fun t => (x g t : ℝ) / (S.value : ℝ)) none).trans
      (integerScalarCubeBox_normalized_norm_le S.positive (x g))
    simpa only [allocatedOriginalSampleSliceSubstitution, realPolynomialMass_C, Real.norm_eq_abs] using hb
  · by_cases ha : short a
    · have hb := (norm_le_pi_norm
        (fun t => (u ⟨⟨a, ha⟩, b, i⟩ t : ℝ) / (sides ⟨a, b, i⟩ : ℝ)) none).trans
        (integerScalarCubeBox_normalized_norm_le (allocatedPrincipalSides_pos B U basis S ⟨a, b, i⟩)
          (u ⟨⟨a, ha⟩, b, i⟩))
      simpa only [allocatedOriginalSampleSliceSubstitution, ha, ↓reduceDIte,
        realPolynomialMass_C, Real.norm_eq_abs] using hb
    · simp only [allocatedOriginalSampleSliceSubstitution, ha, ↓reduceDIte]
      apply (realPolynomialMass_add_le _ _).trans
      apply le_trans _ (hwidth ⟨a, ha⟩ (b, i))
      rw [realPolynomialMass_C]
      apply add_le_add le_rfl
      simpa only [realPolynomialMass_X, mul_one] using
        realPolynomialMass_C_mul_le (width ⟨a, ha⟩ (b, i))
          (MvPolynomial.X (⟨⟨a, ha⟩, b, i⟩ : Input))

noncomputable def allocatedOriginalSampleSliceInput (y : Input → ℝ) : vars → ℝ
  | .inl g => (x g none : ℝ) / S.value
  | .inr ⟨a, b, i⟩ =>
      if ha : short a then (u ⟨⟨a, ha⟩, b, i⟩ none : ℝ) / sides ⟨a, b, i⟩
      else lower ⟨a, ha⟩ (b, i) + width ⟨a, ha⟩ (b, i) * y ⟨⟨a, ha⟩, b, i⟩

theorem allocatedOriginalSampleSliceSubstitution_eval (y : Input → ℝ) (k : vars) :
    MvPolynomial.eval y (allocatedOriginalSampleSliceSubstitution B U basis S x u lower width k) =
      allocatedOriginalSampleSliceInput B U basis S x u lower width y k := by
  rcases k with g | ⟨a, b, i⟩
  · simp only [allocatedOriginalSampleSliceSubstitution, allocatedOriginalSampleSliceInput,
      MvPolynomial.eval_C]
  · by_cases ha : short a <;>
      simp [allocatedOriginalSampleSliceSubstitution, allocatedOriginalSampleSliceInput, ha]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical
open Module

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (scale : LayerSamplerScale (G := G) B U basis R σ)

local notation "Vars" => LayerSamplerVariables G I n B
local notation "sides" => Sum.elim (fun _ : G => scale.value) (allocatedPrincipalSides B U basis scale)

def allocatedChildKernelCoordinate {H : ℕ} (hH : H ≤ scale.value) (g : G) :
    {k : Vars // H ≤ sides k} := ⟨Sum.inl g, hH⟩

def allocatedChildActiveCoordinate {H : ℕ} (hH : H ≤ scale.value)
    (j : Fin m) (i : Fin (n j))
    (hactive : scale.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
    {k : Vars // H ≤ sides k} :=
  ⟨Sum.inr ⟨⟨j, Sum.inr i⟩, a, v⟩, by
    change H ≤ allocatedPrincipalSides B U basis scale _
    rw [allocatedPrincipalSides_active B U basis scale j i hactive a v]
    exact hH⟩

theorem allocatedChildActiveCoordinate_side {H : ℕ} (hH : H ≤ scale.value)
    (j : Fin m) (i : Fin (n j))
    (hactive : scale.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
    sides (allocatedChildActiveCoordinate B U basis scale hH j i hactive a v).val =
      scale.value :=
  allocatedPrincipalSides_active B U basis scale j i hactive a v

theorem allocatedChildSlice_long_coordinate_geometry
    {H q : ℕ} (slice : ResidueBoxSlice (fun k : {k : Vars // H ≤ sides k} => sides k) q)
    (hq : 0 < q) {cost : ℝ}
    (hlarge : 2 * Real.exp cost ≤ (scale.value : ℝ))
    (hfraction : ∀ k, Real.exp (-cost) * (sides k.val : ℝ) ≤ slice.length k)
    (k : {k : Vars // H ≤ sides k}) (hk : sides k.val = scale.value) :
    2 ≤ slice.length k ∧
      0 ≤ (slice.start k : ℝ) / scale.value ∧
      Real.exp (-cost) / 2 ≤ (q : ℝ) * ((slice.length k : ℝ) - 1) / scale.value ∧
      |(slice.start k : ℝ) / scale.value| +
        |(q : ℝ) * ((slice.length k : ℝ) - 1) / scale.value| ≤ 1 := by
  have hg := slice.normalized_endpoint_geometry k hq (by simpa only [hk] using hlarge)
    (hfraction k)
  simpa only [hk] using hg

theorem allocatedChildSlice_kernel_geometry
    {H q : ℕ} (hH : H ≤ scale.value)
    (slice : ResidueBoxSlice (fun k : {k : Vars // H ≤ sides k} => sides k) q)
    (hq : 0 < q) {cost : ℝ}
    (hlarge : 2 * Real.exp cost ≤ (scale.value : ℝ))
    (hfraction : ∀ k, Real.exp (-cost) * (sides k.val : ℝ) ≤ slice.length k)
    (g : G) :
    let k := allocatedChildKernelCoordinate B U basis scale hH g
    2 ≤ slice.length k ∧
      0 ≤ (slice.start k : ℝ) / scale.value ∧
      Real.exp (-cost) / 2 ≤ (q : ℝ) * ((slice.length k : ℝ) - 1) / scale.value ∧
      |(slice.start k : ℝ) / scale.value| +
        |(q : ℝ) * ((slice.length k : ℝ) - 1) / scale.value| ≤ 1 :=
  allocatedChildSlice_long_coordinate_geometry B U basis scale slice hq hlarge hfraction _ rfl

theorem allocatedChildSlice_active_geometry
    {H q : ℕ} (hH : H ≤ scale.value)
    (slice : ResidueBoxSlice (fun k : {k : Vars // H ≤ sides k} => sides k) q)
    (hq : 0 < q) {cost : ℝ}
    (hlarge : 2 * Real.exp cost ≤ (scale.value : ℝ))
    (hfraction : ∀ k, Real.exp (-cost) * (sides k.val : ℝ) ≤ slice.length k)
    (j : Fin m) (i : Fin (n j))
    (hactive : scale.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) :
    let k := allocatedChildActiveCoordinate B U basis scale hH j i hactive a v
    2 ≤ slice.length k ∧
      0 ≤ (slice.start k : ℝ) / scale.value ∧
      Real.exp (-cost) / 2 ≤ (q : ℝ) * ((slice.length k : ℝ) - 1) / scale.value ∧
      |(slice.start k : ℝ) / scale.value| +
        |(q : ℝ) * ((slice.length k : ℝ) - 1) / scale.value| ≤ 1 :=
  allocatedChildSlice_long_coordinate_geometry B U basis scale slice hq hlarge hfraction _
    (allocatedChildActiveCoordinate_side B U basis scale hH j i hactive a v)

theorem allocatedChildSlice_stride_le [Nonempty G]
    {H q : ℕ} (hH : H ≤ scale.value)
    (slice : ResidueBoxSlice (fun k : {k : Vars // H ≤ sides k} => sides k) q)
    (hq : 0 < q) {cost : ℝ}
    (hlarge : 2 * Real.exp cost ≤ (scale.value : ℝ))
    (hfraction : ∀ k, Real.exp (-cost) * (sides k.val : ℝ) ≤ slice.length k) :
    (q : ℝ) ≤ 2 * Real.exp cost := by
  let k := allocatedChildKernelCoordinate B U basis scale hH (Classical.choice inferInstance)
  exact (slice.stride_le_exp_cost (i := k) hq hlarge (hfraction k)).2

def allocatedChildNonshortCoordinate {H : ℕ} (hH : H ≤ scale.value)
    (a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U basis scale.value a})
    (b : B a.val) (v : Fin (layerSamplerDegree I n a.val)) :
    {k : Vars // H ≤ sides k} :=
  ⟨Sum.inr ⟨a.val, b, v⟩, by
    change H ≤ allocatedPrincipalSides B U basis scale _
    rw [allocatedPrincipalSides_long_of_not_short B U basis scale a.val a.property b v]
    exact hH⟩

theorem allocatedChildNonshortCoordinate_side {H : ℕ} (hH : H ≤ scale.value)
    (a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U basis scale.value a})
    (b : B a.val) (v : Fin (layerSamplerDegree I n a.val)) :
    sides (allocatedChildNonshortCoordinate B U basis scale hH a b v).val = scale.value :=
  allocatedPrincipalSides_long_of_not_short B U basis scale a.val a.property b v

theorem allocatedChildSlice_nonshort_geometry
    {H q : ℕ} (hH : H ≤ scale.value)
    (slice : ResidueBoxSlice (fun k : {k : Vars // H ≤ sides k} => sides k) q)
    (hq : 0 < q) {cost : ℝ}
    (hlarge : 2 * Real.exp cost ≤ (scale.value : ℝ))
    (hfraction : ∀ k, Real.exp (-cost) * (sides k.val : ℝ) ≤ slice.length k)
    (a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U basis scale.value a})
    (b : B a.val) (v : Fin (layerSamplerDegree I n a.val)) :
    let k := allocatedChildNonshortCoordinate B U basis scale hH a b v
    2 ≤ slice.length k ∧
      0 ≤ (slice.start k : ℝ) / scale.value ∧
      Real.exp (-cost) / 2 ≤ (q : ℝ) * ((slice.length k : ℝ) - 1) / scale.value ∧
      |(slice.start k : ℝ) / scale.value| +
        |(q : ℝ) * ((slice.length k : ℝ) - 1) / scale.value| ≤ 1 :=
  allocatedChildSlice_long_coordinate_geometry B U basis scale slice hq hlarge hfraction _
    (allocatedChildNonshortCoordinate_side B U basis scale hH a b v)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedOriginalSampleQuadratureUniformBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedCoefficientSource_supported :
    ∀ᵐ x ∂allocatedCoefficientSource B U b hR hσ S,
      ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
        (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (x j) := by
  let μ := fun j => mixedScalarArrayLaw (allocatedLayerCenters B U b S j)
    (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j)
  let : ∀ j, IsProbabilityMeasure (μ j) := fun j =>
    mixedScalarArrayLaw_probability _ _ (allocatedLayerWidths_pos B U b hR hσ S j) _
  exact ae_all_iff.mpr (fun j => (Measure.quasiMeasurePreserving_eval μ j).ae
    (mixedScalarArrayLaw_support _ _ (allocatedLayerWidths_pos B U b hR hσ S j) _))

theorem allocatedCoefficientSource_ambient_small
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v,
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4) :
    ∀ᵐ x ∂allocatedCoefficientSource B U b hR hσ S,
      ∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1 / 2 := by
  filter_upwards [allocatedCoefficientSource_supported B U b hR hσ S] with x hx
  intro a
  exact allocatedLayerColumns_chart B U b hR hσ S o hσ1 C hC hchart hsmall
    a.1.1 a.1.2 _ (hx a.1.1 a.1.2) a.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "degree" => layerSamplerDegree I n
local notation "grid" => allocatedShortAxis (I := I) U basis S.value
local notation "Sample" => CoefficientSamplerArrays (K := vars) I n

include hR hσ in
theorem allocatedSampleRestrictedProfileNoise_short_abs_le (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j) (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (e : ActiveProfileCoefficientIndex G B degree grid) :
    |allocatedSampleRestrictedProfileNoise B U basis S grid sample e| ≤ 1 := by
  rcases e with ⟨⟨⟨j, i⟩, ha⟩, e⟩
  have hrows := (mixedArraySupported_iff_rows _ _ _ (sample j)).mp (hs j)
  cases i with
  | inl i =>
    exact allocatedSampleProfileNoise_continuous_bound B U basis hR hσ S sample j i (hrows.1 i) e
  | inr i =>
    exact allocatedSampleProfileNoise_active_integer_bound B U basis hR hσ S sample j i
      (Nat.lt_of_not_ge ha) (hrows.2 i) e

include hR hσ in
theorem allocatedSampleRestrictedProfileNoise_short_ae_abs_le :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
      ∀ e, |allocatedSampleRestrictedProfileNoise B U basis S grid sample e| ≤ 1 := by
  let μ := fun j => mixedScalarArrayLaw (allocatedLayerCenters B U basis S j)
    (allocatedLayerWidths B U basis S j) (allocatedLayerIntegerPMFs B U basis hR hσ S j)
  let : ∀ j, IsProbabilityMeasure (μ j) := fun j =>
    mixedScalarArrayLaw_probability _ _ (allocatedLayerWidths_pos B U basis hR hσ S j) _
  have hs : ∀ᵐ sample ∂Measure.pi μ, ∀ j,
      mixedArraySupported (allocatedLayerCenters B U basis S j)
        (allocatedLayerWidths B U basis S j)
        (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j) :=
    ae_all_iff.mpr (fun j => (Measure.quasiMeasurePreserving_eval μ j).ae
      (mixedScalarArrayLaw_support _ _ (allocatedLayerWidths_pos B U basis hR hσ S j) _))
  exact hs.mono (fun sample hs =>
    allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))

def allocatedOriginalSampleInactiveCoefficients
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n) :
    ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ :=
  fun a d => (sample (selected a).1).2 (selected a).2 d

variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

include hR hσ in
theorem allocatedOriginalSampleInactiveCoefficients_supported
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j)) :
    ∀ a d, allocatedOriginalSampleInactiveCoefficients B selected sample a d ∈
      (allocatedLayerIntegerPMFs B U b hR hσ S (selected a).1 (selected a).2 d).support := by
  intro a d
  exact ((mixedArraySupported_iff_rows _ _ _ (sample (selected a).1)).mp
    (hs (selected a).1)).2 (selected a).2 d

include hR hσ in
theorem allocatedOriginalSample_forecast_support_ae :
    ∀ᵐ sample ∂allocatedCoefficientSource B U b hR hσ S,
      (∀ a d, allocatedOriginalSampleInactiveCoefficients B selected sample a d ∈
        (allocatedLayerIntegerPMFs B U b hR hσ S (selected a).1 (selected a).2 d).support) ∧
      (∀ e, |allocatedSampleRestrictedProfileNoise B U b S
        (allocatedShortAxis (I := I) U b S.value) sample e| ≤ 1) := by
  filter_upwards [allocatedCoefficientSource_supported B U b hR hσ S] with sample hs
  exact ⟨allocatedOriginalSampleInactiveCoefficients_supported B selected U b hR hσ S sample hs,
    allocatedSampleRestrictedProfileNoise_short_abs_le B U b hR hσ S sample hs⟩

theorem allocatedShortAxis_grid (a : LayerSamplerAxis I n)
    (ha : allocatedShortAxis (I := I) U b S.value a) :
    allocatedGridAxis (I := I) U b S.value a := by
  rcases a with ⟨j, i⟩
  cases i with
  | inl i => exact False.elim ha
  | inr i =>
    exact ha.trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree j).trans (Nat.le_succ _)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

noncomputable def allocatedOriginalSampleLiftLip : ℝ≥0 := Fintype.card Input * m

include hR hσ in
theorem allocatedOriginalSamplePrincipal_mass (sample : Sample)
    (hr : ∀ e, |noise sample e| ≤ 1) (a : Active) :
    (∑ b, |allocatedOriginalSamplePrincipal B U basis S sample a b|) ≤ 1 := by
  classical
  rw [allocatedOriginalSamplePrincipal_eq_fixedPath B U basis S hR hσ sample,
    allocatedFixedPathPrincipal_eq B short R σ (fun j => (hR j).ne')]
  exact jointSlicedProfilePrincipal_unit_mass degree Subtype.val
    (fun a e => noise sample ⟨a, e⟩) (fun _ _ => hr _) a

include hR hσ in
theorem allocatedOriginalSampleLiftMap_lipschitzOn (sample : Sample)
    (hr : ∀ e, |noise sample e| ≤ 1)
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1) :
    LipschitzOnWith (allocatedOriginalSampleLiftLip B U basis S)
      (allocatedOriginalSampleLiftMap B U basis S lower width sample)
      (Metric.closedBall 0 1) := by
  classical
  let c := allocatedOriginalSamplePrincipal B U basis S sample
  have hmap : LipschitzOnWith (allocatedOriginalSampleLiftLip B U basis S)
      (jointSlicedPrincipal c lower width) (Metric.closedBall 0 1) := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (jointSlicedPrincipal_contDiff c lower width).differentiable (by norm_num) x)
      _ (convex_closedBall 0 1)
    intro x hx
    have hx' : ∀ p, |x p| ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      intro p
      exact (norm_le_pi_norm x p).trans hx
    have he := (jointSlicedPrincipal_c2_bounds c lower width
      (m := m) (fun a => by
        change Fintype.card (Fin (a.val.1.val + 1)) ≤ m
        rw [Fintype.card_fin]
        exact Nat.succ_le_of_lt a.val.1.isLt)
      hwidth zero_le_one
      (allocatedOriginalSamplePrincipal_mass B U basis hR hσ S sample hr) x hx').2.1
    change ‖fderiv ℝ (jointSlicedPrincipal c lower width) x‖ ≤
      (allocatedOriginalSampleLiftLip B U basis S : ℝ)
    simpa only [allocatedOriginalSampleLiftLip, NNReal.coe_mul, NNReal.coe_natCast, mul_one] using he
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [allocatedOriginalSampleLiftMap, dist_add_left] using hmap.dist_le_mul x hx y hy

include hR hσ in
theorem allocatedOriginalSampleLiftMap_supported_lipschitzOn (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1) :
    LipschitzOnWith (allocatedOriginalSampleLiftLip B U basis S)
      (allocatedOriginalSampleLiftMap B U basis S lower width sample)
      (Metric.closedBall 0 1) :=
  allocatedOriginalSampleLiftMap_lipschitzOn B U basis hR hσ S sample
    (allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs)
    lower width hwidth

theorem allocatedOriginalSampleLiftMap_affine (sample : Sample)
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ) (x : Input → ℝ) :
    allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1) sample
        (fun j => lower j.1 j.2 + width j.1 j.2 * x j) =
      allocatedOriginalSampleLiftMap B U basis S lower width sample x := by
  funext o
  simp only [allocatedOriginalSampleLiftMap_apply, zero_add, one_mul]

set_option maxHeartbeats 560000 in
private theorem projectedResidue_riemann_on_box
    {D : Type*} [Fintype D] [DecidableEq D] (L : ℕ) (hL : 0 < L)
    (step H M : D → ℕ) (c : D → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (L : ℤ))
    (hdense : ∀ j, δ * L ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : D → Option Empty → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((M j : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L ≤ ε)
    (ψ θ : (D → ℝ) → ℝ) {K : ℝ≥0}
    (hψ : LipschitzOnWith K ψ (Metric.closedBall 0 1)) (hψone : ∀ y, ‖ψ y‖ ≤ 1)
    (hθ : Measurable θ)
    (haff : ∀ x : D → ℝ,
      ψ (fun j => (c j : ℝ) / L + (step j : ℝ) * ((H j : ℝ) - 1) / L * x j) = θ x) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights Empty (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j)
        (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j))).mean
        (fun z => ψ (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / L)) -
      ∫ x, θ x ∂unitBoxMeasure D| ≤
      (2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε := by
  classical
  let project := fun x : D → Option Empty → ℝ => fun j => x j none
  have hproj : LipschitzWith 1 project := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    exact (dist_le_pi_dist (x j) (y j) none).trans (dist_le_pi_dist x y j)
  have hball : Set.MapsTo project (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    exact (norm_le_pi_norm (x j) none).trans ((norm_le_pi_norm x j).trans hx)
  have htest : LipschitzOnWith K (fun x => ψ (project x)) (Metric.closedBall 0 1) := by
    simpa only [mul_one, Function.comp_def] using hψ.comp hproj.lipschitzOnWith hball
  have he := progressionTuple_residue_riemann_on_box (fun _ : D => L)
    step H M c (fun _ => hL) hstep hH hδ hsubset hdense modulus residue hm hmM
    (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)
    (fun j => by simpa only [Measure.real, scalarCubeDomain_empty_volume, ENNReal.toReal_one]
      using hsmall j) hε hmesh (fun x => ψ (project x)) htest zero_le_one
    (fun x _ => hψone _)
  have hid (x : D → Option Empty → ℝ) :
      ψ (project (affineCubeTuple (fun j => (c j : ℝ) / L)
        (fun j => (step j : ℝ) * ((H j : ℝ) - 1) / L) x)) = θ (project x) :=
    haff (project x)
  simp_rw [hid] at he
  rw [scalarCubeProductMeasure_empty_integral D θ hθ] at he
  simpa only [project, ite_true, Measure.real, scalarCubeDomain_empty_volume,
    ENNReal.toReal_one, mul_one, div_one] using he

private theorem measurableProjectedSample
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (g : X → Y → Z) (f : Z → ℝ) (x : X)
    (hg : Measurable (fun p : X × Y => g p.1 p.2)) (hf : Measurable f) :
    Measurable (fun y => f (g x y)) :=
  hf.comp (hg.comp (measurable_const.prodMk measurable_id))

include hR hσ in
set_option maxHeartbeats 560000 in
theorem allocatedOriginalSampleLift_residue_riemann (sample : Sample)
    (hr : ∀ e, |noise sample e| ≤ 1)
    (step H M : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Input → Option Empty → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((M j : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (φ : (Output → ℝ) → ℝ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights Empty (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j)
        (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j))).mean
        (fun z => φ (allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / S.value))) -
      ∫ x, φ (allocatedOriginalSampleLiftMap B U basis S lower width sample x)
        ∂unitBoxMeasure Input| ≤
      (2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε := by
  classical
  intro lower width K
  have hF := allocatedOriginalSampleLiftMap_lipschitzOn B U basis hR hσ S sample hr
    (fun _ _ => 0) (fun _ _ => 1) (by intro _ _; norm_num)
  have hmeas : Measurable (fun x =>
      φ (allocatedOriginalSampleLiftMap B U basis S lower width sample x)) :=
    measurableProjectedSample (allocatedOriginalSampleLiftMap B U basis S lower width) φ sample
      (allocatedOriginalSampleLiftMap_measurable B U basis S lower width) hφ.continuous.measurable
  exact projectedResidue_riemann_on_box (D := Input) S.value S.positive
    step H M c hstep hH hδ hsubset hdense modulus residue hm hmM hsize hsmall hε hmesh
    (fun x => φ (allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1) sample x))
    (fun x => φ (allocatedOriginalSampleLiftMap B U basis S lower width sample x))
    (K := K) (hφ.comp_lipschitzOnWith hF) (fun _ => hφone _) hmeas
    (fun x => congrArg φ (allocatedOriginalSampleLiftMap_affine B U basis S sample lower width x))

include hR hσ in
theorem allocatedOriginalSampleLift_residue_ae_riemann
    (step H M : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Input → Option Empty → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((M j : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (φ : Sample → (Output → ℝ) → ℝ) {Kφ : ℝ≥0}
    (hφ : ∀ sample, LipschitzWith Kφ (φ sample))
    (hφone : ∀ sample y, ‖φ sample y‖ ≤ 1) :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights Empty (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j)
        (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j))).mean
        (fun z => φ sample (allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / S.value))) -
      ∫ x, φ sample (allocatedOriginalSampleLiftMap B U basis S lower width sample x)
        ∂unitBoxMeasure Input| ≤
      (2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε := by
  filter_upwards [allocatedSampleRestrictedProfileNoise_short_ae_abs_le B U basis hR hσ S]
    with sample hr
  exact allocatedOriginalSampleLift_residue_riemann B U basis hR hσ S sample hr
    step H M c hstep hH hδ hsubset hdense modulus residue hm hmM hsize hsmall
    hε hmesh (φ sample) (hφ sample) (hφone sample)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ)

def AllocatedShortIntegerAxis :=
  {a : Σ j : Fin m, Fin (n j) // basisAxisScale (b a.1) a.2 ≤ L ^ (a.1.val + 1)}

noncomputable instance : Fintype (AllocatedShortIntegerAxis U b L) :=
  inferInstanceAs (Fintype {a : Σ j : Fin m, Fin (n j) //
    basisAxisScale (b a.1) a.2 ≤ L ^ (a.1.val + 1)})

def allocatedShortIntegerSelection : AllocatedShortIntegerAxis U b L → Σ j, Fin (n j) :=
  Subtype.val

theorem allocatedShortIntegerSelection_injective :
    Function.Injective (allocatedShortIntegerSelection U b L) :=
  Subtype.val_injective

def allocatedShortIntegerAxisEquiv :
    AllocatedShortIntegerAxis U b L ≃
      {a : LayerSamplerAxis I n // allocatedShortAxis U b L a} where
  toFun a := ⟨⟨a.val.1, Sum.inr a.val.2⟩, a.property⟩
  invFun a := by
    rcases a with ⟨⟨j, i⟩, ha⟩
    cases i with
    | inl i => exact False.elim ha
    | inr i => exact ⟨⟨j, i⟩, ha⟩
  left_inv a := by cases a; rfl
  right_inv a := by
    rcases a with ⟨⟨j, i⟩, ha⟩
    cases i with
    | inl i => exact False.elim ha
    | inr i => rfl

theorem allocatedShortIntegerAxis_card :
    Fintype.card (AllocatedShortIntegerAxis U b L) ≤ ∑ j, n j := by
  calc
    Fintype.card (AllocatedShortIntegerAxis U b L) ≤ Fintype.card (Σ j, Fin (n j)) :=
      Fintype.card_le_of_injective _ (allocatedShortIntegerSelection_injective U b L)
    _ = ∑ j, n j := by simp

theorem allocatedShortIntegerSelection_small (a : AllocatedShortIntegerAxis U b L) :
    basisAxisScale (b (allocatedShortIntegerSelection U b L a).1)
      (allocatedShortIntegerSelection U b L a).2 ≤
      L ^ ((allocatedShortIntegerSelection U b L a).1.val + 1) := a.property

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "activeB" => (fun a : Active => B (Subtype.val a))
local notation "activeDegree" => (fun a : Active => degree (Subtype.val a))
local notation "Input" => PrincipalTupleIndex activeB activeDegree
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

include hR hσ in
theorem allocatedOriginalSampleLift_contained_residue_riemann (sample : Sample)
    (hr : ∀ e, |noise sample e| ≤ 1)
    (step H : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (q : ℕ) (hq : 0 < q) (residue : Input → Option Empty → ZMod q)
    (hsize : ∀ j, q ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (φ : (Output → ℝ) → ℝ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    |(containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).mean
        (fun v => φ (allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value))) -
      ∫ x, φ (allocatedOriginalSampleLiftMap B U basis S lower width sample x)
        ∂unitBoxMeasure Input| ≤
      (2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε := by
  classical
  intro lower width K
  let F := allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1) sample
  let f := fun y : JointBlockParameter activeB activeDegree Empty → ℝ =>
    φ (F (fun j : Input => y ⟨j.1, j.2.1, j.2.2, none⟩))
  have hmean := containedProgressionResidueLaw_mean activeB activeDegree (fun _ => S.value)
    H step c (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
    (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j) f
  have hmean' : (containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).mean
        (fun v => φ (F (fun j => (v j none : ℝ) / S.value))) =
      (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights Empty (H j) q
        (by have := hH j; omega) (fun _ => q) (residue j) (fun _ => hq) (fun _ => le_rfl)
        (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j))).mean
        (fun z => φ (F (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / S.value))) := by
    simpa only [f, principalTupleNormalized, principalTupleIntegers, principalTupleFlatten_apply,
      ite_true, principalResidueWeights] using hmean
  rw [hmean']
  exact allocatedOriginalSampleLift_residue_riemann B U basis hR hσ S sample hr
    step H (fun _ => q) c hstep hH hδ hsubset hdense (fun _ _ => q) residue
    (fun _ _ => hq) (fun _ _ => le_rfl) hsize hsmall hε hmesh φ hφ hφone

theorem allocatedOriginalSampleLift_contained_residue_riemann_of_supported (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (step H : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (q : ℕ) (hq : 0 < q) (residue : Input → Option Empty → ZMod q)
    (hsize : ∀ j, q ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (φ : (Output → ℝ) → ℝ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    |(containedProgressionResidueLaw activeB activeDegree (fun _ => S.value) H step c
        (fun _ => S.positive) (fun j => by have := hH j; omega) hsubset q hq residue
        (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)).mean
        (fun v => φ (allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value))) -
      ∫ x, φ (allocatedOriginalSampleLiftMap B U basis S lower width sample x)
        ∂unitBoxMeasure Input| ≤
      (2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (q : ℝ) / H j + K * ε := by
  exact allocatedOriginalSampleLift_contained_residue_riemann B U basis hR hσ S sample
    (allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs)
    step H c hstep hH hδ hsubset hdense q hq residue hsize hsmall hε hmesh φ hφ hφone

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "Active" => {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))

theorem allocatedOriginalSampleActiveInput_card_le :
    Fintype.card Input ≤ Fintype.card
      (Σ a : LayerSamplerAxis I n, B a × Fin (layerSamplerDegree I n a)) := by
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  apply Finset.sum_le_sum_of_injOn Subtype.val
    (fun _ _ _ _ h => Subtype.val_injective h) (Finset.subset_univ _)
  · intro a _
    exact le_rfl
  · intro a _ _
    exact Nat.zero_le _

theorem allocatedOriginalSampleLiftLip_le_allAxis :
    allocatedOriginalSampleLiftLip B U basis S ≤
      (Fintype.card (Σ a : LayerSamplerAxis I n,
        B a × Fin (layerSamplerDegree I n a)) : ℝ≥0) * m := by
  unfold allocatedOriginalSampleLiftLip
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast allocatedOriginalSampleActiveInput_card_le B U basis S) zero_le

theorem allocatedOriginalSampleQuadrature_mesh_bound
    (step H : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ)) (j : Input) :
    (step j : ℝ) / S.value ≤ 4 / (δ * S.value) := by
  have hs := progression_slice_step_le_inverse_density (c j) S.positive
    (hstep j) (hH j) hδ (hsubset j) (hdense j)
  calc
    (step j : ℝ) / S.value ≤ (4 / δ) / S.value :=
      div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
    _ = 4 / (δ * S.value) := div_div _ _ _

theorem allocatedOriginalSampleQuadrature_residue_sum_bound
    (step H : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j)
    {δ : ℝ} (hδ : 0 < δ)
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ)) (q : ℕ) :
    (∑ j, (q : ℝ) / H j) ≤
      Fintype.card (Σ a : LayerSamplerAxis I n, B a × Fin (layerSamplerDegree I n a)) *
        ((q : ℝ) / (δ * S.value)) := by
  have hpos : 0 < δ * (S.value : ℝ) := mul_pos hδ (by exact_mod_cast S.positive)
  have hH (j : Input) : δ * S.value ≤ (H j : ℝ) := by
    simpa only [card_integerProgressionSupport (c j) (step j) (H j) (hstep j)] using hdense j
  calc
    _ ≤ ∑ _j : Input, (q : ℝ) / (δ * S.value) :=
      Finset.sum_le_sum (fun j _ => div_le_div_of_nonneg_left (Nat.cast_nonneg q) hpos (hH j))
    _ = (Fintype.card Input : ℝ) * ((q : ℝ) / (δ * S.value)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast allocatedOriginalSampleActiveInput_card_le B U basis S)
      (div_nonneg (Nat.cast_nonneg _) hpos.le)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedOriginalSampleFullSliceLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "degree" => layerSamplerDegree I n
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree short
local notation "Sample" => CoefficientSamplerArrays (K := vars) I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))
variable (lower width : ∀ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

noncomputable def allocatedOriginalSampleFullSliceMap (sample : Sample) (y : Input → ℝ) (o : Output) : ℝ :=
  MvPolynomial.eval (fun k => MvPolynomial.eval y
      (allocatedOriginalSampleSliceSubstitution B U basis S x u lower width k))
    (monomialArrayPolynomial Subtype.val (allocatedSampleNormalizedCoefficients B U basis S sample o.1.val)) /
      R o.1.val.1

theorem allocatedOriginalSampleFullSliceMap_eq_eval (sample : Sample) (y : Input → ℝ) (o : Output) :
    allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y o =
      MvPolynomial.eval (allocatedOriginalSampleSliceInput B U basis S x u lower width y)
        (monomialArrayPolynomial Subtype.val (allocatedSampleNormalizedCoefficients B U basis S sample o.1.val)) /
          R o.1.val.1 := by
  simp only [allocatedOriginalSampleFullSliceMap, allocatedOriginalSampleSliceSubstitution_eval]

noncomputable def allocatedOriginalSampleTailNoise (t : ℝ) (sample : Sample) : Coeff → ℝ :=
  activeTailRescale degree short (fun a => σ a.1 / t) (noise sample)

include hR hσ in
theorem allocatedOriginalSampleFullSliceMap_eq_profile (sample : Sample) {t : ℝ} (ht : t ≠ 0) :
    allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample =
      jointSlicedProfileValue degree Subtype.val (fun _ => 1 / 4)
        (unitProfilePrincipalSize (B := B)) (unitProfileTailSize (G := G) (B := B) degree)
        (fun a e => allocatedOriginalSampleTailNoise B U basis S t sample ⟨a, e⟩)
        (fun _ => allocatedOriginalSampleSliceSubstitution B U basis S x u lower width) t := by
  let r := noise sample
  let coeff := fun (a : Active) e => allocatedOriginalSampleTailNoise B U basis S t sample ⟨a, e⟩
  let ξ := fun _ : Active => allocatedOriginalSampleSliceSubstitution B U basis S x u lower width
  have htail (j : Fin m) (N : ℕ) : tailProfileSize (R j) (σ j) N =
      σ j * tailProfileSize (R j) 1 N := by unfold tailProfileSize; ring
  have hpoly (a : Active) :
      monomialArrayPolynomial Subtype.val (fun e : SamplerCoefficientSlot G B degree a.val =>
        coefficientProfileCenter (principalCoefficientSlots degree a.val)
            (principalProfileSize (R a.val.1) (Fintype.card (B a.val))) e +
          coefficientProfileWidth (principalCoefficientSlots degree a.val) (constantCoefficientSlot _ _)
            (R a.val.1 / 4) (principalProfileSize (R a.val.1) (Fintype.card (B a.val)))
            (t * tailProfileSize (R a.val.1) 1 (Fintype.card (SamplerCoefficientSlot G B degree a.val))) e *
              coeff a e) =
        monomialArrayPolynomial Subtype.val (allocatedSampleNormalizedCoefficients B U basis S sample a.val) := by
    rw [← allocatedSampleProfileNoise_polynomial B U basis hR hσ S sample a.val,
      allocatedAxisProfilePolynomial_eq]
    apply congrArg (monomialArrayPolynomial Subtype.val)
    funext e
    rw [htail]
    unfold coeff allocatedOriginalSampleTailNoise activeTailRescale
    congr 1
    exact boundedProfileWidth_noise_rescale degree a.val (R a.val.1 / 4)
      (principalProfileSize (R a.val.1) (Fintype.card (B a.val)))
      (tailProfileSize (R a.val.1) 1 (Fintype.card (SamplerCoefficientSlot G B degree a.val)))
      (σ a.val.1) t (allocatedSampleProfileNoise B U basis S sample a.val e) ht e
  funext y o
  change MvPolynomial.eval (fun k => MvPolynomial.eval y (ξ o.1 k)) _ / R o.1.val.1 = _
  rw [← hpoly o.1]
  change jointSlicedProfileValue degree Subtype.val (fun a => R a.1 / 4)
      (fun a => principalProfileSize (R a.1) (Fintype.card (B a)))
      (fun a => tailProfileSize (R a.1) 1 (Fintype.card (SamplerCoefficientSlot G B degree a)))
      coeff ξ t y o / R o.1.val.1 = _
  rw [jointSlicedProfileValue_unit_scale degree Subtype.val (fun a => R a.1) coeff ξ t y]
  exact mul_div_cancel_left₀ _ (hR o.1.val.1).ne'

include hR hσ in
theorem allocatedOriginalSampleLiftMap_eq_tail_ideal (sample : Sample) (t : ℝ) :
    allocatedOriginalSampleLiftMap B U basis S lower width sample =
      fun y => jointSlicedProfileShift degree Subtype.val (fun _ => 1 / 4)
          (fun a e => allocatedOriginalSampleTailNoise B U basis S t sample ⟨a, e⟩) +
        jointSlicedPrincipal
          (jointSlicedProfilePrincipal degree Subtype.val (unitProfilePrincipalSize (B := B))
            (fun a e => allocatedOriginalSampleTailNoise B U basis S t sample ⟨a, e⟩)) lower width y := by
  rw [allocatedOriginalSampleLiftMap_eq_fixedPath B U basis S lower width hR hσ sample]
  unfold allocatedFixedPathLiftMap
  rw [allocatedFixedPathPrincipal_eq B short R σ (fun j => (hR j).ne'),
    allocatedFixedPathShift_eq B short R σ (fun j => (hR j).ne')]
  have hc : jointSlicedProfilePrincipal degree Subtype.val (unitProfilePrincipalSize (B := B))
      (fun a e => noise sample ⟨a, e⟩) =
      jointSlicedProfilePrincipal degree Subtype.val (unitProfilePrincipalSize (B := B))
        (fun a e => allocatedOriginalSampleTailNoise B U basis S t sample ⟨a, e⟩) := by
    funext a b
    simp only [jointSlicedProfilePrincipal, allocatedOriginalSampleTailNoise, activeTailRescale_principal]
  have hs : (fun o : Output => (1 / 4 : ℝ) * noise sample ⟨o.1, constantCoefficientSlot _ _⟩) =
      jointSlicedProfileShift degree Subtype.val (fun _ => 1 / 4)
        (fun a e => allocatedOriginalSampleTailNoise B U basis S t sample ⟨a, e⟩) := by
    funext o
    simp only [jointSlicedProfileShift, allocatedOriginalSampleTailNoise, activeTailRescale_constant]
  rw [hc, hs]

theorem allocatedOriginalSampleFullSliceMap_measurable (sample : Sample) :
    Measurable (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample) := by
  apply Measurable.of_eval
  intro o
  have hi : Continuous (fun y : Input → ℝ => fun k => MvPolynomial.eval y
      (allocatedOriginalSampleSliceSubstitution B U basis S x u lower width k)) :=
    continuous_pi (fun k => MvPolynomial.continuous_eval _)
  exact (((MvPolynomial.continuous_eval
    (monomialArrayPolynomial Subtype.val (allocatedSampleNormalizedCoefficients B U basis S sample o.1.val))).comp hi).div_const
      (R o.1.val.1)).measurable

include hR hσ in
theorem allocatedOriginalSample_slice_real_perturbation
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (b : ∀ a : Active, B a.val)
    {δ η : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (hw : ∀ a i, δ ≤ width a (b a, i))
    (hlower : ∀ a i, 0 ≤ lower a (b a, i))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (hsmall : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) δ A η)
    (φ : (Output → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ z, ‖φ z‖ ≤ 1) :
    |(∫ y, φ (allocatedOriginalSampleLiftMap B U basis S lower width sample y) ∂unitBoxMeasure Input) -
      ∫ y, φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
        ∂unitBoxMeasure Input| ≤ η := by
  let coeff := fun (a : Active) e => allocatedOriginalSampleTailNoise B U basis S t sample ⟨a, e⟩
  have hcoeff (a : Active) (e : SamplerCoefficientSlot G B degree a.val) : |coeff a e| ≤ 1 :=
    activeTailRescale_abs_le degree short (fun a => σ a.1 / t)
      (allocatedTailRatio_abs_le ht hσbound) (noise sample)
      (allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs) ⟨a, e⟩
  have he := jointSlicedProfileValue_unit_comparison degree (Subtype.val : Active → LayerSamplerAxis I n)
    (m := m) (fun a => Nat.zero_lt_succ _) (fun a => Nat.succ_le_of_lt a.val.1.isLt)
    (fun _ => 1 / 4) coeff hcoeff
    (fun _ => allocatedOriginalSampleSliceSubstitution B U basis S x u lower width)
    (fun _ k => allocatedOriginalSampleSliceSubstitution_degree B U basis S x u lower width k)
    (fun _ k => allocatedOriginalSampleSliceSubstitution_mass B U basis S x u lower width hwidth k)
    lower width
    (fun a b i => allocatedOriginalSampleSliceSubstitution_principal B U basis S x u lower width a b i)
    hwidth b (fun _ => ⟨0, Nat.zero_lt_succ _⟩)
    (unitProfilePrincipalLowerBound_pos B) hδ hδone hη
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw (fun a i _ => hlower a i)
    A hA t hsmall φ hφ hbound
  rw [allocatedOriginalSampleLiftMap_eq_tail_ideal B U basis hR hσ S lower width sample t,
    allocatedOriginalSampleFullSliceMap_eq_profile B U basis hR hσ S x u lower width sample ht.ne']
  exact he

include hR hσ in
theorem allocatedOriginalSample_slice_complex_perturbation
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (b : ∀ a : Active, B a.val)
    {δ η : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (hw : ∀ a i, δ ≤ width a (b a, i))
    (hlower : ∀ a i, 0 ≤ lower a (b a, i))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (hsmall : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) δ A η)
    (φ : (Output → ℝ) → ℂ) (hφ : Measurable φ) (hbound : ∀ z, ‖φ z‖ ≤ 1) :
    ‖(∫ y, φ (allocatedOriginalSampleLiftMap B U basis S lower width sample y) ∂unitBoxMeasure Input) -
      ∫ y, φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
        ∂unitBoxMeasure Input‖ ≤ 2 * η := by
  let f := fun y => φ (allocatedOriginalSampleLiftMap B U basis S lower width sample y)
  let g := fun y => φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
  have hif : Integrable f (unitBoxMeasure Input) :=
    ⟨(hφ.comp ((allocatedOriginalSampleLiftMap_measurable B U basis S lower width).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun y => hbound _))⟩
  have hig : Integrable g (unitBoxMeasure Input) :=
    ⟨(hφ.comp (allocatedOriginalSampleFullSliceMap_measurable B U basis S x u lower width sample)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun y => hbound _))⟩
  have hre := allocatedOriginalSample_slice_real_perturbation B U basis hR hσ S x u lower width
    sample hs hwidth b hδ hδone hη hw hlower A hA ht hσbound hsmall
    (fun y => (φ y).re) (Complex.measurable_re.comp hφ)
    (fun y => (Complex.abs_re_le_norm _).trans (hbound y))
  have him := allocatedOriginalSample_slice_real_perturbation B U basis hR hσ S x u lower width
    sample hs hwidth b hδ hδone hη hw hlower A hA ht hσbound hsmall
    (fun y => (φ y).im) (Complex.measurable_im.comp hφ)
    (fun y => (Complex.abs_im_le_norm _).trans (hbound y))
  have hfre : (∫ y, f y ∂unitBoxMeasure Input).re = ∫ y, (f y).re ∂unitBoxMeasure Input := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hif).symm
  have hgre : (∫ y, g y ∂unitBoxMeasure Input).re = ∫ y, (g y).re ∂unitBoxMeasure Input := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hig).symm
  have hfim : (∫ y, f y ∂unitBoxMeasure Input).im = ∫ y, (f y).im ∂unitBoxMeasure Input := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hif).symm
  have hgim : (∫ y, g y ∂unitBoxMeasure Input).im = ∫ y, (g y).im ∂unitBoxMeasure Input := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hig).symm
  change ‖(∫ y, f y ∂unitBoxMeasure Input) - ∫ y, g y ∂unitBoxMeasure Input‖ ≤ _
  calc
    _ ≤ |((∫ y, f y ∂unitBoxMeasure Input) - ∫ y, g y ∂unitBoxMeasure Input).re| +
        |((∫ y, f y ∂unitBoxMeasure Input) - ∫ y, g y ∂unitBoxMeasure Input).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ η + η := by
      apply add_le_add
      · rw [Complex.sub_re, hfre, hgre]
        exact hre
      · rw [Complex.sub_im, hfim, hgim]
        exact him
    _ = _ := by ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "vars" => LayerSamplerVariables G I n B
local notation "degree" => layerSamplerDegree I n
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := vars) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

noncomputable def allocatedOriginalSampleFullSliceLip (t : ℝ) : ℝ≥0 :=
  (1 + Real.toNNReal |t|) * allocatedOriginalSampleLiftLip B U basis S

variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))

theorem allocatedOriginalSampleFullSliceMap_affine (sample : Sample)
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ) (y : Input → ℝ) :
    allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1) sample
        (fun j => lower j.1 j.2 + width j.1 j.2 * y j) =
      allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y := by
  have hi : allocatedOriginalSampleSliceInput B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
      (fun j => lower j.1 j.2 + width j.1 j.2 * y j) =
      allocatedOriginalSampleSliceInput B U basis S x u lower width y := by
    funext k
    rcases k with g | ⟨a, b, i⟩
    · rfl
    · by_cases ha : short a <;> simp [allocatedOriginalSampleSliceInput, ha]
  funext o
  simp only [allocatedOriginalSampleFullSliceMap_eq_eval, hi]

theorem allocatedOriginalSampleFullSliceMap_supported_lipschitzOn
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t) :
    LipschitzOnWith (allocatedOriginalSampleFullSliceLip B U basis S t)
      (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample)
      (Metric.closedBall 0 1) := by
  let coeff := fun (a : Active) e => allocatedOriginalSampleTailNoise B U basis S t sample ⟨a, e⟩
  let ξ := fun _ : Active => allocatedOriginalSampleSliceSubstitution B U basis S x u lower width
  let tail : Output → MvPolynomial Input ℝ :=
    jointSlicedProfileTail degree Subtype.val (unitProfileTailSize (G := G) (B := B) degree) coeff ξ
  have hcoeff (a : Active) (e : SamplerCoefficientSlot G B degree a.val) : |coeff a e| ≤ 1 :=
    activeTailRescale_abs_le degree short (fun a => σ a.1 / t)
      (allocatedTailRatio_abs_le ht hσbound) (noise sample)
      (allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs) ⟨a, e⟩
  have hmass (o : Output) : realPolynomialMass (tail o) ≤ 1 :=
    slicedProfileTailPolynomial_unit_mass degree o.1.val (coeff o.1) (hcoeff o.1) (ξ o.1)
      (allocatedOriginalSampleSliceSubstitution_mass B U basis S x u lower width hwidth)
  have hdegree (o : Output) : (tail o).totalDegree ≤ m :=
    (slicedProfileTailPolynomial_degree degree o.1.val _ (coeff o.1) (ξ o.1)
      (allocatedOriginalSampleSliceSubstitution_degree B U basis S x u lower width)).trans
        (Nat.succ_le_of_lt o.1.val.1.isLt)
  have htail : LipschitzOnWith (allocatedOriginalSampleLiftLip B U basis S)
      (polynomialVectorMap tail) (Metric.closedBall 0 1) := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y _ => (polynomialVectorMap_contDiff tail).differentiable (by norm_num) y)
      _ (convex_closedBall 0 1)
    intro y hy
    have hy' : ∀ i, |y i| ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      intro i
      exact (norm_le_pi_norm y i).trans hy
    have he := (polynomialVectorMap_mass_c2_bounds tail
      (fun o i => (MvPolynomial.degreeOf_le_totalDegree _ _).trans (hdegree o))
      zero_le_one hmass y hy').2.1
    change ‖fderiv ℝ (polynomialVectorMap tail) y‖ ≤
      (allocatedOriginalSampleLiftLip B U basis S : ℝ)
    simpa only [allocatedOriginalSampleLiftLip, NNReal.coe_mul, NNReal.coe_natCast, mul_one] using he
  have hideal := allocatedOriginalSampleLiftMap_supported_lipschitzOn
    B U basis hR hσ S sample hs lower width hwidth
  have hsplit : allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample =
      fun y => allocatedOriginalSampleLiftMap B U basis S lower width sample y +
        t • polynomialVectorMap tail y := by
    rw [allocatedOriginalSampleFullSliceMap_eq_profile B U basis hR hσ S x u lower width sample ht.ne',
      allocatedOriginalSampleLiftMap_eq_tail_ideal B U basis hR hσ S lower width sample t]
    exact jointSlicedProfileValue_split degree Subtype.val (fun _ => Nat.zero_lt_succ _)
      (fun _ => 1 / 4) (unitProfilePrincipalSize (B := B))
      (unitProfileTailSize (G := G) (B := B) degree) coeff ξ lower width
      (allocatedOriginalSampleSliceSubstitution_principal B U basis S x u lower width) t
  rw [hsplit]
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  calc
    _ ≤ dist (allocatedOriginalSampleLiftMap B U basis S lower width sample y)
          (allocatedOriginalSampleLiftMap B U basis S lower width sample z) +
        dist (t • polynomialVectorMap tail y) (t • polynomialVectorMap tail z) :=
      dist_add_add_le _ _ _ _
    _ ≤ (allocatedOriginalSampleLiftLip B U basis S : ℝ) * dist y z +
        |t| * ((allocatedOriginalSampleLiftLip B U basis S : ℝ) * dist y z) := by
      apply add_le_add (hideal.dist_le_mul y hy z hz)
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using htail.dist_le_mul y hy z hz) (abs_nonneg t)
    _ = _ := by
      simp only [allocatedOriginalSampleFullSliceLip, NNReal.coe_mul, NNReal.coe_add,
        NNReal.coe_one, Real.coe_toNNReal _ (abs_nonneg t)]
      ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSiteWindowLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

def allocatedSiteAxisWindowLog {A : Type*} [Semiring A] (D : A) : A :=
  D * (allocatedSiteCoefficientLog D + 4)

def allocatedSiteFamilyWindowLog {A : Type*} [Semiring A] (D : A) : A :=
  D * (D + D * allocatedSiteAxisWindowLog D + 1)

def allocatedSitePointToleranceLog {A : Type*} [Semiring A] (D E : A) : A :=
  allocatedSiteFamilyWindowLog D + 1 + E

theorem allocatedSiteAxisWindowLog_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ allocatedSiteAxisWindowLog D := by
  have hc := allocatedSiteCoefficientLog_nonneg hD
  unfold allocatedSiteAxisWindowLog
  positivity

theorem allocatedSiteFamilyWindowLog_nonneg {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ allocatedSiteFamilyWindowLog D := by
  have ha := allocatedSiteAxisWindowLog_nonneg hD
  unfold allocatedSiteFamilyWindowLog
  positivity

theorem allocatedSitePointToleranceLog_nonneg {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) :
    0 ≤ allocatedSitePointToleranceLog D E := by
  have hv := allocatedSiteFamilyWindowLog_nonneg hD
  unfold allocatedSitePointToleranceLog
  positivity

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)

include h

theorem allocatedIntegerAxes_card_le :
    (Fintype.card (Σ j : Fin m, Fin (n j)) : ℝ) ≤ D := by
  apply le_trans _ h.axes
  apply Nat.cast_le.mpr
  simp only [LayerSamplerAxis, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]
  exact Finset.sum_le_sum (fun _ _ => Nat.le_add_left _ _)

theorem allocatedSiteAxisWindowVolume_exp_bound (a : Σ j : Fin m, Fin (n j)) :
    allocatedSiteAxisWindowVolume (G := G) B rowSets a ≤ Real.exp (allocatedSiteAxisWindowLog D) := by
  have hC := allocatedSiteCoefficientLog_nonneg h.nonneg
  have hr := allocatedSiteCoefficientRadius_exp_bound B rowSets h a
  have hrows : ((rowSets a.1).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using h.rows a.1
  have hbase := two_mul_add_three_exp_bound hC hr
  unfold allocatedSiteAxisWindowVolume allocatedSiteAxisWindowLog
  exact pow_le_exp_mul_of_le_exp
    (by have hn := allocatedSiteCoefficientRadius_nonneg (G := G) B rowSets a; positivity)
    hbase (by positivity) _ hrows

theorem allocatedSiteFamilyWindowVolume_exp_bound :
    allocatedSiteFamilyWindowVolume (G := G) B rowSets ≤ Real.exp (allocatedSiteFamilyWindowLog D) := by
  have hD := h.nonneg
  have hA := allocatedSiteAxisWindowLog_nonneg hD
  have hn := allocatedIntegerAxes_card_le B rowSets h
  have hs := sum_le_exp_of_card_and_uniform_bound
    (allocatedSiteAxisWindowVolume (G := G) B rowSets) hA hn
    (allocatedSiteAxisWindowVolume_exp_bound B rowSets h)
  have hsum : 0 ≤ ∑ a, allocatedSiteAxisWindowVolume (G := G) B rowSets a :=
    Finset.sum_nonneg (fun a _ => allocatedSiteAxisWindowVolume_nonneg (G := G) B rowSets a)
  have hbase := one_add_le_exp_succ (by positivity : 0 ≤ D + D * allocatedSiteAxisWindowLog D) hs
  unfold allocatedSiteFamilyWindowVolume allocatedSiteFamilyWindowLog
  exact pow_le_exp_mul_of_le_exp (by positivity) hbase (by positivity) _ hn

theorem allocatedSitePointTolerance_inverse_exp_bound {δ E : ℝ} (hδ : 0 < δ)
    (hδE : δ⁻¹ ≤ Real.exp E) :
    (allocatedSitePointTolerance (G := G) B rowSets δ)⁻¹ ≤
      Real.exp (allocatedSitePointToleranceLog D E) := by
  have hvolume := allocatedSiteFamilyWindowVolume_exp_bound B rowSets h
  have hbase : allocatedSiteFamilyWindowVolume (G := G) B rowSets + 1 ≤
      Real.exp (allocatedSiteFamilyWindowLog D + 1) := by
    rw [add_comm]
    exact one_add_le_exp_succ (allocatedSiteFamilyWindowLog_nonneg h.nonneg) hvolume
  unfold allocatedSitePointTolerance allocatedSitePointToleranceLog
  rw [inv_div, div_eq_mul_inv]
  exact (mul_le_mul hbase hδE (inv_nonneg.mpr hδ.le) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformProductAccuracyLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3

def uniformProductAccuracyLog {A : Type*} [Semiring A] (D T E : A) : A :=
  D + D * (T + 4) + E

theorem uniformProductAccuracyLog_nonneg {D T E : ℝ}
    (hD : 0 ≤ D) (hT : 0 ≤ T) (hE : 0 ≤ E) :
    0 ≤ uniformProductAccuracyLog D T E := by unfold uniformProductAccuracyLog; positivity

theorem uniformProductAccuracy_inverse_exp_bound (N : ℕ) {C δ D T E : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hD : 0 ≤ D) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hN : (N : ℝ) ≤ D) (hCT : C ≤ Real.exp T) (hδE : δ⁻¹ ≤ Real.exp E) :
    (uniformProductAccuracy N C δ)⁻¹ ≤ Real.exp (uniformProductAccuracyLog D T E) := by
  have hNexp : (N : ℝ) + 1 ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hCexp : C + 2 ≤ Real.exp (T + 4) :=
    (by linarith : C + 2 ≤ 2 * C + 3).trans (two_mul_add_three_exp_bound hT hCT)
  have hpow := pow_le_exp_mul_of_le_exp (by positivity : 0 ≤ C + 2)
    hCexp (by positivity) N hN
  have hden : ((N : ℝ) + 1) * (C + 2) ^ N ≤ Real.exp (D + D * (T + 4)) :=
    (mul_le_mul hNexp hpow (by positivity) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  unfold uniformProductAccuracy
  apply inv_min_le_of_inv_le
  · rw [inv_one]
    exact Real.one_le_exp_iff.mpr (uniformProductAccuracyLog_nonneg hD hT hE)
  · rw [inv_div, div_eq_mul_inv]
    exact (mul_le_mul hden hδE (inv_nonneg.mpr hδ.le) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm

theorem uniformProductHalfAccuracy_inverse_exp_bound (N : ℕ) {C cap δ D T E : ℝ}
    (hC : 0 ≤ C) (hcap : 0 ≤ cap) (hcapC : cap ≤ C) (hδ : 0 < δ)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hN : (N : ℝ) ≤ D) (hCT : C ≤ Real.exp T) (hδE : δ⁻¹ ≤ Real.exp E) :
    ((uniformProductAccuracy N C δ / 2) / (cap + 1))⁻¹ ≤
      Real.exp (uniformProductAccuracyLog D T E + T + 2) := by
  have hu := uniformProductAccuracy_inverse_exp_bound N hC hδ hD hT hE hN hCT hδE
  have hcapexp : cap + 1 ≤ Real.exp (T + 1) := by
    calc
      _ ≤ 1 + C := by linarith
      _ ≤ _ := one_add_le_exp_succ hT hCT
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ = (uniformProductAccuracy N C δ)⁻¹ * (2 * (cap + 1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    _ ≤ Real.exp (uniformProductAccuracyLog D T E) * (Real.exp 1 * Real.exp (T + 1)) :=
      mul_le_mul hu (mul_le_mul htwo hcapexp (by positivity) (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedActiveSiteSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "activeAxes" => {a : gridAxes // allocatedActiveGrid B U b S a}
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "siteH" => (fun a : activeAxes =>
  allocatedNaturalSiteRadius (G := G) B (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a))) (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)

noncomputable def allocatedActiveSiteValues
    (z : (a : activeAxes) → CoefficientJetAxisRow (rowTypes) a.val.val)
    (s : Finset α) (a : activeAxes) : ℤ :=
  integerBooleanSitesFromRows (rowSets (ig a.val).1)
    (allocatedGridIntegerValues B U b S rowSets a.val (z a)) s

noncomputable def allocatedActiveSiteApproximation
    (e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : (a : activeAxes) → CoefficientJetAxisRow (rowTypes) a.val.val) : ℂ :=
  siteFamilyEval e (allocatedActiveSiteValues B U b S rowSets z)
    (fun s a => (allocatedActiveSiteValues B U b S rowSets z s a : ℝ) / axisN a.val)

include hR in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedActiveSiteApproximation_zero
    (e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (he : ∀ a i s r v, (siteH) a ≤ |v| → (e a).factor i s r v = 0)
    (z : (a : activeAxes) → CoefficientJetAxisRow (rowTypes) a.val.val)
    (hz : ∃ a, z a ∉ allocatedGridSiteWindow B rowSets U b S a.val) :
    allocatedActiveSiteApproximation B U b S rowSets e z = 0 := by
  obtain ⟨a, ha⟩ := hz
  rw [allocatedActiveSiteApproximation, siteFamilyEval_eq]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  have hH : 0 ≤ (siteH) a := by
    have h := allocatedNaturalSiteRadius_nonneg (G := G) B (ig a.val).1 (ig a.val).2 (rowSets (ig a.val).1)
    linarith
  exact reconstructedSiteEval_zero_off_window (rowSets (ig a.val).1) (e a)
    (allocatedGridNaturalScale_pos B U b hR S a.val) (hrows _) hH
    (allocatedSiteCoefficientRadius_sites (G := G) B rowSets (ig a.val)) (he a)
    (allocatedGridIntegerValues B U b S rowSets a.val (z a))
    (fun h => ha ((allocatedGridSiteWindow_integer B rowSets U b S a.val (z a)).mpr h))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)

local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell

include hq hsize in
theorem allocatedActiveGridMass_zero_off_site_window
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (z : (a : activeAxes) → CoefficientJetAxisRow (rowTypes) a.val.val)
    (hz : ∃ a, z a ∉ allocatedGridSiteWindow B rowSets U b S a.val) :
    (∏ a, (laws a.val (z a)).toReal) = 0 := by
  obtain ⟨a, ha⟩ := hz
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  rw [allocatedSupportedGridJetPMF_integer B U b hR hσ S rowSets x q r hcell]
  have hout : ¬∀ t, |(allocatedGridIntegerValues B U b S rowSets a.val (z a) t : ℝ)| ≤
      allocatedNaturalSupportRadius (G := G) B α (ig a.val).1 (ig a.val).2 * axisN a.val := by
    intro ht
    apply ha
    apply allocatedGridSiteWindow_mem B rowSets U b S a.val (z a)
    intro t
    exact (ht t).trans (mul_le_mul_of_nonneg_right
      (allocatedSiteCoefficientRadius_physical (G := G) B rowSets (ig a.val)) (Nat.cast_nonneg _))
  rw [allocatedNaturalPhysicalPoint_zero_off_window B U b hR hσ S (ig a.val).1 (ig a.val).2
    a.property q r hq hsize hcell (allocatedGridIntegerAxis_grid B U b S a.val)
    (rowSets (ig a.val).1) (hrows _) x _ hout, ENNReal.toReal_zero]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedWindowMajorant
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (p : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, PMF (CoefficientJetAxisRow O a.val))

local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

theorem allocatedGridWindowQuarter_le_majorant
    (selected : {a // allocatedGridAxis (I := I) U b S.value a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, Finset (CoefficientJetAxisRow O a.val))
    (hW : ∀ a, selected a → (W a).Nonempty)
    (E : ℝ) (δ A : ℝ≥0)
    (hbudget : E * (∏ a : {a // allocatedGridAxis (I := I) U b S.value a},
      if selected a then ((W a).card : ℝ) else 1) ≤ δ)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (y : EuclideanJetLayers U O) :
    restrictedChartDensity (mixedCoveredJetChart U o b hb bW d)
      (mixedCoveredJetRegion (O := O) (E := Q) U o b d
        (fun j _ => standardLatticeClosedQuarterBox (J j))) 1
      (fun z : MixedCoveredJetSource I O Q n d =>
        allocatedGridWindowWeight B U b S O selected W p
          (fun a => coefficientJetAxisEquiv O I n z.1 a.val) *
          (E * A / scale) / coveredJetArrayScale (O := O) U) y ≤
      allocatedProbabilityMajorant B U b S o
        (allocatedGridWindowPMF B U b S O selected W p hW) δ A d y := by
  let aux := allocatedGridWindowPMF B U b S O selected W p hW
  let chart := mixedCoveredJetChart (O := O) U o b hb bW d
  let small := mixedCoveredJetRegion (O := O) (E := Q) U o b d
    (fun j _ => standardLatticeClosedQuarterBox (J j))
  let rawW := fun z : MixedCoveredJetSource I O Q n d =>
    allocatedGridWindowWeight B U b S O selected W p
      (fun a => coefficientJetAxisEquiv O I n z.1 a.val) *
      (E * A / scale) / coveredJetArrayScale (O := O) U
  let rawP := fun z : MixedCoveredJetSource I O Q n d =>
    allocatedProbabilityGridDensity B U b S aux
      (fun a => coefficientJetAxisEquiv O I n z.1 a.val) *
      ((δ : ℝ) * A / scale) / coveredJetArrayScale (O := O) U
  have hs : 0 < scale := Finset.prod_pos
    (fun a _ => allocatedLongJetOutputScale_pos B U b S (O := O) a)
  have hc : 0 < coveredJetArrayScale (O := O) U := coveredJetArrayScale_pos U
  have hraw (z : MixedCoveredJetSource I O Q n d) : rawW z ≤ rawP z := by
    dsimp only [rawW, rawP]
    rw [allocatedGridWindowWeight_eq_probability B U b S O selected W p hW]
    let D := allocatedProbabilityGridDensity B U b S aux
      (fun a => coefficientJetAxisEquiv O I n z.1 a.val)
    let N : ℝ := ∏ a : {a // allocatedGridAxis (I := I) U b S.value a},
      if selected a then ((W a).card : ℝ) else 1
    change (N * D) * (E * A / scale) / coveredJetArrayScale (O := O) U ≤
      D * ((δ : ℝ) * A / scale) / coveredJetArrayScale (O := O) U
    calc
      _ = D * ((E * N) * A / scale) / coveredJetArrayScale (O := O) U := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget A.coe_nonneg) hs.le)
          (allocatedProbabilityGridDensity_nonneg B U b S aux _)) hc.le
  have hcompare : restrictedChartDensity chart small 1 rawW y ≤
      restrictedChartDensity chart small 1 rawP y := by
    by_cases hy : y ∈ chart '' small
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [restrictedChartDensity_apply chart small 1 rawW
        (mixedCoveredJetChart_injOn U o b hb bW d _
          (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
        restrictedChartDensity_apply chart small 1 rawP
        (mixedCoveredJetChart_injOn U o b hb bW d _
          (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
        one_mul, one_mul]
      exact hraw z
    · rw [restrictedChartDensity_zero chart small 1 rawW hy,
        restrictedChartDensity_zero chart small 1 rawP hy]
  exact hcompare.trans
    (allocatedProbabilityQuarter_le_majorant B U b S o aux hb bW d δ A C V hC hV y)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedProbabilityFourier
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (laws : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, PMF (CoefficientJetAxisRow O a.val))

theorem exists_allocated_probability_fourier (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ P)
    (hLip : (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), let _ : Fintype F := inst
    ∃ (frequency : F → JetAmbientIndex O J → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a i, |(frequency a i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
        allocatedErrorKernelCap B U b S (O := O) η A V ∧
      ∀ y, ‖(allocatedProbabilityTorusKernel B U b S o laws η A y : ℂ) -
        ∑ a, c a * ∏ i, CircleFourier.character (frequency a i • y i)‖ ≤ δ := by
  have h := allocatedProbabilityTorusKernel_bounds B U b S o laws η A C V hC hV
  have hl : LipschitzWith (allocatedErrorKernelLip B U b S (O := O) η A C V)
      (fun y => (allocatedProbabilityTorusKernel B U b S o laws η A y : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Complex.isometry_ofReal.dist_eq]
    exact h.2.dist_le_mul y z
  exact exists_ambient_torus_fourier_approximation _ _ _ hl
    (fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.1 y).1] using (h.1 y).2)
    hδ hP hdim hLip hδP

end Erdos3.VectorPolynomial

namespace Erdos3.BooleanCubeKernel

open Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m q : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin q) ((j : ℕ) + 1))

variable (laws : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
  PMF (CoefficientJetAxisRow (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) a.val))

theorem exists_allocated_probability_standard_fourier (d : ℕ) (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hdim : (Fintype.card (JetAmbientIndex jets J) : ℝ) ≤ P)
    (hLip : (allocatedErrorKernelLip B U b S (O := jets) η A C V : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), let _ : Fintype F := inst
    ∃ (frequency : F → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a j e, e.degree ≤ j.val + 1 → ∀ i,
        |(frequency a j e i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4) * d) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
        allocatedErrorKernelCap B U b S (O := jets) η A V ∧
      ∀ y, ‖(allocatedProbabilityMajorant B U b S o laws η A d
        (standardPhysicalJetMap U y) : ℂ) - coefficientTorusFourierSum U frequency c y‖ ≤ δ := by
  obtain ⟨F, inst, frequency, c, hcard, hfreq, hsum, herr⟩ :=
    exists_allocated_probability_fourier B U b S o laws η A C V hC hV hδ hP hdim hLip hδP
  let _ := inst
  refine ⟨F, inst, fun a => standardJetFrequency d (frequency a), c, hcard, ?_, hsum, ?_⟩
  · intro a j e he i
    exact standardJetFrequency_bound d (frequency a) (hfreq a) j e he i
  · intro y
    change ‖(allocatedProbabilityTorusKernel B U b S o laws η A
      (coveredJetAmbientTorus U d (standardPhysicalJetMap U y)) : ℂ) -
        ∑ a, c a * coefficientTorusCharacter U (standardJetFrequency d (frequency a)) y‖ ≤ δ
    simpa only [standardJetFrequency_character] using
      herr (coveredJetAmbientTorus U d (standardPhysicalJetMap U y))

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedSiteWindowProbability
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} {I : Fin m → Type*} {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

variable [Fintype G] [∀ j, Fintype (I j)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "activeAxes" => {a : gridAxes // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})

theorem allocatedGridSiteWindow_nonempty (a : gridAxes) :
    (allocatedGridSiteWindow B rowSets U b S a).Nonempty := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · refine ⟨(fun _ => 0), ?_⟩
    apply allocatedGridSiteWindow_mem
    intro t
    change |((0 : ℤ) : ℝ)| ≤ _
    rw [Int.cast_zero, abs_zero]
    exact mul_nonneg (allocatedSiteCoefficientRadius_nonneg (G := G) B rowSets ⟨j, i⟩)
      (Nat.cast_nonneg _)

theorem allocatedActiveSiteWindow_error_budget (hR : ∀ j, 0 < R j)
    {δ : ℝ} (hδ : 0 < δ) :
    (allocatedSitePointTolerance (G := G) B rowSets δ /
      allocatedActiveNaturalVolume B U b S rowSets) *
      (∏ a : gridAxes, if allocatedActiveGrid B U b S a then
        ((allocatedGridSiteWindow B rowSets U b S a).card : ℝ) else 1) ≤ δ := by
  have hn := allocatedActiveNaturalVolume_pos B U b hR S rowSets
  have ht := allocatedSitePointTolerance_spec (G := G) B rowSets hδ
  calc
    _ ≤ (allocatedSitePointTolerance (G := G) B rowSets δ /
          allocatedActiveNaturalVolume B U b S rowSets) *
        (allocatedSiteFamilyWindowVolume (G := G) B rowSets *
          allocatedActiveNaturalVolume B U b S rowSets) :=
      mul_le_mul_of_nonneg_left (allocatedActiveSiteWindow_volume B rowSets U b S hR)
        (div_nonneg ht.1.le hn.le)
    _ = allocatedSitePointTolerance (G := G) B rowSets δ *
        allocatedSiteFamilyWindowVolume (G := G) B rowSets := by field_simp
    _ ≤ δ := ht.2

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedFixedPathLiftSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)]
variable (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
variable (R σ : Fin m → ℝ)

local notation "degree" => layerSamplerDegree I n
local notation "Active" => {a // ¬P a}
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree P
local notation "Input" => (Σ a : {a : LayerSamplerAxis I n // ¬P a},
  B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)

omit [∀ a, DecidableEq (B a)] in
theorem allocatedFixedPathLiftMap_measurable
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ) (r : Coeff → ℝ) :
    Measurable (allocatedFixedPathLiftMap B P R σ lower width r) := by
  unfold allocatedFixedPathLiftMap jointSlicedPrincipal sigmaAxisSampler
    principalSliceSingleton principalSliceValue
  fun_prop

omit [∀ a, DecidableEq (B a)] in
theorem allocatedFixedPathLiftMap_norm_le (hR : ∀ j, R j ≠ 0)
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (r : Coeff → ℝ) (hr : ∀ e, |r e| ≤ 1)
    (x : Input → ℝ) (hx : ∀ p, |x p| ≤ 1) :
    ‖allocatedFixedPathLiftMap B P R σ lower width r x‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
  intro o
  have hp := principalSliceValue_abs_le
    (jointSlicedProfilePrincipal degree Subtype.val (unitProfilePrincipalSize (B := B))
      (fun a e => r ⟨a,e⟩) o.1)
    (lower o.1) (width o.1) (hwidth o.1) (fun p => x ⟨o.1,p⟩) (fun p => hx _)
  have hm := jointSlicedProfilePrincipal_unit_mass degree Subtype.val
    (fun a e => r ⟨a,e⟩) (fun _ _ => hr _) o.1
  have hc : |(1 / 4 : ℝ) * r ⟨o.1, constantCoefficientSlot _ _⟩| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_of_le_one_right (by norm_num) (hr _)
  simp only [allocatedFixedPathLiftMap, allocatedFixedPathPrincipal_eq B P R σ hR,
    allocatedFixedPathShift_eq B P R σ hR, Pi.add_apply]
  change |(1 / 4 : ℝ) * r ⟨o.1, constantCoefficientSlot _ _⟩ +
    principalSliceValue _ _ _ _| ≤ 2
  exact (abs_add_le _ _).trans ((add_le_add hc (hp.trans hm)).trans (by norm_num))

theorem allocatedFixedPathLiftDensity_zero_off_ball
    (hR : ∀ j, R j ≠ 0) (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : Active, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (r : Coeff → ℝ) (hr : ∀ e, |r e| ≤ 1)
    (z : Output → ℝ) (hz : 2 < ‖z‖) :
    allocatedFixedPathLiftDensity B P R σ hB lower width r z = 0 := by
  have hd := allocatedFixedPathLiftDensity_law_probability B P R σ hR hB lower width
    ha hδ hprincipal hw hl r hr
  have hb := allocatedFixedPathLiftDensity_cap_lipschitz B P R σ hR hB lower width
    ha hδ hprincipal hw hl r hr
  have hm := allocatedFixedPathLiftMap_measurable B P R σ lower width r
  apply continuousDensity_zero_off_closed volume _ hb.2.continuous hd.2.1
    (S := Metric.closedBall 0 2) Metric.isClosed_closedBall ?_ z
    (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz)
  rw [← hd.1]
  apply (ae_map_iff hm.aemeasurable Metric.isClosed_closedBall.measurableSet).mpr
  filter_upwards [unitBoxMeasure_ae] with x hx
  simpa only [dist_zero_right] using
    allocatedFixedPathLiftMap_norm_le B P R σ hR lower width hwidth r hr x
    (fun p => by rw [abs_of_nonneg (hx p).1.le]; exact (hx p).2)

theorem allocatedFixedPathLiftDensity_compact
    (hR : ∀ j, R j ≠ 0) (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : Active, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (r : Coeff → ℝ) (hr : ∀ e, |r e| ≤ 1) :
    HasCompactSupport (allocatedFixedPathLiftDensity B P R σ hB lower width r) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Output → ℝ) 2)
  intro z hz
  exact allocatedFixedPathLiftDensity_zero_off_ball B P R σ hR hB lower width hwidth
    ha hδ hprincipal hw hl r hr z
    (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastContinuousRetainedExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite

universe u v w uR

variable {R : Type uR} {A : Type u} {S : Type v}
variable [Fintype R] [Fintype A] [Fintype S]
variable (e : R → A → ScalarSiteExpansion.{v,w} S)

noncomputable def forecastSiteMixtureCoefficient (c : R → ℂ)
    (t : Σ r, ∀ a, (e r a).Term) : ℂ :=
  c t.1 * siteFamilyCoefficient (e t.1) t.2

theorem forecastSiteMixture_expansion (c : R → ℂ)
    (y : S → A → ℤ) (x : S → A → ℝ) :
    (∑ r, c r * siteFamilyEval (e r) y x) =
      ∑ t : Σ r, ∀ a, (e r a).Term,
        forecastSiteMixtureCoefficient e c t * ∏ s,
          siteFamilyFactor (e t.1) t.2 s
            (fun a => (y s a : ZMod ((e t.1 a).period (t.2 a)))) (x s) := by
  simp only [Fintype.sum_sigma, forecastSiteMixtureCoefficient, siteFamilyEval,
    Finset.mul_sum, mul_assoc]

omit [Fintype S] in
theorem forecastSiteMixture_coefficient_mass
    {T D C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ r a, (e r a).Bounds (T a) (D a) (C a) L (H a))
    (hC : ∀ a, 0 ≤ C a) (c : R → ℂ) {M : ℝ}
    (hc : (∑ r, ‖c r‖) ≤ M) :
    (∑ t : Σ r, ∀ a, (e r a).Term, ‖forecastSiteMixtureCoefficient e c t‖) ≤
      M * ∏ a, C a := by
  exact sigma_sum_coefficient_norm_le c (fun r => siteFamilyCoefficient (e r))
    (Finset.prod_nonneg (fun a _ => hC a)) hc
    (fun r => siteFamily_coefficient_le (e r) (he r))

theorem forecastResidueWeight_mass (w : R → ℝ) (a : R → ℂ)
    (hw : ∀ r, 0 ≤ w r) (hmass : ∑ r, w r ≤ 1) (ha : ∀ r, ‖a r‖ ≤ 1) :
    (∑ r, ‖(w r : ℂ) * a r‖) ≤ 1 := by
  apply le_trans (Finset.sum_le_sum (fun r _ => ?_)) hmass
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw r)]
  exact mul_le_of_le_one_right (hw r) (ha r)

omit [Fintype S] in
theorem forecastSiteMixture_weighted_mass
    {T D C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ r a, (e r a).Bounds (T a) (D a) (C a) L (H a))
    (hC : ∀ a, 0 ≤ C a) (w : R → ℝ) (a : R → ℂ)
    (hw : ∀ r, 0 ≤ w r) (hmass : ∑ r, w r ≤ 1) (ha : ∀ r, ‖a r‖ ≤ 1) :
    (∑ t : Σ r, ∀ a, (e r a).Term,
      ‖forecastSiteMixtureCoefficient e (fun r => (w r : ℂ) * a r) t‖) ≤ ∏ a, C a := by
  simpa only [one_mul] using forecastSiteMixture_coefficient_mass e he hC
    (fun r => (w r : ℂ) * a r) (forecastResidueWeight_mass w a hw hmass ha)

omit [Fintype S] in

theorem forecastSiteMixture_inactive_mass
    {Ω Z : Type*} [Fintype Ω]
    {T D C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ r a, (e r a).Bounds (T a) (D a) (C a) L (H a))
    (hC : ∀ a, 0 ≤ C a)
    (p : FiniteProbabilityWeights Ω) (gridPoint : Ω → Z) (residue : Ω → R)
    (a : R → ℂ) (ha : ∀ r, ‖a r‖ ≤ 1) (z : Z) :
    (∑ t : Σ r, ∀ a, (e r a).Term,
      ‖forecastSiteMixtureCoefficient e (fun r =>
        (p.fiberMean residue r (fun i => if gridPoint i = z then 1 else 0) : ℂ) * a r) t‖) ≤
      p.fiberMean gridPoint z (fun _ => 1) * ∏ a, C a :=
  forecastSiteMixture_coefficient_mass e he hC _
    (inactiveResidueCoefficient_mass_le p gridPoint residue a ha z)

theorem forecastSiteMixture_error (c μ : R → ℂ)
    (y : S → A → ℤ) (x : S → A → ℝ) {M δ : ℝ}
    (hδ : 0 ≤ δ) (hc : (∑ r, ‖c r‖) ≤ M)
    (he : ∀ r, ‖μ r - siteFamilyEval (e r) y x‖ ≤ δ) :
    ‖(∑ r, c r * μ r) - (∑ r, c r * siteFamilyEval (e r) y x)‖ ≤ M * δ := by
  rw [forecastSiteMixture_expansion]
  exact sigma_sum_approximation_error c μ (fun r => siteFamilyCoefficient (e r))
    (fun r k => ∏ s, siteFamilyFactor (e r) k s
      (fun a => (y s a : ZMod ((e r a).period (k a)))) (x s)) hδ hc he

theorem forecastSiteMixture_weighted_error (w : R → ℝ) (a μ : R → ℂ)
    (hw : ∀ r, 0 ≤ w r) (hmass : ∑ r, w r ≤ 1) (ha : ∀ r, ‖a r‖ ≤ 1)
    (y : S → A → ℤ) (x : S → A → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ r, ‖μ r - siteFamilyEval (e r) y x‖ ≤ δ) :
    ‖(∑ r, (w r : ℂ) * a r * μ r) -
      (∑ r, (w r : ℂ) * a r * siteFamilyEval (e r) y x)‖ ≤ δ := by
  simpa only [one_mul] using forecastSiteMixture_error e
    (fun r => (w r : ℂ) * a r) μ y x hδ (forecastResidueWeight_mass w a hw hmass ha) he

theorem forecastSiteMixture_twisted_error (c μ : R → ℂ)
    (y : S → A → ℤ) (x : S → A → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : (∑ r, ‖c r‖) ≤ 1)
    (he : ∀ r, ‖μ r - siteFamilyEval (e r) y x‖ ≤ δ)
    (G χ : S → ℂ) (hG : ∀ s, ‖G s‖ ≤ 1) (hχ : ∀ s, ‖χ s‖ ≤ 1) :
    ‖((∑ r, c r * μ r) * ∏ s, χ s * G s) -
      ((∑ r, c r * siteFamilyEval (e r) y x) * ∏ s, χ s * G s)‖ ≤ δ := by
  rw [← sub_mul, norm_mul]
  have hprod : ‖∏ s, χ s * G s‖ ≤ 1 := by
    rw [norm_prod]
    apply (Finset.prod_le_prod₀ (fun s _ => norm_nonneg _) (fun s _ => ?_)).trans_eq
      Finset.prod_const_one
    rw [norm_mul]
    exact (mul_le_mul (hχ s) (hG s) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans
    (by simpa only [one_mul] using forecastSiteMixture_error e c μ y x hδ hc he)

theorem forecastSiteMixture_twisted_expansion (c : R → ℂ)
    (y : S → A → ℤ) (x : S → A → ℝ) (G χ : S → ℂ) :
    (∑ r, c r * siteFamilyEval (e r) y x) * (∏ s, χ s * G s) =
      ∑ t : Σ r, ∀ a, (e r a).Term,
        forecastSiteMixtureCoefficient e c t * ∏ s,
          (χ s * G s) * siteFamilyFactor (e t.1) t.2 s
            (fun a => (y s a : ZMod ((e t.1 a).period (t.2 a)))) (x s) := by
  rw [forecastSiteMixture_expansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.prod_mul_distrib]
  ring

omit [Fintype R] [Fintype S] in

theorem forecastSiteMixture_factor_bounds
    {T D C H : A → ℝ} {L K : ℝ≥0}
    (he : ∀ r a, (e r a).Bounds (T a) (D a) (C a) L (H a))
    (t : Σ r, ∀ a, (e r a).Term) (s : S)
    (r : ∀ a, ZMod ((e t.1 a).period (t.2 a)))
    (G : (A → ℝ) → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) (hGL : LipschitzWith K G)
    (χ : ℂ) (hχ : ‖χ‖ ≤ 1) :
    (∀ x, ‖(χ * G x) * siteFamilyFactor (e t.1) t.2 s r x‖ ≤ 1) ∧
      LipschitzWith (K + Fintype.card A * L)
        (fun x => (χ * G x) * siteFamilyFactor (e t.1) t.2 s r x) := by
  obtain ⟨hb, hL⟩ := siteFamilyFactor_bounds (e t.1) (he t.1) t.2 s r
  have hχG : ∀ x, ‖χ * G x‖ ≤ 1 := by
    intro x
    rw [norm_mul]
    exact (mul_le_mul hχ (hG x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hχGL : LipschitzWith K (fun x => χ * G x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
      (by simpa only [dist_eq_norm] using hGL.dist_le_mul x y)
  refine ⟨fun x => ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hχG x) (hb x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · simpa only [one_mul, add_comm] using
      lipschitz_mul_of_bounds (fun x => χ * G x) (siteFamilyFactor (e t.1) t.2 s r)
        hχGL hL (Bf := 1) (Bg := 1) hχG hb

omit [Fintype R] [Fintype S] in
theorem forecastSiteMixture_factor_support
    {T D C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ r a, (e r a).Bounds (T a) (D a) (C a) L (H a))
    (t : Σ r, ∀ a, (e r a).Term) (s : S)
    (r : ∀ a, ZMod ((e t.1 a).period (t.2 a)))
    (G : (A → ℝ) → ℂ) (χ : ℂ) (x : A → ℝ)
    (hx : ∃ a, H a ≤ |x a|) :
    (χ * G x) * siteFamilyFactor (e t.1) t.2 s r x = 0 := by
  rw [siteFamilyFactor_support (e t.1) (he t.1) t.2 s r x hx, mul_zero]

omit [Fintype R] [Fintype S] in

theorem forecastSiteMixture_factor_comp_bounds
    {X : Type*} [PseudoMetricSpace X]
    {T D C H : A → ℝ} {L K Kcoord : ℝ≥0}
    (he : ∀ r a, (e r a).Bounds (T a) (D a) (C a) L (H a))
    (t : Σ r, ∀ a, (e r a).Term) (s : S)
    (r : ∀ a, ZMod ((e t.1 a).period (t.2 a)))
    (G : X → ℂ) (hG : ∀ x, ‖G x‖ ≤ 1) (hGL : LipschitzWith K G)
    (coord : X → A → ℝ) (hcoord : LipschitzWith Kcoord coord)
    (χ : ℂ) (hχ : ‖χ‖ ≤ 1) :
    (∀ x, ‖(χ * G x) * siteFamilyFactor (e t.1) t.2 s r (coord x)‖ ≤ 1) ∧
      LipschitzWith (K + (Fintype.card A * L) * Kcoord)
        (fun x => (χ * G x) * siteFamilyFactor (e t.1) t.2 s r (coord x)) := by
  obtain ⟨hb, hL⟩ := siteFamilyFactor_bounds (e t.1) (he t.1) t.2 s r
  have hχG : ∀ x, ‖χ * G x‖ ≤ 1 := by
    intro x
    rw [norm_mul]
    exact (mul_le_mul hχ (hG x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hχGL : LipschitzWith K (fun x => χ * G x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
      (by simpa only [dist_eq_norm] using hGL.dist_le_mul x y)
  refine ⟨fun x => ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hχG x) (hb (coord x)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · simpa only [one_mul, add_comm, Function.comp_def] using
      lipschitz_mul_of_bounds (fun x => χ * G x)
        (fun x => siteFamilyFactor (e t.1) t.2 s r (coord x))
        hχGL (hL.comp hcoord) (Bf := 1) (Bg := 1) hχG (fun x => hb (coord x))

omit [Fintype R] [Fintype S] in
theorem forecastSiteMixture_factor_comp_support
    {X : Type*} {T D C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ r a, (e r a).Bounds (T a) (D a) (C a) L (H a))
    (t : Σ r, ∀ a, (e r a).Term) (s : S)
    (r : ∀ a, ZMod ((e t.1 a).period (t.2 a)))
    (G : X → ℂ) (coord : X → A → ℝ) (χ : ℂ) (x : X)
    (hx : ∃ a, H a ≤ |coord x a|) :
    (χ * G x) * siteFamilyFactor (e t.1) t.2 s r (coord x) = 0 := by
  rw [siteFamilyFactor_support (e t.1) (he t.1) t.2 s r (coord x) hx, mul_zero]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X J : Type*} [Fintype G] [Fintype X]
  [Fintype J] [DecidableEq J]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
variable (R σ : Fin m → ℝ)
variable (s : Empty ↪ J) (root : J → ℤ) (D : Matrix Empty J ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "degree" => layerSamplerDegree I n
local notation "Active" => {a // ¬P a}
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree P
local notation "Input" => (Σ a : {a : LayerSamplerAxis I n // ¬P a},
  B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)

variable (hR : ∀ j, R j ≠ 0) (hB : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, 4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
  (hprincipal : ∀ j : {a : LayerSamplerAxis I n // ¬P a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
  (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
  (r : ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) P → ℝ) (hr : ∀ e, |r e| ≤ 1)

noncomputable def allocatedFixedPathForecastDensity :
    ((Spatial → ℝ) × (Output → ℝ)) → ℝ :=
  binaryDensity (canonicalZeroSpatialJointDensity s root D hp hW hL)
    (allocatedFixedPathLiftDensity B P R σ hB lower width r)

local notation "f" => canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL
local notation "g" => allocatedFixedPathLiftDensity B P R σ hB lower width r
local notation "density" => allocatedFixedPathForecastDensity (X := X) B P R σ s root D hp hW hL
  hB lower width r

include hR ha hδ hprincipal hw hl hr

theorem allocatedFixedPathForecastDensity_probability_data :
    (∀ y, 0 ≤ density y) ∧ Integrable density ∧ (∫ y, density y) = 1 := by
  have hf := canonicalZeroSpatialJointDensity_probability_data (X := X) s root D hp hW hL
  have hg := allocatedFixedPathLiftDensity_law_probability B P R σ hR hB lower width
    ha hδ hprincipal hw hl r hr
  refine ⟨fun y => mul_nonneg (hf.1 y.1) (hg.2.1 y.2),
    binaryDensity_integrable hf.2.1 hg.2.2.1, ?_⟩
  change (∫ y, binaryDensity f g y ∂volume.prod volume) = 1
  rw [binaryDensity_mass, hf.2.2, hg.2.2.2, one_mul]

theorem allocatedFixedPathForecastDensity_cap_lipschitz
    {κ : ℝ} (hκ : 0 < κ) (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|) :
    let C := Real.toNNReal (anisotropicSpatialDensityCap s κ) + 1
    let K := Real.toNNReal (anisotropicSpatialDensityLip s κ)
    let A := allocatedFixedPathLiftRowCap P ha hδ
    let Cs := C ^ Fintype.card X
    let Ks := Fintype.card X * K * C ^ Fintype.card X
    let Cl := ∏ j, A j
    let Kl := (∏ j, (A j + 1)) * ∑ j, A j * (2 * A j)
    (∀ y, density y ∈ Set.Icc (0 : ℝ) (Cs * Cl)) ∧
      LipschitzWith (Cl * Ks + Cs * Kl) density := by
  intro C K A Cs Ks Cl Kl
  have hf := canonicalZeroSpatialJointDensity_bounds (X := X) s root D hp hW hL
    hκ hroot hminor
  have hg := allocatedFixedPathLiftDensity_cap_lipschitz B P R σ hR hB lower width
    ha hδ hprincipal hw hl r hr
  have hgcap : ∀ y, g y ∈ Set.Icc (0 : ℝ) Cl := by
    simpa only [Cl, A, NNReal.coe_prod] using hg.1
  exact ⟨binaryDensity_cap f g Cs Cl hf.1 hgcap,
    binaryDensity_lipschitz f g Cs Cl Ks Kl hf.1 hgcap hf.2 hg.2⟩

theorem allocatedFixedPathForecastDensity_image_law
    {κ : ℝ} (hκ : 0 < κ) (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|) :
    (sigmaAxisMeasure (fun _ : X => Measure.map
      (canonicalSpatialKernelMap s root D (W := W) (L := L))
      (realDensityMeasure volume (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ Empty))))).prod
        ((unitBoxMeasure Input).map (allocatedFixedPathLiftMap B P R σ lower width r)) =
      realDensityMeasure volume density := by
  have hf := canonicalZeroSpatialJointDensity_bounds (X := X) s root D hp hW hL
    hκ hroot hminor
  have hg := allocatedFixedPathLiftDensity_cap_lipschitz B P R σ hR hB lower width
    ha hδ hprincipal hw hl r hr
  have hglaw := allocatedFixedPathLiftDensity_law_probability B P R σ hR hB lower width
    ha hδ hprincipal hw hl r hr
  rw [canonicalZeroSpatialJointDensity_image_law s root D hp hW hL, hglaw.1]
  exact binaryDensity_measure volume volume f g hf.2.continuous.measurable
    hg.2.continuous.measurable (fun y => (hf.1 y).1)

omit hR ha hδ hprincipal hw hl hr in
private theorem fixedPathDensity_unit_factor {Y : Type*} [PseudoMetricSpace Y]
    (φ : Y → ℝ) (C K : ℝ≥0) (hf : ∀ y, φ y ∈ Set.Icc (0 : ℝ) C)
    (hK : LipschitzWith K φ) :
    let F := fun y => (φ y : ℂ) / ((C : ℝ) + 1 : ℝ)
    (∀ y, ‖F y‖ ≤ 1) ∧ LipschitzWith K F ∧
      (∀ y, (φ y : ℂ) = (((C : ℝ) + 1 : ℝ) : ℂ) * F y) := by
  intro F
  have hpos : (0 : ℝ) < C + 1 := by positivity
  have hden : ‖(((C : ℝ) + 1 : ℝ) : ℂ)‖ = (C : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    change ‖(φ y : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ)‖ ≤ 1
    rw [norm_div, hden, Complex.norm_real, Real.norm_of_nonneg (hf y).1]
    exact (div_le_one hpos).mpr ((hf y).2.trans (by linarith))
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((φ x : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ))
      ((φ y : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ)) ≤ (K : ℝ) * dist x y
    rw [dist_eq_norm, ← sub_div, norm_div, ← Complex.ofReal_sub, Complex.norm_real, hden]
    have hd := hK.dist_le_mul x y
    rw [dist_eq_norm] at hd
    exact (div_le_self (norm_nonneg _) (by linarith [C.coe_nonneg] : (1 : ℝ) ≤ C + 1)).trans hd
  · intro y
    change (φ y : ℂ) = (((C : ℝ) + 1 : ℝ) : ℂ) *
      ((φ y : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

theorem allocatedFixedPathForecastDensity_normalized_bounds
    {κ : ℝ} (hκ : 0 < κ) (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|) :
    let C := Real.toNNReal (anisotropicSpatialDensityCap s κ) + 1
    let K := Real.toNNReal (anisotropicSpatialDensityLip s κ)
    let A := allocatedFixedPathLiftRowCap P ha hδ
    let Cs := C ^ Fintype.card X
    let Ks := Fintype.card X * K * C ^ Fintype.card X
    let Cl := ∏ j, A j
    let Kl := (∏ j, (A j + 1)) * ∑ j, A j * (2 * A j)
    let H : ℝ := Cs * Cl + 1
    let F := fun y => (density y : ℂ) / (H : ℂ)
    (∀ y, ‖F y‖ ≤ 1) ∧ LipschitzWith (Cl * Ks + Cs * Kl) F ∧
      (∀ y, (density y : ℂ) = (H : ℂ) * F y) := by
  intro C K A Cs Ks Cl Kl H F
  have hb := allocatedFixedPathForecastDensity_cap_lipschitz (X := X)
    B P R σ s root D hp hW hL hR hB lower width ha hδ hprincipal hw hl r hr
    hκ hroot hminor
  exact fixedPathDensity_unit_factor density (Cs * Cl) (Cl * Ks + Cs * Kl) hb.1 hb.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X J : Type*} [Fintype G] [Fintype X]
  [Fintype J] [DecidableEq J]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
variable (R σ : Fin m → ℝ)
variable (s : Empty ↪ J) (root : J → ℤ) (D : Matrix Empty J ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "degree" => layerSamplerDegree I n
local notation "Active" => {a // ¬P a}
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree P
local notation "Input" => (Σ a : {a : LayerSamplerAxis I n // ¬P a},
  B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)

variable (hR : ∀ j, R j ≠ 0) (hB : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, 4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
  (hprincipal : ∀ j : {a : LayerSamplerAxis I n // ¬P a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
  (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
  (r : ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) P → ℝ) (hr : ∀ e, |r e| ≤ 1)

local notation "ContinuousCoord" => ((Spatial → ℝ) × (Output → ℝ))
local notation "density" => allocatedFixedPathForecastDensity (X := X) B P R σ s root D hp hW hL
  hB lower width r

attribute [local instance] ScalarSiteExpansion.termFinite

include hR ha hδ hprincipal hw hl hr

theorem forecastInactive_actual_smooth_factor_bounds
    {κ : ℝ} (hκ : 0 < κ) (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|)
    {Inactive Cell Site : Type*} [Fintype Inactive]
    (e : Cell → Inactive → ScalarSiteExpansion Site)
    {Tsite Dsite Csite Hsite : Inactive → ℝ} {Lsite : ℝ≥0}
    (he : ∀ cell a, (e cell a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    (t : Σ cell, ∀ a, (e cell a).Term) (site : Site)
    (res : ∀ a, ZMod ((e t.1 a).period (t.2 a)))
    (χ : ℂ) (hχ : ‖χ‖ ≤ 1) :
    let C := Real.toNNReal (anisotropicSpatialDensityCap s κ) + 1
    let K := Real.toNNReal (anisotropicSpatialDensityLip s κ)
    let Acap := allocatedFixedPathLiftRowCap P ha hδ
    let Cs := C ^ Fintype.card X
    let Ks := Fintype.card X * K * C ^ Fintype.card X
    let Cl := ∏ j, Acap j
    let Kl := (∏ j, (Acap j + 1)) * ∑ j, Acap j * (2 * Acap j)
    let H : ℝ := Cs * Cl + 1
    let F := fun y : ContinuousCoord × (Inactive → ℝ) => (density y.1 : ℂ) / (H : ℂ)
    let factor := fun y : ContinuousCoord × (Inactive → ℝ) =>
      (χ * F y) * siteFamilyFactor (e t.1) t.2 site res y.2
    (∀ y, ‖factor y‖ ≤ 1) ∧
      LipschitzWith (Cl * Ks + Cs * Kl + Fintype.card Inactive * Lsite) factor ∧
      (∀ y, (∃ a, Hsite a ≤ |y.2 a|) → factor y = 0) ∧
      (∀ y, (χ * (density y.1 : ℂ)) * siteFamilyFactor (e t.1) t.2 site res y.2 =
        (H : ℂ) * factor y) := by
  intro C K Acap Cs Ks Cl Kl H F factor
  have hb := allocatedFixedPathForecastDensity_normalized_bounds (X := X)
    B P R σ s root D hp hW hL hR hB lower width ha hδ hprincipal hw hl r hr
    hκ hroot hminor
  have hF : ∀ y : ContinuousCoord × (Inactive → ℝ), ‖F y‖ ≤ 1 := fun y => hb.1 y.1
  have hFL : LipschitzWith (Cl * Ks + Cs * Kl) F := by
    simpa only [Function.comp_def, mul_one] using hb.2.1.comp
      (LipschitzWith.prod_fst (α := ContinuousCoord) (β := Inactive → ℝ))
  have hfactor := forecastSiteMixture_factor_comp_bounds e he t site res
    F hF hFL Prod.snd
    (LipschitzWith.prod_snd (α := ContinuousCoord) (β := Inactive → ℝ)) χ hχ
  refine ⟨hfactor.1, ?_, ?_, ?_⟩
  · simpa only [mul_one] using hfactor.2
  · intro y hy
    exact forecastSiteMixture_factor_comp_support e he t site res F Prod.snd χ y hy
  · intro y
    have hnorm : (density y.1 : ℂ) = (H : ℂ) * F y := hb.2.2 y.1
    change (χ * (density y.1 : ℂ)) * siteFamilyFactor (e t.1) t.2 site res y.2 =
      (H : ℂ) * ((χ * F y) * siteFamilyFactor (e t.1) t.2 site res y.2)
    rw [hnorm]
    ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X J : Type*} [Fintype G] [Fintype X]
  [Fintype J] [DecidableEq J]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
variable (R σ : Fin m → ℝ)
variable (s : Empty ↪ J) (root : J → ℤ) (D : Matrix Empty J ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "degree" => layerSamplerDegree I n
local notation "Active" => {a // ¬P a}
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree P
local notation "Input" => (Σ a : {a : LayerSamplerAxis I n // ¬P a},
  B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)

variable (hR : ∀ j, R j ≠ 0) (hB : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, 4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
  (hprincipal : ∀ j : {a : LayerSamplerAxis I n // ¬P a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
  (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
  (r : ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) P → ℝ) (hr : ∀ e, |r e| ≤ 1)

local notation "f" => canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL
local notation "g" => allocatedFixedPathLiftDensity B P R σ hB lower width r
local notation "density" => allocatedFixedPathForecastDensity (X := X) B P R σ s root D hp hW hL
  hB lower width r

include hR ha hδ hprincipal hw hl hr

theorem allocatedFixedPathForecastDensity_zero_off_ball
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (z : (Spatial → ℝ) × (Output → ℝ)) (hz : 3 < ‖z‖) : density z = 0 := by
  have hor : 3 < ‖z.1‖ ∨ 3 < ‖z.2‖ := by
    simpa only [Prod.norm_def, lt_max_iff] using hz
  rcases hor with hsp | hlift
  · change f z.1 * g z.2 = 0
    rw [canonicalZeroSpatialJointDensity_zero_outside s root D hp hW hL hroot z.1 hsp,
      zero_mul]
  · change f z.1 * g z.2 = 0
    rw [allocatedFixedPathLiftDensity_zero_off_ball B P R σ hR hB lower width hwidth
      ha hδ hprincipal hw hl r hr z.2 (by linarith), mul_zero]

theorem allocatedFixedPathForecastDensity_compact
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1) :
    HasCompactSupport density := by
  apply HasCompactSupport.intro
    (isCompact_closedBall (0 : (Spatial → ℝ) × (Output → ℝ)) 3)
  intro z hz
  exact allocatedFixedPathForecastDensity_zero_off_ball B P R σ s root D hp hW hL
    hR hB lower width ha hδ hprincipal hw hl r hr hroot hwidth z
    (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite

private theorem forecast_singleton_site_eval
    {A : Type*} [Fintype A] (e : A → ScalarSiteExpansion (Finset Empty))
    (z : A → ℤ) (x : A → ℝ) :
    siteFamilyEval e (fun _ => z) (fun _ => x) =
      ∑ k, siteFamilyCoefficient e k * siteFamilyFactor e k ∅
        (fun a => (z a : ZMod ((e a).period (k a)))) x := by
  simp only [siteFamilyEval, Fintype.prod_unique]
  rfl

theorem forecastRetained_normalized_expansion
    {Q A : Type*} [Fintype Q] [Fintype A]
    {Cell : Q → Type*} [∀ q, Fintype (Cell q)]
    (e : ∀ q, Cell q → A → ScalarSiteExpansion (Finset Empty))
    (c : ∀ q, Cell q → ℂ) (phase : Q → ℂ)
    (z : A → ℤ) (x : A → ℝ) (G H F : ℂ) (hG : G = H * F) :
    G * (∑ q, (∑ r, c q r * siteFamilyEval (e q r) (fun _ => z) (fun _ => x)) * phase q) =
      ∑ t : Σ q, Σ r : Cell q, ∀ a, (e q r a).Term,
        (H * forecastSiteMixtureCoefficient (e t.1) (c t.1) t.2) *
          ((phase t.1 * F) * siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) x) := by
  simp_rw [forecast_singleton_site_eval]
  rw [Fintype.sum_sigma]
  simp only [Finset.mul_sum, Finset.sum_mul, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [forecastSiteMixtureCoefficient]
  rw [hG]
  ring

theorem forecastRetained_normalized_coefficient_mass
    {Q A : Type*} [Fintype Q] [Fintype A]
    {Cell : Q → Type*} [∀ q, Fintype (Cell q)]
    (e : ∀ q, Cell q → A → ScalarSiteExpansion (Finset Empty))
    (c : ∀ q, Cell q → ℂ) {H M : ℝ} (hH : 0 ≤ H)
    (hmass : (∑ q, ∑ t : Σ r : Cell q, ∀ a, (e q r a).Term,
      ‖forecastSiteMixtureCoefficient (e q) (c q) t‖) ≤ M) :
    (∑ t : Σ q, Σ r : Cell q, ∀ a, (e q r a).Term,
      ‖(H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (c t.1) t.2‖) ≤ H * M := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hH, Fintype.sum_sigma]
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by simpa only [Fintype.sum_sigma] using hmass) hH

end Erdos3

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X J : Type*} [Fintype G] [Fintype X]
  [Fintype J] [DecidableEq J]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
variable (R σ : Fin m → ℝ)
variable (s : Empty ↪ J) (root : J → ℤ) (D : Matrix Empty J ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "degree" => layerSamplerDegree I n
local notation "Active" => {a // ¬P a}
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree P
local notation "Input" => (Σ a : {a : LayerSamplerAxis I n // ¬P a},
  B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)

variable (hR : ∀ j, R j ≠ 0) (hB : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, 4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
  (hprincipal : ∀ j : {a : LayerSamplerAxis I n // ¬P a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
  (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
  (r : ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) P → ℝ) (hr : ∀ e, |r e| ≤ 1)

local notation "ContinuousCoord" => ((Spatial → ℝ) × (Output → ℝ))
local notation "density" => allocatedFixedPathForecastDensity (X := X) B P R σ s root D hp hW hL
  hB lower width r

attribute [local instance] ScalarSiteExpansion.termFinite

include hR ha hδ hprincipal hw hl hr

theorem forecastRetained_actual_smooth_expansion
    {κ : ℝ} (hκ : 0 < κ) (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|)
    {Q Inactive : Type*} [Fintype Q] [Fintype Inactive]
    {Cell : Q → Type*} [∀ q, Fintype (Cell q)]
    (e : ∀ q, Cell q → Inactive → ScalarSiteExpansion (Finset Empty))
    {Tsite Dsite Csite Hsite : Inactive → ℝ} {Lsite : ℝ≥0}
    (he : ∀ q cell i, (e q cell i).Bounds (Tsite i) (Dsite i) (Csite i) Lsite (Hsite i))
    (c : ∀ q, Cell q → ℂ) (phase : Q → ℂ) (hphase : ∀ q, ‖phase q‖ ≤ 1)
    {M : ℝ} (hmass : (∑ q, ∑ t : Σ cell : Cell q, ∀ i, (e q cell i).Term,
      ‖forecastSiteMixtureCoefficient (e q) (c q) t‖) ≤ M) :
    let C := Real.toNNReal (anisotropicSpatialDensityCap s κ) + 1
    let K := Real.toNNReal (anisotropicSpatialDensityLip s κ)
    let Acap := allocatedFixedPathLiftRowCap P ha hδ
    let Cs := C ^ Fintype.card X
    let Ks := Fintype.card X * K * C ^ Fintype.card X
    let Cl := ∏ j, Acap j
    let Kl := (∏ j, (Acap j + 1)) * ∑ j, Acap j * (2 * Acap j)
    let H : ℝ := Cs * Cl + 1
    let F := fun y : ContinuousCoord × (Inactive → ℝ) => (density y.1 : ℂ) / (H : ℂ)
    let Term := Σ q, Σ cell : Cell q, ∀ i, (e q cell i).Term
    let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (c t.1) t.2
    let factor := fun (t : Term) (z : Inactive → ℤ) (y : ContinuousCoord × (Inactive → ℝ)) =>
      (phase t.1 * F y) * siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
        (fun i => (z i : ZMod ((e t.1 t.2.1 i).period (t.2.2 i)))) y.2
    (∑ t : Term, ‖coeff t‖) ≤ H * M ∧
      (∀ t z y, ‖factor t z y‖ ≤ 1) ∧
      (∀ t z, LipschitzWith (Cl * Ks + Cs * Kl + Fintype.card Inactive * Lsite) (factor t z)) ∧
      ∀ (z : Inactive → ℤ) (y : ContinuousCoord × (Inactive → ℝ)),
        (density y.1 : ℂ) *
          (∑ q, (∑ cell, c q cell * siteFamilyEval (e q cell)
            (fun _ => z) (fun _ => y.2)) * phase q) =
          ∑ t : Term, coeff t * factor t z y := by
  intro C K Acap Cs Ks Cl Kl H F Term coeff factor
  have hb := allocatedFixedPathForecastDensity_normalized_bounds (X := X)
    B P R σ s root D hp hW hL hR hB lower width ha hδ hprincipal hw hl r hr
    hκ hroot hminor
  have hterm (t : Term) (z : Inactive → ℤ) :=
    forecastInactive_actual_smooth_factor_bounds (X := X)
      B P R σ s root D hp hW hL hR hB lower width ha hδ hprincipal hw hl r hr
      hκ hroot hminor (e t.1) (he t.1) t.2 ∅
      (fun i => (z i : ZMod ((e t.1 t.2.1 i).period (t.2.2 i)))) (phase t.1) (hphase t.1)
  refine ⟨forecastRetained_normalized_coefficient_mass e c (by positivity) hmass,
    (fun t z => (hterm t z).1), (fun t z => (hterm t z).2.1), ?_⟩
  intro z y
  exact forecastRetained_normalized_expansion e c phase z y.2
    (density y.1 : ℂ) (H : ℂ) (F y) (hb.2.2 y.1)

theorem forecastRetained_actual_smooth_error
    {κ : ℝ} (hκ : 0 < κ) (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|)
    (y : ContinuousCoord) {target model : ℂ} {ε : ℝ}
    (happrox : ‖target - model‖ ≤ ε) :
    let C := Real.toNNReal (anisotropicSpatialDensityCap s κ) + 1
    let Acap := allocatedFixedPathLiftRowCap P ha hδ
    let H : ℝ := C ^ Fintype.card X * (∏ j, Acap j) + 1
    ‖(density y : ℂ) * target - (density y : ℂ) * model‖ ≤ H * ε := by
  intro C Acap H
  have hb := allocatedFixedPathForecastDensity_normalized_bounds (X := X)
    B P R σ s root D hp hW hL hR hB lower width ha hδ hprincipal hw hl r hr
    hκ hroot hminor
  have hH : 0 ≤ H := by positivity
  have hcap : ‖(density y : ℂ)‖ ≤ H := by
    calc
      _ = ‖(H : ℂ) * ((density y : ℂ) / (H : ℂ))‖ := congrArg norm (hb.2.2 y)
      _ ≤ H * 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hH]
        exact mul_le_mul_of_nonneg_left (hb.1 y) hH
      _ = H := mul_one H
  rw [← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_right hcap (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left happrox hH)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite

variable {ContinuousCoord : Type*} [PseudoMetricSpace ContinuousCoord]
variable (density : ContinuousCoord → ℝ) (H : ℝ) (hH : 1 ≤ H)
variable (hdensity : ∀ y, ‖density y‖ ≤ H)
variable (densityLip : ℝ≥0) (hLip : LipschitzWith densityLip density)

include hH hdensity hLip in

theorem forecastContinuous_site_factor_bounds
    {A Cell Site : Type*} [Fintype A]
    (e : Cell → A → ScalarSiteExpansion Site)
    {Tsite Dsite Csite Hsite : A → ℝ} {Lsite : ℝ≥0}
    (he : ∀ cell a, (e cell a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    (t : Σ cell, ∀ a, (e cell a).Term) (site : Site)
    (res : ∀ a, ZMod ((e t.1 a).period (t.2 a)))
    (χ : ℂ) (hχ : ‖χ‖ ≤ 1) :
    let F := fun y : ContinuousCoord × (A → ℝ) => (density y.1 : ℂ) / (H : ℂ)
    let factor := fun y : ContinuousCoord × (A → ℝ) =>
      (χ * F y) * siteFamilyFactor (e t.1) t.2 site res y.2
    (∀ y, ‖factor y‖ ≤ 1) ∧
      LipschitzWith (densityLip + Fintype.card A * Lsite) factor ∧
      (∀ y, (∃ a, Hsite a ≤ |y.2 a|) → factor y = 0) ∧
      (∀ y, (χ * (density y.1 : ℂ)) * siteFamilyFactor (e t.1) t.2 site res y.2 =
        (H : ℂ) * factor y) := by
  intro F factor
  have hb := forecastContinuous_normalized_bounds density H hH hdensity densityLip hLip
  have hF : ∀ y : ContinuousCoord × (A → ℝ), ‖F y‖ ≤ 1 := fun y => hb.1 y.1
  have hFL : LipschitzWith densityLip F := by
    simpa only [Function.comp_def, mul_one] using hb.2.1.comp
      (LipschitzWith.prod_fst (α := ContinuousCoord) (β := A → ℝ))
  have hf := forecastSiteMixture_factor_comp_bounds e he t site res F hF hFL Prod.snd
    (LipschitzWith.prod_snd (α := ContinuousCoord) (β := A → ℝ)) χ hχ
  refine ⟨hf.1, ?_, ?_, ?_⟩
  · simpa only [mul_one] using hf.2
  · intro y hy
    exact forecastSiteMixture_factor_comp_support e he t site res F Prod.snd χ y hy
  · intro y
    have hn : (density y.1 : ℂ) = (H : ℂ) * F y := hb.2.2 y.1
    change (χ * (density y.1 : ℂ)) * siteFamilyFactor (e t.1) t.2 site res y.2 =
      (H : ℂ) * ((χ * F y) * siteFamilyFactor (e t.1) t.2 site res y.2)
    rw [hn]
    ring

include hH hdensity hLip in

theorem forecastRetained_continuous_expansion
    {Q A : Type*} [Fintype Q] [Fintype A]
    {Cell : Q → Type*} [∀ q, Fintype (Cell q)]
    (e : ∀ q, Cell q → A → ScalarSiteExpansion (Finset Empty))
    {Tsite Dsite Csite Hsite : A → ℝ} {Lsite : ℝ≥0}
    (he : ∀ q cell a, (e q cell a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    (c : ∀ q, Cell q → ℂ) (phase : Q → ℂ) (hphase : ∀ q, ‖phase q‖ ≤ 1)
    {M : ℝ} (hmass : (∑ q, ∑ t : Σ cell : Cell q, ∀ a, (e q cell a).Term,
      ‖forecastSiteMixtureCoefficient (e q) (c q) t‖) ≤ M) :
    let F := fun y : ContinuousCoord × (A → ℝ) => (density y.1 : ℂ) / (H : ℂ)
    let Term := Σ q, Σ cell : Cell q, ∀ a, (e q cell a).Term
    let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (c t.1) t.2
    let factor := fun (t : Term) (z : A → ℤ) (y : ContinuousCoord × (A → ℝ)) =>
      (phase t.1 * F y) * siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
        (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
    (∑ t : Term, ‖coeff t‖) ≤ H * M ∧
      (∀ t z y, ‖factor t z y‖ ≤ 1) ∧
      (∀ t z, LipschitzWith (densityLip + Fintype.card A * Lsite) (factor t z)) ∧
      ∀ (z : A → ℤ) (y : ContinuousCoord × (A → ℝ)),
        (density y.1 : ℂ) *
          (∑ q, (∑ cell, c q cell * siteFamilyEval (e q cell)
            (fun _ => z) (fun _ => y.2)) * phase q) =
          ∑ t : Term, coeff t * factor t z y := by
  intro F Term coeff factor
  have hb := forecastContinuous_normalized_bounds density H hH hdensity densityLip hLip
  have hterm (t : Term) (z : A → ℤ) :=
    forecastContinuous_site_factor_bounds density H hH hdensity densityLip hLip
      (e t.1) (he t.1) t.2 ∅
      (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) (phase t.1) (hphase t.1)
  refine ⟨forecastRetained_normalized_coefficient_mass e c (zero_le_one.trans hH) hmass,
    (fun t z => (hterm t z).1), (fun t z => (hterm t z).2.1), ?_⟩
  intro z y
  exact forecastRetained_normalized_expansion e c phase z y.2
    (density y.1 : ℂ) (H : ℂ) (F y) (hb.2.2 y.1)

omit [PseudoMetricSpace ContinuousCoord] in
include hH hdensity in

theorem forecastRetained_continuous_error (y : ContinuousCoord)
    {target model : ℂ} {ε : ℝ} (happrox : ‖target - model‖ ≤ ε) :
    ‖(density y : ℂ) * target - (density y : ℂ) * model‖ ≤ H * ε :=
  forecastContinuous_scaled_error density H hH hdensity y happrox

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedOriginalSampleForecastAtom
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal

variable {A S Out : Type*} [Fintype A] [Fintype Out]

theorem exists_forecast_individual_period_factor
    {N : ℕ} [NeZero N] (χ : AddChar (Out → ZMod N) ℂ)
    (e : A → ScalarSiteExpansion S)
    {T D C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (D a) (C a) L (H a))
    {v O : ℝ} (hq : (orderOf χ : ℝ) ≤ Real.exp v)
    (hperiod : ∀ a, D a ≤ Real.exp O)
    (k : ∀ a, (e a).Term) (s : S) :
    let M := orderOf χ * commonSitePeriod e k
    0 < M ∧ (M : ℝ) ≤ Real.exp (v + Fintype.card A * O) ∧
      ∃ f : (Out → ZMod M) → (A → ZMod M) → (A → ℝ) → ℂ,
        (∀ b z x, ‖f b z x‖ ≤ 1) ∧
        (∀ b z, LipschitzWith (Fintype.card A * L) (f b z)) ∧
        (∀ (b : Out → ℤ) (z : A → ℤ) (x : A → ℝ),
          f (fun i => (b i : ZMod M)) (fun a => (z a : ZMod M)) x =
            star (χ (fun i => (b i : ZMod N))) *
              siteFamilyFactor e k s (fun a => (z a : ZMod ((e a).period (k a)))) x) ∧
        ∀ b z x, (∃ a, H a ≤ |x a|) → f b z x = 0 := by
  intro M
  have hq0 := zmod_character_order_pos χ
  let : NeZero (orderOf χ) := ⟨hq0.ne'⟩
  have hM : 0 < M := Nat.mul_pos hq0 (commonSitePeriod_pos e he k)
  let : NeZero M := ⟨hM.ne'⟩
  have hdq : orderOf χ ∣ M := dvd_mul_right _ _
  have hda (a : A) : (e a).period (k a) ∣ M :=
    (commonSitePeriod_dvd e k a).trans (dvd_mul_left _ _)
  have hcommon : (commonSitePeriod e k : ℝ) ≤ Real.exp (Fintype.card A * O) := by
    simpa only [Real.exp_nat_mul] using commonSitePeriod_le_pow e he hperiod k
  have hMbound : (M : ℝ) ≤ Real.exp (v + Fintype.card A * O) := by
    simpa only [M, Nat.cast_mul, Real.exp_add] using
      mul_le_mul hq hcommon (Nat.cast_nonneg _) (Real.exp_nonneg _)
  obtain ⟨ψ, _, _, _, hψ⟩ := exists_characterOrder_descent χ
  let phase (b : Out → ZMod M) : ℂ :=
    star (ψ (fun i => ZMod.castHom hdq (ZMod (orderOf χ)) (b i)))
  let residues (z : A → ZMod M) : ∀ a, ZMod ((e a).period (k a)) :=
    fun a => ZMod.castHom (hda a) (ZMod ((e a).period (k a))) (z a)
  let f := fun b z x => phase b * siteFamilyFactor e k s (residues z) x
  have hphase (b : Out → ZMod M) : ‖phase b‖ = 1 := by
    simp only [phase, norm_star, AddChar.norm_apply]
  refine ⟨hM, hMbound, f, ?_, ?_, ?_, ?_⟩
  · intro b z x
    dsimp only [f]
    rw [norm_mul, hphase, one_mul]
    exact (siteFamilyFactor_bounds e he k s (residues z)).1 x
  · intro b z
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    change ‖phase b * siteFamilyFactor e k s (residues z) x -
      phase b * siteFamilyFactor e k s (residues z) y‖ ≤ _
    rw [← mul_sub, norm_mul, hphase, one_mul]
    simpa only [dist_eq_norm] using
      (siteFamilyFactor_bounds e he k s (residues z)).2.dist_le_mul x y
  · intro b z x
    dsimp only [f, phase, residues]
    simp only [map_intCast]
    rw [hψ b]
  · intro b z x hx
    dsimp only [f]
    rw [siteFamilyFactor_support e he k s (residues z) x hx, mul_zero]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X J : Type*} [Fintype G] [Fintype X]
  [Fintype J] [DecidableEq J]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
variable (R σ : Fin m → ℝ)
variable (s : Empty ↪ J) (root : J → ℤ) (D : Matrix Empty J ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "degree" => layerSamplerDegree I n
local notation "Active" => {a // ¬P a}
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree P
local notation "Input" => (Σ a : {a : LayerSamplerAxis I n // ¬P a},
  B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)

variable (hR : ∀ j, R j ≠ 0) (hB : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, 4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬P a}, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
  (hprincipal : ∀ j : {a : LayerSamplerAxis I n // ¬P a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
  (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
  (r : ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) P → ℝ) (hr : ∀ e, |r e| ≤ 1)

local notation "ContinuousCoord" => ((Spatial → ℝ) × (Output → ℝ))
local notation "density" => allocatedFixedPathForecastDensity (X := X) B P R σ s root D hp hW hL
  hB lower width r

attribute [local instance] ScalarSiteExpansion.termFinite

include hR ha hδ hprincipal hw hl hr

theorem exists_forecast_smooth_individual_period_factor
    {κ : ℝ} (hκ : 0 < κ) (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|)
    {Inactive Site Out : Type*} [Fintype Inactive] [Fintype Out]
    {N : ℕ} [NeZero N] (χ : AddChar (Out → ZMod N) ℂ)
    (e : Inactive → ScalarSiteExpansion Site)
    {Tsite Dsite Csite Hsite : Inactive → ℝ} {Lsite : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    {v O : ℝ} (hq : (orderOf χ : ℝ) ≤ Real.exp v)
    (hperiod : ∀ a, Dsite a ≤ Real.exp O)
    (k : ∀ a, (e a).Term) (site : Site) :
    let C := Real.toNNReal (anisotropicSpatialDensityCap s κ) + 1
    let K := Real.toNNReal (anisotropicSpatialDensityLip s κ)
    let Acap := allocatedFixedPathLiftRowCap P ha hδ
    let Cs := C ^ Fintype.card X
    let Ks := Fintype.card X * K * C ^ Fintype.card X
    let Cl := ∏ j, Acap j
    let Kl := (∏ j, (Acap j + 1)) * ∑ j, Acap j * (2 * Acap j)
    let H : ℝ := Cs * Cl + 1
    let M := orderOf χ * commonSitePeriod e k
    0 < M ∧ (M : ℝ) ≤ Real.exp (v + Fintype.card Inactive * O) ∧
      ∃ f : (Out → ZMod M) → (Inactive → ZMod M) →
          (ContinuousCoord × (Inactive → ℝ)) → ℂ,
        (∀ b z y, ‖f b z y‖ ≤ 1) ∧
        (∀ b z, LipschitzWith
          (Cl * Ks + Cs * Kl + Fintype.card Inactive * Lsite) (f b z)) ∧
        (∀ (b : Out → ℤ) (z : Inactive → ℤ) (y : ContinuousCoord) (xi : Inactive → ℝ),
          (density y : ℂ) * star (χ (fun i => (b i : ZMod N))) *
            siteFamilyFactor e k site (fun a => (z a : ZMod ((e a).period (k a)))) xi =
          (H : ℂ) * f (fun i => (b i : ZMod M)) (fun a => (z a : ZMod M)) (y, xi)) ∧
        (∀ b z y, (∃ a, Hsite a ≤ |y.2 a|) → f b z y = 0) ∧
        (∀ b z y, density y.1 = 0 → f b z y = 0) := by
  intro C K Acap Cs Ks Cl Kl H M
  have hb := allocatedFixedPathForecastDensity_normalized_bounds (X := X)
    B P R σ s root D hp hW hL hR hB lower width ha hδ hprincipal hw hl r hr
    hκ hroot hminor
  obtain ⟨hM, hMb, g, hg, hgL, hgeval, hgsupport⟩ :=
    exists_forecast_individual_period_factor χ e he hq hperiod k site
  let F := fun y : ContinuousCoord × (Inactive → ℝ) => (density y.1 : ℂ) / (H : ℂ)
  have hF : ∀ y : ContinuousCoord × (Inactive → ℝ), ‖F y‖ ≤ 1 := fun y => hb.1 y.1
  have hFL : LipschitzWith (Cl * Ks + Cs * Kl) F := by
    simpa only [Function.comp_def, mul_one] using hb.2.1.comp
      (LipschitzWith.prod_fst (α := ContinuousCoord) (β := Inactive → ℝ))
  let f := fun b z (y : ContinuousCoord × (Inactive → ℝ)) => F y * g b z y.2
  refine ⟨hM, hMb, f, ?_, ?_, ?_, ?_, ?_⟩
  · intro b z y
    dsimp only [f]
    rw [norm_mul]
    exact (mul_le_mul (hF y) (hg b z y.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro b z
    have hGL : LipschitzWith (Fintype.card Inactive * Lsite)
        (fun y : ContinuousCoord × (Inactive → ℝ) => g b z y.2) := by
      simpa only [Function.comp_def, mul_one] using (hgL b z).comp
        (LipschitzWith.prod_snd (α := ContinuousCoord) (β := Inactive → ℝ))
    simpa only [one_mul, add_comm] using
      lipschitz_mul_of_bounds F (fun y => g b z y.2) hFL hGL
        (Bf := 1) (Bg := 1) hF (fun y => hg b z y.2)
  · intro b z y xi
    change (density y : ℂ) * star (χ (fun i => (b i : ZMod N))) *
      siteFamilyFactor e k site (fun a => (z a : ZMod ((e a).period (k a)))) xi =
      (H : ℂ) * (F (y, xi) * g (fun i => (b i : ZMod M)) (fun a => (z a : ZMod M)) xi)
    rw [hgeval]
    have hnorm : (density y : ℂ) = (H : ℂ) * F (y, xi) := hb.2.2 y
    rw [hnorm]
    ring
  · intro b z y hy
    change F y * g b z y.2 = 0
    rw [hgsupport b z y.2 hy, mul_zero]
  · intro b z y hy
    change ((density y.1 : ℂ) / (H : ℂ)) * g b z y.2 = 0
    rw [hy, Complex.ofReal_zero, zero_div, zero_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "amin" => unitProfilePrincipalLowerBound B
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {δ : ℝ} (hδ : 0 < δ)

noncomputable def allocatedOriginalSampleForecastDensity (sample : Sample) : Domain → ℝ :=
  allocatedFixedPathForecastDensity (X := X) B short R σ s root D hp hW hL
    hB lower width (noise sample)

noncomputable def allocatedOriginalForecastCap : ℝ≥0 :=
  (Real.toNNReal (anisotropicSpatialDensityCap s 1) + 1) ^ Fintype.card X *
    ∏ a, allocatedFixedPathLiftRowCap short hamin hδ a

noncomputable def allocatedOriginalForecastLip : ℝ≥0 :=
  (∏ a, allocatedFixedPathLiftRowCap short hamin hδ a) *
    (Fintype.card X * Real.toNNReal (anisotropicSpatialDensityLip s 1) *
      (Real.toNNReal (anisotropicSpatialDensityCap s 1) + 1) ^ Fintype.card X) +
  (Real.toNNReal (anisotropicSpatialDensityCap s 1) + 1) ^ Fintype.card X *
    ((∏ a, (allocatedFixedPathLiftRowCap short hamin hδ a + 1)) *
      ∑ a, allocatedFixedPathLiftRowCap short hamin hδ a *
        (2 * allocatedFixedPathLiftRowCap short hamin hδ a))

local notation "density" => allocatedOriginalSampleForecastDensity (X := X)
  B U basis S s root D hp hW hL hB lower width
local notation "cap" => allocatedOriginalForecastCap (X := X) B U basis S s hδ
local notation "lip" => allocatedOriginalForecastLip (X := X) B U basis S s hδ

noncomputable def allocatedOriginalSampleNormalizedForecast (sample : Sample) (z : Domain) : ℂ :=
  (density sample z : ℂ) / (((cap : ℝ) + 1 : ℝ) : ℂ)

variable (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)

include hR hσ hδ hw hl in
theorem allocatedOriginalSampleForecastDensity_ae_probability :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
      (∀ z, 0 ≤ density sample z) ∧ Integrable (density sample) ∧
        (∫ z, density sample z) = 1 := by
  filter_upwards [allocatedSampleRestrictedProfileNoise_short_ae_abs_le B U basis hR hσ S]
    with sample hr
  exact allocatedFixedPathForecastDensity_probability_data B short R σ s root D hp hW hL
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr

include hR hσ hδ hw hl in
theorem allocatedOriginalSampleForecastDensity_ae_bounds
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W) :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
      (∀ z, density sample z ∈ Set.Icc (0 : ℝ) cap) ∧ LipschitzWith lip (density sample) := by
  filter_upwards [allocatedSampleRestrictedProfileNoise_short_ae_abs_le B U basis hR hσ S]
    with sample hr
  exact allocatedFixedPathForecastDensity_cap_lipschitz B short R σ s root D hp hW hL
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
    zero_lt_one hroot (by simp only [Matrix.det_isEmpty, abs_one, le_refl])

include hR hσ hδ hw hl in
theorem allocatedOriginalSampleNormalizedForecast_ae_bounds
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W) :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
      (∀ z, ‖allocatedOriginalSampleNormalizedForecast (X := X)
        B U basis S s root D hp hW hL hB lower width hδ sample z‖ ≤ 1) ∧
      LipschitzWith lip (allocatedOriginalSampleNormalizedForecast (X := X)
        B U basis S s root D hp hW hL hB lower width hδ sample) ∧
      (∀ z, (density sample z : ℂ) = (((cap : ℝ) + 1 : ℝ) : ℂ) *
        allocatedOriginalSampleNormalizedForecast (X := X)
          B U basis S s root D hp hW hL hB lower width hδ sample z) := by
  filter_upwards [allocatedSampleRestrictedProfileNoise_short_ae_abs_le B U basis hR hσ S]
    with sample hr
  exact allocatedFixedPathForecastDensity_normalized_bounds B short R σ s root D hp hW hL
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
    zero_lt_one hroot (by simp only [Matrix.det_isEmpty, abs_one, le_refl])

include hR hσ hδ hw hl in
theorem allocatedOriginalSampleForecastDensity_ae_support
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1) :
    ∀ᵐ sample ∂allocatedCoefficientSource B U basis hR hσ S,
      (∀ z : Domain, 3 < ‖z‖ → density sample z = 0) ∧ HasCompactSupport (density sample) := by
  filter_upwards [allocatedSampleRestrictedProfileNoise_short_ae_abs_le B U basis hR hσ S]
    with sample hr
  exact ⟨allocatedFixedPathForecastDensity_zero_off_ball B short R σ s root D hp hW hL
      (fun j => (hR j).ne') hB lower width hamin hδ
      (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr hroot hwidth,
    allocatedFixedPathForecastDensity_compact B short R σ s root D hp hW hL
      (fun j => (hR j).ne') hB lower width hamin hδ
      (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr hroot hwidth⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedForecastAllAxisRowCap {δ : ℝ} (hδ : 0 < δ)
    (a : LayerSamplerAxis I n) : ℝ≥0 :=
  allocatedFixedPathLiftRowCap (fun _ : LayerSamplerAxis I n => False)
    (unitProfilePrincipalLowerBound_pos B) hδ ⟨a, not_false⟩

noncomputable def allocatedForecastAllAxisLiftCap {δ : ℝ} (hδ : 0 < δ) : ℝ≥0 :=
  ∏ a, (allocatedForecastAllAxisRowCap B hδ a + 1)

noncomputable def allocatedForecastAllAxisLiftLip {δ : ℝ} (hδ : 0 < δ) : ℝ≥0 :=
  allocatedForecastAllAxisLiftCap B hδ *
    ∑ a, allocatedForecastAllAxisRowCap B hδ a * (2 * allocatedForecastAllAxisRowCap B hδ a)

variable (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
variable {δ : ℝ} (hδ : 0 < δ)

omit [DecidablePred P] in
theorem allocatedFixedPathLiftRowCap_eq_allAxis (a : {a // ¬P a}) :
    allocatedFixedPathLiftRowCap P (unitProfilePrincipalLowerBound_pos B) hδ a =
      allocatedForecastAllAxisRowCap B hδ a.val := rfl

theorem allocatedFixedPathLift_prod_add_one_le_allAxis :
    (∏ a, (allocatedFixedPathLiftRowCap P (unitProfilePrincipalLowerBound_pos B) hδ a + 1)) ≤
      allocatedForecastAllAxisLiftCap B hδ := by
  apply Finset.prod_le_prod_of_injOn Subtype.val
      (fun _ _ _ _ h => Subtype.val_injective h) (Finset.subset_univ _)
  · intro a _
    exact le_rfl
  · intro a _ _
    exact le_add_of_nonneg_left zero_le

theorem allocatedFixedPathLift_prod_le_allAxis :
    (∏ a, allocatedFixedPathLiftRowCap P (unitProfilePrincipalLowerBound_pos B) hδ a) ≤
      allocatedForecastAllAxisLiftCap B hδ := by
  calc
    _ ≤ ∏ a, (allocatedFixedPathLiftRowCap P
        (unitProfilePrincipalLowerBound_pos B) hδ a + 1) :=
      Finset.prod_le_prod (fun _ _ => le_add_of_nonneg_right zero_le_one)
    _ ≤ _ := allocatedFixedPathLift_prod_add_one_le_allAxis B P hδ

theorem allocatedFixedPathLift_sum_lip_le_allAxis :
    (∑ a, allocatedFixedPathLiftRowCap P (unitProfilePrincipalLowerBound_pos B) hδ a *
      (2 * allocatedFixedPathLiftRowCap P (unitProfilePrincipalLowerBound_pos B) hδ a)) ≤
    ∑ a, allocatedForecastAllAxisRowCap B hδ a * (2 * allocatedForecastAllAxisRowCap B hδ a) := by
  apply Finset.sum_le_sum_of_injOn Subtype.val
      (fun _ _ _ _ h => Subtype.val_injective h) (Finset.subset_univ _)
  · intro a _
    exact le_rfl
  · intro a _ _
    exact zero_le

theorem allocatedFixedPathLift_lip_le_allAxis :
    (∏ a, (allocatedFixedPathLiftRowCap P (unitProfilePrincipalLowerBound_pos B) hδ a + 1)) *
      (∑ a, allocatedFixedPathLiftRowCap P (unitProfilePrincipalLowerBound_pos B) hδ a *
        (2 * allocatedFixedPathLiftRowCap P (unitProfilePrincipalLowerBound_pos B) hδ a)) ≤
      allocatedForecastAllAxisLiftLip B hδ :=
  mul_le_mul' (allocatedFixedPathLift_prod_add_one_le_allAxis B P hδ)
    (allocatedFixedPathLift_sum_lip_le_allAxis B P hδ)

variable {X Zsp : Type*} [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
variable (s : Empty ↪ Zsp)

noncomputable def allocatedForecastAllAxisCap : ℝ≥0 :=
  (Real.toNNReal (anisotropicSpatialDensityCap s 1) + 1) ^ Fintype.card X *
    allocatedForecastAllAxisLiftCap B hδ

noncomputable def allocatedForecastAllAxisLip : ℝ≥0 :=
  allocatedForecastAllAxisLiftCap B hδ *
    (Fintype.card X * Real.toNNReal (anisotropicSpatialDensityLip s 1) *
      (Real.toNNReal (anisotropicSpatialDensityCap s 1) + 1) ^ Fintype.card X) +
  (Real.toNNReal (anisotropicSpatialDensityCap s 1) + 1) ^ Fintype.card X *
    allocatedForecastAllAxisLiftLip B hδ

variable {G : Type*} [Fintype G] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

omit [DecidableEq Zsp] [∀ a, DecidableEq (B a)] in
theorem allocatedOriginalForecastCap_le_allAxis :
    allocatedOriginalForecastCap (X := X) B U basis S s hδ ≤
      allocatedForecastAllAxisCap (X := X) B hδ s := by
  exact mul_le_mul' le_rfl (allocatedFixedPathLift_prod_le_allAxis B
    (allocatedShortAxis U basis S.value) hδ)

omit [DecidableEq Zsp] [∀ a, DecidableEq (B a)] in
theorem allocatedOriginalForecastLip_le_allAxis :
    allocatedOriginalForecastLip (X := X) B U basis S s hδ ≤
      allocatedForecastAllAxisLip (X := X) B hδ s := by
  exact add_le_add
    (mul_le_mul' (allocatedFixedPathLift_prod_le_allAxis B
      (allocatedShortAxis U basis S.value) hδ) le_rfl)
    (mul_le_mul' le_rfl (allocatedFixedPathLift_lip_le_allAxis B
      (allocatedShortAxis U basis S.value) hδ))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "amin" => unitProfilePrincipalLowerBound B
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

omit [∀ index, DecidableEq (B index)] in
theorem allocatedOriginalSampleForecastDensity_coordinate_bound_two
    [∀ index, DecidableEq (B index)]
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (sample : Sample) (v : Domain)
    (hne : allocatedOriginalSampleForecastDensity (X := X) B U basis S s root D hp hW hL
      hB lower width sample v ≠ 0) :
    ∀ i : X, |v.1 ⟨i, .inl ()⟩| ≤ 2 := by
  apply canonicalZeroSpatialJointDensity_coordinate_bound_two s root D hp hW hL hroot v.1
  exact (mul_ne_zero_iff.mp hne).1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {δ : ℝ} (hδ : 0 < δ)
  (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)

local notation "density" => allocatedOriginalSampleForecastDensity (X := X)
  B U basis S s root D hp hW hL hB lower width
local notation "cap" => allocatedOriginalForecastCap (X := X) B U basis S s hδ
local notation "lip" => allocatedOriginalForecastLip (X := X) B U basis S s hδ

attribute [local instance] ScalarSiteExpansion.termFinite

include hR hσ hw hl in

theorem exists_allocatedOriginalSampleForecastAtom
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    {Inactive Site Out : Type*} [Fintype Inactive] [Fintype Out]
    {N : ℕ} [NeZero N] (χ : AddChar (Out → ZMod N) ℂ)
    (e : Inactive → ScalarSiteExpansion Site)
    {Tsite Dsite Csite Hsite : Inactive → ℝ} {Lsite : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    {v O : ℝ} (hq : (orderOf χ : ℝ) ≤ Real.exp v)
    (hperiod : ∀ a, Dsite a ≤ Real.exp O)
    (k : ∀ a, (e a).Term) (site : Site) :
    let M := orderOf χ * commonSitePeriod e k
    0 < M ∧ (M : ℝ) ≤ Real.exp (v + Fintype.card Inactive * O) ∧
      ∃ f : (Out → ZMod M) → (Inactive → ZMod M) →
          (Domain × (Inactive → ℝ)) → ℂ,
        (∀ b z y, ‖f b z y‖ ≤ 1) ∧
        (∀ b z, LipschitzWith (lip + Fintype.card Inactive * Lsite) (f b z)) ∧
        (∀ (b : Out → ℤ) (z : Inactive → ℤ) (y : Domain) (xi : Inactive → ℝ),
          (density sample y : ℂ) * star (χ (fun i => (b i : ZMod N))) *
            siteFamilyFactor e k site (fun a => (z a : ZMod ((e a).period (k a)))) xi =
          (((cap : ℝ) + 1 : ℝ) : ℂ) *
            f (fun i => (b i : ZMod M)) (fun a => (z a : ZMod M)) (y, xi)) ∧
        (∀ b z y, (∃ a, Hsite a ≤ |y.2 a|) → f b z y = 0) ∧
        (∀ b z y, density sample y.1 = 0 → f b z y = 0) := by
  exact exists_forecast_smooth_individual_period_factor (X := X)
    B short R σ s root D hp hW hL (fun j => (hR j).ne') hB lower width
    hamin hδ (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample)
    (allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs)
    zero_lt_one hroot (by simp only [Matrix.det_isEmpty, abs_one, le_refl])
    χ e he hq hperiod k site

include hR hσ hw hl in

theorem exists_allocatedOriginalSampleForecastAtom_supported
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {Inactive Site Out : Type*} [Fintype Inactive] [Fintype Out]
    {N : ℕ} [NeZero N] (χ : AddChar (Out → ZMod N) ℂ)
    (e : Inactive → ScalarSiteExpansion Site)
    {Tsite Dsite Csite : Inactive → ℝ} {Hsite : ℝ} {Lsite : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite Hsite)
    {v O : ℝ} (hq : (orderOf χ : ℝ) ≤ Real.exp v)
    (hperiod : ∀ a, Dsite a ≤ Real.exp O)
    (k : ∀ a, (e a).Term) (site : Site) :
    let M := orderOf χ * commonSitePeriod e k
    0 < M ∧ (M : ℝ) ≤ Real.exp (v + Fintype.card Inactive * O) ∧
      ∃ f : (Out → ZMod M) → (Inactive → ZMod M) →
          (Domain × (Inactive → ℝ)) → ℂ,
        (∀ b z y, ‖f b z y‖ ≤ 1) ∧
        (∀ b z, LipschitzWith (lip + Fintype.card Inactive * Lsite) (f b z)) ∧
        (∀ (b : Out → ℤ) (z : Inactive → ℤ) (y : Domain) (xi : Inactive → ℝ),
          (density sample y : ℂ) * star (χ (fun i => (b i : ZMod N))) *
            siteFamilyFactor e k site (fun a => (z a : ZMod ((e a).period (k a)))) xi =
          (((cap : ℝ) + 1 : ℝ) : ℂ) *
            f (fun i => (b i : ZMod M)) (fun a => (z a : ZMod M)) (y, xi)) ∧
        (∀ b z y, max 3 Hsite < ‖y‖ → f b z y = 0) ∧
        (∀ b z, HasCompactSupport (f b z)) := by
  have hroot' : ∀ j, |(root j : ℝ)| ≤ 1 + W := by
    intro j
    have hj : |(root j : ℝ)| ≤ ∑ j, |(root j : ℝ)| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (root i : ℝ)) (Finset.mem_univ j)
    linarith
  obtain ⟨hM, hMb, f, hf, hfL, hfeval, hsite, hdensity⟩ :=
    exists_allocatedOriginalSampleForecastAtom (X := X) B U basis hR hσ S
      s root D hp hW hL hB lower width hδ hw hl sample hs hroot'
      χ e he hq hperiod k site
  refine ⟨hM, hMb, f, hf, hfL, hfeval, ?_⟩
  have hzero : ∀ b z y, max 3 Hsite < ‖y‖ → f b z y = 0 := by
    intro b z y hy
    have hor : max 3 Hsite < ‖y.1‖ ∨ max 3 Hsite < ‖y.2‖ := by
      simpa only [Prod.norm_def, lt_max_iff] using hy
    rcases hor with hcontinuous | hinactive
    · apply hdensity b z y
      exact allocatedFixedPathForecastDensity_zero_off_ball (X := X)
        B short R σ s root D hp hW hL (fun j => (hR j).ne') hB lower width
        hamin hδ (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample)
        (allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs)
        hroot hwidth y.1 ((le_max_left 3 Hsite).trans_lt hcontinuous)
    · apply hsite b z y
      by_contra hn
      have hb : ‖y.2‖ ≤ max 3 Hsite := by
        apply (pi_norm_le_iff_of_nonneg
          ((by norm_num : (0 : ℝ) ≤ 3).trans (le_max_left _ _))).mpr
        intro a
        rw [Real.norm_eq_abs]
        exact (lt_of_not_ge (fun h => hn ⟨a, h⟩)).le.trans (le_max_right _ _)
      exact (not_le.mpr hinactive) hb
  refine ⟨hzero, ?_⟩
  intro b z
  apply HasCompactSupport.intro
    (isCompact_closedBall (0 : Domain × (Inactive → ℝ)) (max 3 Hsite))
  intro y hy
  exact hzero b z y
    (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedBooleanSite
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))

theorem allocatedSlicedAveragedIdealDensity_cap_lipschitz
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p) :
    let K := fun e : Row => SlicedProductBlock.uniformCap
      {j : Fin (degree e.2.val) // j ≠ ⟨0, Nat.zero_lt_succ _⟩}
      (a * δ ^ (Fintype.card {j : Fin (degree e.2.val) // j ≠ ⟨0, Nat.zero_lt_succ _⟩} + 1))
      (mul_pos ha (pow_pos hδ _))
    (∀ y, allocatedSlicedAveragedIdealDensity B U basis S hB lower width y ∈ Set.Icc (0 : ℝ) (∏ e, K e)) ∧
      LipschitzWith ((∏ e, (K e + 1)) * ∑ e, K e * (2 * K e))
        (allocatedSlicedAveragedIdealDensity B U basis S hB lower width) := by
  intro K
  have hm := allocatedSlicedConditionalIdealDensity_measurable B U basis S hB lower width
  simp only [← NNReal.coe_prod]
  apply densityMixture_uniform_bound (unitCoefficientSource Coeff)
    (allocatedSlicedConditionalIdealDensity B U basis S hB lower width)
    (∏ e, K e) ((∏ e, (K e + 1)) * ∑ e, K e * (2 * K e))
  · intro y
    exact (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards [unitCoefficientSource_abs_le Coeff] with r hr
    have hc (e : Row) (b : B e.2.val) : a ≤
        |jointSlicedProfilePrincipal degree axis (unitProfilePrincipalSize (B := B))
          (fun e j => r ⟨e.2, j⟩) e b| :=
      (hprincipal e.2).trans (jointSlicedProfilePrincipal_unit_bounds degree axis
        (fun e j => r ⟨e.2, j⟩) (fun e j => hr _) e b).1
    have he := jointSlicedPrincipalDensity_cap_lipschitz (fun e : Row => hB e.2)
      (fun e => ⟨0, Nat.zero_lt_succ _⟩) _ (fun e => lower e.2) (fun e => width e.2)
      (fun e => (1 / 4 : ℝ) * r ⟨e.2, constantCoefficientSlot _ _⟩) ha hδ hc (fun e => hw e.2) (fun e => hl e.2)
    simpa only [allocatedSlicedConditionalIdealDensity, K, NNReal.coe_prod] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))

noncomputable def slicedJointDensityLogBudget (O m : ℕ) (P : ℝ) : ℝ :=
  (O + 2) * (P + (P + 2) * (m + 1) + 1) + O + 1

theorem slicedJointDensityLogBudget_nonneg (O m : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ slicedJointDensityLogBudget O m P := by
  unfold slicedJointDensityLogBudget
  positivity

theorem allocatedSlicedAveragedIdealDensity_uniform_bounds
    (O : ℕ) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    {a δ P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p) :
    let L := slicedJointDensityLogBudget O m P
    (∀ y, allocatedSlicedAveragedIdealDensity B U basis S hB lower width y ∈ Set.Icc 0 (Real.exp L)) ∧
      LipschitzWith ⟨Real.exp L, Real.exp_nonneg _⟩
        (allocatedSlicedAveragedIdealDensity B U basis S hB lower width) := by
  let K := fun e : Row => SlicedProductBlock.uniformCap
    {j : Fin (degree e.2.val) // j ≠ ⟨0, Nat.zero_lt_succ _⟩}
    (a * δ ^ (Fintype.card {j : Fin (degree e.2.val) // j ≠ ⟨0, Nat.zero_lt_succ _⟩} + 1))
    (mul_pos ha (pow_pos hδ _))
  have hk (e : Row) : (K e : ℝ) ≤ Real.exp (P + (P + 2) * (m + 1)) := by
    apply slicedUniformCap_le_exp ha hδ hP haP hδP m
    apply (Fintype.card_subtype_le _).trans
    rw [Fintype.card_fin]
    exact Nat.succ_le_of_lt e.2.val.1.isLt
  have hb := densityProductConstants_le_exp K (by positivity) hk O hO
  have he := allocatedSlicedAveragedIdealDensity_cap_lipschitz B U basis S hB lower width ha hδ hprincipal hw hl
  constructor
  · intro y
    refine ⟨(he.1 y).1, (he.1 y).2.trans ?_⟩
    simpa only [K, NNReal.coe_prod, slicedJointDensityLogBudget] using hb.1
  · apply he.2.weaken
    apply NNReal.coe_le_coe.mp
    convert hb.2 using 1
    rfl

theorem exists_allocatedSlicedIdeal_site_expansion
    [∀ j, DecidableEq (I j)]
    (O : ℕ) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    {a δ P H ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hH : 0 < H) (hε : 0 < ε)
    (hHP : H ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let Q := slicedJointDensityLogBudget O m P + P
    ∃ z : ℕ, (z : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      ∃ (c : (Bool × LayerSamplerAxis I n → Fin z) → ℂ)
        (f : (Bool × LayerSamplerAxis I n → Fin z) → Bool → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith ⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ (f k s)) ∧
        ∀ x : Bool → LayerSamplerAxis I n → ℝ, (∀ s d, |x s d| ≤ H) →
          ‖(allocatedSlicedAveragedIdealDensity B U basis S hB lower width
              (siteDensityRestriction grid x) : ℂ) - ∑ k, c k * ∏ s, f k s (x s)‖ ≤ ε := by
  let L := slicedJointDensityLogBudget O m P
  have hL : 0 ≤ L := slicedJointDensityLogBudget_nonneg O m hP
  have hb := allocatedSlicedAveragedIdealDensity_uniform_bounds B U basis S O hO hB lower width
    ha hδ hP haP hδP hprincipal hw hl
  let F : (Bool → LayerSamplerAxis I n → ℝ) → ℂ := fun x =>
    (allocatedSlicedAveragedIdealDensity B U basis S hB lower width (siteDensityRestriction grid x) : ℂ)
  have hcap (x) : ‖F x‖ ≤ Real.exp L := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hb.1 _).1]
    exact (hb.1 _).2
  have hLip := siteDensityRestriction_complex_lipschitz grid
    (allocatedSlicedAveragedIdealDensity B U basis S hB lower width) hb.2
  have hPL : Real.exp P ≤ Real.exp (L + P) := Real.exp_le_exp.mpr (by linarith)
  have hLL : Real.exp L ≤ Real.exp (L + P) := Real.exp_le_exp.mpr (by linarith)
  have he := exists_grouped_site_approximation F
    ⟨Real.exp L, Real.exp_nonneg _⟩ ⟨Real.exp L, Real.exp_nonneg _⟩ hcap hLip
    hH hε (add_nonneg hL hP) (hHP.trans hPL) hLL hLL (hεP.trans hPL)
  simpa only [Fintype.card_bool] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))

theorem exists_allocatedSlicedIdeal_boolean_site_expansion
    [∀ j, DecidableEq (I j)]
    (O : ℕ) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    {a δ P H ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hH : 0 < H) (hε : 0 < ε)
    (hHP : H ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let Q := slicedJointDensityLogBudget O m P + P
    ∃ z : ℕ, (z : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      ∃ (c : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith ⟨Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12), Real.exp_nonneg _⟩ (f k s)) ∧
        ∀ x : Finset (Fin 1) → LayerSamplerAxis I n → ℝ, (∀ s d, |x s d| ≤ H) →
          ‖(allocatedSlicedAveragedIdealDensity B U basis S hB lower width
              (oneCubeSiteRestriction grid x) : ℂ) - ∑ k, c k * ∏ s, f k s (x s)‖ ≤ ε := by
  let L := slicedJointDensityLogBudget O m P
  have hL : 0 ≤ L := slicedJointDensityLogBudget_nonneg O m hP
  have hb := allocatedSlicedAveragedIdealDensity_uniform_bounds B U basis S O hO hB lower width
    ha hδ hP haP hδP hprincipal hw hl
  let F : (Finset (Fin 1) → LayerSamplerAxis I n → ℝ) → ℂ := fun x =>
    (allocatedSlicedAveragedIdealDensity B U basis S hB lower width (oneCubeSiteRestriction grid x) : ℂ)
  have hcap (x) : ‖F x‖ ≤ Real.exp L := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hb.1 _).1]
    exact (hb.1 _).2
  have hLip := oneCubeSiteRestriction_complex_lipschitz grid
    (allocatedSlicedAveragedIdealDensity B U basis S hB lower width) hb.2
  have hPL : Real.exp P ≤ Real.exp (L + P) := Real.exp_le_exp.mpr (by linarith)
  have hLL : Real.exp L ≤ Real.exp (L + P) := Real.exp_le_exp.mpr (by linarith)
  have he := exists_grouped_site_approximation F
    ⟨Real.exp L, Real.exp_nonneg _⟩ ⟨Real.exp L, Real.exp_nonneg _⟩ hcap hLip
    hH hε (add_nonneg hL hP) (hHP.trans hPL) hLL hLL (hεP.trans hPL)
  simpa only [Fintype.card_finset, Fintype.card_fin, pow_one] using he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SlicedSourceErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

theorem slicedSourceErrorBudget {ι : Type*} [Fintype ι]
    (O m : ℕ) {Pcap Op E F C a δ : ℝ}
    (hPcap : 0 ≤ Pcap) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hC0 : 0 ≤ C) (hCF : C ≤ Real.exp F)
    (ha : a⁻¹ ≤ Real.exp Pcap) (hδ : δ⁻¹ ≤ Real.exp Pcap) :
    let Qcap := VectorPolynomial.slicedJointDensityLogBudget O m Pcap
    let G := (Fintype.card ι : ℝ) * max Op 0
    let εgrid := Real.exp (-(Qcap + (E + F) + 1))
    let εlong := Real.exp (-(G + (E + F) + 1))
    let P := max Pcap (G + (E + F) + 2)
    0 < εgrid ∧ εgrid ≤ 1 ∧ εgrid⁻¹ = Real.exp (Qcap + (E + F) + 1) ∧
      0 < εlong ∧ εlong ≤ 1 ∧ εlong⁻¹ ≤ Real.exp P ∧
      0 ≤ P ∧ a⁻¹ ≤ Real.exp P ∧ δ⁻¹ ≤ Real.exp P ∧ 4 ≤ Real.exp P ∧
      C * (Real.exp Qcap * εgrid + εlong * ∏ _i : ι, Real.exp Op) ≤ Real.exp (-E) := by
  intro Qcap G εgrid εlong P
  have hQ : 0 ≤ Qcap := VectorPolynomial.slicedJointDensityLogBudget_nonneg O m hPcap
  have hG : 0 ≤ G := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  obtain ⟨hg0, hg1, hgi, hl0, hl1, hli, herr⟩ :=
    slicedSourceAccuracy_bounds hQ hG (add_nonneg hE hF)
  have hPcapP : Pcap ≤ P := le_max_left _ _
  have hP2 : 2 ≤ P := (by linarith only [hG, hE, hF] : 2 ≤ G + (E + F) + 2).trans (le_max_right _ _)
  have hPlong : G + (E + F) + 1 ≤ P :=
    (by linarith : G + (E + F) + 1 ≤ G + (E + F) + 2).trans (le_max_right _ _)
  have hprod : (∏ _i : ι, Real.exp Op) ≤ Real.exp G := by
    simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ (Real.exp 1)^2 := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨hg0, hg1, hgi, hl0, hl1, hli.trans_le (Real.exp_le_exp.mpr hPlong),
    hPcap.trans hPcapP, ha.trans (Real.exp_le_exp.mpr hPcapP),
    hδ.trans (Real.exp_le_exp.mpr hPcapP), hfour.trans (Real.exp_le_exp.mpr hP2), ?_⟩
  calc
    _ ≤ C * Real.exp (-(E + F)) := mul_le_mul_of_nonneg_left (herr _ hprod) hC0
    _ ≤ Real.exp F * Real.exp (-(E + F)) := mul_le_mul_of_nonneg_right hCF (Real.exp_nonneg _)
    _ = Real.exp (-E) := by rw [← Real.exp_add]; congr 1; ring

theorem slicedSourceErrorBudget_of_card_le {ι : Type*} [Fintype ι]
    (O m : ℕ) {D Pcap Op E F C a δ : ℝ}
    (hD : 0 ≤ D) (hcard : (Fintype.card ι : ℝ) ≤ D)
    (hPcap : 0 ≤ Pcap) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hC0 : 0 ≤ C) (hCF : C ≤ Real.exp F)
    (ha : a⁻¹ ≤ Real.exp Pcap) (hδ : δ⁻¹ ≤ Real.exp Pcap) :
    let Qcap := VectorPolynomial.slicedJointDensityLogBudget O m Pcap
    let G := D * max Op 0
    let εgrid := Real.exp (-(Qcap + (E + F) + 1))
    let εlong := Real.exp (-(G + (E + F) + 1))
    let P := max Pcap (G + (E + F) + 2)
    0 < εgrid ∧ εgrid ≤ 1 ∧ εgrid⁻¹ = Real.exp (Qcap + (E + F) + 1) ∧
      0 < εlong ∧ εlong ≤ 1 ∧ εlong⁻¹ ≤ Real.exp P ∧
      0 ≤ P ∧ a⁻¹ ≤ Real.exp P ∧ δ⁻¹ ≤ Real.exp P ∧ 4 ≤ Real.exp P ∧
      C * (Real.exp Qcap * εgrid + εlong * ∏ _i : ι, Real.exp Op) ≤ Real.exp (-E) := by
  intro Qcap G εgrid εlong P
  have hQ : 0 ≤ Qcap := VectorPolynomial.slicedJointDensityLogBudget_nonneg O m hPcap
  have hG : 0 ≤ G := mul_nonneg hD (le_max_right _ _)
  obtain ⟨hg0, hg1, hgi, hl0, hl1, hli, herr⟩ :=
    slicedSourceAccuracy_bounds hQ hG (add_nonneg hE hF)
  have hPcapP : Pcap ≤ P := le_max_left _ _
  have hP2 : 2 ≤ P := (by linarith only [hG, hE, hF] : 2 ≤ G + (E + F) + 2).trans (le_max_right _ _)
  have hPlong : G + (E + F) + 1 ≤ P :=
    (by linarith : G + (E + F) + 1 ≤ G + (E + F) + 2).trans (le_max_right _ _)
  have hprod : (∏ _i : ι, Real.exp Op) ≤ Real.exp G := by
    simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard (le_max_right _ _))
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ (Real.exp 1)^2 := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨hg0, hg1, hgi, hl0, hl1, hli.trans_le (Real.exp_le_exp.mpr hPlong),
    hPcap.trans hPcapP, ha.trans (Real.exp_le_exp.mpr hPcapP),
    hδ.trans (Real.exp_le_exp.mpr hPcapP), hfour.trans (Real.exp_le_exp.mpr hP2), ?_⟩
  calc
    _ ≤ C * Real.exp (-(E + F)) := mul_le_mul_of_nonneg_left (herr _ hprod) hC0
    _ ≤ Real.exp F * Real.exp (-(E + F)) := mul_le_mul_of_nonneg_right hCF (Real.exp_nonneg _)
    _ = Real.exp (-E) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SlicedSourceUniformAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

theorem exists_slicedSourceUniformAccuracy (O m : ℕ) {Pcap E F a δ : ℝ}
    (hPcap : 0 ≤ Pcap) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (ha : a⁻¹ ≤ Real.exp Pcap) (hδ : δ⁻¹ ≤ Real.exp Pcap) :
    ∃ εgrid : ℝ, 0 < εgrid ∧ εgrid ≤ 1 ∧
      εgrid⁻¹ = Real.exp (VectorPolynomial.slicedJointDensityLogBudget O m Pcap + (E + F) + 1) ∧
      ∀ (ι : Type*) [Fintype ι] (Op : ℝ),
        ∃ εlong P : ℝ, 0 < εlong ∧ εlong ≤ 1 ∧ εlong⁻¹ ≤ Real.exp P ∧
          0 ≤ P ∧ a⁻¹ ≤ Real.exp P ∧ δ⁻¹ ≤ Real.exp P ∧ 4 ≤ Real.exp P ∧
          ∀ C : ℝ, 0 ≤ C → C ≤ Real.exp F →
            C * (Real.exp (VectorPolynomial.slicedJointDensityLogBudget O m Pcap) * εgrid +
              εlong * ∏ _i : ι, Real.exp Op) ≤ Real.exp (-E) := by
  let Qcap := VectorPolynomial.slicedJointDensityLogBudget O m Pcap
  let εgrid := Real.exp (-(Qcap + (E + F) + 1))
  have hg := slicedSourceErrorBudget (ι := Empty) O m (Op := 0)
    hPcap hE hF (Real.exp_nonneg F) le_rfl ha hδ
  refine ⟨εgrid, hg.1, hg.2.1, hg.2.2.1, ?_⟩
  intro ι hι Op
  let G := (Fintype.card ι : ℝ) * max Op 0
  let εlong := Real.exp (-(G + (E + F) + 1))
  let P := max Pcap (G + (E + F) + 2)
  obtain ⟨_, _, _, hl0, hl1, hli, hP, haP, hδP, h4, herr⟩ :=
    slicedSourceErrorBudget (ι := ι) O m (Op := Op)
      hPcap hE hF (Real.exp_nonneg F) le_rfl ha hδ
  refine ⟨εlong, P, hl0, hl1, hli, hP, haP, hδP, h4, ?_⟩
  intro C hC0 hC
  have hb : 0 ≤ Real.exp Qcap * εgrid + εlong * ∏ _i : ι, Real.exp Op := by
    exact add_nonneg (mul_nonneg (Real.exp_nonneg _) hg.1.le)
      (mul_nonneg hl0.le (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)))
  exact (mul_le_mul_of_nonneg_right hC hb).trans herr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ForecastIntegerAxisSplit
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

def AllocatedActiveIntegerAxis (L : ℕ) :=
  {a : Σ j : Fin m, Fin (n j) // L ^ (a.1.val + 1) < basisAxisScale (basis a.1) a.2}

noncomputable instance (L : ℕ) : Fintype (AllocatedActiveIntegerAxis U basis L) :=
  inferInstanceAs (Fintype {a : Σ j : Fin m, Fin (n j) //
    L ^ (a.1.val + 1) < basisAxisScale (basis a.1) a.2})

noncomputable def allocatedActiveIntegerGridScale (R : Fin m → ℝ) (L : ℕ)
    (a : AllocatedActiveIntegerAxis U basis L) : ℝ :=
  R a.val.1 * (basisAxisScale (basis a.val.1) a.val.2 : ℝ)

theorem allocatedActiveIntegerGridScale_pos {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (L : ℕ) (a : AllocatedActiveIntegerAxis U basis L) :
    0 < allocatedActiveIntegerGridScale U basis R L a :=
  mul_pos (hR a.val.1) (Nat.cast_pos.mpr (basisAxisScale_pos _ _))

theorem allocatedActiveIntegerGridScale_mesh {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    {L : ℕ} (hL : 0 < L) {H q : ℝ} (hq : 0 ≤ q) (hRinv : ∀ j, (R j)⁻¹ ≤ H)
    (a : AllocatedActiveIntegerAxis U basis L) :
    q / allocatedActiveIntegerGridScale U basis R L a ≤ q * H / L := by
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hpow : L ≤ L ^ (a.val.1.val + 1) :=
    Nat.le_self_pow (by omega) L
  have hscale : (L : ℝ) ≤ basisAxisScale (basis a.val.1) a.val.2 := by
    exact_mod_cast hpow.trans a.property.le
  have hqR : 0 ≤ q / R a.val.1 := div_nonneg hq (hR _).le
  calc
    q / allocatedActiveIntegerGridScale U basis R L a =
        (q / R a.val.1) / basisAxisScale (basis a.val.1) a.val.2 := by
      simp only [allocatedActiveIntegerGridScale, div_div]
    _ ≤ (q / R a.val.1) / L := div_le_div_of_nonneg_left hqR hLR hscale
    _ ≤ q * H / L := by
      apply div_le_div_of_nonneg_right _ hLR.le
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hRinv _) hq

variable {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

theorem allocatedActiveIntegerGrid_complex_quadrature
    (hR : ∀ j, 0 < R j) {H q radius : ℝ} (hH : 0 ≤ H) (hq : 0 < q)
    (hRinv : ∀ j, (R j)⁻¹ ≤ H) (hradius : 0 ≤ radius)
    (hmesh : q * H / S.value ≤ 1)
    (f : (AllocatedActiveIntegerAxis U basis S.value → ℝ) → ℂ) {K : ℝ≥0}
    (hLip : LipschitzWith K f) (c : AllocatedActiveIntegerAxis U basis S.value → ℝ)
    (hsupport : ∀ x, radius < ‖x‖ → f x = 0) :
    ‖((q ^ Fintype.card (AllocatedActiveIntegerAxis U basis S.value) /
          (∏ a, allocatedActiveIntegerGridScale U basis R S.value a) : ℝ) : ℂ) *
        (∑' z : AllocatedActiveIntegerAxis U basis S.value → ℤ,
          f (fun a => (c a + q * z a) /
            allocatedActiveIntegerGridScale U basis R S.value a)) - ∫ x, f x‖ ≤
      2 * (2 * radius + 2) ^ Fintype.card (AllocatedActiveIntegerAxis U basis S.value) *
        (K : ℝ) * (q * H / S.value) := by
  apply scaledRectangular_complex_quadrature f hLip c
    (allocatedActiveIntegerGridScale U basis R S.value) hq
    (allocatedActiveIntegerGridScale_pos U basis hR S.value) hradius
    (div_nonneg (mul_nonneg hq.le hH) (Nat.cast_nonneg _)) hmesh
    (fun a => allocatedActiveIntegerGridScale_mesh U basis hR S.positive hq.le hRinv a)
    hsupport

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ)

noncomputable def forecastIntegerAxisMerge
    (short : AllocatedShortIntegerAxis U basis L → ℤ)
    (active : AllocatedActiveIntegerAxis U basis L → ℤ)
    (a : Σ j : Fin m, Fin (n j)) : ℤ :=
  if h : basisAxisScale (basis a.1) a.2 ≤ L ^ (a.1.val + 1)
    then short ⟨a, h⟩ else active ⟨a, Nat.lt_of_not_ge h⟩

theorem forecastIntegerAxisMerge_short
    (short : AllocatedShortIntegerAxis U basis L → ℤ)
    (active : AllocatedActiveIntegerAxis U basis L → ℤ)
    (a : AllocatedShortIntegerAxis U basis L) :
    forecastIntegerAxisMerge U basis L short active a.val = short a := by
  rw [forecastIntegerAxisMerge, dite_eq_left a.property]
  rfl

theorem forecastIntegerAxisMerge_active
    (short : AllocatedShortIntegerAxis U basis L → ℤ)
    (active : AllocatedActiveIntegerAxis U basis L → ℤ)
    (a : AllocatedActiveIntegerAxis U basis L) :
    forecastIntegerAxisMerge U basis L short active a.val = active a := by
  rw [forecastIntegerAxisMerge, dite_eq_right (Nat.not_le.mpr a.property)]
  rfl

noncomputable def forecastIntegerAxisSplit :
    ((Σ j : Fin m, Fin (n j)) → ℤ) ≃ᵐ
      ((AllocatedShortIntegerAxis U basis L → ℤ) ×
        (AllocatedActiveIntegerAxis U basis L → ℤ)) where
  toFun z := (fun a => z a.val, fun a => z a.val)
  invFun z := forecastIntegerAxisMerge U basis L z.1 z.2
  left_inv z := by
    funext a
    dsimp only [forecastIntegerAxisMerge]
    split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext a
      exact forecastIntegerAxisMerge_short U basis L z.1 z.2 a
    · funext a
      exact forecastIntegerAxisMerge_active U basis L z.1 z.2 a
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

theorem forecastIntegerAxisSplit_measurePreserving :
    MeasurePreserving (forecastIntegerAxisSplit U basis L) Measure.count
      (Measure.count.prod Measure.count) := by
  refine ⟨(forecastIntegerAxisSplit U basis L).measurable, ?_⟩
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (forecastIntegerAxisSplit U basis L).measurable
    (measurableSet_singleton z)]
  have he : (forecastIntegerAxisSplit U basis L) ⁻¹' {z} =
      {(forecastIntegerAxisSplit U basis L).symm z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      apply (forecastIntegerAxisSplit U basis L).injective
      rw [hx, MeasurableEquiv.apply_symm_apply]
    · intro hx
      rw [hx, MeasurableEquiv.apply_symm_apply]
  rw [he, Measure.count_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.count_singleton, Measure.count_singleton, one_mul]

theorem forecastIntegerAxisSplit_integrable_iff
    (f : ((Σ j : Fin m, Fin (n j)) → ℤ) → ℂ) :
    Integrable (fun z => f (forecastIntegerAxisMerge U basis L z.1 z.2))
        (Measure.count.prod Measure.count) ↔ Integrable f Measure.count := by
  exact ((forecastIntegerAxisSplit_measurePreserving U basis L).symm
    (forecastIntegerAxisSplit U basis L)).integrable_comp_emb
      (forecastIntegerAxisSplit U basis L).symm.measurableEmbedding

theorem forecastIntegerAxisSplit_integral
    (f : ((Σ j : Fin m, Fin (n j)) → ℤ) → ℂ) :
    (∫ z, f z ∂Measure.count) =
      ∫ z, f (forecastIntegerAxisMerge U basis L z.1 z.2)
        ∂Measure.count.prod Measure.count := by
  exact (((forecastIntegerAxisSplit_measurePreserving U basis L).symm
    (forecastIntegerAxisSplit U basis L)).integral_comp
      (forecastIntegerAxisSplit U basis L).symm.measurableEmbedding f).symm

theorem forecastIntegerAxisSplit_integral_tsum
    (f : ((Σ j : Fin m, Fin (n j)) → ℤ) → ℂ)
    (hf : Integrable f Measure.count) :
    (∫ z, f z ∂Measure.count) =
      ∑' short : AllocatedShortIntegerAxis U basis L → ℤ,
        ∑' active : AllocatedActiveIntegerAxis U basis L → ℤ,
          f (forecastIntegerAxisMerge U basis L short active) := by
  have hi := (forecastIntegerAxisSplit_integrable_iff U basis L f).mpr hf
  rw [forecastIntegerAxisSplit_integral U basis L f, integral_prod _ hi,
    integral_countable hi.integral_prod_left]
  simp only [count_real_singleton, one_smul]
  apply tsum_congr
  intro short
  have hrow := Measure.ae_count_iff.mp hi.prod_right_ae short
  simpa only [count_real_singleton, one_smul] using integral_countable hrow

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastOriginalDensityRegularity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Input" => (Σ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a}, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "amin" => unitProfilePrincipalLowerBound B
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {δ : ℝ} (hδ : 0 < δ)

variable (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
  (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
    (allocatedLayerWidths B U basis S j)
    (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))

local notation "density" => allocatedOriginalSampleForecastDensity (X := X)
  B U basis S s root D hp hW hL hB lower width sample

include hδ hw hl hs in

theorem allocatedOriginalSampleForecastDensity_continuous_of_supported
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W) :
    Continuous density := by
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  exact (allocatedFixedPathForecastDensity_cap_lipschitz (X := X)
    B short R σ s root D hp hW hL (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
    zero_lt_one hroot (by simp only [Matrix.det_isEmpty, abs_one, le_refl])).2.continuous

include hδ hw hl hs in

theorem allocatedOriginalSampleForecastDensity_active_bound_two_of_supported
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (y : Domain) (hne : density y ≠ 0) (a : Output) : |y.2 a| ≤ 2 := by
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have hnorm : ‖y.2‖ ≤ 2 := by
    by_contra hn
    have hz := allocatedFixedPathLiftDensity_zero_off_ball B short R σ
      (fun j => (hR j).ne') hB lower width hwidth hamin hδ
      (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr y.2
      (lt_of_not_ge hn)
    apply hne
    change canonicalZeroSpatialJointDensity (X := X) s root D hp hW hL y.1 *
      allocatedFixedPathLiftDensity B short R σ hB lower width (noise sample) y.2 = 0
    rw [hz, mul_zero]
  have hcoord : |y.2 a| ≤ ‖y.2‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm y.2 a
  exact hcoord.trans hnorm

include hδ hw hl hs in
theorem allocatedOriginalSampleForecastDensity_active_bound_three_of_supported
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (y : Domain) (hne : density y ≠ 0) (a : Output) : |y.2 a| ≤ 3 :=
  (allocatedOriginalSampleForecastDensity_active_bound_two_of_supported
    B U basis hR hσ S s root D hp hW hL hB lower width hδ hw hl sample hs hwidth y hne a).trans
      (by norm_num)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.OneCubeSliceSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {D : Type*} [Fintype D] {B : D → Type*} [∀ d, Fintype (B d)]
variable (h : D → ℕ) (P : D → Prop) [DecidablePred P]

theorem oneCubeSlicedParameter_norm_le
    (lower width : ∀ d : {d // ¬P d}, B d.val × Fin (h d.val) → ℝ)
    (hw : ∀ d p, |lower d p| + |width d p| ≤ 1)
    (x : OneCubeActiveEndpoint (B := B) h P → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    ‖oneCubeSlicedParameter h P lower width x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  rcases j with ⟨d,b,i,r⟩
  have hx₀ := hx ⟨(false,d),b,i⟩
  have hx₁ := hx ⟨(true,d),b,i⟩
  have hxabs : |x ⟨(false,d),b,i⟩| ≤ 1 := by rw [abs_of_nonneg hx₀.1]; exact hx₀.2
  have hdiff : |x ⟨(true,d),b,i⟩ - x ⟨(false,d),b,i⟩| ≤ 1 := abs_le.mpr ⟨by linarith [hx₀.2, hx₁.1], by linarith [hx₀.1, hx₁.2]⟩
  cases r with
  | none =>
    simp only [oneCubeSlicedParameter, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans ((add_le_add le_rfl
      (by simpa only [abs_mul, mul_one] using mul_le_mul_of_nonneg_left hxabs (abs_nonneg (width d (b,i))))).trans (hw d (b,i)))
  | some r =>
    simp only [oneCubeSlicedParameter, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans (by linarith [hw d (b,i), abs_nonneg (lower d (b,i))])

theorem oneCubeSlicedParameter_ae_norm_le
    (lower width : ∀ d : {d // ¬P d}, B d.val × Fin (h d.val) → ℝ)
    (hw : ∀ d p, |lower d p| + |width d p| ≤ 1) :
    ∀ᵐ x ∂unitBoxMeasure (OneCubeActiveEndpoint (B := B) h P),
      ‖oneCubeSlicedParameter h P lower width x‖ ≤ 1 := by
  filter_upwards [unitBoxMeasure_ae] with x hx
  exact oneCubeSlicedParameter_norm_le h P lower width hw x (fun j => ⟨(hx j).1.le, (hx j).2⟩)

end Erdos3

end

end OAI
end

