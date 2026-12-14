import Conjectures.Erdos.ProgressionsPort.G0113
import Conjectures.Erdos.ProgressionsPort.G0127

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedCoarseSource
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finite_reconstruction_shift {V Y : Type*} [AddCommGroup V] [DecidableEq V]
    (window : Finset V) (weight : V → ℂ) (f g : V → Y) (test : Y → ℂ)
    (s : V) (hrec : ∀ v, f v = g (v + s)) :
    (∑ v ∈ window, weight v * test (f v)) =
      ∑ v ∈ window.image (fun w => w + s), weight (v - s) * test (g v) := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro v _
    rw [add_sub_cancel_right, hrec]
  · intro a _ b _ he
    exact add_right_cancel he

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical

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
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
    (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
    (allocatedPrincipalSides B U b S))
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

noncomputable def allocatedTranslatedProfileTerm
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple) : ℂ :=
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i
  let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    (principalResidueLabel refined y)
  ∑ a : cells,
    let shift := allocatedResidueReferenceShift B U b S X modulus q reference wholeReference x y a.val
    (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ (window).image (fun w => w + shift),
        (allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW mesh (principalResidueLabel modulus y) (v - shift) / (A : ℂ)) *
        test (reconstruct a.val v) * profile y (point (reconstruct a.val v))

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedResidueWeightedProfileTerm_translate
    (hq : ∀ t, 0 < q t)
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (hwhole : ∀ r, principalResidueLabel refined (wholeReference r) = r)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple) :
    allocatedResidueWeightedProfileTerm (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile y =
    allocatedTranslatedProfileTerm (τ := τ) (ξ := ξ)
      B U b S X modulus q reference wholeReference x hM selection hx N hW mesh base cells point test profile y := by
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  unfold allocatedResidueWeightedProfileTerm allocatedTranslatedProfileTerm
  dsimp only
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  let shift := allocatedResidueReferenceShift B U b S X modulus q reference wholeReference x y a.val
  let oldR := allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells
    (principalAxisRestrict grid y) (principalResidueLabel refined (principalAxisRestrict (fun a => ¬grid a) y)) a
  let newR := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    (principalResidueLabel refined y) a.val
  let term := fun v : X → (Unit ⊕ Fin dim) → ℤ =>
    (selectedResidueCellWeight q cells V a : ℂ) *
      (allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
        (trimmedSpatialRootScale τ N q) hW mesh (principalResidueLabel modulus y) v / (A : ℂ)) *
      test (oldR v) * profile y (point (oldR v))
  change (∑ v : window, term v.val) = _
  rw [← Finset.sum_subtype (window) (fun _ => Iff.rfl) term]
  have hrec : ∀ v, oldR v = newR (v + shift) :=
    (allocatedResidueReferenceShift_spec B U b S X modulus q reference wholeReference x hq href hwhole
      base y a.val).2.1
  have heq := finite_reconstruction_shift window
    (fun v => allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
      (trimmedSpatialRootScale τ N q) hW mesh (principalResidueLabel modulus y) v / (A : ℂ))
    oldR newR (fun v => test v * profile y (point v)) shift hrec
  have h := congrArg (fun z : ℂ => (selectedResidueCellWeight q cells V a : ℂ) * z) heq
  simpa only [term, oldR, newR, shift, A, V, Finset.mul_sum, mul_assoc] using h

theorem allocatedResidueWeightedReference_translate
    (hq : ∀ t, 0 < q t)
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (hwhole : ∀ r, principalResidueLabel refined (wholeReference r) = r)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (Z : ℝ) :
    (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides
      (allocatedPrincipalSides_pos B U b S)).complexMean
      (allocatedResidueWeightedProfileTerm (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile) / (Z : ℂ) =
    (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides
      (allocatedPrincipalSides_pos B U b S)).complexMean
      (allocatedTranslatedProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q reference wholeReference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ) := by
  apply congrArg (fun z : ℂ => z / (Z : ℂ))
  apply congrArg (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides
    (allocatedPrincipalSides_pos B U b S)).complexMean
  funext y
  exact allocatedResidueWeightedProfileTerm_translate B U b S X modulus q reference wholeReference x
    hM selection hx N hW mesh base cells point test hq href hwhole profile y

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical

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
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
    (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
    (allocatedPrincipalSides B U b S))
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

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedResidueWeightedProfileTerm_translate_at
    (hq : ∀ t, 0 < q t)
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple)
    (hwhole : principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) =
      principalResidueLabel refined y) :
    allocatedResidueWeightedProfileTerm (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile y =
    allocatedTranslatedProfileTerm (τ := τ) (ξ := ξ)
      B U b S X modulus q reference wholeReference x hM selection hx N hW mesh base cells point test profile y := by
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  unfold allocatedResidueWeightedProfileTerm allocatedTranslatedProfileTerm
  dsimp only
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  let shift := allocatedResidueReferenceShift B U b S X modulus q reference wholeReference x y a.val
  let oldR := allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells
    (principalAxisRestrict grid y) (principalResidueLabel refined (principalAxisRestrict (fun a => ¬grid a) y)) a
  let newR := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    (principalResidueLabel refined y) a.val
  let term := fun v : X → (Unit ⊕ Fin dim) → ℤ =>
    (selectedResidueCellWeight q cells V a : ℂ) *
      (allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
        (trimmedSpatialRootScale τ N q) hW mesh (principalResidueLabel modulus y) v / (A : ℂ)) *
      test (oldR v) * profile y (point (oldR v))
  change (∑ v : window, term v.val) = _
  rw [← Finset.sum_subtype (window) (fun _ => Iff.rfl) term]
  have hrec : ∀ v, oldR v = newR (v + shift) :=
    (allocatedResidueReferenceShift_spec_at B U b S X modulus q reference wholeReference x hq href
      base y hwhole a.val).2.1
  have heq := finite_reconstruction_shift window
    (fun v => allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
      (trimmedSpatialRootScale τ N q) hW mesh (principalResidueLabel modulus y) v / (A : ℂ))
    oldR newR (fun v => test v * profile y (point v)) shift hrec
  have h := congrArg (fun z : ℂ => (selectedResidueCellWeight q cells V a : ℂ) * z) heq
  simpa only [term, oldR, newR, shift, A, V, Finset.mul_sum, mul_assoc] using h

end Erdos3.VectorPolynomial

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
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
    (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
    (allocatedPrincipalSides B U b S))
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

noncomputable def allocatedRecenteredProfileTerm
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple) : ℂ :=
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i
  let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    (principalResidueLabel refined y)
  ∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
    ∑ v ∈ window,
      (allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
        (trimmedSpatialRootScale τ N q) hW mesh (principalResidueLabel modulus y) v / (A : ℂ)) *
      test (reconstruct a.val v) * profile y (point (reconstruct a.val v))

noncomputable def allocatedRecenteredProfileMass
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple) : ℝ :=
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i
  let reconstruct := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    (principalResidueLabel refined y)
  ∑ a : cells, selectedResidueCellWeight q cells V a *
    ((∑ v ∈ window, ‖profile y (point (reconstruct a.val v))‖) / A)

variable (hq : ∀ t, 0 < q t) (hN : ∀ t, 0 < N t) (hτ : 0 < τ)
variable (href : ∀ u r, principalResidueLabel (residueRefinedPeriod modulus q) (reference u r) = r)
variable (hwhole : ∀ r, principalResidueLabel (residueRefinedPeriod modulus q) (wholeReference r) = r)
variable (Q : ℝ≥0) (hQ : 1 ≤ Q) (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
variable (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
variable (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
  pivotFullImage
    (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
    (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
variable (hmesh : 0 < mesh) {ε : ℝ} (hε : 0 ≤ ε) (hmargin : (3 + 2 * mesh) + 2 * ε ≤ 4)
variable (hsize : ∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
  (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ ε * trimmedSpatialRootScale τ N q t)
variable (htest : ∀ v, ‖test v‖ ≤ 1)

local notation "shiftError" => Fintype.card X *
  ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
    (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (8 * mesh + ε)) *
  (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
    anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X

include hq hN hτ href hwhole hQ hratio hbudget hperiod hmesh hε hmargin hsize htest in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedTranslatedProfileTerm_recenter_error
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple) :
    ‖allocatedTranslatedProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q reference wholeReference x hM selection hx N hW mesh base cells point test profile y -
      allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile y‖ ≤
      shiftError * allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x N base cells point profile y := by
  let H := trimmedSpatialRootScale τ N q
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t)
    (trimmedSpatialSlopeScale W τ N q t) S.value i
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let K := allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh (principalResidueLabel modulus y)
  let recons := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base (principalResidueLabel refined y)
  let shift := fun a : cells => allocatedResidueReferenceShift B U b S X modulus q reference wholeReference x y a.val
  have hH (t) : 0 < H t := (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).1
  have hA : 0 < A := Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim) (hH t)
      (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).2 (Nat.cast_pos.mpr S.positive) i))
  have hE : 0 ≤ shiftError := by
    have hκ : 0 ≤ 1 / (M : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg M)
    have hLip := anisotropicSpatialDensityLip_nonneg selection hκ
    have hCap := anisotropicSpatialDensityCap_nonneg selection hκ
    positivity
  have hcell (a : cells) :
      ‖(∑ v ∈ (window).image (fun w => w + shift a), (K (v - shift a) / (A : ℂ)) *
          test (recons a.val v) * profile y (point (recons a.val v))) -
        ∑ v ∈ window, (K v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v))‖ ≤
      (shiftError * (∑ v ∈ window, ‖profile y (point (recons a.val v))‖)) / A := by
    have hnormalized := allocatedResidueReferenceShift_normalized B U b S X modulus q reference wholeReference x
      hq href hwhole H hH hε hsize y a.val
    have hlattice := (allocatedResidueReferenceShift_spec B U b S X modulus q reference wholeReference x
      hq href hwhole base y a.val).1
    have hs : shift a ∈ spatialWindow H (2 * ε) := by
      apply spatialWindow_of_coordinate_bound H (fun t => (hH t).le) hε (shift a)
      intro t i
      have h := (norm_le_pi_norm _ i).trans (hnormalized t)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hH t)] at h
      simpa only [mul_comm] using (div_le_iff₀ (hH t)).mp h
    have hglobal := allocatedResidueSpatialKernel_shift_global B U b S x X hM selection hx modulus H hW mesh
      Q hQ hratio hbudget hperiod hH hmesh hε hmargin (principalResidueLabel modulus y)
      (shift a) hlattice hnormalized
    have hsupp := allocatedResidueSpatialKernel_zero_outside B U b S x X hM selection hx modulus H hW mesh
      hbudget hH hmesh (principalResidueLabel modulus y)
    have hraw := spatialWeight_shifted_window_error H (fun t => (hH t).le) K
      (fun v => test (recons a.val v) * profile y (point (recons a.val v)))
      (by positivity : 0 ≤ 2 * ε) hmargin hsupp (shift a) hs hglobal
    have hmass : (∑ v ∈ window, ‖test (recons a.val v) * profile y (point (recons a.val v))‖) ≤
        ∑ v ∈ window, ‖profile y (point (recons a.val v))‖ := by
      apply Finset.sum_le_sum
      intro v _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (htest _) (norm_nonneg _)).trans_eq (one_mul _)
    have hd := div_le_div_of_nonneg_right (hraw.trans (mul_le_mul_of_nonneg_left hmass hE)) hA.le
    simpa only [div_mul_eq_mul_div, ← Finset.sum_div, ← sub_div, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hA.le, mul_assoc] using hd
  change ‖(∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ (window).image (fun w => w + shift a), (K (v - shift a) / (A : ℂ)) *
        test (recons a.val v) * profile y (point (recons a.val v))) -
    (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ window, (K v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v)))‖ ≤
    shiftError * ∑ a : cells, selectedResidueCellWeight q cells V a *
      ((∑ v ∈ window, ‖profile y (point (recons a.val v))‖) / A)
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a : cells, selectedResidueCellWeight q cells V a *
        ((shiftError * (∑ v ∈ window, ‖profile y (point (recons a.val v))‖)) / A) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (selectedResidueCellWeight_nonneg q cells V a)]
      exact mul_le_mul_of_nonneg_left (hcell a) (selectedResidueCellWeight_nonneg q cells V a)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

include hq hN hτ href hwhole hQ hratio hbudget hperiod hmesh hε hmargin hsize htest in
theorem allocatedTranslatedReference_recenter_error
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (Z : ℝ) (hZ : 0 < Z) :
    ‖(whole).complexMean
        (allocatedTranslatedProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q reference wholeReference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ) -
      (whole).complexMean
        (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ)‖ ≤
      shiftError * (whole).mean
        (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x N base cells point profile) / Z := by
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  apply div_le_div_of_nonneg_right _ hZ.le
  have h := (whole).norm_complexMean_sub_le
    (allocatedTranslatedProfileTerm (τ := τ) (ξ := ξ)
      B U b S X modulus q reference wholeReference x hM selection hx N hW mesh base cells point test profile)
    (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile)
    (fun y => shiftError * allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile y)
    (fun y _ => by apply allocatedTranslatedProfileTerm_recenter_error <;> assumption)
  simpa only [FiniteProbabilityWeights.mean_const_mul] using h

include hq hN hτ href hwhole hQ hratio hbudget hperiod hmesh hε hmargin hsize htest in
theorem allocatedResidueWeightedReference_recenter_error
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (Z : ℝ) (hZ : 0 < Z) :
    ‖(whole).complexMean
        (allocatedResidueWeightedProfileTerm (τ := τ) (ξ := ξ)
          B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile) / (Z : ℂ) -
      (whole).complexMean
        (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ)‖ ≤
      shiftError * (whole).mean
        (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x N base cells point profile) / Z := by
  rw [allocatedResidueWeightedReference_translate B U b S X modulus q reference wholeReference x
    hM selection hx N hW mesh base cells point test hq href hwhole profile Z]
  apply allocatedTranslatedReference_recenter_error <;> assumption

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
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

variable (hq : ∀ t, 0 < q t) (hN : ∀ t, 0 < N t) (hτ : 0 < τ)

include hW hq hN hτ in
omit [DecidableEq G] [NeZero modulus] in
theorem allocatedRecenteredProfileMass_nonneg
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple) :
    0 ≤ allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile y := by
  have hA : 0 < ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
      (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i := by
    apply Finset.prod_pos
    intro t _
    apply Finset.prod_pos
    intro i _
    have hs := trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)
    exact physicalSpatialOutputScale_pos (Fin dim) hs.1 hs.2 (Nat.cast_pos.mpr S.positive) i
  unfold allocatedRecenteredProfileMass
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (selectedResidueCellWeight_nonneg _ _ _ _)
    (div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hA.le))

include hq hN hτ in
theorem allocatedRecenteredProfileTerm_mesh_error
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (coarse E : ℝ)
    (hE : 0 ≤ E) (htest : ∀ v, ‖test v‖ ≤ 1)
    (hkernel : ∀ r v, v ∈ window →
      ‖allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW mesh r v -
        allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW coarse r v‖ ≤ E)
    (y : fullTuple) :
    ‖allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile y -
      allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW coarse base cells point test profile y‖ ≤
      E * allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x N base cells point profile y := by
  let H := trimmedSpatialRootScale τ N q
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim) (H t)
    (trimmedSpatialSlopeScale W τ N q t) S.value i
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let K := fun radius => allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW radius
    (principalResidueLabel modulus y)
  let recons := allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
    (principalResidueLabel refined y)
  have hA : 0 < A := Finset.prod_pos (fun t _ => Finset.prod_pos (fun i _ =>
    physicalSpatialOutputScale_pos (Fin dim)
      (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).1
      (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).2 (Nat.cast_pos.mpr S.positive) i))
  have hcell (a : cells) :
      ‖(∑ v ∈ window, (K mesh v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v))) -
        ∑ v ∈ window, (K coarse v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v))‖ ≤
      E * ((∑ v ∈ window, ‖profile y (point (recons a.val v))‖) / A) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro v hv
    have hid : (K mesh v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v)) -
        (K coarse v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v)) =
      ((K mesh v - K coarse v) / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v)) := by ring
    rw [hid, norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le]
    calc
      _ ≤ (E / A) * 1 * ‖profile y (point (recons a.val v))‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul (div_le_div_of_nonneg_right (hkernel _ v hv) hA.le)
          (htest _) (norm_nonneg _) (div_nonneg hE hA.le)
      _ = _ := by ring
  change ‖(∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ window, (K mesh v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v))) -
    (∑ a : cells, (selectedResidueCellWeight q cells V a : ℂ) *
      ∑ v ∈ window, (K coarse v / (A : ℂ)) * test (recons a.val v) * profile y (point (recons a.val v)))‖ ≤
    E * ∑ a : cells, selectedResidueCellWeight q cells V a *
      ((∑ v ∈ window, ‖profile y (point (recons a.val v))‖) / A)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (selectedResidueCellWeight_nonneg q cells V a)]
  exact (mul_le_mul_of_nonneg_left (hcell a) (selectedResidueCellWeight_nonneg q cells V a)).trans_eq (by ring)

include hq hN hτ in

theorem allocatedRecenteredProfileTerm_mesh_error_law
    (law : FiniteProbabilityWeights fullTuple)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (coarse E : ℝ)
    (hE : 0 ≤ E) (htest : ∀ v, ‖test v‖ ≤ 1)
    (hkernel : ∀ r v, v ∈ window →
      ‖allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW mesh r v -
        allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW coarse r v‖ ≤ E) :
    ‖law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) -
      law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW coarse base cells point test profile)‖ ≤
      E * law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x N base cells point profile) := by
  have h := law.norm_complexMean_sub_le _ _
    (fun y => E * allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile y)
    (fun y _ => allocatedRecenteredProfileTerm_mesh_error B U b S X modulus q wholeReference x
      hM selection hx N hW mesh base cells point test hq hN hτ profile coarse E hE htest hkernel y)
  simpa only [FiniteProbabilityWeights.mean_const_mul] using h

include hq hN hτ in

theorem allocatedRecenteredProfileTerm_remesh_law
    (law : FiniteProbabilityWeights fullTuple)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    (Q : ℝ≥0) (hQ : 1 ≤ Q)
    (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
    (hroot : ∀ g, |((x g none : ℤ) : ℝ)| ≤ 1 + W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (hmesh : 0 < mesh) (coarse : ℝ) (hcoarse : 0 < coarse)
    (htest : ∀ v, ‖test v‖ ≤ 1) :
    ‖law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) -
      law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW coarse base cells point test profile)‖ ≤
      (Fintype.card X *
        (4 * (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (mesh + coarse)) *
        (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X) *
      law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x N base cells point profile) := by
  have hκ : 0 ≤ 1 / (M : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hM)).le
  have hLip := anisotropicSpatialDensityLip_nonneg selection hκ
  have hCap := anisotropicSpatialDensityCap_nonneg selection hκ
  apply allocatedRecenteredProfileTerm_mesh_error_law B U b S X modulus q wholeReference x
    hM selection hx N hW mesh base cells point test hq hN hτ law profile coarse _
    (by positivity) htest
  exact allocatedResidueSpatialKernel_remesh B U b S x X hM selection hx modulus
    (trimmedSpatialRootScale τ N q) hW mesh Q hQ hratio hroot hperiod
    (fun t => (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).1) hmesh coarse hcoarse

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

include hq hN hτ in
theorem allocatedRecenteredReference_mesh_error
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (coarse E Z : ℝ)
    (hE : 0 ≤ E) (hZ : 0 < Z) (htest : ∀ v, ‖test v‖ ≤ 1)
    (hkernel : ∀ r v, v ∈ window →
      ‖allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW mesh r v -
        allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW coarse r v‖ ≤ E) :
    ‖(whole).complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW mesh base cells point test profile) / (Z : ℂ) -
      (whole).complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW coarse base cells point test profile) / (Z : ℂ)‖ ≤
      E * ((whole).mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x N base cells point profile) / Z) := by
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  have h := (whole).norm_complexMean_sub_le _ _
    (fun y => E * allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile y)
    (fun y _ => allocatedRecenteredProfileTerm_mesh_error B U b S X modulus q wholeReference x
      hM selection hx N hW mesh base cells point test hq hN hτ profile coarse E hE htest hkernel y)
  exact (div_le_div_of_nonneg_right h hZ.le).trans_eq (by rw [FiniteProbabilityWeights.mean_const_mul]; ring)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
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

variable (hq : ∀ t, 0 < q t) (hN : ∀ t, 0 < N t) (hτ : 0 < τ)

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

noncomputable def allocatedRecenteredCoarseMesh (Q : ℝ≥0) (V ε : ℝ) : ℝ :=
  spatialTupleCoarseMesh (Fintype.card X)
    ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) * anisotropicSpatialDensityCap selection (1 / (M : ℝ)))
    V ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
      (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q)) ε

include hq hN hτ in
theorem allocatedRecenteredReference_coarse_comparison_law
    (law : FiniteProbabilityWeights fullTuple)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    (Q : ℝ≥0) (hQ : 1 ≤ Q) (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
    (hroot : ∀ g, |((x g none : ℤ) : ℝ)| ≤ 1 + W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (Z V ε : ℝ) (hZ : 0 < Z) (hε : 0 < ε)
    (hMass : law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile) / Z ≤ V) :
    let coarse := allocatedRecenteredCoarseMesh (M := M) X modulus selection Q V ε
    0 < coarse ∧ coarse ≤ 1 / 4 ∧
      ∀ (fine : ℝ), 0 < fine → fine ≤ coarse →
      ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
      ‖law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW fine base cells point test profile) / (Z : ℂ) -
        law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW coarse base cells point test profile) / (Z : ℂ)‖ ≤ ε := by
  intro coarse
  let cap := (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
    anisotropicSpatialDensityCap selection (1 / (M : ℝ))
  let lip := (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
    (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q)
  have hκ : 0 ≤ 1 / (M : ℝ) := by positivity
  have hcap : 0 ≤ cap := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (anisotropicSpatialDensityCap_nonneg selection hκ)
  have hlip : 0 ≤ lip := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (anisotropicSpatialDensityLip_nonneg selection hκ) Q.coe_nonneg)
  have hMass0 : 0 ≤ law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile) / Z := by
    apply div_nonneg _ hZ.le
    exact law.mean_nonneg (fun y => allocatedRecenteredProfileMass_nonneg B U b S X modulus q
      wholeReference x N hW base cells point hq hN hτ profile y)
  have hcoarse := spatialTupleCoarseMesh_spec (Fintype.card X) hcap (hMass0.trans hMass) hlip hε
  refine ⟨hcoarse.1, hcoarse.2.1, ?_⟩
  intro fine hfine hle test htest
  have hcoarse0 : 0 < coarse := hcoarse.1
  let error := Fintype.card X * (8 * lip * coarse) * (1 + cap)^Fintype.card X
  have herror : 0 ≤ error := by dsimp only [error]; positivity
  have hH (t : X) : 0 < trimmedSpatialRootScale τ N q t :=
    (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).1
  have hkernel : ∀ r v, v ∈ window →
      ‖allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW fine r v -
        allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
          (trimmedSpatialRootScale τ N q) hW coarse r v‖ ≤ error := by
    intro r v hv
    have h := allocatedResidueSpatialKernel_remesh B U b S x X hM selection hx modulus
      (trimmedSpatialRootScale τ N q) hW fine Q hQ hratio hroot hperiod hH hfine coarse hcoarse.1 r v hv
    apply h.trans
    change Fintype.card X * (4 * (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
      (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (fine + coarse)) *
      (1 + cap)^Fintype.card X ≤ error
    calc
      _ = Fintype.card X * (4 * lip * (fine + coarse)) * (1 + cap)^Fintype.card X := by
        dsimp only [lip]; ring
      _ ≤ Fintype.card X * (4 * lip * (coarse + coarse)) * (1 + cap)^Fintype.card X := by gcongr
      _ = error := by dsimp only [error]; ring
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  have he := allocatedRecenteredProfileTerm_mesh_error_law (ξ := ξ) B U b S X modulus q wholeReference x
    hM selection hx N hW fine base cells point test hq hN hτ law profile coarse error herror htest hkernel
  apply (div_le_div_of_nonneg_right he hZ.le).trans
  rw [mul_div_assoc]
  exact hcoarse.2.2 hcap le_rfl hlip le_rfl hMass0 hMass

include hq hN hτ in
theorem allocatedRecenteredReference_coarse_comparison
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    (Q : ℝ≥0) (hQ : 1 ≤ Q) (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
    (hroot : ∀ g, |((x g none : ℤ) : ℝ)| ≤ 1 + W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (Z V ε : ℝ) (hZ : 0 < Z) (hε : 0 < ε)
    (hMass : (whole).mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile) / Z ≤ V) :
    let coarse := allocatedRecenteredCoarseMesh (M := M) X modulus selection Q V ε
    0 < coarse ∧ coarse ≤ 1 / 4 ∧
      ∀ (fine : ℝ), 0 < fine → fine ≤ coarse →
      ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
      ‖(whole).complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW fine base cells point test profile) / (Z : ℂ) -
        (whole).complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
          B U b S X modulus q wholeReference x hM selection hx N hW coarse base cells point test profile) / (Z : ℂ)‖ ≤ ε  := by
  exact allocatedRecenteredReference_coarse_comparison_law B U b S X modulus q wholeReference x
    hM selection hx N hW base cells point hq hN hτ whole profile Q hQ hratio hroot hperiod Z V ε hZ hε hMass

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped NNReal

noncomputable def allocatedEarlyRecenteredMesh {dim : ℕ} {G : Type*} [Fintype G]
    (X : Type*) [Fintype X] (selection : Fin dim ↪ G) (M modulus : ℕ) (p E : ℝ) : ℝ :=
  allocatedRecenteredCoarseMesh (M := M) X modulus selection (allocatedPrimitiveRootRatio (Real.exp p))
    (Real.exp (coefficientErrorVolumeLog p + 4)) (Real.exp (-E))

noncomputable def allocatedEarlyCoarseInput {A : Type*} [Semiring A] (m dim : ℕ) (s : A) : A :=
  let R := s + (m + dim + 2 : ℕ)
  2 * R + R ^ 3 + anisotropicSpatialCapLog R + spatialLipschitzEnvelope R +
    coefficientErrorVolumeLog R + 8

theorem allocatedEarlyCoarseInput_bounds (m dim : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    let R := s + (m + dim + 2 : ℕ)
    let T := allocatedEarlyCoarseInput m dim s
    0 ≤ T ∧ R ≤ T ∧ R ^ 3 ≤ T ∧
      R ^ 3 + anisotropicSpatialCapLog R ≤ T ∧
      R ^ 3 + spatialLipschitzEnvelope R + R ≤ T ∧
      coefficientErrorVolumeLog R + 4 ≤ T := by
  intro R T
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hcap := anisotropicSpatialCapLog_nonneg hR
  have hlip := (spatialCostEnvelopes_nonneg hR (le_refl (0 : ℝ))).2.2.2.2
  have hmass : 0 ≤ coefficientErrorVolumeLog R := by unfold coefficientErrorVolumeLog; positivity
  have hcube : 0 ≤ R ^ 3 := pow_nonneg hR _
  dsimp only [T, allocatedEarlyCoarseInput]
  change 0 ≤ 2 * R + R ^ 3 + anisotropicSpatialCapLog R + spatialLipschitzEnvelope R +
      coefficientErrorVolumeLog R + 8 ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hR, hcap, hlip, hmass, hcube]

theorem allocatedEarlyRecenteredMesh_partition_budget (m : ℕ) {dim : ℕ}
    {G : Type*} [Fintype G] (X : Type*) [Fintype X]
    (selection : Fin dim ↪ G) {M modulus : ℕ} {p E : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp p) (hmod : modulus ≤ M ^ (m + 1)) :
    let r := allocatedEarlyRecenteredMesh X selection M modulus p E
    let T := allocatedEarlyCoarseInput m dim (p + E)
    0 < r ∧ r ≤ 1 / 4 ∧ r⁻¹ ≤ Real.exp (coarseSpatialReciprocalLog T) ∧
      allocatedSpatialCoefficientCap X selection M modulus r ≤
        Real.exp (coarseSpatialPartitionLog T) := by
  let s := p + E
  let R := s + (m + dim + 2 : ℕ)
  let T := allocatedEarlyCoarseInput m dim s
  have hs : 0 ≤ s := add_nonneg hp hE
  have hR2 : 2 ≤ R := by
    dsimp [R]
    push_cast
    linarith only [hs, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hR : 0 ≤ R := by linarith only [hR2]
  obtain ⟨hT, hRT, hcubeT, hcapT, hlipT, hmassT⟩ := allocatedEarlyCoarseInput_bounds m dim hs
  change R ≤ T at hRT
  have hpR : p + 1 ≤ R := by
    dsimp [R, s]; push_cast
    linarith only [hE, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hpR' : p ≤ R := by linarith only [hpR]
  have hER : E ≤ R := by
    dsimp [R, s]; push_cast
    linarith only [hp, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hmR : ((m + 1 : ℕ) : ℝ) ≤ R := by
    dsimp [R]; push_cast
    linarith only [hs, Nat.cast_nonneg (α := ℝ) dim]
  have hnR : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    dsimp [R]; push_cast
    linarith only [hs, Nat.cast_nonneg (α := ℝ) m]
  have hGR := hG.trans hpR'
  have hXR := hX.trans hpR'
  have hMR := hMP.trans (Real.exp_le_exp.mpr hpR')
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
  have hQ : (allocatedPrimitiveRootRatio (Real.exp p) : ℝ) ≤ Real.exp R := by
    rw [(allocatedPrimitiveRootRatio_bounds (Real.exp_pos p).le).1, add_comm]
    exact (one_add_le_exp_succ hp (le_refl (Real.exp p))).trans (Real.exp_le_exp.mpr hpR)
  have hcapInput : (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ)) ≤ Real.exp T := by
    calc
      _ ≤ Real.exp (R ^ 3) * Real.exp (anisotropicSpatialCapLog R) := by gcongr
      _ = Real.exp (R ^ 3 + anisotropicSpatialCapLog R) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hcapT
  have hlipInput : (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * allocatedPrimitiveRootRatio (Real.exp p)) ≤
      Real.exp T := by
    calc
      _ ≤ Real.exp (R ^ 3) * (Real.exp (spatialLipschitzEnvelope R) * Real.exp R) := by gcongr
      _ = Real.exp (R ^ 3 + spatialLipschitzEnvelope R + R) := by
        rw [← Real.exp_add, ← Real.exp_add, add_assoc]
      _ ≤ _ := Real.exp_le_exp.mpr hlipT
  have hmassLog : coefficientErrorVolumeLog p ≤ coefficientErrorVolumeLog R := by
    unfold coefficientErrorVolumeLog
    gcongr
  have hmassInput : Real.exp (coefficientErrorVolumeLog p + 4) ≤ Real.exp T :=
    Real.exp_le_exp.mpr ((add_le_add hmassLog le_rfl).trans hmassT)
  have hε : 0 < Real.exp (-E) := Real.exp_pos _
  have hεInput : (Real.exp (-E))⁻¹ ≤ Real.exp T := by
    rw [← Real.exp_neg, neg_neg]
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
  have hcap0 := mul_nonneg (pow_nonneg (Nat.cast_nonneg modulus (α := ℝ)) (Fintype.card (Unit ⊕ Fin dim))) hC0
  have hlip0 := mul_nonneg (pow_nonneg (Nat.cast_nonneg modulus (α := ℝ)) (Fintype.card (Unit ⊕ Fin dim)))
    (mul_nonneg hL0 (NNReal.coe_nonneg (allocatedPrimitiveRootRatio (Real.exp p))))
  have hspec := spatialTupleCoarseMesh_spec (Fintype.card X) hcap0
    (Real.exp_pos (coefficientErrorVolumeLog p + 4)).le hlip0 hε
  have hcost := spatialTupleCoarseMesh_partition_budget (Fintype.card X)
    (Fintype.card (Unit ⊕ Fin dim)) hcap0 (Real.exp_pos (coefficientErrorVolumeLog p + 4)).le hlip0
    (Nat.cast_nonneg _) hC0 hε hT (hXR.trans hRT) (hnR.trans hRT)
    hcapInput hmassInput hlipInput hεInput hmodInput hΓInput hCInput
  exact ⟨hspec.1, hspec.2.1, hcost.1, hcost.2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_allocatedEarlyCoarseLog_bound (m dim : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {s : ℝ}, 0 ≤ s →
      coarseSpatialReciprocalLog (allocatedEarlyCoarseInput m dim s) ≤ (s + a) ^ a ∧
      coarseSpatialPartitionLog (allocatedEarlyCoarseInput m dim s) ≤ (s + a) ^ a := by
  let poly : Polynomial ℕ :=
    coarseSpatialReciprocalLog (allocatedEarlyCoarseInput m dim Polynomial.X) +
      coarseSpatialPartitionLog (allocatedEarlyCoarseInput m dim Polynomial.X)
  obtain ⟨a, ha, hpoly⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro s hs
  have hsum : coarseSpatialReciprocalLog (allocatedEarlyCoarseInput m dim s) +
      coarseSpatialPartitionLog (allocatedEarlyCoarseInput m dim s) ≤ (s + a) ^ a := by
    simpa [poly, allocatedEarlyCoarseInput, coarseSpatialReciprocalLog, coarseSpatialPartitionLog,
      spatialTupleToleranceLog, spatialLipschitzEnvelope, spatialFixedProfileEnvelope,
      anisotropicSpatialCapLog, coefficientErrorVolumeLog, Polynomial.eval₂_pow] using hpoly s hs
  obtain ⟨hinv, hpartition⟩ := coarseSpatialLogs_nonneg (allocatedEarlyCoarseInput_bounds m dim hs).1
  exact ⟨(le_add_of_nonneg_right hpartition).trans hsum,
    (le_add_of_nonneg_left hinv).trans hsum⟩

theorem exists_allocatedEarlyRecenteredMesh_budget (m dim : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {G : Type*} [Fintype G] (X : Type*) [Fintype X]
      (selection : Fin dim ↪ G) {M modulus : ℕ} {p E : ℝ},
      0 ≤ p → 0 ≤ E → (Fintype.card G : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      0 < M → (M : ℝ) ≤ Real.exp p → modulus ≤ M ^ (m + 1) →
      let r := allocatedEarlyRecenteredMesh X selection M modulus p E
      0 < r ∧ r ≤ 1 / 4 ∧ r⁻¹ ≤ Real.exp ((p + E + a) ^ a) ∧
        allocatedSpatialCoefficientCap X selection M modulus r ≤ Real.exp ((p + E + a) ^ a) := by
  obtain ⟨a, ha, hlogs⟩ := exists_allocatedEarlyCoarseLog_bound m dim
  refine ⟨a, ha, ?_⟩
  intro G _ X _ selection M modulus p E hp hE hG hX hM hMP hmod r
  have h := allocatedEarlyRecenteredMesh_partition_budget m X selection hp hE hG hX hM hMP hmod
  have hlog := hlogs (add_nonneg hp hE)
  exact ⟨h.1, h.2.1, h.2.2.1.trans (Real.exp_le_exp.mpr hlog.1),
    h.2.2.2.trans (Real.exp_le_exp.mpr hlog.2)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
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

variable (hq : ∀ t, 0 < q t) (hN : ∀ t, 0 < N t) (hτ : 0 < τ)

include hq hN hτ in
theorem allocatedRecentered_early_coarse_source_law
    (law : FiniteProbabilityWeights fullTuple)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ)
    {p E : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ p)
    (hMP : (M : ℝ) ≤ Real.exp p) (hmodulus : modulus ≤ M ^ (m + 1))
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp p)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hWscale : W ≤ Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ))
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (hmass : law.mean (allocatedRecenteredProfileMass (W := W) (τ := τ) (ξ := ξ)
      B U b S X modulus q wholeReference x N base cells point profile) ≤
        coarseReferenceMassConstant dim X W S.value) :
    let coarse := allocatedEarlyRecenteredMesh X selection M modulus p E
    let T := allocatedEarlyCoarseInput m dim (p + E)
    0 < coarse ∧ coarse ≤ 1 / 4 ∧ coarse⁻¹ ≤ Real.exp (coarseSpatialReciprocalLog T) ∧
      allocatedSpatialCoefficientCap X selection M modulus coarse ≤ Real.exp (coarseSpatialPartitionLog T) ∧
    ∀ (fine : ℝ), 0 < fine → fine ≤ coarse →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ v, ‖test v‖ ≤ 1) →
    ∀ κ : ℝ,
      κ ≤ (law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW fine base cells point test profile)).re →
      κ - Real.exp (-E) ≤ (law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
        B U b S X modulus q wholeReference x hM selection hx N hW coarse base cells point test profile)).re := by
  intro coarse T
  obtain ⟨hc, hc1, hci, hcost⟩ := allocatedEarlyRecenteredMesh_partition_budget m X selection
    hp hE hG hX hM hMP hmodulus
  refine ⟨hc, hc1, hci, hcost, ?_⟩
  have hS : (0 : ℝ) < S.value := Nat.cast_pos.mpr S.positive
  have hS1 : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hratio : (1 + W) / (S.value : ℝ) ≤ allocatedPrimitiveRootRatio (Real.exp p) := by
    rw [(allocatedPrimitiveRootRatio_bounds (Real.exp_pos p).le).1]
    apply (div_le_iff₀ hS).mpr
    have hv := mul_le_mul_of_nonneg_right hvars hS.le
    nlinarith only [hWscale, hv, hS1]
  obtain ⟨y, _⟩ := law.exists_weight_pos
  have hroot (g : G) : |((x g none : ℤ) : ℝ)| ≤ 1 + W := by
    have h := (allocatedPhysicalCube_root_budget B U b S (fun _ => 0) x y (.inl g)).trans hbudget
    change |(((0 : ℤ) + (x g none : ℤ) : ℤ) : ℝ)| ≤ W at h
    simp only [zero_add] at h
    linarith only [h]
  have hMass := hmass.trans (coarseReferenceMassConstant_exp_bound dim X hp hdim hX hS1 hW hvars hWscale)
  have hcompare := allocatedRecenteredReference_coarse_comparison_law (ξ := ξ) B U b S X modulus q
    wholeReference x hM selection hx N hW base cells point hq hN hτ law profile
    (allocatedPrimitiveRootRatio (Real.exp p)) (allocatedPrimitiveRootRatio_bounds (Real.exp_pos p).le).2.1
    hratio hroot hperiod 1 (Real.exp (coefficientErrorVolumeLog p + 4)) (Real.exp (-E))
    (by norm_num) (Real.exp_pos _) (by simpa only [div_one] using hMass)
  intro fine hfine hle test htest κ hsource
  have he := hcompare.2.2 fine hfine hle test htest
  simp only [Complex.ofReal_one, div_one] at he
  have hre := (Complex.re_le_norm _).trans he
  rw [Complex.sub_re] at hre
  change _ - (law.complexMean (allocatedRecenteredProfileTerm (τ := τ) (ξ := ξ)
    B U b S X modulus q wholeReference x hM selection hx N hW coarse base cells point test profile)).re ≤ _ at hre
  linarith only [hsource, hre]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedActualNormalizedTupleComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def allocatedActualScalarTupleStatement (m dim : ℕ) (keepProjection : Bool := false) : Prop :=
    ∃ A Amass : ℕ, 2 ≤ A ∧ 2 ≤ Amass ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x) (_hdim : dim ≤ m + 1),
    ∃ (d : ℕ) (hd : 0 < d), let : NeZero d := ⟨hd.ne'⟩
    (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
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
      ((if keepProjection then And
        (∀ y, physicalDensityProjection.{_, _, uX, 0} U
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) d density (g y))
      else id) <|
      ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
        {X : Type uX} [Fintype X] [DecidableEq X]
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
        (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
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
      )

end Erdos3.VectorPolynomial

end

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

def allocatedConstructedTupleTail (A Amass : ℕ) : Prop :=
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
    (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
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
    allocatedRefinedTupleMassEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
      stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass
      (physicalCubeEuclideanSample U d poly hmem) test cap Z η

def allocatedConstructedScalarTupleTail (A Amass : ℕ) : Prop :=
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
    (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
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

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable (m dim : ℕ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

theorem exists_allocated_scalar_tuple_comparison :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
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
    {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    (modulus : ℕ) [NeZero modulus]
    (_hspatialPeriod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    {mesh : ℝ} (_hmesh : 0 < mesh) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ z, ‖test z‖ ≤ 1)
    {P Rrank ε : ℝ} (_hP : 0 ≤ P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (_hτP : 1 / τ ≤ Real.exp P) (_hstride : ∀ t, (q t : ℝ) ≤ Real.exp P)
    (_hε : 0 < ε) (_hεP : 1 / ε ≤ Real.exp P)
    (_hsize : ∀ t, Real.exp ((P + K) ^ K) ≤ (N t : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j))
    (_hRank : Real.exp ((P + K) ^ K) ≤ Rrank)
    (η : ℝ≥0) {δf L : ℝ} (_hδf : 0 < δf) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex jets J) : ℝ) ≤ L) (_hδL : δf⁻¹ ≤ Real.exp L),
    let A := Real.toNNReal (coefficientDeckPeriodCap jets Q modulus)
    (allocatedErrorKernelLip B U b S (O := jets) η A C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedErrorKernelCap B U b S (O := jets) η A V ≤ Real.exp P →
    let Cψ := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / S.value) ^ dim) ^ Fintype.card X
    let Merr := (η : ℝ) * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1)
    ∀ [NeZero (residueRefinedPeriod modulus q)]
    (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0)
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
      EuclideanJetLayers U jets → ℝ)
    (C₀ δsp Cg Z : ℝ), 0 < Z →
    allocatedRefinedTupleMassEstimate B U b hR hσ S x jetRows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δsp mesh base cells hmass
        (physicalCubeEuclideanSample U d p hm) test Cg Z η →
    allocatedRefinedTupleScalarEstimate B U b hR hσ S x jetRows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δsp mesh base cells hmass
        (physicalCubeEuclideanSample U d p hm) test Cg Z (Cψ * (Vsp * (Merr + 2 * δf + ε))) := by
  obtain ⟨K, hK, huniform⟩ := exists_allocated_reference_tail_bound m dim
  refine ⟨K, hK, ?_⟩
  intro G _ _ I _ n B _ J _ U b R σ hR hσ S x _ hb o Q _ bW d _ C V hC hV ν _ _
    M hM selection hx modulus _ hspatialPeriod hperiod X _ _ q hq reference N hN
    W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget mesh hmesh base cells hmass
    p hp hm test htest P Rrank ε hP hX hdim hτP hstride hε hεP hsize hrank hRank
    η δf L hδf hL hamb hδL A hLip hfreqP hcoeffP Cψ Vsp Merr _ s hA residue g C₀ δsp Cg Z hZ hestimate
  have hbound := huniform B U b hR hσ S x hb o bW d C V hC hV ν hM selection hx modulus
    hspatialPeriod hperiod q hq reference N hN hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget
    hmesh base cells hmass p hp hm test htest hP hX hdim hτP hstride hε hεP hsize hrank hRank
    η hδf hL hamb hδL hLip hfreqP hcoeffP
  exact allocatedRefinedTupleMassEstimate_scalar B U b hR hσ S x jetRows X hM selection hx modulus s hA
    q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δsp mesh base cells hmass
    (physicalCubeEuclideanSample U d p hm) test Cg Z η hZ hestimate hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable (m dim : ℕ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

def allocatedPrimitiveScalarStatement (K : ℕ) : Prop :=
    ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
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
    {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
    (modulus : ℕ) [NeZero modulus] (_hmod : modulus ≤ M ^ (m + 1))
    (_hspatialPeriod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (N : X → ℕ) (hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    {mesh : ℝ} (_hmesh : 0 < mesh) (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ z, ‖test z‖ ≤ 1)
    {P Rrank ε : ℝ} (_hP : 0 ≤ P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (_hτP : 1 / τ ≤ Real.exp P) (_hstride : ∀ t, (q t : ℝ) ≤ Real.exp P)
    (_hε : 0 < ε) (_hεP : 1 / ε ≤ Real.exp P)
    (_hsize : ∀ t, Real.exp ((P + K) ^ K) ≤ (N t : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j))
    (_hRank : Real.exp ((P + K) ^ K) ≤ Rrank)
    {Perr : ℝ} (_hPerr : 0 ≤ Perr) (_hdimBound : dim ≤ m + 1)
    (_hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Perr)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ Perr) (_hn : ∀ j, (n j : ℝ) ≤ Perr)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ Perr)
    (_hMP : (M : ℝ) ≤ Real.exp Perr) (_hSP : (S.value : ℝ) ≤ Real.exp Perr)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp Perr) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp Perr)
    (_hBudget : allocatedErrorFourierOutput m Perr ≤ P)
    (η : ℝ≥0) (_hη1 : η ≤ 1) {δf : ℝ} (_hδf : 0 < δf) (_hδfP : δf⁻¹ ≤ Real.exp Perr),
    let A := Real.toNNReal (coefficientDeckPeriodCap jets Q modulus)
    let Cψ := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / S.value) ^ dim) ^ Fintype.card X
    let Merr := (η : ℝ) * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1)
    ∀ [NeZero (residueRefinedPeriod modulus q)]
    (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0)
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) →
      EuclideanJetLayers U jets → ℝ)
    (C₀ δsp Cg Z : ℝ), 0 < Z →
    allocatedRefinedTupleMassEstimate B U b hR hσ S x jetRows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δsp mesh base cells hmass
        (physicalCubeEuclideanSample U d p hm) test Cg Z η →
    allocatedRefinedTupleScalarEstimate B U b hR hσ S x jetRows X hM selection hx modulus s hA
      q reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δsp mesh base cells hmass
        (physicalCubeEuclideanSample U d p hm) test Cg Z (Cψ * (Vsp * (Merr + 2 * δf + ε)))

theorem exists_allocated_primitive_scalar_tuple_comparison :
    ∃ K : ℕ, 2 ≤ K ∧ allocatedPrimitiveScalarStatement m dim K := by
  obtain ⟨K, hK, htest⟩ := exists_allocated_scalar_tuple_comparison m dim
  refine ⟨K, hK, ?_⟩
  unfold allocatedPrimitiveScalarStatement
  intro G _ _ I _ n B _ J _ U b R σ hR hσ S x _ hb o Q _ bW d _ C V hC hV ν _ _
    M hM selection hx modulus _ hmod hspatialPeriod hperiod X _ _ q hq reference N hN
    W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget mesh hmesh base cells hmass
    p hp hm test htestBound P Rrank ε hP hX hdim hτP hstride hε hεP hsize hrank hRank
    Perr hPerr hdimBound hvars hI hn hJ hMP hSP hCP hVP hBudget η hη1 δf hδf hδfP
    A Cψ Vsp Merr _ s hA residue g C₀ δsp Cg Z hZ hestimate
  obtain ⟨hL, _hp, hamb, hδL, hLip, hfreq, hcoeff⟩ :=
    allocatedErrorPrimitive_fourier_budget B U b S jetRows
      (by simpa only [Fintype.card_fin] using hdimBound) (fun _ => Subtype.val_injective)
      hb bW M modulus hmod η C V hPerr hvars hI hn hJ hη1 hMP hSP hCP hVP hδfP
  exact htest B U b hR hσ S x hb o bW d C V hC hV ν hM selection hx modulus
    hspatialPeriod hperiod q hq reference N hN hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget
    hmesh base cells hmass p hp hm test htestBound hP hX hdim hτP hstride hε hεP
    hsize hrank hRank η hδf hL hamb hδL hLip (hfreq.trans (Real.exp_le_exp.mpr hBudget))
    (hcoeff.trans (Real.exp_le_exp.mpr hBudget)) s hA residue g C₀ δsp Cg Z hZ hestimate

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

theorem allocatedConstructedScalarTail_of_original (A Amass K : ℕ)
    (hAmass : 2 ≤ Amass) (hK : 2 ≤ K)
    (hscalar : allocatedPrimitiveScalarStatement.{uG, uI, uB, uJ, uQ, uX} m dim K)
    (hP : 0 ≤ P) (hL : (S.value : ℝ) ≤ Real.exp P) (hdim : dim ≤ m + 1)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hdata : allocatedConstructedTupleTail.{uG, uI, uB, uJ, uX, uQ}
      B U b S x (P := P) hM selection hx hb o hR hσ C V d g A Amass) :
    allocatedConstructedScalarTupleTail.{uG, uI, uB, uJ, uX, uQ}
      B U b S x (P := P) hM selection hx hb o hR hσ C V d g
      A (max Amass K) := by

  have hinstI : instI = (fun j => Classical.typeDecidableEq (I j)) := Subsingleton.elim _ _
  have hinstB : instB = (fun a => Classical.typeDecidableEq (B a)) := Subsingleton.elim _ _
  subst instI instB
  unfold allocatedPrimitiveScalarStatement at hscalar
  unfold allocatedConstructedTupleTail at hdata
  unfold allocatedConstructedScalarTupleTail
  intro O rows cap hm₀ hvars hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ Perr Pmass hPerr hQtotal
    δf ε hδf hδfP hε hεP hX hXdim poly hpoly hmem N stride hs Rrank W τ ξ₀ ρ C₀ δ mesh Z
    hW hτ hξ hξ1 hρ hτP hstride hsize hrank hRank hspatial hρ8 hρshift hbudget hC₀ hLC hWC
    hmeshSize hδ hρmove hmesh hZ base cells hmass test htest Kcov _ bW Pc E T η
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
  obtain ⟨hN, modulus, hmodulus, hrest⟩ := hspatialData base cells hmass test htest bW
    hPc hE hT hη hη1 hMP hRupper hRi hσi hcountc hηE hstridec hlarge
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hrest⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ := hrest
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod, s, hsA, hi,
    hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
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
  have hresult := hcomparisonRule hcompare
  exact hresult

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedActualScalarTupleComparison (m dim : ℕ) :
    allocatedActualScalarTupleStatement m dim := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedActualTupleComparison m dim
  obtain ⟨K, hK, hscalar⟩ := exists_allocated_primitive_scalar_tuple_comparison m dim
  unfold allocatedActualScalarTupleStatement
  refine ⟨A, max Amass K,
    hA, hAmass.trans (le_max_left _ _), ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hactual B U b S x hP hG hL hM selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, ?_⟩
  exact allocatedConstructedScalarTail_of_original B U b S x hM selection hx hb o hR hσ C V d g
    A Amass K hAmass hK hscalar hP hL hdim hC hV ν hdata

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedActualScalarTupleComparison_withProjection (m dim : ℕ) :
    allocatedActualScalarTupleStatement m dim true := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedActualTupleComparison_withProjection m dim
  obtain ⟨K, hK, hscalar⟩ := exists_allocated_primitive_scalar_tuple_comparison m dim
  unfold allocatedActualScalarTupleStatement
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
  exact allocatedConstructedScalarTail_of_original B U b S x hM selection hx hb o hR hσ C V d g
    A Amass K hAmass hK hscalar hP hL hdim hC hV ν hdata

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedActualNormalizedTupleComparison (m dim : ℕ) :
    allocatedActualNormalizedTupleStatement m dim := by
  obtain ⟨A, Ac, hA, hAc, hactual⟩ := allocatedActualScalarTupleComparison m dim
  obtain ⟨An, hAn, hnorm⟩ := exists_allocated_narrow_normalization m
  unfold allocatedActualNormalizedTupleStatement
  refine ⟨A, max Ac An, hA, hAc.trans (le_max_left _ _), ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hactual B U b S x hP hG hL hM selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  let _ := coefficientTorus_compact_of_lattice (K := LayerSamplerVariables G I n B) U
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, ?_⟩
  intro hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ p Etarget hp hEtarget
    hvarsp hIp hnp hJp hXp hCp hMp D hD Perr Pmass hPerr hAccuracy hQ
    hnormdim poly hpoly hmem N stride hs Rrank W τ ξ₀ ρ C₀ δ mesh
    hW hτ hξ hξ1 hρ hWScale hWP hξP hτP hstride hsize hrank hRank hspatial hρ8
    hρshift hbudget hC₀ hLC hWC hmeshSize hδ hρmove hmesh base cells hcells bases hbases
    test htest Kcov _ bW Pc T hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge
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
  obtain ⟨hN, modulus, hmodulus, hrest⟩ := hspatialData base cells hmass test htest bW
    hPc hPcErr hlog hT ha.1 ha.2.1 hMP hRupper hRi hσi hcountc ha.2.2.le hstridec hlarge
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hrest⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ := hrest
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod, s, hsA, hi,
    hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  have htail := allocatedCoefficientErrorAccuracy_bound B U b hb bW rows hdim
    (fun _ => Subtype.val_injective) X selection C hp hE1 hvarsp hIp hnp hJp hXp hCp
    hM hMp hmod hD (by exact_mod_cast S.positive) hW hWScale
  have hnormalized := coefficientError_normalized_exp_bound htail hnormal.2.1.1
  have htailZ := (div_le_iff₀ hnormal.2.2.1).mp hnormalized
  exact allocatedRefinedTupleScalarEstimate_mono B U b hR hσ S x rows X hM selection hx
    modulus s hsA stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh
    base cells hmass (physicalCubeEuclideanSample U d poly hmem) test cap Z
    hnormal.2.2.1.le hcompare (htailZ.trans_eq (mul_comm _ _))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedProductCoarseBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

noncomputable def recenteredShiftLog {A : Type*} [Semiring A] (p l : A) : A :=
  p + p ^ 3 + spatialLipschitzEnvelope p + l +
    p * (p ^ 3 + anisotropicSpatialCapLog p + 1)

theorem recenteredShiftLog_nonneg {p l : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l) :
    0 ≤ recenteredShiftLog p l := by
  have hcap := anisotropicSpatialCapLog_nonneg hp
  have hlip := (spatialCostEnvelopes_nonneg hp hl).2.2.2.2
  unfold recenteredShiftLog
  positivity

theorem recenteredShiftFactor_exp_bound {I G X : Type*}
    [Fintype I] [Fintype G] [Fintype X] (selection : I ↪ G)
    {M period : ℕ} {p l : ℝ} {Q : ℝ≥0}
    (hp : 0 ≤ p) (hM : 0 < M) (hMp : (M : ℝ) ≤ Real.exp p)
    (hperiod : (period : ℝ) ≤ Real.exp (p ^ 2))
    (hI : (Fintype.card (Unit ⊕ I) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hQ : (Q : ℝ) ≤ Real.exp l) :
    Fintype.card X *
      ((period : ℝ) ^ Fintype.card (Unit ⊕ I) *
        (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q)) *
      (1 + (period : ℝ) ^ Fintype.card (Unit ⊕ I) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X ≤
      Real.exp (recenteredShiftLog p l) := by
  have hfree : (Fintype.card (UnselectedColumn selection) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hG
  have hprofile := spatialProfileLog_le_fixedEnvelope
    (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn selection)) hp hI (by linarith)
  have hLip := (anisotropicSpatialDensityLip_le_exp selection hp hM hMp hI hG).trans
    (Real.exp_le_exp.mpr (show _ ≤ spatialLipschitzEnvelope p by
      unfold spatialLipschitzEnvelope
      linarith))
  have hcap := anisotropicSpatialDensityCap_exp_bound selection hp hM hMp hI hG
  have hκ : 0 ≤ 1 / (M : ℝ) := by positivity
  have hLip0 := anisotropicSpatialDensityLip_nonneg selection hκ
  have hcap0 := anisotropicSpatialDensityCap_nonneg selection hκ
  have hperiodPower : (period : ℝ) ^ Fintype.card (Unit ⊕ I) ≤ Real.exp (p ^ 3) :=
    (pow_le_exp_mul_of_le_exp (Nat.cast_nonneg _) hperiod (sq_nonneg p) _ hI).trans_eq
      (congrArg Real.exp (by ring))
  have hbase : (period : ℝ) ^ Fintype.card (Unit ⊕ I) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ)) ≤
      Real.exp (p ^ 3 + anisotropicSpatialCapLog p) := by
    calc
      _ ≤ Real.exp (p ^ 3) * Real.exp (anisotropicSpatialCapLog p) := by gcongr
      _ = _ := (Real.exp_add _ _).symm
  have hlog0 : 0 ≤ p ^ 3 + anisotropicSpatialCapLog p :=
    add_nonneg (pow_nonneg hp _) (anisotropicSpatialCapLog_nonneg hp)
  have hpower := pow_le_exp_mul_of_le_exp
    (show 0 ≤ 1 + (period : ℝ) ^ Fintype.card (Unit ⊕ I) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ)) by positivity)
    (one_add_le_exp_succ hlog0 hbase) (by linarith : 0 ≤ p ^ 3 + anisotropicSpatialCapLog p + 1)
    (Fintype.card X) hX
  have hcount : (Fintype.card X : ℝ) ≤ Real.exp p :=
    hX.trans (by linarith [Real.add_one_le_exp p])
  calc
    _ ≤ Real.exp p * (Real.exp (p ^ 3) * (Real.exp (spatialLipschitzEnvelope p) * Real.exp l)) *
        Real.exp (p * (p ^ 3 + anisotropicSpatialCapLog p + 1)) := by gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; unfold recenteredShiftLog; ring

theorem exists_recenteredShiftLog_bound :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → recenteredShiftLog p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := recenteredShiftLog Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, recenteredShiftLog, spatialLipschitzEnvelope, spatialFixedProfileEnvelope,
    anisotropicSpatialCapLog, Polynomial.eval₂_pow] using hbound p hp

noncomputable def recenteredMesh (E shiftLog massLog normalizerLog : ℝ) : ℝ :=
  Real.exp (-(E + shiftLog + massLog + normalizerLog + 2)) / 16

theorem recenteredMesh_spec {E shiftLog massLog normalizerLog : ℝ}
    (hE : 0 ≤ E) (hs : 0 ≤ shiftLog) (hm : 0 ≤ massLog) (hz : 0 ≤ normalizerLog) :
    let mesh := recenteredMesh E shiftLog massLog normalizerLog
    0 < mesh ∧ (3 + 2 * mesh) + 2 * mesh ≤ 4 ∧
      8 * mesh + mesh ≤ Real.exp (-(E + shiftLog + massLog + normalizerLog + 2)) ∧
      mesh⁻¹ ≤ Real.exp (E + shiftLog + massLog + normalizerLog + 18) := by
  intro mesh
  have he : 0 < Real.exp (-(E + shiftLog + massLog + normalizerLog + 2)) := Real.exp_pos _
  have he1 : Real.exp (-(E + shiftLog + massLog + normalizerLog + 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hmpos : 0 < mesh := div_pos he (by norm_num)
  refine ⟨hmpos, ?_, ?_, ?_⟩
  · dsimp only [mesh, recenteredMesh]
    linarith
  · dsimp only [mesh, recenteredMesh]
    linarith
  · dsimp only [mesh, recenteredMesh]
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    calc
      _ ≤ Real.exp 16 * Real.exp (E + shiftLog + massLog + normalizerLog + 2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (16 : ℝ)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem recenteredComparisonError_le_exp
    {shiftFactor mass capFactor mesh shiftSize Z E shiftLog massLog capLog normalizerLog coverAccuracy : ℝ}
    (hmass : 0 ≤ mass)
    (hmesh : 0 ≤ mesh) (hsize : 0 ≤ shiftSize) (hZ : 0 < Z)
    (hs : shiftFactor ≤ Real.exp shiftLog) (hm : mass ≤ Real.exp massLog)
    (hc : capFactor ≤ Real.exp capLog) (hz : Z⁻¹ ≤ Real.exp normalizerLog)
    (hsmall : 8 * mesh + shiftSize ≤ Real.exp (-(E + shiftLog + massLog + normalizerLog + 2)))
    (haccuracy : E + capLog + normalizerLog + 2 ≤ coverAccuracy) :
    (shiftFactor * (8 * mesh + shiftSize) * mass + capFactor * Real.exp (-coverAccuracy)) / Z ≤
      Real.exp (-E) := by
  have hfirst : shiftFactor * (8 * mesh + shiftSize) * mass * Z⁻¹ ≤ Real.exp (-E - 2) := by
    calc
      _ ≤ Real.exp shiftLog * Real.exp (-(E + shiftLog + massLog + normalizerLog + 2)) *
          Real.exp massLog * Real.exp normalizerLog := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hsecond : capFactor * Real.exp (-coverAccuracy) * Z⁻¹ ≤ Real.exp (-E - 2) := by
    calc
      _ ≤ Real.exp capLog * Real.exp (-coverAccuracy) * Real.exp normalizerLog := by gcongr
      _ = Real.exp (capLog - coverAccuracy + normalizerLog) := by rw [← Real.exp_add, ← Real.exp_add]; rfl
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [div_eq_mul_inv, add_mul]
  calc
    _ ≤ 2 * Real.exp (-E - 2) := by linarith
    _ ≤ Real.exp 2 * Real.exp (-E - 2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators NNReal

def allocatedOriginalCoverAccuracy {A : Type*} [Semiring A] (P E : A) : A :=
  E + coefficientErrorSpatialLog P + 3

noncomputable def allocatedOriginalMassLog {A : Type*} [Semiring A]
    (m : ℕ) (P p₁ w v : A) : A :=
  coefficientErrorVolumeLog P + allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v + 1

noncomputable def allocatedOriginalCoverMesh (m : ℕ) (P p₁ w v E : ℝ) : ℝ :=
  recenteredMesh E (recenteredShiftLog P (P + 1)) (allocatedOriginalMassLog m P p₁ w v) 1

theorem allocatedOriginalCoverMesh_spec (m : ℕ) {P p₁ w v E : ℝ}
    (hP : 0 ≤ P) (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    let mesh := allocatedOriginalCoverMesh m P p₁ w v E
    0 < mesh ∧ (3 + 2 * mesh) + 2 * mesh ≤ 4 ∧
      8 * mesh + mesh ≤ Real.exp (-(E + recenteredShiftLog P (P + 1) +
        allocatedOriginalMassLog m P p₁ w v + 1 + 2)) ∧
      mesh⁻¹ ≤ Real.exp (E + recenteredShiftLog P (P + 1) +
        allocatedOriginalMassLog m P p₁ w v + 19) := by
  have hmass := allocatedSiteSpatialMassLog_nonneg
    (allocatedComparisonDimension_bounds m hp₁).1 hw hv
  have hmassLog : 0 ≤ allocatedOriginalMassLog m P p₁ w v := by
    unfold allocatedOriginalMassLog coefficientErrorVolumeLog
    positivity
  simpa only [allocatedOriginalCoverMesh, add_assoc, show (1 : ℝ) + 18 = 19 by norm_num] using
    recenteredMesh_spec hE (recenteredShiftLog_nonneg hP (by linarith)) hmassLog (by norm_num : (0 : ℝ) ≤ 1)

theorem allocatedOriginalCover_error_bound {G X : Type*} [Fintype G] [Fintype X]
    (m dim : ℕ) (selection : Fin dim ↪ G)
    {M modulus : ℕ} {P p₁ w v E D W L Z : ℝ}
    (hP : 0 ≤ P) (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp P)
    (hmodulus : (modulus : ℝ) ≤ Real.exp (P ^ 2))
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ P)
    (hG : (Fintype.card G : ℝ) ≤ P) (hX : (Fintype.card X : ℝ) ≤ P)
    (hL : 1 ≤ L) (hW : 0 ≤ W) (hD : D ≤ Real.exp P) (hWL : W ≤ D * L)
    (hZ : 0 < Z) (hZi : Z⁻¹ ≤ 2) :
    let mesh := allocatedOriginalCoverMesh m P p₁ w v E
    let Qratio := Real.toNNReal (1 + D)
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X
    let cap := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let shiftError := Fintype.card X *
      ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
        (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Qratio) * (8 * mesh + mesh)) *
      (1 + (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    1 ≤ Qratio ∧ (1 + W) / L ≤ Qratio ∧
      (shiftError * (factor * Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v + 1)) +
        cap * factor * Real.exp (-allocatedOriginalCoverAccuracy P E)) / Z ≤ Real.exp (-E) := by
  intro mesh Qratio factor cap shiftError
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hD0 : 0 ≤ D := (mul_nonneg_iff_of_pos_right hL0).mp (hW.trans hWL)
  have hQ : (Qratio : ℝ) = 1 + D := Real.coe_toNNReal _ (by linarith)
  have hQ1 : 1 ≤ Qratio := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_one, hQ]
    linarith
  have hratio : (1 + W) / L ≤ Qratio := by
    rw [hQ]
    apply (div_le_iff₀ hL0).mpr
    nlinarith
  have hQexp : (Qratio : ℝ) ≤ Real.exp (P + 1) := by
    rw [hQ]
    exact one_add_le_exp_succ hP hD
  have hj : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ P := by
    simpa only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, add_comm] using hdim
  let shiftFactor := Fintype.card X *
    ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Qratio)) *
    (1 + (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
  have hshift : shiftFactor ≤ Real.exp (recenteredShiftLog P (P + 1)) :=
    recenteredShiftFactor_exp_bound selection hP hM hMP hmodulus hj hG hX hQexp
  have hfactor : factor ≤ Real.exp (coefficientErrorVolumeLog P) :=
    referenceErrorVolumeFactor_exp_bound dim X hP hdim hX hL hW hD hWL
  have hcap : cap * factor ≤ Real.exp (coefficientErrorSpatialLog P) :=
    (coefficientErrorSpatialFactor_exp_bound dim X selection hP hM hMP hmodulus hdim hG hX hL hW hD hWL).2
  have hmass : factor * Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v + 1) ≤
      Real.exp (allocatedOriginalMassLog m P p₁ w v) := by
    calc
      _ ≤ Real.exp (coefficientErrorVolumeLog P) *
          Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v + 1) :=
        mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold allocatedOriginalMassLog; ring
  have hfactor0 : 0 ≤ factor := by
    have hprofile := smoothProbabilityProfile_pos_zero
    dsimp only [factor]
    positivity
  have hZi' : Z⁻¹ ≤ Real.exp 1 := hZi.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hmesh := allocatedOriginalCoverMesh_spec m hP hp₁ hw hv hE
  have hbound := recenteredComparisonError_le_exp
    (mul_nonneg hfactor0 (Real.exp_pos _).le) hmesh.1.le hmesh.1.le hZ
    hshift hmass hcap hZi' hmesh.2.2.1
    (show E + coefficientErrorSpatialLog P + 1 + 2 ≤ allocatedOriginalCoverAccuracy P E by
      unfold allocatedOriginalCoverAccuracy
      linarith)
  refine ⟨hQ1, hratio, ?_⟩
  have hshiftEq : shiftError = shiftFactor * (8 * mesh + mesh) := by
    dsimp only [shiftError, shiftFactor]
    ring
  simpa only [hshiftEq] using hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators NNReal

theorem allocatedOriginalCover_error_bound_mesh {G X : Type*} [Fintype G] [Fintype X]
    (m dim : ℕ) (selection : Fin dim ↪ G)
    {M modulus : ℕ} {P p₁ w v E D W L Z : ℝ}
    (hP : 0 ≤ P) (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp P)
    (hmodulus : (modulus : ℝ) ≤ Real.exp (P ^ 2))
    (hdim : ((dim + 1 : ℕ) : ℝ) ≤ P)
    (hG : (Fintype.card G : ℝ) ≤ P) (hX : (Fintype.card X : ℝ) ≤ P)
    (hL : 1 ≤ L) (hW : 0 ≤ W) (hD : D ≤ Real.exp P) (hWL : W ≤ D * L)
    (hZ : 0 < Z) (hZi : Z⁻¹ ≤ 2) :
    let mesh := allocatedOriginalCoverMesh m P p₁ w v E
    ∀ (small : ℝ), 0 < small → small ≤ mesh →
    let Qratio := Real.toNNReal (1 + D)
    let factor := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X
    let cap := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    let shiftError := Fintype.card X *
      ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
        (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Qratio) * (8 * small + mesh)) *
      (1 + (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
    1 ≤ Qratio ∧ (1 + W) / L ≤ Qratio ∧
      (shiftError * (factor * Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v + 1)) +
        cap * factor * Real.exp (-allocatedOriginalCoverAccuracy P E)) / Z ≤ Real.exp (-E) := by
  intro mesh small hsmall hsmallMesh Qratio factor cap shiftError
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hD0 : 0 ≤ D := (mul_nonneg_iff_of_pos_right hL0).mp (hW.trans hWL)
  have hQ : (Qratio : ℝ) = 1 + D := Real.coe_toNNReal _ (by linarith)
  have hQ1 : 1 ≤ Qratio := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_one, hQ]
    linarith
  have hratio : (1 + W) / L ≤ Qratio := by
    rw [hQ]
    apply (div_le_iff₀ hL0).mpr
    nlinarith
  have hQexp : (Qratio : ℝ) ≤ Real.exp (P + 1) := by
    rw [hQ]
    exact one_add_le_exp_succ hP hD
  have hj : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ P := by
    simpa only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, add_comm] using hdim
  let shiftFactor := Fintype.card X *
    ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Qratio)) *
    (1 + (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X
  have hshift : shiftFactor ≤ Real.exp (recenteredShiftLog P (P + 1)) :=
    recenteredShiftFactor_exp_bound selection hP hM hMP hmodulus hj hG hX hQexp
  have hfactor : factor ≤ Real.exp (coefficientErrorVolumeLog P) :=
    referenceErrorVolumeFactor_exp_bound dim X hP hdim hX hL hW hD hWL
  have hcap : cap * factor ≤ Real.exp (coefficientErrorSpatialLog P) :=
    (coefficientErrorSpatialFactor_exp_bound dim X selection hP hM hMP hmodulus hdim hG hX hL hW hD hWL).2
  have hmass : factor * Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v + 1) ≤
      Real.exp (allocatedOriginalMassLog m P p₁ w v) := by
    calc
      _ ≤ Real.exp (coefficientErrorVolumeLog P) *
          Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m p₁) w v + 1) :=
        mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold allocatedOriginalMassLog; ring
  have hfactor0 : 0 ≤ factor := by
    have hprofile := smoothProbabilityProfile_pos_zero
    dsimp only [factor]
    positivity
  have hZi' : Z⁻¹ ≤ Real.exp 1 := hZi.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hmesh := allocatedOriginalCoverMesh_spec m hP hp₁ hw hv hE
  have hbound := recenteredComparisonError_le_exp
    (mul_nonneg hfactor0 (Real.exp_pos _).le) hsmall.le hmesh.1.le hZ
    hshift hmass hcap hZi'
    ((show 8 * small + mesh ≤ 8 * mesh + mesh by linarith).trans hmesh.2.2.1)
    (show E + coefficientErrorSpatialLog P + 1 + 2 ≤ allocatedOriginalCoverAccuracy P E by
      unfold allocatedOriginalCoverAccuracy
      linarith)
  refine ⟨hQ1, hratio, ?_⟩
  have hshiftEq : shiftError = shiftFactor * (8 * small + mesh) := by
    dsimp only [shiftError, shiftFactor]
    ring
  simpa only [hshiftEq] using hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped NNReal

noncomputable def allocatedProductCoarseMesh (m : ℕ) {dim : ℕ} {G : Type*} [Fintype G]
    (X : Type*) [Fintype X] (selection : Fin dim ↪ G) (M modulus : ℕ) (p pAccuracy w v E : ℝ) : ℝ :=
  allocatedRecenteredCoarseMesh (M := M) X modulus selection (allocatedPrimitiveRootRatio (Real.exp p))
    (Real.exp (allocatedOriginalMassLog m p pAccuracy w v + 1)) (Real.exp (-E))

noncomputable def allocatedProductCoarseInput {A : Type*} [Semiring A]
    (m dim : ℕ) (p pAccuracy w v E : A) : A :=
  allocatedEarlyCoarseInput m dim (p + E) + allocatedOriginalMassLog m p pAccuracy w v + 1

theorem allocatedProductCoarseMesh_partition_budget (m : ℕ) {dim : ℕ}
    {G : Type*} [Fintype G] (X : Type*) [Fintype X]
    (selection : Fin dim ↪ G) {M modulus : ℕ} {p pAccuracy w v E : ℝ}
    (hp : 0 ≤ p) (hpAccuracy : 0 ≤ pAccuracy) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hG : (Fintype.card G : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp p) (hmod : modulus ≤ M ^ (m + 1)) :
    let r := allocatedProductCoarseMesh m X selection M modulus p pAccuracy w v E
    let T := allocatedProductCoarseInput m dim p pAccuracy w v E
    0 < r ∧ r ≤ 1 / 4 ∧ r⁻¹ ≤ Real.exp (coarseSpatialReciprocalLog T) ∧
      allocatedSpatialCoefficientCap X selection M modulus r ≤
        Real.exp (coarseSpatialPartitionLog T) := by
  let s := p + E
  let R := s + (m + dim + 2 : ℕ)
  let T₀ := allocatedEarlyCoarseInput m dim s
  let T := allocatedProductCoarseInput m dim p pAccuracy w v E
  have hs : 0 ≤ s := add_nonneg hp hE
  have hR2 : 2 ≤ R := by
    dsimp [R]
    push_cast
    linarith only [hs, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hR : 0 ≤ R := by linarith only [hR2]
  obtain ⟨hT₀, hRT₀, hcubeT₀, hcapT₀, hlipT₀, _hmassT₀⟩ := allocatedEarlyCoarseInput_bounds m dim hs
  have hmassLog : 0 ≤ allocatedOriginalMassLog m p pAccuracy w v := by
    have hsite := allocatedSiteSpatialMassLog_nonneg
      (allocatedComparisonDimension_bounds m hpAccuracy).1 hw hv
    unfold allocatedOriginalMassLog coefficientErrorVolumeLog
    positivity
  have hT₀T : T₀ ≤ T := by
    change T₀ ≤ T₀ + allocatedOriginalMassLog m p pAccuracy w v + 1
    linarith only [hmassLog]
  have hT : 0 ≤ T := hT₀.trans hT₀T
  have hRT : R ≤ T := hRT₀.trans hT₀T
  have hcubeT : R ^ 3 ≤ T := hcubeT₀.trans hT₀T
  have hcapT : R ^ 3 + anisotropicSpatialCapLog R ≤ T := hcapT₀.trans hT₀T
  have hlipT : R ^ 3 + spatialLipschitzEnvelope R + R ≤ T := hlipT₀.trans hT₀T
  have hmassT : allocatedOriginalMassLog m p pAccuracy w v + 1 ≤ T := by
    change allocatedOriginalMassLog m p pAccuracy w v + 1 ≤
      T₀ + allocatedOriginalMassLog m p pAccuracy w v + 1
    linarith only [hT₀]
  have hpR : p + 1 ≤ R := by
    dsimp [R, s]; push_cast
    linarith only [hE, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hpR' : p ≤ R := by linarith only [hpR]
  have hER : E ≤ R := by
    dsimp [R, s]; push_cast
    linarith only [hp, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) dim]
  have hmR : ((m + 1 : ℕ) : ℝ) ≤ R := by
    dsimp [R]; push_cast
    linarith only [hs, Nat.cast_nonneg (α := ℝ) dim]
  have hnR : (Fintype.card (Unit ⊕ Fin dim) : ℝ) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    dsimp [R]; push_cast
    linarith only [hs, Nat.cast_nonneg (α := ℝ) m]
  have hGR := hG.trans hpR'
  have hXR := hX.trans hpR'
  have hMR := hMP.trans (Real.exp_le_exp.mpr hpR')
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
  have hQ : (allocatedPrimitiveRootRatio (Real.exp p) : ℝ) ≤ Real.exp R := by
    rw [(allocatedPrimitiveRootRatio_bounds (Real.exp_pos p).le).1, add_comm]
    exact (one_add_le_exp_succ hp (le_refl (Real.exp p))).trans (Real.exp_le_exp.mpr hpR)
  have hcapInput : (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ)) ≤ Real.exp T := by
    calc
      _ ≤ Real.exp (R ^ 3) * Real.exp (anisotropicSpatialCapLog R) := by gcongr
      _ = Real.exp (R ^ 3 + anisotropicSpatialCapLog R) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hcapT
  have hlipInput : (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * allocatedPrimitiveRootRatio (Real.exp p)) ≤
      Real.exp T := by
    calc
      _ ≤ Real.exp (R ^ 3) * (Real.exp (spatialLipschitzEnvelope R) * Real.exp R) := by gcongr
      _ = Real.exp (R ^ 3 + spatialLipschitzEnvelope R + R) := by
        rw [← Real.exp_add, ← Real.exp_add, add_assoc]
      _ ≤ _ := Real.exp_le_exp.mpr hlipT
  have hmassInput : Real.exp (allocatedOriginalMassLog m p pAccuracy w v + 1) ≤ Real.exp T :=
    Real.exp_le_exp.mpr hmassT
  have hε : 0 < Real.exp (-E) := Real.exp_pos _
  have hεInput : (Real.exp (-E))⁻¹ ≤ Real.exp T := by
    rw [← Real.exp_neg, neg_neg]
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
  have hcap0 := mul_nonneg (pow_nonneg (Nat.cast_nonneg modulus (α := ℝ)) (Fintype.card (Unit ⊕ Fin dim))) hC0
  have hlip0 := mul_nonneg (pow_nonneg (Nat.cast_nonneg modulus (α := ℝ)) (Fintype.card (Unit ⊕ Fin dim)))
    (mul_nonneg hL0 (NNReal.coe_nonneg (allocatedPrimitiveRootRatio (Real.exp p))))
  have hspec := spatialTupleCoarseMesh_spec (Fintype.card X) hcap0
    (Real.exp_pos (allocatedOriginalMassLog m p pAccuracy w v + 1)).le hlip0 hε
  have hcost := spatialTupleCoarseMesh_partition_budget (Fintype.card X)
    (Fintype.card (Unit ⊕ Fin dim)) hcap0 (Real.exp_pos (allocatedOriginalMassLog m p pAccuracy w v + 1)).le hlip0
    (Nat.cast_nonneg _) hC0 hε hT (hXR.trans hRT) (hnR.trans hRT)
    hcapInput hmassInput hlipInput hεInput hmodInput hΓInput hCInput
  exact ⟨hspec.1, hspec.2.1, hcost.1, hcost.2⟩

theorem allocatedOriginalProfile_normalized_mass_bound (m dim : ℕ)
    (X : Type*) [Fintype X] {P pAccuracy w v mass D W L Z : ℝ}
    (hP : 0 ≤ P) (hdim : ((dim + 1 : ℕ) : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P) (hL : 1 ≤ L) (hW : 0 ≤ W)
    (hD : D ≤ Real.exp P) (hWL : W ≤ D * L) (hZ : 0 < Z) (hZi : Z⁻¹ ≤ 2)
    (hmass : mass ≤ (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / L) ^ dim) ^ Fintype.card X *
      Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m pAccuracy) w v + 1)) :
    mass / Z ≤ Real.exp (allocatedOriginalMassLog m P pAccuracy w v + 1) := by
  have hfactor := referenceErrorVolumeFactor_exp_bound dim X hP hdim hX hL hW hD hWL
  have hmass' : mass ≤ Real.exp (allocatedOriginalMassLog m P pAccuracy w v) := by
    apply hmass.trans
    calc
      _ ≤ Real.exp (coefficientErrorVolumeLog P) *
          Real.exp (allocatedSiteSpatialMassLog (allocatedComparisonDimension m pAccuracy) w v + 1) :=
        mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold allocatedOriginalMassLog; ring
  have hZi' : Z⁻¹ ≤ Real.exp 1 := hZi.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  calc
    mass / Z ≤ Real.exp (allocatedOriginalMassLog m P pAccuracy w v) / Z :=
      div_le_div_of_nonneg_right hmass' hZ.le
    _ = Real.exp (allocatedOriginalMassLog m P pAccuracy w v) * Z⁻¹ := div_eq_mul_inv _ _
    _ ≤ Real.exp (allocatedOriginalMassLog m P pAccuracy w v) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left hZi' (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProjectedNormalizedComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedActualNormalizedTupleComparison_withProjection (m dim : ℕ) :
    allocatedActualNormalizedTupleStatement m dim true := by
  obtain ⟨A, Ac, hA, hAc, hactual⟩ := allocatedActualScalarTupleComparison_withProjection m dim
  obtain ⟨An, hAn, hnorm⟩ := exists_allocated_narrow_normalization m
  unfold allocatedActualNormalizedTupleStatement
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
    test htest Kcov _ bW Pc T hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge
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
  obtain ⟨hN, modulus, hmodulus, hrest⟩ := hspatialData base cells hmass test htest bW
    hPc hPcErr hlog hT ha.1 ha.2.1 hMP hRupper hRi hσi hcountc ha.2.2.le hstridec hlarge
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hrest⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ := hrest
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod, s, hsA, hi,
    hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  have htail := allocatedCoefficientErrorAccuracy_bound B U b hb bW rows hdim
    (fun _ => Subtype.val_injective) X selection C hp hE1 hvarsp hIp hnp hJp hXp hCp
    hM hMp hmod hD (by exact_mod_cast S.positive) hW hWScale
  have hnormalized := coefficientError_normalized_exp_bound htail hnormal.2.1.1
  have htailZ := (div_le_iff₀ hnormal.2.2.1).mp hnormalized
  exact allocatedRefinedTupleScalarEstimate_mono B U b hR hσ S x rows X hM selection hx
    modulus s hsA stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh
    base cells hmass (physicalCubeEuclideanSample U d poly hmem) test cap Z
    hnormal.2.2.1.le hcompare (htailZ.trans_eq (mul_comm _ _))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSeparatedGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel

noncomputable def allocatedOriginalGeometryLog {A : Type*} [Semiring A]
    (m : ℕ) (P p₁ w v E : A) : A :=
  3 * p₁ + E + recenteredShiftLog P (P + 1) + allocatedOriginalMassLog m P p₁ w v +
    (comparisonProfileBound : ℕ) + 30

theorem trimmedSpatialRootScale_ge_exp {X : Type*} (N stride : X → ℕ)
    {P ρ : ℝ} {K : ℕ} (hP : 2 ≤ P) (hK : 2 ≤ K) (hρ : 0 < ρ)
    (hρP : 1 / ρ ≤ Real.exp P) (hs : ∀ t, 0 < stride t)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P)
    (hN : ∀ t, Real.exp ((P + K) ^ K) ≤ (N t : ℝ)) (t : X) :
    Real.exp P ≤ trimmedSpatialRootScale ρ N stride t := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpower : 3 * P + 8 ≤ (P + K) ^ K := by
    calc
      _ ≤ (P + 2) ^ 2 := by nlinarith
      _ ≤ (P + K) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hK
  have hbound : (8 * (stride t : ℝ) * Real.exp P) / ρ ≤ (N t : ℝ) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp 8 * Real.exp P * Real.exp P * Real.exp P := by
        gcongr
        · linarith [Real.add_one_le_exp (8 : ℝ)]
        · exact hstride t
        · simpa only [one_div] using hρP
      _ = Real.exp (3 * P + 8) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ _ := (Real.exp_le_exp.mpr hpower).trans (hN t)
  have hmul := (div_le_iff₀ hρ).mp hbound
  unfold trimmedSpatialRootScale
  apply (le_div_iff₀ (Nat.cast_pos.mpr (hs t))).mpr
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  nlinarith

theorem allocatedOriginalCover_geometry (m n : ℕ) {X : Type*} (N stride : X → ℕ)
    {P p₁ w v E P₀ L ρ : ℝ} {K : ℕ}
    (hP : 0 ≤ P) (hp₁ : 0 ≤ p₁) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hgeometry : allocatedOriginalGeometryLog m P p₁ w v E ≤ P₀) (hK : 2 ≤ K)
    (hn : (n : ℝ) ≤ p₁) (hL : 0 ≤ L) (hLp : L ≤ Real.exp p₁)
    (hρ : 0 < ρ) (hρP : 1 / ρ ≤ Real.exp P₀) (hs : ∀ t, 0 < stride t)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P₀)
    (hN : ∀ t, Real.exp ((P₀ + K) ^ K) ≤ (N t : ℝ)) (t : X) :
    ((n : ℝ) + 1) * (2 * (1 + ((n : ℝ) + 1) * L)) ≤
        allocatedOriginalCoverMesh m P p₁ w v E * trimmedSpatialRootScale ρ N stride t ∧
      8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * trimmedSpatialRootScale ρ N stride t := by
  let mesh := allocatedOriginalCoverMesh m P p₁ w v E
  let meshLog := E + recenteredShiftLog P (P + 1) + allocatedOriginalMassLog m P p₁ w v + 19
  have hmesh := allocatedOriginalCoverMesh_spec m hP hp₁ hw hv hE
  have hshift0 := recenteredShiftLog_nonneg hP (by linarith : 0 ≤ P + 1)
  have hmass0 : 0 ≤ allocatedOriginalMassLog m P p₁ w v := by
    have h := allocatedSiteSpatialMassLog_nonneg (allocatedComparisonDimension_bounds m hp₁).1 hw hv
    unfold allocatedOriginalMassLog coefficientErrorVolumeLog
    positivity
  have hprofile0 : (0 : ℝ) ≤ comparisonProfileBound := Nat.cast_nonneg _
  have hP₀ : 2 ≤ P₀ := by
    unfold allocatedOriginalGeometryLog at hgeometry
    linarith
  have hlog : 3 * p₁ + 3 + meshLog ≤ P₀ := by
    unfold allocatedOriginalGeometryLog at hgeometry
    dsimp only [meshLog]
    linarith
  have hprof : (comparisonProfileBound : ℝ) ≤ P₀ := by
    unfold allocatedOriginalGeometryLog at hgeometry
    linarith
  have hcount : (n : ℝ) + 1 ≤ Real.exp p₁ := by linarith [Real.add_one_le_exp p₁]
  have hentry : 1 + ((n : ℝ) + 1) * L ≤ Real.exp (2 * p₁ + 1) := by
    have hprod : ((n : ℝ) + 1) * L ≤ Real.exp (2 * p₁) := by
      calc
        _ ≤ Real.exp p₁ * Real.exp p₁ := by gcongr
        _ = _ := by rw [← Real.exp_add, ← two_mul]
    exact one_add_le_exp_succ (by positivity) hprod
  have hmove : ((n : ℝ) + 1) * (2 * (1 + ((n : ℝ) + 1) * L)) ≤ Real.exp (3 * p₁ + 3) := by
    calc
      _ ≤ Real.exp p₁ * (Real.exp 2 * Real.exp (2 * p₁ + 1)) := by
        gcongr
        linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hroot := trimmedSpatialRootScale_ge_exp N stride hP₀ hK hρ hρP hs hstride hN t
  have hratio : (((n : ℝ) + 1) * (2 * (1 + ((n : ℝ) + 1) * L))) / mesh ≤
      trimmedSpatialRootScale ρ N stride t := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp (3 * p₁ + 3) * Real.exp meshLog := by
        apply mul_le_mul hmove hmesh.2.2.2 (inv_nonneg.mpr hmesh.1.le) (Real.exp_pos _).le
      _ = Real.exp (3 * p₁ + 3 + meshLog) := (Real.exp_add _ _).symm
      _ ≤ _ := (Real.exp_le_exp.mpr hlog).trans hroot
  have hprofile : (probabilityProfileLipschitz : ℝ) ≤ trimmedSpatialRootScale ρ N stride t :=
    probabilityProfileLipschitz_le_comparisonProfileBound.trans
      (hprof.trans ((by linarith [Real.add_one_le_exp P₀] : P₀ ≤ Real.exp P₀).trans hroot))
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm] using (div_le_iff₀ hmesh.1).mp hratio
  · linarith [(Real.exp_pos P₀).trans_le hroot]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel

noncomputable def allocatedSeparatedGeometryLog {A : Type*} [Semiring A]
    (m : ℕ) (P pAccuracy pSampling w v E : A) : A :=
  3 * pSampling + E + recenteredShiftLog P (P + 1) +
    allocatedOriginalMassLog m P pAccuracy w v + (comparisonProfileBound : ℕ) + 30

theorem allocatedOriginalCover_separated_geometry (m n : ℕ) {X : Type*} (N stride : X → ℕ)
    {P pAccuracy pSampling w v E P₀ L ρ : ℝ} {K : ℕ}
    (hP : 0 ≤ P) (hpAccuracy : 0 ≤ pAccuracy) (hAccuracySampling : pAccuracy ≤ pSampling) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E)
    (hgeometry : allocatedSeparatedGeometryLog m P pAccuracy pSampling w v E ≤ P₀) (hK : 2 ≤ K)
    (hn : (n : ℝ) ≤ pAccuracy) (hL : 0 ≤ L) (hLp : L ≤ Real.exp pSampling)
    (hρ : 0 < ρ) (hρP : 1 / ρ ≤ Real.exp P₀) (hs : ∀ t, 0 < stride t)
    (hstride : ∀ t, (stride t : ℝ) ≤ Real.exp P₀)
    (hN : ∀ t, Real.exp ((P₀ + K) ^ K) ≤ (N t : ℝ)) (t : X) :
    ((n : ℝ) + 1) * (2 * (1 + ((n : ℝ) + 1) * L)) ≤
        allocatedOriginalCoverMesh m P pAccuracy w v E * trimmedSpatialRootScale ρ N stride t ∧
      8 * (probabilityProfileLipschitz : ℝ) ≤ 20 * trimmedSpatialRootScale ρ N stride t := by
  have hpSampling : 0 ≤ pSampling := hpAccuracy.trans hAccuracySampling
  let mesh := allocatedOriginalCoverMesh m P pAccuracy w v E
  let meshLog := E + recenteredShiftLog P (P + 1) + allocatedOriginalMassLog m P pAccuracy w v + 19
  have hmesh := allocatedOriginalCoverMesh_spec m hP hpAccuracy hw hv hE
  have hshift0 := recenteredShiftLog_nonneg hP (by linarith : 0 ≤ P + 1)
  have hmass0 : 0 ≤ allocatedOriginalMassLog m P pAccuracy w v := by
    have h := allocatedSiteSpatialMassLog_nonneg (allocatedComparisonDimension_bounds m hpAccuracy).1 hw hv
    unfold allocatedOriginalMassLog coefficientErrorVolumeLog
    positivity
  have hprofile0 : (0 : ℝ) ≤ comparisonProfileBound := Nat.cast_nonneg _
  have hP₀ : 2 ≤ P₀ := by
    unfold allocatedSeparatedGeometryLog at hgeometry
    linarith
  have hlog : 3 * pSampling + 3 + meshLog ≤ P₀ := by
    unfold allocatedSeparatedGeometryLog at hgeometry
    dsimp only [meshLog]
    linarith
  have hprof : (comparisonProfileBound : ℝ) ≤ P₀ := by
    unfold allocatedSeparatedGeometryLog at hgeometry
    linarith
  have hcount : (n : ℝ) + 1 ≤ Real.exp pSampling := by linarith [Real.add_one_le_exp pSampling]
  have hentry : 1 + ((n : ℝ) + 1) * L ≤ Real.exp (2 * pSampling + 1) := by
    have hprod : ((n : ℝ) + 1) * L ≤ Real.exp (2 * pSampling) := by
      calc
        _ ≤ Real.exp pSampling * Real.exp pSampling := by gcongr
        _ = _ := by rw [← Real.exp_add, ← two_mul]
    exact one_add_le_exp_succ (by positivity) hprod
  have hmove : ((n : ℝ) + 1) * (2 * (1 + ((n : ℝ) + 1) * L)) ≤ Real.exp (3 * pSampling + 3) := by
    calc
      _ ≤ Real.exp pSampling * (Real.exp 2 * Real.exp (2 * pSampling + 1)) := by
        gcongr
        linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hroot := trimmedSpatialRootScale_ge_exp N stride hP₀ hK hρ hρP hs hstride hN t
  have hratio : (((n : ℝ) + 1) * (2 * (1 + ((n : ℝ) + 1) * L))) / mesh ≤
      trimmedSpatialRootScale ρ N stride t := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp (3 * pSampling + 3) * Real.exp meshLog := by
        apply mul_le_mul hmove hmesh.2.2.2 (inv_nonneg.mpr hmesh.1.le) (Real.exp_pos _).le
      _ = Real.exp (3 * pSampling + 3 + meshLog) := (Real.exp_add _ _).symm
      _ ≤ _ := (Real.exp_le_exp.mpr hlog).trans hroot
  have hprofile : (probabilityProfileLipschitz : ℝ) ≤ trimmedSpatialRootScale ρ N stride t :=
    probabilityProfileLipschitz_le_comparisonProfileBound.trans
      (hprof.trans ((by linarith [Real.add_one_le_exp P₀] : P₀ ≤ Real.exp P₀).trans hroot))
  refine ⟨?_, ?_⟩
  · simpa only [mul_comm] using (div_le_iff₀ hmesh.1).mp hratio
  · linarith [(Real.exp_pos P₀).trans_le hroot]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedProjectedSpatialComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedSpatialLateLog (P Q : ℝ) : ℝ :=
  2 * Q + 3 + Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) * allocatedAmbientLog m P

theorem allocatedSpatialLateInputBounds
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (C V : Fin m → ℝ≥0) {P Q W : ℝ} (hP : 0 ≤ P) (hPQ : P ≤ Q)
    (hm : (m : ℝ) ≤ P) (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P) (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P)
    (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P) (hW : 0 ≤ W) (hWQ : W ≤ Real.exp Q) :
    let l := allocatedSpatialLateLog (G := G) B P Q
    let C₀ := 1 + (S.value : ℝ) + W
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    0 ≤ l ∧ Q ≤ l ∧ 1 ≤ C₀ ∧ (S.value : ℝ) ≤ C₀ ∧ W ≤ C₀ ∧
      C₀ ≤ Real.exp l ∧ cap ≤ Real.exp l ∧
      allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ Real.exp l ∧
      W ≤ Real.exp l ∧ (probabilityProfileLipschitz : ℝ) ≤ Real.exp l := by
  intro l C₀ cap
  have hQ : 0 ≤ Q := hP.trans hPQ
  let caplog := (Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) : ℝ) * allocatedAmbientLog m P
  have hcaplog : 0 ≤ caplog := mul_nonneg (Nat.cast_nonneg _) (allocatedAmbientLog_nonneg m hP)
  have hleq : l = 2 * Q + 3 + caplog := rfl
  have hl : 0 ≤ l := by rw [hleq]; positivity
  have hQl : Q ≤ l := by linarith
  have hLQ := hLP.trans (Real.exp_le_exp.mpr hPQ)
  have hcapbase := (allocatedAmbientConstants_exp_bounds B R σ S.value S.positive
    (fun j => Fintype.card (J j)) C V hP hm hR hσ hRP hσP hcount hI hn hJ hAP hLP hCP hVP).1
  have hcap : cap ≤ Real.exp l := by
    calc
      _ ≤ (Real.exp (allocatedAmbientLog m P)) ^ Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) := by
        dsimp [cap]
        gcongr
      _ = Real.exp caplog := by rw [← Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hC : C₀ ≤ Real.exp l := by
    have h1 : 1 ≤ Real.exp Q := Real.one_le_exp hQ
    calc
      _ ≤ 3 * Real.exp Q := by dsimp [C₀]; linarith
      _ ≤ Real.exp 2 * Real.exp Q := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
      _ = Real.exp (Q + 2) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hvsucc : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 1 ≤ Real.exp Q := by
    linarith [Real.add_one_le_exp Q]
  have hentryeq : allocatedPhysicalEntryBudget B U b S (fun _ => 0) =
      1 + ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 1) * S.value := by
    simp [allocatedPhysicalEntryBudget, allocatedPhysicalRootBudget]
    ring
  have hentry : allocatedPhysicalEntryBudget B U b S (fun _ => 0) ≤ Real.exp l := by
    rw [hentryeq]
    calc
      _ ≤ 1 + Real.exp Q * Real.exp Q := add_le_add le_rfl
        (mul_le_mul hvsucc hLQ (Nat.cast_nonneg _) (Real.exp_pos _).le)
      _ = 1 + Real.exp (2 * Q) := by rw [← Real.exp_add, ← two_mul]
      _ ≤ Real.exp (2 * Q + 1) := one_add_le_exp_succ (by positivity) le_rfl
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨hl, hQl, ?_, ?_, ?_, hC, hcap, hentry,
    hWQ.trans (Real.exp_le_exp.mpr hQl), hAP.trans (Real.exp_le_exp.mpr (hPQ.trans hQl))⟩
  all_goals dsimp [C₀]; linarith [Nat.cast_nonneg (α := ℝ) S.value]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def allocatedSpatiallyNormalizedTupleStatement (m dim : ℕ) (keepProjection : Bool := false) : Prop :=
    ∃ A Amass : ℕ, 2 ≤ A ∧ 2 ≤ Amass ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x) (_hdim : dim ≤ m + 1),
    ∃ (d : ℕ) (hd : 0 < d), let : NeZero d := ⟨hd.ne'⟩
    (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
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
      ((if keepProjection then And
        (∀ y, physicalDensityProjection.{_, _, uX, 0} U
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) d density (g y))
      else id) <|
      ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
        {X : Type uX} [Fintype X] [DecidableEq X]
        {p Etarget : ℝ} (_hp : 0 ≤ p) (_hEtarget : 0 ≤ Etarget)
        (_hvarsp : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
        (_hIp : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (_hnp : ∀ j, (n j : ℝ) ≤ p)
        (_hJp : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
        (_hXp : (Fintype.card X : ℝ) ≤ p) (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp p)
        (_hMp : (M : ℝ) ≤ Real.exp p)
        (_hmsp : ((m + 2 : ℕ) : ℝ) ≤ p),
        let ξ₀ := normalizedTupleNarrowWidth X (PrincipalTupleIndex B (layerSamplerDegree I n))
          selection M p Etarget
        let hξ := normalizedTupleNarrowWidth_pos X (PrincipalTupleIndex B (layerSamplerDegree I n))
          selection M p Etarget
        ∀ {D : ℝ} (_hD : D ≤ Real.exp p)
        {Perr Pmass : ℝ} (_hPerr : P ≤ Perr)
        (_hAccuracy : allocatedCoefficientAccuracyLog m p (Etarget + 3) ≤ Perr)
        (_hQ : allocatedScalarSamplingBudget m dim A P Perr ≤ Pmass)
        (_hnormdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Pmass)
        (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
        (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
        (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
        {Rrank W τ : ℝ}
        (hW : 0 ≤ W) (hτ : 0 < τ),
        let l := allocatedSpatialLateLog (G := G) B P Pmass
        let δ := normalizedTupleRadius X selection M p Etarget W
        let mesh := δ / 4
        ∀ (_hWScale : W ≤ D * S.value) (_hWP : W ≤ Real.exp Pmass)
        (_hξP : ξ₀⁻¹ ≤ Real.exp Pmass)
        (_hτP : 1 / τ ≤ Real.exp Pmass) (_hstride : ∀ t, (stride t : ℝ) ≤ Real.exp Pmass)
        (_hsize : ∀ t, Real.exp ((Pmass + Amass) ^ Amass) ≤ (N t : ℝ))
        (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (poly j))
        (_hRank : Real.exp ((Pmass + Amass) ^ Amass) ≤ Rrank)
        (_hspatialSize : ∀ t, Real.exp (normalizedTupleSideLog X
          (PrincipalTupleIndex B (layerSamplerDegree I n)) selection p Etarget l) ≤ (N t : ℝ))
        (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
        (base : X → ℤ)
        (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
        (_hcells : cells.Nonempty) (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty)
        (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
        {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
        (bW : ∀ j, Basis (Kcov j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        {Pc T : ℝ} (_hPc : 0 ≤ Pc) (_hPcErr : Pc ≤ Perr) (_hT : 0 ≤ T)
        (_hMP : (M : ℝ) ≤ Real.exp Pc) (_hRupper : ∀ j, R j ≤ Real.exp Pc)
        (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp Pc) (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp Pc)
        (_hcountc : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp Pc)
        (_hstridec : ∀ t, (stride t : ℝ) ≤ Real.exp T)
        (_hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B (Fin dim) O Pc
          (allocatedCoefficientAccuracyLog m p (Etarget + 3))
          ((m+1 : ℕ)*Pc + Fintype.card X*T)) ≤ S.value),
        let widths := narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ₀ N
        let baseDensity := fun (a : X → ℤ) z => density (affineSampleCoefficientTorus U
          (fun j => translate (fun t => (a t : ℝ)) (poly j))
          (fun j => coefficients_translate_mem (U j) (fun t => (a t : ℝ)) (poly j) (hmem j))
          (fun k t => (z (k, t) : ℝ)))
        let Z := selectedJointDensityMass bases stride cells widths baseDensity
        ∃ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z),
        (|Z - 1| ≤ Real.exp (-Pmass) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
          0 < Z ∧ Z⁻¹ ≤ 2) ∧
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
        ‖allocatedRefinedTupleDifference B U b hR hσ S x rows X hM selection hx modulus s hA
          stride reference residue hb o bW d g N hN hW hτ hξ mesh base cells hmass
          (physicalCubeEuclideanSample U d poly hmem) test Z‖ ≤ Real.exp (-Etarget)
      )

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedSpatiallyNormalizedTupleComparison (m dim : ℕ) :
    allocatedSpatiallyNormalizedTupleStatement m dim := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedActualNormalizedTupleComparison m dim
  unfold allocatedSpatiallyNormalizedTupleStatement
  refine ⟨A, Amass, hA, hAmass, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hactual B U b S x hP hG hL hM selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, ?_⟩
  intro hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ p Etarget hp hEtarget
    hvarsp hIp hnp hJp hXp hCp hMp hmsp ξ₀ hξ D hD Perr Pmass hPerr hAccuracy hQ
    hnormdim poly hpoly hmem N stride hs Rrank W τ hW hτ l δ mesh
    hWScale hWP hξP hτP hstride hsize hrank hRank hspatialSize
    hbudget base cells hcells bases hbases
    test htest Kcov _ bW Pc T hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge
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
      hδ.le hρmove hmesh base cells hcells bases hbases test htest bW
      hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge'
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hrest⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ := hrest
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hmass, hnormal, hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod,
    s, hsA, hi, hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  exact allocatedRefinedTupleDifference_exp_bound B U b hR hσ S x rows X hM selection hx
    modulus s hsA stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh
    base cells hmass (physicalCubeEuclideanSample U d poly hmem) test cap Z
    hnormal.2.1.1 hcompare hboundary (hsite modulus hmod)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedSpatiallyNormalizedTupleComparison_withProjection (m dim : ℕ) :
    allocatedSpatiallyNormalizedTupleStatement m dim true := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedActualNormalizedTupleComparison_withProjection m dim
  unfold allocatedSpatiallyNormalizedTupleStatement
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
    test htest Kcov _ bW Pc T hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge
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
      hδ.le hρmove hmesh base cells hcells bases hbases test htest bW
      hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge'
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hrest⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ := hrest
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hmass, hnormal, hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod,
    s, hsA, hi, hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  exact allocatedRefinedTupleDifference_exp_bound B U b hR hσ S x rows X hM selection hx
    modulus s hsA stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh
    base cells hmass (physicalCubeEuclideanSample U d poly hmem) test cap Z
    hnormal.2.1.1 hcompare hboundary (hsite modulus hmod)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCoverLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

def allocatedIdealCoverInputLog {A : Type*} [Semiring A] (m : ℕ) (D c : A) : A :=
  allocatedSiteCoefficientLog D + (m + 1 : ℕ) * D + c + 4

theorem allocatedIdealCoverInputLog_bounds (m : ℕ) {D c : ℝ}
    (hD : 0 ≤ D) (hc : 0 ≤ c) :
    let L := allocatedIdealCoverInputLog m D c
    0 ≤ L ∧ D ^ 2 + 2 * D ≤ L ∧ (m + 1 : ℕ) * D + 2 ≤ L ∧
      allocatedSiteCoefficientLog D + 1 ≤ L ∧ D ≤ L ∧ c ≤ L := by
  have hm : 0 ≤ (m + 1 : ℕ) * D := mul_nonneg (Nat.cast_nonneg _) hD
  dsimp only [allocatedIdealCoverInputLog, allocatedSiteCoefficientLog]
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · nlinarith [sq_nonneg D]
  constructor
  · linarith
  constructor <;> nlinarith [sq_nonneg D]

noncomputable def allocatedIdealCoverPrimitiveLog {A : Type*} [Semiring A]
    (m : ℕ) (p c : A) : A :=
  8 * allocatedIdealCoverInputLog m (allocatedComparisonDimension m p) c + 14

noncomputable def allocatedIdealCoverPrimitiveRadius (m : ℕ) (p c : ℝ) : ℝ :=
  Real.exp (-allocatedIdealCoverPrimitiveLog m p c)

theorem allocatedIdealCoverPrimitiveRadius_bounds (m : ℕ) {p c : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) :
    0 ≤ allocatedIdealCoverPrimitiveLog m p c ∧
      0 < allocatedIdealCoverPrimitiveRadius m p c ∧
      allocatedIdealCoverPrimitiveRadius m p c ≤ 1 ∧
      (allocatedIdealCoverPrimitiveRadius m p c)⁻¹ = Real.exp (allocatedIdealCoverPrimitiveLog m p c) := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hL := (allocatedIdealCoverInputLog_bounds m hD hc).1
  have hlog : 0 ≤ allocatedIdealCoverPrimitiveLog m p c := by
    unfold allocatedIdealCoverPrimitiveLog
    positivity
  refine ⟨hlog, Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlog)
  · simp only [allocatedIdealCoverPrimitiveRadius, Real.exp_neg, inv_inv]

theorem exists_allocatedIdealCoverPrimitiveLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → allocatedIdealCoverPrimitiveLog m p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedIdealCoverPrimitiveLog m Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedIdealCoverPrimitiveLog, allocatedIdealCoverInputLog,
    allocatedSiteCoefficientLog, allocatedComparisonDimension, Polynomial.eval₂_pow] using hbound p hp

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

theorem allocatedIdealCoverRadius_inverse_from_dimensions {D c : ℝ}
    (h : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)
    (hc : 0 ≤ c) (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ D)
    (hn : ∀ j, (n j : ℝ) ≤ D)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCc : ∀ j, C j ≤ Real.exp c) (j : Fin m) :
    (allocatedIdealCoverRadius (G := G) B rowSets C j)⁻¹ ≤
      Real.exp (8 * allocatedIdealCoverInputLog m D c + 14) := by
  obtain ⟨hL, hLA, hLI, hLW, hLD, hLc⟩ := allocatedIdealCoverInputLog_bounds m h.nonneg hc
  have hde : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have heL := Real.exp_le_exp.mpr hLD
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpowtwo : (2 : ℝ) ^ Fintype.card α ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (Fintype.card α) h.cube
  have hbase : (Fintype.card α : ℝ) + 1 ≤ Real.exp D := by
    linarith [Real.add_one_le_exp D, h.cube]
  have hpow := pow_le_exp_mul_of_le_exp (by positivity) hbase h.nonneg
    (j.val + 1) (h.layer_degree B j)
  have hA : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤
        Real.exp (D ^ 2 + 2 * D) := by
    calc
      _ ≤ Real.exp D * (Real.exp D * Real.exp (D * D)) := by
        gcongr
        exact (h.coefficients j).trans hde
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hIdeal : partitionedIdealRadius α m + 1 ≤ Real.exp (allocatedIdealCoverInputLog m D c) := by
    apply (partitionedIdealRadius_add_one_le_exp α m).trans
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_left h.cube (by positivity : 0 ≤ (m : ℝ) + 1)
    push_cast at hLI
    linarith
  have hWindow (i : Fin (n j)) : allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1 ≤
      Real.exp (allocatedIdealCoverInputLog m D c) := by
    have h1 := one_add_le_exp_succ (allocatedSiteCoefficientLog_nonneg h.nonneg)
      (allocatedSiteCoefficientRadius_exp_bound B rowSets h ⟨j, i⟩)
    have h2 : allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1 ≤
        Real.exp (allocatedSiteCoefficientLog D + 1) := by
      simpa only [add_comm] using h1
    exact h2.trans (Real.exp_le_exp.mpr hLW)
  have hrows : ((rowSets j).card : ℝ) ≤ D := by
    simpa only [Fintype.card_coe] using h.rows j
  exact allocatedIdealCoverRadius_inv_le_exp B rowSets hL C hC j
    (hA.trans (Real.exp_le_exp.mpr hLA)) hIdeal ((hn j).trans (hde.trans heL)) hWindow
    (hrows.trans (hde.trans heL)) ((hI j).trans (hde.trans heL))
    ((hCc j).trans (Real.exp_le_exp.mpr hLc))

theorem allocatedIdealCoverPrimitiveRadius_le {p c : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hq : Fintype.card α ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCc : ∀ j, C j ≤ Real.exp c) (j : Fin m) :
    allocatedIdealCoverPrimitiveRadius m p c ≤ allocatedIdealCoverRadius (G := G) B rowSets C j := by
  have h := allocatedComparisonDimensions_of_primitive (G := G) (α := α)
    (O := fun j => (rowSets j : Type _)) B
    (fun j => (Subtype.val : rowSets j → Finset α)) hq (fun _ => Subtype.val_injective) hp hvars hI hn
  have hpD := (allocatedComparisonDimension_bounds m hp).2.2.1
  have hi := allocatedIdealCoverRadius_inverse_from_dimensions B rowSets h hc
    (fun j => (hI j).trans hpD) (fun j => (hn j).trans hpD) C hC hCc j
  have hr := allocatedIdealCoverRadius_pos (G := G) B rowSets C hC j
  have hinv := (inv_le_inv₀ (Real.exp_pos (allocatedIdealCoverPrimitiveLog m p c)) (inv_pos.mpr hr)).2 hi
  simpa only [allocatedIdealCoverPrimitiveRadius, Real.exp_neg, inv_inv] using hinv

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem kernelOutputEnvelope_mono {D p D' p' : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hDD : D ≤ D') (hpp : p ≤ p') :
    kernelOutputEnvelope D p ≤ kernelOutputEnvelope D' p' := by
  have hD' : 0 ≤ D' := hD.trans hDD
  have hp' : 0 ≤ p' := hp.trans hpp
  have hi : kernelInverseEnvelope D p ≤ kernelInverseEnvelope D' p' := by
    unfold kernelInverseEnvelope
    gcongr
  have hg : kernelGeometryEnvelope D p ≤ kernelGeometryEnvelope D' p' := by
    unfold kernelGeometryEnvelope
    gcongr
  have hg0 := kernelGeometryEnvelope_nonneg hD hp
  unfold kernelOutputEnvelope
  gcongr

namespace VectorPolynomial

theorem allocatedJointLengthEnvelope_mono (m : ℕ) {D p e D' p' e' : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p)
    (hDD : D ≤ D') (hpp : p ≤ p') (hee : e ≤ e') :
    allocatedJointLengthEnvelope m D p e ≤ allocatedJointLengthEnvelope m D' p' e' := by
  have hD' : 0 ≤ D' := hD.trans hDD
  have hp' : 0 ≤ p' := hp.trans hpp
  have hi : kernelInverseEnvelope D p ≤ kernelInverseEnvelope D' p' := by
    unfold kernelInverseEnvelope
    gcongr
  have hk : allocatedKernelEnvelope m D p ≤ allocatedKernelEnvelope m D' p' := by
    unfold allocatedKernelEnvelope
    gcongr
  have ho := kernelOutputEnvelope_mono hD (show 0 ≤ 4 * (p + 8) by positivity)
    hDD (show 4 * (p + 8) ≤ 4 * (p' + 8) by linarith)
  have hd : allocatedDensityEnvelope m D p ≤ allocatedDensityEnvelope m D' p' := by
    unfold allocatedDensityEnvelope
    gcongr
  have hi0 := kernelInverseEnvelope_nonneg hD hp
  have hk0 : 0 ≤ allocatedKernelEnvelope m D p := by
    unfold allocatedKernelEnvelope
    positivity
  have hd0 := allocatedDensityEnvelope_nonneg m hD hp
  dsimp only [allocatedJointLengthEnvelope, allocatedFrontEnvelope,
    allocatedAccuracyEnvelope, allocatedTupleEnvelope]
  gcongr

theorem coefficientErrorAccuracyLog_mono {D e D' e' : ℝ}
    (hD : 0 ≤ D) (hDD : D ≤ D') (hee : e ≤ e') :
    coefficientErrorAccuracyLog D e ≤ coefficientErrorAccuracyLog D' e' := by
  have hD' : 0 ≤ D' := hD.trans hDD
  dsimp only [coefficientErrorAccuracyLog, coefficientErrorSpatialLog, coefficientMajorantMassLog,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog]
  gcongr

theorem allocatedComparisonDimension_mono (m : ℕ) {p p' : ℝ}
    (hp : 0 ≤ p) (hpp : p ≤ p') :
    allocatedComparisonDimension m p ≤ allocatedComparisonDimension m p' := by
  unfold allocatedComparisonDimension
  gcongr

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

theorem allocatedIdealCoverRadius_half_le_physical
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (j : Fin m) :
    allocatedIdealCoverRadius (G := G) B rowSets C j / 2 ≤
      allocatedPhysicalChartRadius (G := G) B α C 1 j := by
  let N : ℝ := Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
  let A : ℝ := (2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)
  let H := allocatedIdealCoverSupport (G := G) B rowSets j
  let D : ℝ := 4 * (C j + 1) * ((Fintype.card (I j) : ℝ) + 1)
  let r : ℝ := (rowSets j).card + 1
  let : Nonempty (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :=
    ⟨⟨0, by simp⟩⟩
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α :=
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)))
  have hA : 0 < A := by dsimp [A]; positivity
  have hH : 0 ≤ H := allocatedIdealCoverSupport_nonneg B rowSets j
  have hNA : N * A ≤ H := allocatedIdealCoverSupport_inactive B rowSets j
  have hr : 1 ≤ r := by
    dsimp only [r]
    linarith [Nat.cast_nonneg (α := ℝ) (rowSets j).card]
  have hCj := hC j
  have hD : 0 < D := by dsimp [D]; positivity
  have hnum : (N + 1) * A ≤ 2 * (H + 1) := by nlinarith
  have hden : D * ((N + 1) * A) ≤ 2 * (D * r * (H + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hnum hD.le
    have hrow := mul_le_mul_of_nonneg_right hr (show 0 ≤ D * (H + 1) by positivity)
    nlinarith
  have hleft : 0 < D * r * (H + 1) := by positivity
  have hright : 0 < D * ((N + 1) * A) := by positivity
  have hi : 1 / (D * r * (H + 1)) ≤ 2 / (D * ((N + 1) * A)) :=
    (div_le_div_iff₀ hleft hright).mpr (by simpa only [one_mul] using hden)
  have hh : (1 / (D * r * (H + 1))) / 2 ≤ 1 / (D * ((N + 1) * A)) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hi
  convert hh using 1 <;>
    simp only [allocatedIdealCoverRadius, finiteRowChartRadius, allocatedPhysicalChartRadius,
      D, r, H, N, A, add_comm (1 : ℝ)] <;> ring

noncomputable def allocatedSourceCoverRadiusLog {A : Type*} [Semiring A]
    (m : ℕ) (p c : A) : A := allocatedIdealCoverPrimitiveLog m p c + 1

noncomputable def allocatedSourceCoverRadius (m : ℕ) (p c : ℝ) : ℝ :=
  Real.exp (-allocatedSourceCoverRadiusLog m p c)

theorem allocatedSourceCoverRadius_bounds {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) :
    0 ≤ allocatedSourceCoverRadiusLog m p c ∧
      0 < allocatedSourceCoverRadius m p c ∧ allocatedSourceCoverRadius m p c ≤ 1 ∧
      (allocatedSourceCoverRadius m p c)⁻¹ = Real.exp (allocatedSourceCoverRadiusLog m p c) ∧
      allocatedSourceCoverRadius m p c ≤ allocatedIdealCoverPrimitiveRadius m p c / 2 := by
  have hL := (allocatedIdealCoverPrimitiveRadius_bounds m hp hc).1
  have hlog : 0 ≤ allocatedSourceCoverRadiusLog m p c := by
    unfold allocatedSourceCoverRadiusLog
    linarith
  refine ⟨hlog, Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlog), ?_, ?_⟩
  · simp only [allocatedSourceCoverRadius, Real.exp_neg, inv_inv]
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp (-allocatedSourceCoverRadiusLog m p c) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left htwo (Real.exp_pos _).le
      _ = allocatedIdealCoverPrimitiveRadius m p c := by
        rw [← Real.exp_add]
        unfold allocatedSourceCoverRadiusLog allocatedIdealCoverPrimitiveRadius
        congr 1
        ring

theorem allocatedSourceCoverRadius_le_charts {p c : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hq : Fintype.card α ≤ m + 1)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (hCc : ∀ j, C j ≤ Real.exp c) (j : Fin m) :
    allocatedSourceCoverRadius m p c ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j ∧
      allocatedSourceCoverRadius m p c ≤ allocatedIdealCoverRadius (G := G) B rowSets C j := by
  have hhalf := (allocatedSourceCoverRadius_bounds (m := m) hp hc).2.2.2.2
  have hcover := allocatedIdealCoverPrimitiveRadius_le B rowSets hp hc hq hvars hI hn C hC hCc j
  have hsmall := hhalf.trans (div_le_div_of_nonneg_right hcover (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨hsmall.trans (allocatedIdealCoverRadius_half_le_physical B rowSets C hC j), ?_⟩
  have hpos := allocatedIdealCoverRadius_pos (G := G) B rowSets C hC j
  exact hsmall.trans (by linarith)

theorem allocatedSourceCoverRadiusLog_mono {p c p' c' : ℝ}
    (hp : 0 ≤ p) (hpp : p ≤ p') (hcc : c ≤ c') :
    allocatedSourceCoverRadiusLog m p c ≤ allocatedSourceCoverRadiusLog m p' c' := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hDD := allocatedComparisonDimension_mono m hp hpp
  unfold allocatedSourceCoverRadiusLog allocatedIdealCoverPrimitiveLog allocatedIdealCoverInputLog
    allocatedSiteCoefficientLog
  gcongr

theorem exists_allocatedSourceCoverRadiusLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p c : ℝ}, 0 ≤ p → 0 ≤ c →
      allocatedSourceCoverRadiusLog m p c ≤ (p + c + a) ^ a := by
  let poly : Polynomial ℕ := allocatedSourceCoverRadiusLog m Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p c hp hc
  apply (allocatedSourceCoverRadiusLog_mono hp (by linarith : p ≤ p + c)
    (by linarith : c ≤ p + c)).trans
  simpa [poly, allocatedSourceCoverRadiusLog, allocatedIdealCoverPrimitiveLog, allocatedIdealCoverInputLog,
    allocatedSiteCoefficientLog, allocatedComparisonDimension, Polynomial.eval₂_pow] using
    hbound (p + c) (add_nonneg hp hc)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem allocatedActualProfileFourier_nonneg (m : ℕ) {D p e g s : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hg : 0 ≤ g) (hs : 0 ≤ s) :
    0 ≤ allocatedProfileFourierOutput (allocatedActualProfileInput m D p e g s) := by
  have hinput := (allocatedActualProfileInput_bounds m hD hp he hg hs).1
  have hlog := allocatedProfileErrorLog_nonneg hinput
  unfold allocatedProfileFourierOutput allocatedProfileFourierInput
  positivity

theorem exists_allocatedActualProfileFourier_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {D p e g s : ℝ},
      0 ≤ D → 0 ≤ p → 0 ≤ e → 0 ≤ g → 0 ≤ s →
      allocatedProfileFourierOutput (allocatedActualProfileInput m D p e g s) ≤
        (D + p + e + g + s + a) ^ a := by
  let poly : Polynomial ℕ := allocatedProfileFourierOutput
    (allocatedActualProfileInput m Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X)
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro D p e g s hD hp he hg hs
  let R := D + p + e + g + s
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hDR : D ≤ R := by dsimp [R]; linarith
  have hpR : p ≤ R := by dsimp [R]; linarith
  have heR : e ≤ R := by dsimp [R]; linarith
  have hgR : g ≤ R := by dsimp [R]; linarith
  have hsR : s ≤ R := by dsimp [R]; linarith
  have hinput : allocatedActualProfileInput m D p e g s ≤
      allocatedActualProfileInput m R R R R R := by
    dsimp only [allocatedActualProfileInput, allocatedDensityEnvelope, allocatedProxyLipEnvelope,
      allocatedIdealLipEnvelope, kernelOutputEnvelope, kernelGeometryEnvelope, kernelInverseEnvelope]
    gcongr
  have hinput0 := (allocatedActualProfileInput_bounds m hD hp he hg hs).1
  have hinputR : 0 ≤ allocatedActualProfileInput m R R R R R := hinput0.trans hinput
  have hmono : allocatedProfileFourierOutput (allocatedActualProfileInput m D p e g s) ≤
      allocatedProfileFourierOutput (allocatedActualProfileInput m R R R R R) := by
    dsimp only [allocatedProfileFourierOutput, allocatedProfileFourierInput, allocatedProfileErrorLog,
      allocatedErrorKernelLog]
    gcongr
  apply hmono.trans
  simpa [poly, R, allocatedProfileFourierOutput, allocatedProfileFourierInput,
    allocatedProfileErrorLog, allocatedErrorKernelLog, allocatedActualProfileInput,
    allocatedDensityEnvelope, allocatedProxyLipEnvelope, allocatedIdealLipEnvelope,
    kernelOutputEnvelope, kernelGeometryEnvelope, kernelInverseEnvelope,
    Polynomial.eval₂_pow] using hbound R (by dsimp [R]; positivity)

theorem allocatedOriginalGeometryLog_nonneg (m : ℕ) {P p w v E : ℝ}
    (hP : 0 ≤ P) (hp : 0 ≤ p) (hw : 0 ≤ w) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    0 ≤ allocatedOriginalGeometryLog m P p w v E := by
  have hshift := recenteredShiftLog_nonneg hP (by linarith : 0 ≤ P + 1)
  have hmass := allocatedSiteSpatialMassLog_nonneg (allocatedComparisonDimension_bounds m hp).1 hw hv
  unfold allocatedOriginalGeometryLog allocatedOriginalMassLog coefficientErrorVolumeLog
  positivity

theorem exists_allocatedOriginalGeometryLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {P p w v E : ℝ},
      0 ≤ P → 0 ≤ p → 0 ≤ w → 0 ≤ v → 0 ≤ E →
      allocatedOriginalGeometryLog m P p w v E ≤ (P + p + w + v + E + a) ^ a := by
  let poly : Polynomial ℕ := allocatedOriginalGeometryLog m
    Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro P p w v E hP hp hw hv hE
  let R := P + p + w + v + E
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hPR : P ≤ R := by dsimp [R]; linarith
  have hpR : p ≤ R := by dsimp [R]; linarith
  have hwR : w ≤ R := by dsimp [R]; linarith
  have hvR : v ≤ R := by dsimp [R]; linarith
  have hER : E ≤ R := by dsimp [R]; linarith
  have hmono : allocatedOriginalGeometryLog m P p w v E ≤
      allocatedOriginalGeometryLog m R R R R R := by
    dsimp only [allocatedOriginalGeometryLog, allocatedOriginalMassLog, allocatedSiteSpatialMassLog,
      allocatedComparisonDimension, recenteredShiftLog, coefficientErrorVolumeLog, anisotropicSpatialCapLog,
      spatialLipschitzEnvelope, spatialFixedProfileEnvelope, coefficientMajorantMassLog]
    gcongr
  apply hmono.trans
  simpa [poly, R, allocatedOriginalGeometryLog, allocatedOriginalMassLog,
    allocatedSiteSpatialMassLog, allocatedComparisonDimension, recenteredShiftLog,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog, spatialLipschitzEnvelope,
    spatialFixedProfileEnvelope, coefficientMajorantMassLog, Polynomial.eval₂_pow] using
    hbound R (by dsimp [R]; positivity)

theorem exists_allocatedSiteFourier_total_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p w v : ℝ}, 0 ≤ p → 0 ≤ w → 0 ≤ v →
      allocatedSiteErrorFourierOutput m p w v ≤ (p + w + v + a) ^ a := by
  obtain ⟨a, ha, hbound⟩ := exists_allocatedSiteErrorFourierOutput_bound m
  refine ⟨a, ha, ?_⟩
  intro p w v hp hw hv
  have hpR : p ≤ p + w + v := by linarith
  have hwR : w ≤ p + w + v := by linarith
  have hvR : v ≤ p + w + v := by linarith
  have hR : 0 ≤ p + w + v := by positivity
  apply le_trans ?_ (hbound (p + w + v) (by positivity))
  have hD := allocatedComparisonDimension_mono m hp hpR
  have hD0 := (allocatedComparisonDimension_bounds m hp).1
  have hDR := (allocatedComparisonDimension_bounds m hR).1
  have hT : allocatedSiteErrorPrimitiveLog m p w v ≤
      allocatedSiteErrorPrimitiveLog m (p + w + v) (p + w + v) (p + w + v) := by
    dsimp only [allocatedSiteErrorPrimitiveLog, allocatedErrorPrimitiveLog]
    gcongr
  have hT0 := (allocatedSiteErrorPrimitiveLog_bounds m hp hw hv).1
  have hTR := (allocatedSiteErrorPrimitiveLog_bounds m hR hR hR).1
  have hL : allocatedSiteErrorFourierInput m p w v ≤
      allocatedSiteErrorFourierInput m (p + w + v) (p + w + v) (p + w + v) := by
    dsimp only [allocatedSiteErrorFourierInput, allocatedErrorKernelLog]
    gcongr
  have hL0 := (allocatedSiteErrorFourier_budgets m hp hw hv).1
  have hLR := (allocatedSiteErrorFourier_budgets m hR hR hR).1
  dsimp only [allocatedSiteErrorFourierOutput]
  gcongr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedSpatialLogPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem allocatedSpatialLateLog_nonneg {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 ≤ allocatedSpatialLateLog (G := G) B P Q := by
  have := allocatedAmbientLog_nonneg m hP
  unfold allocatedSpatialLateLog
  positivity

theorem exists_allocatedSpatialLateLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {G : Type*} [Fintype G]
      {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] {P Q T : ℝ},
      0 ≤ P → 0 ≤ Q → P ≤ T → Q ≤ T →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ T →
      allocatedSpatialLateLog (G := G) B P Q ≤ (T + a) ^ a := by
  let scalar : Polynomial ℕ := 7 * (Polynomial.C (layerTailDegree m + 1) * (4 * (Polynomial.X + 8)) + 8)
  let common : Polynomial ℕ := Polynomial.X + Polynomial.X * scalar + 1
  let width : Polynomial ℕ := Polynomial.C (m + 4) * (Polynomial.X + 8)
  let mixed : Polynomial ℕ := (2 * Polynomial.X + 1) * (width + common) + 3 * Polynomial.X + 1
  let ambient : Polynomial ℕ := Polynomial.X + Polynomial.X * (2 * mixed + 4 * Polynomial.X + 9) + 1
  let poly : Polynomial ℕ := 2 * Polynomial.X + 3 +
    Polynomial.C (m * (m + 1)) * (Polynomial.X + 1) ^ m * ambient
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ P Q T hP hQ hPT hQT hvars
  have hT : 0 ≤ T := hP.trans hPT
  have hslots : (Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) : ℝ) ≤
      (m : ℝ) * (m + 1) * (T + 1) ^ m := by
    have h : (Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) : ℝ) ≤
        (m : ℝ) * (m + 1) * ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 1) ^ m := by
      exact_mod_cast coefficientSlot_card_le (K := LayerSamplerVariables G I n B) m
    apply h.trans
    gcongr
  have hambient : allocatedAmbientLog m P ≤ allocatedAmbientLog m T := by
    dsimp only [allocatedAmbientLog, allocatedMixedLog, allocatedWidthLog, allocatedCommonLog,
      allocatedScalarLog, integerInterpolationLogEnvelope]
    gcongr
  have hA0 := allocatedAmbientLog_nonneg m hP
  calc
    allocatedSpatialLateLog (G := G) B P Q ≤
        2 * T + 3 + ((m : ℝ) * (m + 1) * (T + 1) ^ m) * allocatedAmbientLog m T := by
      unfold allocatedSpatialLateLog
      gcongr
    _ ≤ _ := by
      simpa [poly, ambient, mixed, width, common, scalar, allocatedAmbientLog, allocatedMixedLog,
        allocatedWidthLog, allocatedCommonLog, allocatedScalarLog, integerInterpolationLogEnvelope,
        Polynomial.eval₂_pow] using hbound T hT

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedNormalizedScalePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem allocatedNormalizedScaleLog_mono (m : ℕ) {p Pc E T p' Pc' E' T' : ℝ}
    (hp : 0 ≤ p) (hPc : 0 ≤ Pc) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hpp : p ≤ p') (hPcc : Pc ≤ Pc') (hEE : E ≤ E') (hTT : T ≤ T') :
    allocatedNormalizedScaleLog m p Pc E T ≤ allocatedNormalizedScaleLog m p' Pc' E' T' := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  have hDD := allocatedComparisonDimension_mono m hp hpp
  have hee := coefficientErrorAccuracyLog_mono (show 0 ≤ allocatedComparisonDimension m p + 1 by positivity)
    (add_le_add hDD le_rfl) (add_le_add hEE (le_refl (3 : ℝ)))
  have hJ := allocatedJointLengthEnvelope_mono m hD hPc hDD hPcc hee
  have hL : allocatedNormalizedInitialLog m p Pc E T ≤ allocatedNormalizedInitialLog m p' Pc' E' T' := by
    unfold allocatedNormalizedInitialLog
    exact add_le_add hJ (mul_le_mul hpp hTT hT (hp.trans hpp))
  have hQ : allocatedNormalizedScaleInput m p Pc E T ≤ allocatedNormalizedScaleInput m p' Pc' E' T' := by
    unfold allocatedNormalizedScaleInput
    exact add_le_add (add_le_add (add_le_add hDD hL) hPcc) le_rfl
  have hQ0 := (allocatedNormalizedScaleBudget_bounds m hp hPc hE hT).2.1
  have hQ' : 0 ≤ allocatedNormalizedScaleInput m p' Pc' E' T' := hQ0.trans hQ
  dsimp only [allocatedNormalizedScaleLog]
  gcongr

theorem exists_allocatedNormalizedScaleLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p Pc E T : ℝ}, 0 ≤ p → 0 ≤ Pc → 0 ≤ E → 0 ≤ T →
      allocatedNormalizedScaleLog m p Pc E T ≤ (p + Pc + E + T + a) ^ a := by
  let poly : Polynomial ℕ := allocatedNormalizedScaleLog m Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p Pc E T hp hPc hE hT
  have hmono := allocatedNormalizedScaleLog_mono m hp hPc hE hT
    (show p ≤ p + Pc + E + T by linarith) (show Pc ≤ p + Pc + E + T by linarith)
    (show E ≤ p + Pc + E + T by linarith) (show T ≤ p + Pc + E + T by linarith)
  apply hmono.trans
  simpa [poly, allocatedNormalizedScaleLog, allocatedNormalizedScaleInput,
    allocatedNormalizedInitialLog, allocatedJointLengthEnvelope, allocatedFrontEnvelope,
    allocatedAccuracyEnvelope, allocatedTupleEnvelope, allocatedKernelEnvelope,
    allocatedDensityEnvelope, kernelOutputEnvelope, kernelGeometryEnvelope, kernelInverseEnvelope,
    coefficientErrorAccuracyLog, coefficientErrorSpatialLog, coefficientMajorantMassLog,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog, allocatedComparisonDimension,
    Polynomial.eval₂_pow] using hbound (p + Pc + E + T) (by positivity)

theorem exists_allocatedNormalizedScale_polynomial_upper (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {G : Type*} [Fintype G]
      {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type*) [∀ v, Fintype (B v)]
      {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
      {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
      {p Pc E T : ℝ}, 0 ≤ p → 0 ≤ Pc → 0 ≤ E → 0 ≤ T →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
      (∀ j, (n j : ℝ) ≤ p) → (∀ j, (R j)⁻¹ ≤ Real.exp Pc) → (∀ j, (σ j)⁻¹ ≤ Real.exp Pc) →
      ((allocatedNormalizedScale (G := G) B U b hR hσ p Pc E T).value : ℝ) ≤
        Real.exp ((p + Pc + E + T + a) ^ a) := by
  obtain ⟨a, ha, hlog⟩ := exists_allocatedNormalizedScaleLog_bound m
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ J _ U b R σ hR hσ p Pc E T hp hPc hE hT hvars hn hRi hσi
  exact (allocatedNormalizedScale_upper B U b hR hσ hp hPc hE hT hvars hn hRi hσi).trans
    (Real.exp_le_exp.mpr (hlog hp hPc hE hT))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedTupleSideThreshold
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def tupleEarlyLogEnvelope {A : Type*} [Semiring A] (p E : A) : A :=
  p + (p ^ 3 + anisotropicSpatialCapLog p) + (coefficientErrorVolumeLog p + 4) +
    spatialDisplacementEnvelope p + E + 3

noncomputable def tupleWidthLogEnvelope {A : Type*} [Semiring A] (p E : A) : A :=
  2 * (tupleEarlyLogEnvelope p E + spatialTupleToleranceLog (tupleEarlyLogEnvelope p E)) + 4

noncomputable def tupleLateLogEnvelope {A : Type*} [Semiring A] (p E l : A) : A :=
  spatialDiscretizationEnvelope p l + spatialMeshEnvelope p l + spatialLipschitzCostEnvelope p l +
    spatialTupleToleranceLog (tupleEarlyLogEnvelope p E) + E + 3 + 2 * l +
    (1 + 2 * p) + (1 + 2 * p) * p + p + 40

noncomputable def tupleSideLogEnvelope {A : Type*} [Semiring A] (p E l : A) : A :=
  3 * tupleLateLogEnvelope p E l + tupleWidthLogEnvelope p E + 3 * l + 17

theorem tupleLogEnvelopes_nonneg {p E l : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l) :
    0 ≤ tupleEarlyLogEnvelope p E ∧ 0 ≤ tupleWidthLogEnvelope p E ∧
      0 ≤ tupleLateLogEnvelope p E l ∧ 0 ≤ tupleSideLogEnvelope p E l := by
  dsimp only [tupleEarlyLogEnvelope, tupleWidthLogEnvelope, tupleLateLogEnvelope, tupleSideLogEnvelope,
    spatialTupleToleranceLog, spatialDiscretizationEnvelope, spatialMeshEnvelope,
    spatialLipschitzCostEnvelope, spatialLipschitzEnvelope, spatialDisplacementEnvelope,
    spatialFixedProfileEnvelope, anisotropicSpatialCapLog, coefficientErrorVolumeLog]
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem normalizedTuple_log_envelopes (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G) {p E l : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l)
    (hq : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hN : (Fintype.card N : ℝ) ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) :
    normalizedTupleWidthLog N s p E ≤ tupleWidthLogEnvelope p E ∧
      normalizedTupleSideLog X N s p E l ≤ tupleSideLogEnvelope p E l := by
  obtain ⟨he, hd, hcoords⟩ := spatialAuxiliaryDimensions (N := N) s hG hN
  have hdis := spatialDisplacementLog_le_envelope _ _ _ _ hp hq hd he hN
  have hearly : anisotropicTupleEarlyBudget N s p (E + 3) ≤ tupleEarlyLogEnvelope p E := by
    unfold anisotropicTupleEarlyBudget tupleEarlyLogEnvelope
    linarith
  have hearly0 := (anisotropicTupleEarlyBudget_bounds N s hp (by linarith : 0 ≤ E + 3)).1
  have ht : spatialTupleToleranceLog (anisotropicTupleEarlyBudget N s p (E + 3)) ≤
      spatialTupleToleranceLog (tupleEarlyLogEnvelope p E) := by
    unfold spatialTupleToleranceLog
    gcongr
  have hw : normalizedTupleWidthLog N s p E ≤ tupleWidthLogEnvelope p E := by
    unfold normalizedTupleWidthLog tupleWidthLogEnvelope
    linarith
  have hA := spatialDiscretizationLog_le_envelope _ _ hp hl hq hd
  have hT := anisotropicSpatialMeshLog_le_envelope _ _ hp hl hq hd
  have hprof := spatialProfileLog_le_fixedEnvelope _ _ hp hq (he.trans (by linarith))
  have hK : p ^ 3 + anisotropicSpatialCapLog p +
      2 * spatialProfileLog (Fintype.card (Unit ⊕ Fin q)) (Fintype.card (UnselectedColumn s)) p + l + 1 ≤
        spatialLipschitzCostEnvelope p l := by
    unfold spatialLipschitzCostEnvelope spatialLipschitzEnvelope
    linarith
  have hprod : (Fintype.card (Option (G ⊕ N) × X) : ℝ) ≤ (1 + 2 * p) * p := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hcoords hX (Nat.cast_nonneg _) (by positivity)
  have hlate : normalizedTupleLateBudget X N s p E l ≤ tupleLateLogEnvelope p E l := by
    unfold normalizedTupleLateBudget tupleLateLogEnvelope
    linarith
  refine ⟨hw, ?_⟩
  unfold normalizedTupleSideLog tupleSideLogEnvelope
  linarith

theorem tupleSideLogEnvelope_mono {p E l P F L : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l) (hP : p ≤ P) (hF : E ≤ F) (hL : l ≤ L) :
    tupleSideLogEnvelope p E l ≤ tupleSideLogEnvelope P F L := by
  have hP0 : 0 ≤ P := hp.trans hP
  dsimp only [tupleEarlyLogEnvelope, tupleWidthLogEnvelope, tupleLateLogEnvelope, tupleSideLogEnvelope,
    spatialTupleToleranceLog, spatialDiscretizationEnvelope, spatialMeshEnvelope,
    spatialLipschitzCostEnvelope, spatialLipschitzEnvelope, spatialDisplacementEnvelope,
    spatialFixedProfileEnvelope, anisotropicSpatialCapLog, coefficientErrorVolumeLog]
  gcongr

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem exists_allocatedTupleSideThreshold_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {G : Type*} [Fintype G]
      {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type*) [∀ i, Fintype (B i)]
      (X : Type*) [Fintype X] {q : ℕ} (s : Fin q ↪ G) {P Q p E : ℝ},
      0 ≤ P → 0 ≤ Q → 0 ≤ p → 0 ≤ E → P ≤ Q → p ≤ Q → E ≤ Q →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
      (Fintype.card X : ℝ) ≤ p → (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ p →
      normalizedTupleSideLog X (PrincipalTupleIndex B (layerSamplerDegree I n)) s p E
        (allocatedSpatialLateLog (G := G) B P Q) ≤ (Q + a) ^ a := by
  obtain ⟨b, _hb, hlate⟩ := exists_allocatedSpatialLateLog_bound m
  let poly : Polynomial ℕ := tupleSideLogEnvelope Polynomial.X Polynomial.X
    ((Polynomial.X + Polynomial.C b) ^ b)
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ X _ q s P Q p E hP hQ hp hE hPQ hpQ hEQ hvars hX hq
  have hG : (Fintype.card G : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans hvars
  have hN : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (allocatedPrincipalIndex_card_le_variables (G := G) B)).trans hvars
  have hl := allocatedSpatialLateLog_nonneg (G := G) B hP hQ
  have hlb := hlate B hP hQ hPQ (le_refl Q) (hvars.trans hpQ)
  have hraw := (normalizedTuple_log_envelopes X (PrincipalTupleIndex B (layerSamplerDegree I n))
    s hp hE hl hq hG hN hX).2
  have hmono := tupleSideLogEnvelope_mono hp hE hl hpQ hEQ hlb
  apply (hraw.trans hmono).trans
  simpa [poly, tupleSideLogEnvelope, tupleLateLogEnvelope, tupleWidthLogEnvelope,
    tupleEarlyLogEnvelope, spatialTupleToleranceLog, spatialDiscretizationEnvelope,
    spatialMeshEnvelope, spatialLipschitzCostEnvelope, spatialLipschitzEnvelope,
    spatialDisplacementEnvelope, spatialFixedProfileEnvelope, anisotropicSpatialCapLog,
    coefficientErrorVolumeLog, Polynomial.eval₂_pow] using hbound Q hQ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedNormalizedRefinedData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem allocatedNormalizedCoefficientInput {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {p : ℝ} (hp : 0 ≤ p) (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p) :
    let D := allocatedComparisonDimension m p
    0 ≤ D ∧ p ≤ D ∧ ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤
        Real.exp D := by
  obtain ⟨hD, _, hpD, _, hc, _⟩ := allocatedComparisonDimension_bounds m hp
  refine ⟨hD, hpD, ?_⟩
  intro j
  have hcount := (boundedCoefficientExponent_card_le_geometricSiteBudget m 0
    (Nat.succ_le_of_lt j.isLt) hp hvars).trans hc
  linarith [Real.add_one_le_exp (allocatedComparisonDimension m p)]

noncomputable def allocatedPrimitiveNormalizedScaleLog {A : Type*} [Semiring A]
    (m : ℕ) (p E T : A) : A :=
  allocatedNormalizedScaleLog m p (allocatedComparisonDimension m p) E T

theorem exists_allocatedPrimitiveNormalizedScaleLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p E T : ℝ}, 0 ≤ p → 0 ≤ E → 0 ≤ T →
      allocatedPrimitiveNormalizedScaleLog m p E T ≤ (p + E + T + a) ^ a := by
  let poly : Polynomial ℕ := allocatedPrimitiveNormalizedScaleLog m Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p E T hp hE hT
  have hpq : p ≤ p + E + T := by linarith
  have hD : allocatedComparisonDimension m p ≤ allocatedComparisonDimension m (p + E + T) := by
    unfold allocatedComparisonDimension
    gcongr
  have hmono := allocatedNormalizedScaleLog_mono m hp (allocatedComparisonDimension_bounds m hp).1
    hE hT hpq hD (show E ≤ p + E + T by linarith) (show T ≤ p + E + T by linarith)
  apply hmono.trans
  simpa [poly, allocatedPrimitiveNormalizedScaleLog, allocatedNormalizedScaleLog,
    allocatedNormalizedScaleInput, allocatedNormalizedInitialLog, allocatedJointLengthEnvelope,
    allocatedFrontEnvelope, allocatedAccuracyEnvelope, allocatedTupleEnvelope, allocatedKernelEnvelope,
    allocatedDensityEnvelope, kernelOutputEnvelope, kernelGeometryEnvelope, kernelInverseEnvelope,
    coefficientErrorAccuracyLog, coefficientErrorSpatialLog, coefficientMajorantMassLog,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog, allocatedComparisonDimension,
    Polynomial.eval₂_pow] using hbound (p + E + T) (by positivity)

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

noncomputable def allocatedPrimitiveNormalizedScale (p E T : ℝ) :
    LayerSamplerScale (G := G) B U b R σ :=
  allocatedNormalizedScale B U b hR hσ p (allocatedComparisonDimension m p) E T

theorem allocatedPrimitiveNormalizedScale_upper {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hn : ∀ j, (n j : ℝ) ≤ p)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p) :
    ((allocatedPrimitiveNormalizedScale (G := G) B U b hR hσ p E T).value : ℝ) ≤
      Real.exp (allocatedPrimitiveNormalizedScaleLog m p E T) := by
  obtain ⟨hD, hpD, _⟩ := allocatedNormalizedCoefficientInput B hp hvars
  exact allocatedNormalizedScale_upper B U b hR hσ hp hD hE hT hvars hn
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hpD))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hpD))

theorem allocatedPrimitiveNormalizedScale_ready
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset α) (hq : Fintype.card α ≤ m + 1)
    (hinj : ∀ j, Function.Injective (rows j)) (X : Type*) [Fintype X]
    {p E T : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) :
    Real.exp (allocatedRefinedJointLengthLog (G := G) B α O (allocatedComparisonDimension m p)
      (allocatedCoefficientAccuracyLog m p (E + 3))
      ((m + 1 : ℕ) * allocatedComparisonDimension m p + Fintype.card X * T)) ≤
        ((allocatedPrimitiveNormalizedScale (G := G) B U b hR hσ p E T).value : ℝ) :=
  allocatedNormalizedScale_ready B U b hR hσ rows hq hinj X hp
    (allocatedComparisonDimension_bounds m hp).1 hE hT hvars hI hn hX

theorem exists_allocatedPrimitiveNormalizedScale_upper (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {G : Type*} [Fintype G]
      {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
      (B : LayerSamplerAxis I n → Type*) [∀ v, Fintype (B v)]
      {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
      {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
      {p E T : ℝ}, 0 ≤ p → 0 ≤ E → 0 ≤ T →
      (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p →
      (∀ j, (n j : ℝ) ≤ p) → (∀ j, (R j)⁻¹ ≤ Real.exp p) → (∀ j, (σ j)⁻¹ ≤ Real.exp p) →
      ((allocatedPrimitiveNormalizedScale (G := G) B U b hR hσ p E T).value : ℝ) ≤
        Real.exp ((p + E + T + a) ^ a) := by
  obtain ⟨a, ha, hlog⟩ := exists_allocatedPrimitiveNormalizedScaleLog_bound m
  refine ⟨a, ha, ?_⟩
  intro G _ I _ n B _ J _ U b R σ hR hσ p E T hp hE hT hvars hn hRi hσi
  exact (allocatedPrimitiveNormalizedScale_upper B U b hR hσ hp hE hT hvars hn hRi hσi).trans
    (Real.exp_le_exp.mpr (hlog hp hE hT))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem exists_allocatedNormalizedScale_refined_data
    {p E T : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hσ1 : ∀ j, σ j ≤ 1) (hRP : ∀ j, R j ≤ Real.exp p)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp p) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp p) :
    ∃ S : LayerSamplerScale (G := G) B U b R σ,
      S = allocatedPrimitiveNormalizedScale B U b hR hσ p E T ∧
      (S.value : ℝ) ≤ Real.exp (allocatedPrimitiveNormalizedScaleLog m p E T) ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
        {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
        (rows : ∀ j, O j → Finset α) (X : Type*) [Fintype X],
        (Fintype.card X : ℝ) ≤ p → ∀ {M : ℕ}, 0 < M →
        ∀ (selection : α ↪ G), GoodScalarKernelTuple selection (1 / (M : ℝ)) M x →
        Fintype.card α ≤ m + 1 → (∀ j, Function.Injective (rows j)) →
        (∀ j o, (rows j o).card ≤ j.val + 1) → (M : ℝ) ≤ Real.exp p →
        allocatedStrideRefinedStatement B U b hR hσ S x rows X M selection hσ1
          (allocatedComparisonDimension m p) T (allocatedCoefficientAccuracy m p (E + 3)) := by
  classical
  let S := allocatedPrimitiveNormalizedScale (G := G) B U b hR hσ p E T
  obtain ⟨hP, hpP, hcount⟩ := allocatedNormalizedCoefficientInput B hp hvars
  have hEP : 0 ≤ E + 3 := by positivity
  obtain ⟨hη, hη1, hηE⟩ := allocatedCoefficientAccuracy_bounds m hp hEP
  refine ⟨S, rfl, allocatedPrimitiveNormalizedScale_upper B U b hR hσ hp hE hT hvars hn hRi hσi, ?_⟩
  intro α _ _ x O _ _ rows X _ hX M hM selection hx hq hinj hrows hMP
  exact allocatedStrideRefinedStatement_of_data B U b hR hσ S x rows X
    hM selection hx hq hinj hrows hσ1 hP (allocatedCoefficientAccuracyLog_nonneg m hp hEP)
    hT hη hη1 (hMP.trans (Real.exp_le_exp.mpr hpP))
    (fun j => (hRP j).trans (Real.exp_le_exp.mpr hpP))
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hpP))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hpP)) hcount hηE.le
    (allocatedPrimitiveNormalizedScale_ready B U b hR hσ rows hq hinj X
      hp hE hT hvars hI hn hX)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedUnifiedSamplingBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedTupleErrorBudget (m : ℕ) (P p E : ℝ) : ℝ :=
  P + allocatedCoefficientAccuracyLog m p (E + 3)

noncomputable def allocatedUnifiedSamplingBudget (m dim A : ℕ) (P p E : ℝ) : ℝ :=
  allocatedScalarSamplingBudget m dim A P (allocatedTupleErrorBudget m P p E) +
    tupleWidthLogEnvelope p E + P + p + E + p * (p + 1)

theorem allocatedUnifiedSamplingBudget_bounds (m dim A : ℕ) {P p E : ℝ}
    (hP : 0 ≤ P) (hp : 0 ≤ p) (hE : 0 ≤ E) :
    let Perr := allocatedTupleErrorBudget m P p E
    let Q := allocatedUnifiedSamplingBudget m dim A P p E
    0 ≤ Perr ∧ P ≤ Perr ∧ allocatedCoefficientAccuracyLog m p (E + 3) ≤ Perr ∧
      0 ≤ Q ∧ allocatedScalarSamplingBudget m dim A P Perr ≤ Q ∧
      tupleWidthLogEnvelope p E ≤ Q ∧ P + p ≤ Q ∧ p ≤ Q ∧ E ≤ Q ∧ p * (p + 1) ≤ Q := by
  have hacc : 0 ≤ allocatedCoefficientAccuracyLog m p (E + 3) := by
    have h := (allocatedCoefficientAccuracy_bounds m hp (by linarith : 0 ≤ E + 3)).2.1
    exact neg_nonpos.mp (Real.exp_le_one_iff.mp h)
  have herr : 0 ≤ allocatedTupleErrorBudget m P p E := add_nonneg hP hacc
  have hs := (allocatedScalarSamplingBudget_bounds m dim A hP herr).1
  have hw := (tupleLogEnvelopes_nonneg hp hE (le_refl (0 : ℝ))).2.1
  have hpp : 0 ≤ p * (p + 1) := by positivity
  dsimp only [allocatedTupleErrorBudget, allocatedUnifiedSamplingBudget] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem exists_allocatedUnifiedSamplingThreshold_bound (m dim A K : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {P p E : ℝ}, 0 ≤ P → 0 ≤ p → 0 ≤ E →
      (allocatedUnifiedSamplingBudget m dim A P p E + K) ^ K ≤ (P + p + E + a) ^ a := by
  obtain ⟨c, _hc, hacc⟩ := exists_allocatedCoefficientAccuracyLog_bound m
  obtain ⟨b, _hb, hscalar⟩ := exists_allocatedScalarSamplingThreshold_bound m dim A 1
  let r : Polynomial ℕ := Polynomial.X + (Polynomial.X + 3 + Polynomial.C c) ^ c
  let poly : Polynomial ℕ :=
    ((r + Polynomial.C b) ^ b + tupleWidthLogEnvelope Polynomial.X Polynomial.X +
      Polynomial.X + Polynomial.X * (Polynomial.X + 1) + Polynomial.C K) ^ K
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro P p E hP hp hE
  let R := P + p + E
  let rR := R + (R + 3 + c) ^ c
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpR : p ≤ R := by dsimp [R]; linarith
  have hER : E ≤ R := by dsimp [R]; linarith
  have hPR : P ≤ R := by dsimp [R]; linarith
  have hrr : 0 ≤ rR := by dsimp [rR]; positivity
  have hPr : P ≤ rR := hPR.trans (le_add_of_nonneg_right (by positivity))
  have hacc' : allocatedCoefficientAccuracyLog m p (E + 3) ≤ (R + 3 + c) ^ c := by
    apply (hacc hp (by linarith : 0 ≤ E + 3)).trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp [R]
    linarith
  have herrr : allocatedTupleErrorBudget m P p E ≤ rR := by
    unfold allocatedTupleErrorBudget
    exact add_le_add hPR hacc'
  have hbud := allocatedUnifiedSamplingBudget_bounds m dim A hP hp hE
  have hs := hscalar hP hbud.1 hPr herrr
  simp only [Nat.cast_one, pow_one] at hs
  have hwidth : tupleWidthLogEnvelope p E ≤ tupleWidthLogEnvelope R R := by
    dsimp only [tupleWidthLogEnvelope, tupleEarlyLogEnvelope, spatialTupleToleranceLog,
      spatialDisplacementEnvelope, spatialFixedProfileEnvelope, anisotropicSpatialCapLog,
      coefficientErrorVolumeLog]
    gcongr
  have hprod : p * (p + 1) ≤ R * (R + 1) := by gcongr
  have hQ : allocatedUnifiedSamplingBudget m dim A P p E ≤
      (rR + b) ^ b + tupleWidthLogEnvelope R R + R + R * (R + 1) := by
    unfold allocatedUnifiedSamplingBudget
    dsimp only [R] at *
    linarith
  have hQ0 := hbud.2.2.2.1
  calc
    _ ≤ ((rR + b) ^ b + tupleWidthLogEnvelope R R + R + R * (R + 1) + K) ^ K :=
      pow_le_pow_left₀ (by positivity) (add_le_add hQ le_rfl) K
    _ ≤ _ := by
      simpa [poly, r, rR, R, tupleWidthLogEnvelope, tupleEarlyLogEnvelope, spatialTupleToleranceLog,
        spatialDisplacementEnvelope, spatialFixedProfileEnvelope, anisotropicSpatialCapLog,
        coefficientErrorVolumeLog, Polynomial.eval₂_pow] using hbound R hR

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedChosenScaleBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedChosenScaleBudget {A : Type*} [Semiring A]
    (m : ℕ) (p E T : A) : A :=
  allocatedPrimitiveNormalizedScaleLog m p E T + p + E + T

theorem allocatedChosenScaleBudget_bounds (m : ℕ) {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    let P := allocatedChosenScaleBudget m p E T
    0 ≤ P ∧ p ≤ P ∧ E ≤ P ∧ T ≤ P ∧ allocatedComparisonDimension m p ≤ P ∧
      allocatedPrimitiveNormalizedScaleLog m p E T ≤ P := by
  have hD := (allocatedComparisonDimension_bounds m hp).1
  obtain ⟨_, hQ, hDQ, _, _, hQL⟩ := allocatedNormalizedScaleBudget_bounds m hp hD hE hT
  have hL : 0 ≤ allocatedPrimitiveNormalizedScaleLog m p E T := hQ.trans hQL
  have hDL : allocatedComparisonDimension m p ≤ allocatedPrimitiveNormalizedScaleLog m p E T :=
    hDQ.trans hQL
  dsimp only [allocatedChosenScaleBudget]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem exists_allocatedChosenThreshold_bound (m A K : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p E T : ℝ}, 0 ≤ p → 0 ≤ E → 0 ≤ T →
      let P := allocatedChosenScaleBudget m p E T
      let V := (p + E + T + a) ^ a
      P ≤ V ∧ (P + A) ^ A ≤ V ∧ (P + p + E + K) ^ K ≤ V := by
  obtain ⟨b, _, hlog⟩ := exists_allocatedPrimitiveNormalizedScaleLog_bound m
  let H : Polynomial ℕ := (Polynomial.X + Polynomial.C b) ^ b + Polynomial.X
  let poly : Polynomial ℕ := H + (H + Polynomial.C A) ^ A +
    (H + 2 * Polynomial.X + Polynomial.C K) ^ K + 1
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p E T hp hE hT
  let u := p + E + T
  let Hval := (u + b) ^ b + u
  let P := allocatedChosenScaleBudget m p E T
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hH : 0 ≤ Hval := by dsimp [Hval]; positivity
  have hP : 0 ≤ P := (allocatedChosenScaleBudget_bounds m hp hE hT).1
  have hPH : P ≤ Hval := by
    have h := hlog hp hE hT
    dsimp [P, allocatedChosenScaleBudget, Hval, u]
    linarith
  have hA : (P + A) ^ A ≤ (Hval + A) ^ A :=
    pow_le_pow_left₀ (by positivity) (add_le_add hPH le_rfl) A
  have hK : (P + p + E + K) ^ K ≤ (Hval + 2 * u + K) ^ K := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [u] at *
    linarith
  have hbnd : Hval + (Hval + A) ^ A + (Hval + 2 * u + K) ^ K + 1 ≤ (u + a) ^ a := by
    simpa [poly, H, Hval, Polynomial.eval₂_pow] using hbound u hu
  have hA0 : 0 ≤ (Hval + A) ^ A := by positivity
  have hK0 : 0 ≤ (Hval + 2 * u + K) ^ K := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedProjectedBudgetedComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def allocatedBudgetedTupleStatement (m dim : ℕ) (keepProjection : Bool := false) : Prop :=
    ∃ A Amass : ℕ, 2 ≤ A ∧ 2 ≤ Amass ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x) (_hdim : dim ≤ m + 1),
    ∃ (d : ℕ) (hd : 0 < d), let : NeZero d := ⟨hd.ne'⟩
    (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin dim)) U)] [BorelSpace (SiteTorus (Finset (Fin dim)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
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
      ((if keepProjection then And
        (∀ y, physicalDensityProjection.{_, _, uX, 0} U
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) d density (g y))
      else id) <|
      ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
        {X : Type uX} [Fintype X] [DecidableEq X]
        {p Etarget : ℝ} (_hp : 0 ≤ p) (_hEtarget : 0 ≤ Etarget)
        (_hvarsp : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
        (_hIp : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (_hnp : ∀ j, (n j : ℝ) ≤ p)
        (_hJp : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
        (_hXp : (Fintype.card X : ℝ) ≤ p) (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp p)
        (_hMp : (M : ℝ) ≤ Real.exp p)
        (_hmsp : ((m + 2 : ℕ) : ℝ) ≤ p),
        let ξ₀ := normalizedTupleNarrowWidth X (PrincipalTupleIndex B (layerSamplerDegree I n))
          selection M p Etarget
        let hξ := normalizedTupleNarrowWidth_pos X (PrincipalTupleIndex B (layerSamplerDegree I n))
          selection M p Etarget
        ∀ {D : ℝ} (_hD : D ≤ Real.exp p),
        let Perr := allocatedTupleErrorBudget m P p Etarget
        let Pmass := allocatedUnifiedSamplingBudget m dim A P p Etarget
        ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
        (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
        (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
        {Rrank W τ : ℝ}
        (hW : 0 ≤ W) (hτ : 0 < τ),
        let δ := normalizedTupleRadius X selection M p Etarget W
        let mesh := δ / 4
        ∀ (_hWScale : W ≤ D * S.value)
        (_hτP : 1 / τ ≤ Real.exp Pmass) (_hstride : ∀ t, (stride t : ℝ) ≤ Real.exp Pmass)
        (_hsize : ∀ t, Real.exp ((P + p + Etarget + Amass) ^ Amass) ≤ (N t : ℝ))
        (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (poly j))
        (_hRank : Real.exp ((P + p + Etarget + Amass) ^ Amass) ≤ Rrank)
        (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
        (base : X → ℤ)
        (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
        (_hcells : cells.Nonempty) (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty)
        (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
        {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
        (bW : ∀ j, Basis (Kcov j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        {Pc T : ℝ} (_hPc : 0 ≤ Pc) (_hPcErr : Pc ≤ Perr) (_hT : 0 ≤ T)
        (_hMP : (M : ℝ) ≤ Real.exp Pc) (_hRupper : ∀ j, R j ≤ Real.exp Pc)
        (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp Pc) (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp Pc)
        (_hcountc : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp Pc)
        (_hstridec : ∀ t, (stride t : ℝ) ≤ Real.exp T)
        (_hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B (Fin dim) O Pc
          (allocatedCoefficientAccuracyLog m p (Etarget + 3))
          ((m+1 : ℕ)*Pc + Fintype.card X*T)) ≤ S.value),
        let widths := narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ₀ N
        let baseDensity := fun (a : X → ℤ) z => density (affineSampleCoefficientTorus U
          (fun j => translate (fun t => (a t : ℝ)) (poly j))
          (fun j => coefficients_translate_mem (U j) (fun t => (a t : ℝ)) (poly j) (hmem j))
          (fun k t => (z (k, t) : ℝ)))
        let Z := selectedJointDensityMass bases stride cells widths baseDensity
        ∃ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z),
        (|Z - 1| ≤ Real.exp (-Pmass) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
          0 < Z ∧ Z⁻¹ ≤ 2) ∧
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
        ‖allocatedRefinedTupleDifference B U b hR hσ S x rows X hM selection hx modulus s hA
          stride reference residue hb o bW d g N hN hW hτ hξ mesh base cells hmass
          (physicalCubeEuclideanSample U d poly hmem) test Z‖ ≤ Real.exp (-Etarget)
      )

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedBudgetedTupleComparison (m dim : ℕ) :
    allocatedBudgetedTupleStatement m dim := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedSpatiallyNormalizedTupleComparison m dim
  obtain ⟨bside, hbside, hside⟩ := exists_allocatedTupleSideThreshold_bound m
  let K := max Amass bside
  obtain ⟨a, ha, hcut⟩ := exists_allocatedUnifiedSamplingThreshold_bound m dim A K
  unfold allocatedBudgetedTupleStatement
  refine ⟨A, a, hA, ha, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hconstruct⟩ := hactual B U b S x hP hG hL hM selection hx hdim
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, ?_⟩
  intro hm hvars hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ p Etarget hp hEtarget
    hvarsp hIp hnp hJp hXp hCp hMp hmsp ξ₀ hξ D hD Perr Pmass
    poly hpoly hmem N stride hs Rrank W τ hW hτ δ mesh
    hWScale hτP hstride hsize hrank hRank hbudget base cells hcells bases hbases
    test htest Kcov _ bW Pc T hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge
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
    test htest bW hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedBudgetedTupleComparison_withProjection (m dim : ℕ) :
    allocatedBudgetedTupleStatement m dim true := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedSpatiallyNormalizedTupleComparison_withProjection m dim
  obtain ⟨bside, hbside, hside⟩ := exists_allocatedTupleSideThreshold_bound m
  let K := max Amass bside
  obtain ⟨a, ha, hcut⟩ := exists_allocatedUnifiedSamplingThreshold_bound m dim A K
  unfold allocatedBudgetedTupleStatement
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
    test htest Kcov _ bW Pc T hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge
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
    test htest bW hPc hPcErr hT hMP hRupper hRi hσi hcountc hstridec hlarge

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedOriginalProjectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def allocatedOriginalProjectionBudget (m dim A : ℕ) (p E T : ℝ) : ℝ :=
  allocatedUnifiedSamplingBudget m dim A (allocatedChosenScaleBudget m p E T) p E + E + 3

theorem allocatedOriginalProjectionBudget_bounds (m dim A : ℕ) {p E T : ℝ}
    (hp : 0 ≤ p) (hE : 0 ≤ E) (hT : 0 ≤ T) :
    let P := allocatedChosenScaleBudget m p E T
    let Q := allocatedUnifiedSamplingBudget m dim A P p E
    let B := allocatedOriginalProjectionBudget m dim A p E T
    0 ≤ B ∧ Q ≤ B ∧ P ≤ B ∧ E + 3 ≤ B := by
  have hP := (allocatedChosenScaleBudget_bounds m hp hE hT).1
  obtain ⟨_, _, _, hQ, _, _, hPQ, _, _, _⟩ :=
    allocatedUnifiedSamplingBudget_bounds m dim A hP hp hE
  dsimp only [allocatedOriginalProjectionBudget]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem exists_allocatedOriginalThreshold_bound (m dim A Kproj Ktuple : ℕ) (hKtuple : 1 ≤ Ktuple) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {p E T : ℝ}, 0 ≤ p → 0 ≤ E → 0 ≤ T →
      (allocatedOriginalProjectionBudget m dim A p E T + Kproj) ^ Kproj ≤
        (p + E + T + a) ^ a ∧
      (p + E + T + Ktuple) ^ Ktuple ≤ (p + E + T + a) ^ a := by
  obtain ⟨c, _, hshift⟩ := exists_natPolynomial_eval_budget
    ((2 * Polynomial.X + 3 + Polynomial.C Kproj) ^ Kproj)
  obtain ⟨b, _, hbudget⟩ := exists_allocatedUnifiedSamplingThreshold_bound m dim A c
  obtain ⟨a₀, ha₀, hchosen⟩ := exists_allocatedChosenThreshold_bound m A b
  refine ⟨max a₀ Ktuple, ha₀.trans (le_max_left _ _), ?_⟩
  intro p E T hp hE hT
  let P := allocatedChosenScaleBudget m p E T
  let Q := allocatedUnifiedSamplingBudget m dim A P p E
  have hP : 0 ≤ P := (allocatedChosenScaleBudget_bounds m hp hE hT).1
  obtain ⟨_, _, _, hQ, _, _, _, _, hEQ, _⟩ :=
    allocatedUnifiedSamplingBudget_bounds m dim A hP hp hE
  have hproj : (allocatedOriginalProjectionBudget m dim A p E T + Kproj) ^ Kproj ≤
      (Q + c) ^ c := by
    calc
      _ ≤ (2 * Q + 3 + Kproj) ^ Kproj := by
        apply pow_le_pow_left₀
          (add_nonneg (allocatedOriginalProjectionBudget_bounds m dim A hp hE hT).1 (Nat.cast_nonneg _))
        dsimp [allocatedOriginalProjectionBudget, Q, P] at *
        linarith
      _ ≤ _ := by simpa [Polynomial.eval₂_pow] using hshift Q hQ
  have hlarge := hchosen hp hE hT
  have hu : 0 ≤ p + E + T := by positivity
  exact ⟨(hproj.trans (hbudget hP hp hE)).trans
      (hlarge.2.2.trans (shifted_power_self_mono hu (by omega) (le_max_left _ _))),
    shifted_power_self_mono hu hKtuple (le_max_right _ _)⟩

theorem originalTupleProjectionPrecision_bound {E Z : ℝ} (hZ : 1 / 2 ≤ Z) :
    (2 * Real.exp (-(E + 4)) + Real.exp (-(E + 4))) / Z + Real.exp (-(E + 1)) ≤
      Real.exp (-E) := by
  have hZpos : 0 < Z := by linarith
  have hη := (Real.exp_pos (-(E + 4))).le
  have hfirst : (2 * Real.exp (-(E + 4)) + Real.exp (-(E + 4))) / Z ≤
      6 * Real.exp (-(E + 4)) := by
    apply (div_le_iff₀ hZpos).mpr
    nlinarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hsix : (6 : ℝ) ≤ Real.exp 3 := by
    calc
      _ = (2 : ℝ) * 3 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 2 := mul_le_mul htwo hthree (by norm_num) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  have hsmall : 6 * Real.exp (-(E + 4)) ≤ Real.exp (-(E + 1)) := by
    calc
      _ ≤ Real.exp 3 * Real.exp (-(E + 4)) := mul_le_mul_of_nonneg_right hsix hη
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ 2 * Real.exp (-(E + 1)) := by linarith
    _ ≤ Real.exp 1 * Real.exp (-(E + 1)) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProjectedChosenComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def allocatedChosenScaleTupleStatement (m dim : ℕ) (keepProjection : Bool := false) : Prop :=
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
    let P := allocatedChosenScaleBudget m p Etarget T
    let Pc := allocatedComparisonDimension m p
    ∃ S : LayerSamplerScale (G := G) B U b R σ,
      S = allocatedPrimitiveNormalizedScale B U b hR hσ p Etarget T ∧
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
      ((if keepProjection then And
        (∀ y, physicalDensityProjection.{_, _, uX, 0} U
          (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
          (allocatedPhysicalCubeDirections B U b S x y) d density (g y))
      else id) <|
      ∀ (_hCp : ∀ j, (C j : ℝ) ≤ Real.exp p) (_hVp : ∀ j, (V j : ℝ) ≤ Real.exp p)
        {X : Type uX} [Fintype X] [DecidableEq X] (_hXp : (Fintype.card X : ℝ) ≤ p),
        let ξ₀ := normalizedTupleNarrowWidth X (PrincipalTupleIndex B (layerSamplerDegree I n))
          selection M p Etarget
        let hξ := normalizedTupleNarrowWidth_pos X (PrincipalTupleIndex B (layerSamplerDegree I n))
          selection M p Etarget
        let W : ℝ := Fintype.card (LayerSamplerVariables G I n B) * (S.value : ℝ)
        let hW : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        let Pmass := allocatedUnifiedSamplingBudget m dim A P p Etarget
        ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
        (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
        (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
        {Rrank τ : ℝ} (hτ : 0 < τ),
        let δ := normalizedTupleRadius X selection M p Etarget W
        let mesh := δ / 4
        ∀ (_hτp : 1 / τ ≤ Real.exp p) (_hstrideT : ∀ t, (stride t : ℝ) ≤ Real.exp T)
        (_hsize : ∀ t, Real.exp ((p + Etarget + T + a) ^ a) ≤ (N t : ℝ))
        (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (poly j))
        (_hRank : Real.exp ((p + Etarget + T + a) ^ a) ≤ Rrank)
        (base : X → ℤ)
        (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
        (_hcells : cells.Nonempty) (bases : Finset (X → ℤ)) (_hbases : bases.Nonempty)
        (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (_htest : ∀ v, ‖test v‖ ≤ 1)
        {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
        (bW : ∀ j, Basis (Kcov j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))),
        let widths := narrowTrimmedSpatialWidths (G := G)
          (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ₀ N
        let baseDensity := fun (a : X → ℤ) z => density (affineSampleCoefficientTorus U
          (fun j => translate (fun t => (a t : ℝ)) (poly j))
          (fun j => coefficients_translate_mem (U j) (fun t => (a t : ℝ)) (poly j) (hmem j))
          (fun k t => (z (k, t) : ℝ)))
        let Z := selectedJointDensityMass bases stride cells widths baseDensity
        ∃ (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z),
        (|Z - 1| ≤ Real.exp (-Pmass) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
          0 < Z ∧ Z⁻¹ ≤ 2) ∧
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
        ‖allocatedRefinedTupleDifference B U b hR hσ S x rows X hM selection hx modulus s hA
          stride reference residue hb o bW d g N hN hW hτ hξ mesh base cells hmass
          (physicalCubeEuclideanSample U d poly hmem) test Z‖ ≤ Real.exp (-Etarget)
      )

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedChosenScaleTupleComparison (m dim : ℕ) :
    allocatedChosenScaleTupleStatement m dim := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedBudgetedTupleComparison m dim
  obtain ⟨a, ha, hcut⟩ := exists_allocatedChosenThreshold_bound m A Amass
  unfold allocatedChosenScaleTupleStatement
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
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hdata⟩ :=
    hconstruct hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, ?_⟩
  intro hCp hVp X _ _ hXp ξ₀ hξ W hW Pmass poly hpoly hmem N stride hs Rrank τ hτ
    δ mesh hτp hstrideT hsize hrank hRank base cells hcells bases hbases test htest Kcov _ bW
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
    ((Real.exp_le_exp.mpr hNS).trans hRank) hbudget base cells hcells bases hbases test htest bW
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

theorem allocatedChosenScaleTupleComparison_withProjection (m dim : ℕ) :
    allocatedChosenScaleTupleStatement m dim true := by
  obtain ⟨A, Amass, hA, hAmass, hactual⟩ := allocatedBudgetedTupleComparison_withProjection m dim
  obtain ⟨a, ha, hcut⟩ := exists_allocatedChosenThreshold_bound m A Amass
  unfold allocatedChosenScaleTupleStatement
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
    δ mesh hτp hstrideT hsize hrank hRank base cells hcells bases hbases test htest Kcov _ bW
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
    ((Real.exp_le_exp.mpr hNS).trans hRank) hbudget base cells hcells bases hbases test htest bW
    hPc (hPcP.trans hPerr) hT (hMp.trans (Real.exp_le_exp.mpr hpPc))
    (fun j => (hRup j).trans (Real.exp_le_exp.mpr hpPc))
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hpPc))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hpPc)) hcountc hstrideT hlarge

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedGridlessWindowMajorant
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
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "longScale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)
local notation "covolumes" => (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ^ Fintype.card (O j))

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter

omit [Fintype α] in
theorem allocatedGridlessWindow_le_probability_majorant
    (selected : {a // allocatedGridAxis (I := I) U b S.value a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, PMF (CoefficientJetAxisRow O a.val))
    (hW : ∀ a, selected a → (W a).Nonempty)
    (f : AllocatedLongJetRows B U b S O → ℝ)
    (E : ℝ) (hE : 0 ≤ E) (δ A : ℝ≥0)
    (hbudget : E * (∏ a : {a // allocatedGridAxis (I := I) U b S.value a},
      if selected a then ((W a).card : ℝ) else 1) ≤ δ)
    (hF : ∀ z (r : ∀ j, O j → Q j → ZMod d),
      coefficientDeckJetDensity root dirs rows d r * |f z| ≤ (A : ℝ) / longScale)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (y : EuclideanJetLayers U O) :
    E * |allocatedChartGridMultiplier B U b S O hb o bW d
        (allocatedGridWindowWeight B U b S O selected W p) y *
      allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y| ≤
      allocatedProbabilityMajorant B U b S o
        (allocatedGridWindowPMF B U b S O selected W p hW) δ A d y := by
  let weight := allocatedGridWindowWeight B U b S O selected W p
  let raw := fun z : MixedCoveredJetSource I O Q n d =>
    weight ((coefficientJetAxisSplit O I n grid z.1).1) *
      (E * A / longScale) / coveredJetArrayScale (O := O) U
  have hc := coveredJetArrayScale_pos (O := O) U
  have hraw : E * |allocatedChartGridMultiplier B U b S O hb o bW d weight y *
      allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y| ≤
      restrictedChartDensity chart region 1 raw y := by
    by_cases hy : y ∈ chart '' region
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [allocatedChartGridMultiplier_apply B U b S O hb o bW d weight z hz,
        allocatedGridlessCoveredProfile,
        restrictedChartDensity_apply chart region 1 _
          (mixedCoveredJetChart_injOn U o b hb bW d quarter
            (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
        restrictedChartDensity_apply chart region 1 raw
          (mixedCoveredJetChart_injOn U o b hb bW d quarter
            (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
        one_mul, one_mul]
      have hw := allocatedGridWindowWeight_nonneg B U b S O selected W p
        ((coefficientJetAxisSplit O I n grid z.1).1)
      have hd := coefficientDeckJetDensity_nonneg root dirs rows d z.2
      rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_div, abs_of_nonneg hd, abs_of_pos hc]
      calc
        _ = (E * weight ((coefficientJetAxisSplit O I n grid z.1).1)) *
            (coefficientDeckJetDensity root dirs rows d z.2 *
              |f ((coefficientJetAxisSplit O I n grid z.1).2)|) / coveredJetArrayScale (O := O) U := by ring
        _ ≤ (E * weight ((coefficientJetAxisSplit O I n grid z.1).1)) *
            ((A : ℝ) / longScale) / coveredJetArrayScale (O := O) U :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hF _ _) (mul_nonneg hE hw)) hc.le
        _ = raw z := by dsimp only [raw]; ring
    · rw [allocatedGridlessCoveredProfile,
        restrictedChartDensity_zero chart region 1 _ hy,
        restrictedChartDensity_zero chart region 1 raw hy, mul_zero, abs_zero, mul_zero]
  exact hraw.trans
    (allocatedGridWindowQuarter_le_majorant B U b S o p hb bW d
      selected W hW E δ A hbudget C V hC hV y)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedPhysicalGridMask
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]
variable (T : Fin m → ℝ)

noncomputable def allocatedPhysicalGridCondition
    (z : AllocatedFrozenJetRows B U b S O) : Prop :=
  ∀ (j : Fin m) (i : Fin (n j)) (hg : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (t : O j), |(z ⟨⟨j, Sum.inr i⟩, hg⟩ t : ℝ) / basisAxisScale (b j) i| ≤ T j * R j

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

noncomputable def allocatedPhysicalGridMask (y : EuclideanJetLayers U O) : ℂ :=
  allocatedComplexGridMultiplier B U b S O hb o bW d
    (fun z => if allocatedPhysicalGridCondition B U b S O T z then 1 else 0) y

omit [∀ j, Fintype (O j)] in
theorem allocatedPhysicalGridMask_apply (z : MixedCoveredJetSource I O Q n d) (hz : z ∈ region) :
    allocatedPhysicalGridMask B U b S O T hb o bW d (chart z) =
      if allocatedPhysicalGridCondition B U b S O T ((split z.1).1) then 1 else 0 :=
  allocatedComplexGridMultiplier_apply B U b S O hb o bW d _ z hz

omit [∀ j, Fintype (O j)] in
theorem allocatedPhysicalGridMask_zero (y : EuclideanJetLayers U O) (hy : y ∉ chart '' region) :
    allocatedPhysicalGridMask B U b S O T hb o bW d y = 0 :=
  allocatedComplexGridMultiplier_zero B U b S O hb o bW d _ y hy

omit [∀ j, Fintype (O j)] in
theorem allocatedPhysicalGridMask_norm (y : EuclideanJetLayers U O) :
    ‖allocatedPhysicalGridMask B U b S O T hb o bW d y‖ ≤ 1 := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedPhysicalGridMask_apply B U b S O T hb o bW d z hz]
    split_ifs <;> norm_num
  · rw [allocatedPhysicalGridMask_zero B U b S O T hb o bW d y hy]
    norm_num

theorem allocatedPhysicalGridMask_measurable :
    Measurable (allocatedPhysicalGridMask B U b S O T hb o bW d) := by
  apply allocatedComplexGridMultiplier_measurable
  exact measurable_of_countable _

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [∀ j, DecidableEq (O j)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (hT : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
include hT in
theorem allocatedPhysicalGridMask_fixes_source (hσ1 : ∀ j, σ j ≤ 1)
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (q : ℕ) (f : ((Σ a : {a // ¬grid a}, O a.val.1) → ℝ) → ℝ)
    (y : EuclideanJetLayers U O) :
    allocatedPhysicalGridMask B U b S O T hb o bW d y *
        (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f y : ℂ) =
      (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f y : ℂ) := by
  rw [allocatedWholeMaskedCoveredProfile_grid_multiplier B U b hR hσ S x rows hb o bW d y₀ q f]
  dsimp only
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedPhysicalGridMask_apply B U b S O T hb o bW d z hz,
      allocatedChartGridMultiplier_apply B U b S O hb o bW d _ z hz]
    by_cases hc : allocatedPhysicalGridCondition B U b S O T ((split z.1).1)
    · rw [ite_eq_left hc, one_mul]
    · have hzero : allocatedGridJetDensity B U b hR hσ S x
          (principalAxisRestrict grid y₀) (principalAxisRestrict (fun a => ¬grid a) y₀) rows
          ((split z.1).1) = 0 := by
        by_contra hne
        apply hc
        intro j i hg t
        exact (allocatedGridJetDensity_scaled_support_bound B U b hR hσ S x
          (principalAxisRestrict grid y₀) (principalAxisRestrict (fun a => ¬grid a) y₀)
          rows z.1 hne j (hσ1 j) i hg t).trans
          (mul_le_mul_of_nonneg_right (hT j) (hR j).le)
      rw [hzero, zero_mul, Complex.ofReal_zero, mul_zero]
  · rw [allocatedChartGridMultiplier, restrictedChartDensity_zero _ _ _ _ hy,
      zero_mul, Complex.ofReal_zero, mul_zero]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedIdealScalePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem allocatedPhysicalIdealLengthEnvelope_mono (m : ℕ)
    {D p e w E D' p' e' w' E' : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hDD : D ≤ D') (hpp : p ≤ p') (hee : e ≤ e') (hww : w ≤ w') (hEE : E ≤ E') :
    allocatedPhysicalIdealLengthEnvelope m D p e w E ≤
      allocatedPhysicalIdealLengthEnvelope m D' p' e' w' E' := by
  have hD' := hD.trans hDD
  have hp' := hp.trans hpp
  have he' := he.trans hee
  have hw' := hw.trans hww
  have ho := kernelOutputEnvelope_mono hD (show 0 ≤ 4 * (p + 8) by positivity)
    hDD (show 4 * (p + 8) ≤ 4 * (p' + 8) by linarith)
  have hd : allocatedDensityEnvelope m D p ≤ allocatedDensityEnvelope m D' p' := by
    unfold allocatedDensityEnvelope
    gcongr
  have hd0 := allocatedDensityEnvelope_nonneg m hD hp
  have hs : allocatedSupportEnvelope m D p ≤ allocatedSupportEnvelope m D' p' := by
    unfold allocatedSupportEnvelope
    gcongr
  have hs0 := allocatedSupportEnvelope_nonneg m hD hp
  have ht : allocatedTestEnvelope m D p (E + 3) ≤ allocatedTestEnvelope m D' p' (E' + 3) := by
    unfold allocatedTestEnvelope
    gcongr
  have hlength := allocatedJointLengthEnvelope_mono m hD hp hDD hpp ht
  have hg : allocatedIdealGridEnvelope m D p e ≤ allocatedIdealGridEnvelope m D' p' e' := by
    unfold allocatedIdealGridEnvelope allocatedIdealRadiusEnvelope
      allocatedProxyLipEnvelope allocatedIdealLipEnvelope
    gcongr
  have hg0 := allocatedIdealGridEnvelope_nonneg m hD hp he
  have hmesh : allocatedIdealMeshEnvelope m D p e ≤ allocatedIdealMeshEnvelope m D' p' e' := by
    unfold allocatedIdealMeshEnvelope
    gcongr
  unfold allocatedPhysicalIdealLengthEnvelope allocatedTestLengthEnvelope
  gcongr

theorem allocatedIdealScaleLog_mono (m : ℕ) {D p e w E D' p' e' w' E' : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (he : 0 ≤ e) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hDD : D ≤ D') (hpp : p ≤ p') (hee : e ≤ e') (hww : w ≤ w') (hEE : E ≤ E') :
    allocatedIdealScaleLog m D p e w E ≤ allocatedIdealScaleLog m D' p' e' w' E' := by
  have hlength := allocatedPhysicalIdealLengthEnvelope_mono m hD hp he hw hDD hpp hee hww hEE
  have hQ : allocatedIdealScaleInput m D p e w E ≤ allocatedIdealScaleInput m D' p' e' w' E' := by
    unfold allocatedIdealScaleInput
    gcongr
  have hQ0 := (allocatedIdealScaleInput_bounds m hD hp he hw hE).2.1
  dsimp only [allocatedIdealScaleLog]
  gcongr

theorem exists_allocatedIdealScaleLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ {D p e w E : ℝ},
      0 ≤ D → 0 ≤ p → 0 ≤ e → 0 ≤ w → 0 ≤ E →
      allocatedIdealScaleLog m D p e w E ≤ (D + p + e + w + E + a) ^ a := by
  let poly : Polynomial ℕ := allocatedIdealScaleLog m
    Polynomial.X Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro D p e w E hD hp he hw hE
  have hmono := allocatedIdealScaleLog_mono m hD hp he hw hE
    (show D ≤ D + p + e + w + E by linarith)
    (show p ≤ D + p + e + w + E by linarith)
    (show e ≤ D + p + e + w + E by linarith)
    (show w ≤ D + p + e + w + E by linarith)
    (show E ≤ D + p + e + w + E by linarith)
  apply hmono.trans
  simpa [poly, allocatedIdealScaleLog, allocatedIdealScaleInput,
    allocatedPhysicalIdealLengthEnvelope, allocatedTestLengthEnvelope,
    allocatedJointLengthEnvelope, allocatedTestEnvelope, allocatedFrontEnvelope,
    allocatedAccuracyEnvelope, allocatedTupleEnvelope, allocatedKernelEnvelope,
    allocatedIdealMeshEnvelope, allocatedIdealGridEnvelope, allocatedIdealRadiusEnvelope,
    allocatedProxyLipEnvelope, allocatedIdealLipEnvelope, allocatedSupportEnvelope,
    allocatedDensityEnvelope, kernelOutputEnvelope, kernelGeometryEnvelope,
    kernelInverseEnvelope, Polynomial.eval₂_pow] using hbound (D + p + e + w + E) (by positivity)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NormalizedTupleLargerBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem normalizedTuple_log_mono (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G)
    {p E l P F L : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l)
    (hpP : p ≤ P) (hEF : E ≤ F) (hlL : l ≤ L) :
    normalizedTupleWidthLog N s p E ≤ normalizedTupleWidthLog N s P F ∧
      normalizedTupleSideLog X N s p E l ≤ normalizedTupleSideLog X N s P F L := by
  have hP := hp.trans hpP
  have hF := hE.trans hEF
  have hL := hl.trans hlL
  constructor
  · dsimp only [normalizedTupleWidthLog, anisotropicTupleEarlyBudget, spatialTupleToleranceLog,
      spatialDisplacementLog, spatialProfileLog, anisotropicSpatialCapLog, coefficientErrorVolumeLog]
    gcongr
  · dsimp only [normalizedTupleSideLog, normalizedTupleLateBudget, normalizedTupleWidthLog,
      anisotropicTupleEarlyBudget, spatialTupleToleranceLog, spatialDiscretizationLog,
      anisotropicSpatialMeshLog, spatialDisplacementLog, spatialProfileLog,
      anisotropicSpatialCapLog, coefficientErrorVolumeLog]
    gcongr

theorem normalizedTuple_log_envelopes_of_le (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (s : Fin q ↪ G)
    {p E l P : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l) (hpP : p ≤ P)
    (hq : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ P)
    (hG : (Fintype.card G : ℝ) ≤ P) (hN : (Fintype.card N : ℝ) ≤ P)
    (hX : (Fintype.card X : ℝ) ≤ P) :
    normalizedTupleWidthLog N s p E ≤ tupleWidthLogEnvelope P E ∧
      normalizedTupleSideLog X N s p E l ≤ tupleSideLogEnvelope P E l := by
  obtain ⟨hwidth, hside⟩ := normalizedTuple_log_mono X N s hp hE hl hpP le_rfl le_rfl
  obtain ⟨hwidth', hside'⟩ := normalizedTuple_log_envelopes X N s (hp.trans hpP) hE hl hq hG hN hX
  exact ⟨hwidth.trans hwidth', hside.trans hside'⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedReference
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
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

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  sides (allocatedPrincipalSides_pos B U b S)

noncomputable def allocatedSupportedWholeReference (modulus : ℕ) :
    (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus) → fullTuple :=
  (whole).supportedFiberReference (principalResidueLabel modulus)

theorem allocatedSupportedWholeReference_label (modulus : ℕ) (y : fullTuple)
    (hy : (whole).weight y ≠ 0) :
    principalResidueLabel modulus (allocatedSupportedWholeReference B U b S modulus
      (principalResidueLabel modulus y)) = principalResidueLabel modulus y :=
  (whole).supportedFiberReference_label (principalResidueLabel modulus) y hy

theorem allocatedSupportedWholeReference_weight (modulus : ℕ)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus) :
    (whole).weight (allocatedSupportedWholeReference B U b S modulus r) ≠ 0 :=
  (whole).supportedFiberReference_weight (principalResidueLabel modulus) r

end Erdos3.VectorPolynomial

end

end OAI
end

