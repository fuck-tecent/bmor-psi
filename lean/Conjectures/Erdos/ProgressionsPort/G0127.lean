import Conjectures.Erdos.ProgressionsPort.G0125

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedIdealReferenceInsertion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_profile_sum_sub {T : Type*} [Fintype T]
    (a : T → ℂ) (f g : T → ℝ) :
    ‖(∑ t, a t * (f t : ℂ)) - ∑ t, a t * (g t : ℂ)‖ ≤
      ∑ t, ‖a t‖ * |f t - g t| := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t _
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_nested_profile_reference_sub {Ω R T : Type*}
    [Fintype Ω] [Fintype R] [Fintype T]
    (p : FiniteProbabilityWeights Ω) (q : FiniteProbabilityWeights R)
    (a : Ω → R → T → ℂ) (f g : Ω → R → T → ℝ)
    {E Z : ℝ} (hZ : 0 < Z)
    (he : ∀ u r, (∑ t, ‖a u r t‖ * |f u r t - g u r t|) ≤ E) :
    ‖p.complexMean (fun u => q.complexMean (fun r => ∑ t, a u r t * (f u r t : ℂ))) / (Z : ℂ) -
      p.complexMean (fun u => q.complexMean (fun r => ∑ t, a u r t * (g u r t : ℂ))) / (Z : ℂ)‖ ≤ E / Z := by
  have hi (u) : ‖q.complexMean (fun r => ∑ t, a u r t * (f u r t : ℂ)) -
      q.complexMean (fun r => ∑ t, a u r t * (g u r t : ℂ))‖ ≤ E := by
    exact (q.norm_complexMean_sub_le _ _ (fun _ => E)
      (fun r _ => (norm_profile_sum_sub (a u r) (f u r) (g u r)).trans (he u r))).trans_eq (q.mean_const E)
  have ho := (p.norm_complexMean_sub_le _ _ (fun _ => E) (fun u _ => hi u)).trans_eq (p.mean_const E)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  exact div_le_div_of_nonneg_right ho hZ.le

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

omit [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
  [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
  [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
  [NeZero modulus] [NeZero (residueRefinedPeriod modulus q)]
  [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedRefinedReferenceProfile_as_covered
    (u : PrincipalAxisTuples (α := Fin dim) grid sides)
    (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) :
    allocatedRefinedReferenceProfile B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d u r =
      allocatedCoveredProfileDensity B U b hR hσ S x u (reference u r) rows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (allocatedLongProfileDensity B U b S x rows modulus (residue u r)
          (allocatedContinuousLongJetProxy B U b S x u rows s hA)) := by
  simp only [allocatedRefinedReferenceProfile, allocatedCoveredProfileDensity, allocatedLongProfileDensity_proxy]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

local notation "frozenTuple" => PrincipalAxisTuples (α := Fin dim) grid sides
local notation "label" => (PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a))
  (fun a => layerSamplerDegree I n (Subtype.val a)) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q))
local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

noncomputable def allocatedRefinedProfileCoefficient (u : frozenTuple) (r : label)
    (t : cells × window) : ℂ :=
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i
  (selectedResidueCellWeight q cells V t.1 : ℂ) *
    (allocatedRefinedSpatialKernel (τ := τ) B U b S x X hM selection hx modulus q reference N hW mesh u r t.2.val / (A : ℂ)) *
    test (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val)

noncomputable def allocatedRefinedCoveredReference
    (profile : frozenTuple → label → EuclideanJetLayers U O → ℝ) : ℂ :=
  (frozen).complexMean (fun u =>
    ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).complexMean (fun r =>
      ∑ t : cells × window,
        allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
          reference N hW mesh base cells test u r t *
        (profile u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val)) : ℂ))) /
    (Z : ℂ)

noncomputable def allocatedRefinedCoveredError
    (f g : frozenTuple → label → EuclideanJetLayers U O → ℝ) (u : frozenTuple) (r : label) : ℝ :=
  ∑ t : cells × window,
    ‖allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
      reference N hW mesh base cells test u r t‖ *
    |f u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val)) -
      g u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val))|

theorem allocatedRefinedTupleReference_as_coveredReference :
    allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
      B U b hR hσ S x rows X hM selection hx modulus s hA q reference residue hb o bW d
      N hW mesh base cells point test Z =
    allocatedRefinedCoveredReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
      (allocatedRefinedReferenceProfile B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d) := by
  rfl

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedCoveredReference_error
    (f g : frozenTuple → label → EuclideanJetLayers U O → ℝ) {E : ℝ}
    (hZ : 0 < Z)
    (he : ∀ u r, allocatedRefinedCoveredError (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test f g u r ≤ E) :
    ‖allocatedRefinedCoveredReference (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z f -
      allocatedRefinedCoveredReference (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z g‖ ≤ E / Z := by
  exact norm_nested_profile_reference_sub _ _ _ _ _ hZ he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

noncomputable def allocatedRefinedIdealProfile (δ : ℝ≥0) :=
  fun u r => allocatedCoveredProfileDensity B U b hR hσ S x u (reference u r) rows hb o bW d
    (fun j _ => standardLatticeClosedQuarterBox (J j))
    (allocatedLongProfileDensity B U b S x rows modulus (residue u r)
      (physicalActiveProfileIdeal (G := G) (B := B) (G × Option (Fin dim)) (layerSamplerDegree I n)
        grid (fun a => rows a.val.1) (fun a => R a.1) (fun a => hR a.1) δ))

noncomputable def allocatedRefinedIdealReference (δ : ℝ≥0) : ℂ :=
  allocatedRefinedCoveredReference (τ := τ) (ξ := ξ)
    B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
    (allocatedRefinedIdealProfile B U b hR hσ S x rows X modulus q reference residue hb o bW d δ)

theorem allocatedRefinedTupleReference_ideal_error (δ : ℝ≥0) {E : ℝ} (hZ : 0 < Z)
    (he : ∀ u r, allocatedRefinedCoveredError (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test
      (allocatedRefinedReferenceProfile B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d)
      (allocatedRefinedIdealProfile B U b hR hσ S x rows X modulus q reference residue hb o bW d δ) u r ≤ E) :
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus s hA q reference residue hb o bW d
        N hW mesh base cells point test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
        N hW mesh base cells point test Z δ‖ ≤ E / Z := by
  rw [allocatedRefinedTupleReference_as_coveredReference]
  exact allocatedRefinedCoveredReference_error B U b S x X hM selection hx modulus q reference
    N hW mesh base cells point test Z _ _ hZ he

theorem allocatedRefinedTupleReference_ideal_exp_error (δ : ℝ≥0)
    {P E Fsp Merr δf ε : ℝ}
    (hFsp0 : 0 ≤ Fsp) (hFsp : Fsp ≤ Real.exp (coefficientErrorSpatialLog P))
    (hMerr : Merr ≤ profileReferenceAccuracy P E)
    (hδf : δf ≤ profileReferenceAccuracy P E) (hε : ε ≤ profileReferenceAccuracy P E)
    (hZ : 1 / 2 ≤ Z)
    (he : ∀ u r, allocatedRefinedCoveredError (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test
      (allocatedRefinedReferenceProfile B U b hR hσ S x rows X modulus s hA q reference residue hb o bW d)
      (allocatedRefinedIdealProfile B U b hR hσ S x rows X modulus q reference residue hb o bW d δ) u r ≤
        Fsp * (Merr + 2 * δf + ε)) :
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus s hA q reference residue hb o bW d
        N hW mesh base cells point test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
        N hW mesh base cells point test Z δ‖ ≤ Real.exp (-E) := by
  have hZ0 : 0 < Z := by linarith
  exact (allocatedRefinedTupleReference_ideal_error B U b hR hσ S x rows X hM selection hx modulus
    s hA q reference residue hb o bW d N hW mesh base cells point test Z δ hZ0 he).trans
    (profileReferenceAccuracy_normalized_error hFsp0 hFsp hMerr hδf hε hZ)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable (m dim : ℕ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

theorem exists_allocated_reference_profile_window_bound :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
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
    (modulus : ℕ) [NeZero modulus]
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    (_hperiodSp : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    {P Rrank ε : ℝ} (_hP : 0 ≤ P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (_hτP : 1 / τ ≤ Real.exp P) (_hstride : ∀ t, (q t : ℝ) ≤ Real.exp P)
    (_hε : 0 < ε) (_hεP : 1 / ε ≤ Real.exp P)
    (_hsize : ∀ t, Real.exp ((P + K) ^ K) ≤ (N t : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j))
    (_hRank : Real.exp ((P + K) ^ K) ≤ Rrank)
    (spatialMesh : ℝ) (_hspatialMesh : 0 < spatialMesh)
    (Cm : ℝ≥0) (_hCm : 1 ≤ (Cm : ℝ))
    (_hmasks : ∀ u r j z, 0 ≤ allocatedIntegerKernelMask B U b S x jetRows j modulus (residue u r j) z ∧
      allocatedIntegerKernelMask B U b S x jetRows j modulus (residue u r j) z ≤ Cm)
    (profile₁ profile₂ : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
      (allocatedPrincipalSides B U b S) →
      ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets a.val.1) → ℝ) → ℝ)
    (Cf Cg Kf Kg : ℝ≥0)
    (_hf : ∀ u, LipschitzWith Kf (profile₁ u)) (_hg : ∀ u, LipschitzWith Kg (profile₂ u))
    (_hfb : ∀ u z, |profile₁ u z| ≤ Cf) (_hgb : ∀ u z, |profile₂ u z| ≤ Cg)
    {δf L : ℝ} (_hδf : 0 < δf) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex jets J) : ℝ) ≤ L) (_hδL : δf⁻¹ ≤ Real.exp L),
    let A := Real.toNNReal (coefficientDeckPeriodCap jets Q modulus) * Cm ^ Fintype.card (LayerSamplerAxis I n)
    (allocatedProfileErrorLip B U b S (O := jets) A Cf Cg Kf Kg C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedProfileErrorCap B U b S (O := jets) A Cf Cg V ≤ Real.exp P →
    (∀ u, Integrable (allocatedUnmaskedLongProfileDensity B U b S (fun z => |profile₁ u z - profile₂ u z|))
      (allocatedLongJetReference B U b S jets)) →
    ∀ Merr : ℝ,
    (∀ u, (A : ℝ) * (∫ z, allocatedUnmaskedLongProfileDensity B U b S (fun v => |profile₁ u v - profile₂ u v|) z
      ∂allocatedLongJetReference B U b S jets) ≤ Merr) →
    let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
      (((1 + W) / S.value) ^ dim) ^ Fintype.card X
    let Csp := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (Mk : ℝ))) ^ Fintype.card X
    ∀ test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ, (∀ w, ‖test w‖ ≤ 1) → ∀ u r,
    allocatedRefinedCoveredError (τ := τ) (ξ := ξ)
      B U b S x X hMk selection hx modulus q reference N _hW spatialMesh base cells
      (physicalCubeEuclideanSample U d p hm) test
      (fun u r => allocatedCoveredProfileDensity B U b hR hσ S x u (reference u r) jetRows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (allocatedLongProfileDensity B U b S x jetRows modulus (residue u r) (profile₁ u)))
      (fun u r => allocatedCoveredProfileDensity B U b hR hσ S x u (reference u r) jetRows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (allocatedLongProfileDensity B U b S x jetRows modulus (residue u r) (profile₂ u))) u r ≤
      Csp * (Vsp * (Merr + 2 * δf + ε)) := by
  obtain ⟨K, hK, htail⟩ := exists_allocated_weighted_profile_error m dim
  refine ⟨K, hK, ?_⟩
  intro G _ _ I _ n B _ J _ U b R σ hR hσ S x Mk hMk selection hx _ hb o Q _ bW d _ C V hC hV ν _ _
    modulus _ hperiod hperiodSp X _ _ q hq reference residue N hN W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift
    hbudget base cells hmass p hp hm P Rrank ε hP hX hdim hτP hstride hε hεP hsize hrank hRank
    spatialMesh hspatialMesh Cm hCm hmasks profile₁ profile₂ Cf Cg Kf Kg hf hg hfb hgb
    δf L hδf hL hamb hδL A hLip hfreqP hcoeffP hi Merr hMerr Vsp Csp test htest u r
  let _ := coefficientTorus_compact_of_lattice (K := Fin dim) U
  let _ : MeasurableSpace (CoefficientTorus (K := Fin dim) U) := borel _
  let _ : BorelSpace (CoefficientTorus (K := Fin dim) U) := ⟨rfl⟩
  let H := trimmedSpatialRootScale τ N q
  let T := trimmedSpatialSlopeScale W τ N q
  let Vs := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let y := principalAxisJoin (allocatedGridAxis (I := I) U b S.value) u (reference u r)
  have hgeo (t : X) := allocatedNarrow_reference_jet_geometry B U b S (fun _ => 0) x y N q hN hq
    hW hτ hξ1 hρ hsizeSp hρ8 hρshift t
  have hH (t) : 0 < H t := (hgeo t).1
  have hT (t) : 0 < T t := (trimmedSpatial_scales_pos hW hτ N q t (hN t) (hq t)).2
  have hCsp : 0 ≤ Csp := pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (anisotropicSpatialDensityCap_nonneg selection (by positivity))) _
  have hsp : ∀ w ∈ spatialWindow H 4,
      ‖allocatedRefinedSpatialKernel (τ := τ) B U b S x X hMk selection hx modulus q reference N hW spatialMesh u r w‖ ≤ Csp :=
    allocatedReferenceSpatialProxy_bound B U b S x y hMk selection hx modulus hperiodSp H hH hW hbudget hspatialMesh
  have h := htail hP hX hdim U (probabilityAddHaar _) ν p hp hm d q hq
    (Real.exp_pos P).le le_rfl hτ hε hτP hεP hstride (fun t => (N t : ℝ)) hsize hrank hRank
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y) (allocatedPhysicalCubeDirections B U b S x y)
    base cells Vs (narrowTrimmedSpatialWidths_pos hW hτ hξ N hN) hmass H T hH hT
    (Nat.cast_pos.mpr S.positive) (trimmedSpatial_scale_ratio hW N q)
    (fun t => (hgeo t).2.1) (fun t => (hgeo t).2.2.1) (fun t => (hgeo t).2.2.2)
    (allocatedRefinedSpatialKernel (τ := τ) B U b S x X hMk selection hx modulus q reference N hW spatialMesh u r)
    hCsp hsp test htest
    B b S o hR hσ x u (reference u r) jetRows hb bW modulus hperiod modulus (residue u r)
    Cm hCm (hmasks u r) (profile₁ u) (profile₂ u) (hf u) (hg u) (hfb u) (hgb u)
    C V hC hV hδf hL hamb hδL hLip hfreqP hcoeffP (hi u) Merr (hMerr u)
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

local notation "frozenTuple" => PrincipalAxisTuples (α := Fin dim) grid sides
local notation "label" => (PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a))
  (fun a => layerSamplerDegree I n (Subtype.val a)) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q))
local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

noncomputable def allocatedRefinedComplexReference
    (profile : frozenTuple → label → EuclideanJetLayers U O → ℂ) : ℂ :=
  (frozen).complexMean (fun u =>
    ((long).fiberLaw (principalResidueLabel (residueRefinedPeriod modulus q))).complexMean (fun r =>
      ∑ t : cells × window,
        allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
          reference N hW mesh base cells test u r t *
        profile u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val)))) /
    (Z : ℂ)

noncomputable def allocatedRefinedComplexError
    (f g : frozenTuple → label → EuclideanJetLayers U O → ℂ) (u : frozenTuple) (r : label) : ℝ :=
  ∑ t : cells × window,
    ‖allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
      reference N hW mesh base cells test u r t‖ *
    ‖f u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val)) -
      g u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val))‖

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedComplexReference_real
    (f : frozenTuple → label → EuclideanJetLayers U O → ℝ) :
    allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
      (fun u r y => (f u r y : ℂ)) =
    allocatedRefinedCoveredReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z f := rfl

omit [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedIdealReference_as_complex (δ : ℝ≥0) :
    allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
      B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
      N hW mesh base cells point test Z δ =
    allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
      (fun u r y => (allocatedRefinedIdealProfile B U b hR hσ S x rows X modulus q reference residue hb o bW d δ u r y : ℂ)) := rfl

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedComplexReference_error
    (f g : frozenTuple → label → EuclideanJetLayers U O → ℂ) {E : ℝ}
    (hZ : 0 < Z)
    (he : ∀ u r, allocatedRefinedComplexError (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test f g u r ≤ E) :
    ‖allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z f -
      allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z g‖ ≤ E / Z := by
  exact norm_nested_complex_profile_reference_sub _ _ _ _ _ hZ he

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedComplexReference_sum {T : Type*} [Fintype T]
    (c : T → ℂ) (F : T → frozenTuple → label → EuclideanJetLayers U O → ℂ) :
    allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
      (fun u r y => ∑ i, c i * F i u r y) =
    ∑ i, c i * allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z (F i) := by
  have hsum (u : frozenTuple) (r : label) :
      (∑ t : cells × window,
        allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
          reference N hW mesh base cells test u r t *
          ∑ i, c i * F i u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val))) =
      ∑ i, c i * ∑ t : cells × window,
        allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
          reference N hW mesh base cells test u r t *
          F i u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp only [allocatedRefinedComplexReference, hsum, finiteComplexMean_sum,
    finiteComplexMean_const_mul, Finset.sum_div, mul_div_assoc]

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedComplexReference_pointwise_error
    (f g : frozenTuple → label → EuclideanJetLayers U O → ℂ)
    (envelope : frozenTuple → label → EuclideanJetLayers U O → ℝ)
    {ε mass : ℝ} (hε : 0 ≤ ε) (hZ : 0 < Z)
    (hpoint : ∀ u r y, ‖f u r y - g u r y‖ ≤ ε * envelope u r y)
    (hmass : ∀ u r, (∑ t : cells × window,
      ‖allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
        reference N hW mesh base cells test u r t‖ *
      envelope u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val))) ≤ mass) :
    ‖allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z f -
      allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z g‖ ≤ (ε * mass) / Z := by
  apply allocatedRefinedComplexReference_error B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z f g hZ
  intro u r
  unfold allocatedRefinedComplexError
  calc
    _ ≤ ∑ t : cells × window,
      ‖allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
        reference N hW mesh base cells test u r t‖ *
      (ε * envelope u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val))) := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (hpoint u r _) (norm_nonneg _)
    _ = ε * ∑ t : cells × window,
      ‖allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
        reference N hW mesh base cells test u r t‖ *
      envelope u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmass u r) hε

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

local notation "frozenTuple" => PrincipalAxisTuples (α := Fin dim) grid sides
local notation "label" => (PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a))
  (fun a => layerSamplerDegree I n (Subtype.val a)) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q))
local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedComplexReference_const_mul
    (c : ℂ) (F : frozenTuple → label → EuclideanJetLayers U O → ℂ) :
    allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
      (fun u r y => c * F u r y) =
    c * allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z F := by
  simpa using allocatedRefinedComplexReference_sum (τ := τ) (ξ := ξ)
    B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
    (T := Unit) (fun _ => c) (fun _ => F)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

local notation "frozenTuple" => PrincipalAxisTuples (α := Fin dim) grid sides
local notation "label" => (PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a))
  (fun a => layerSamplerDegree I n (Subtype.val a)) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q))
local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

variable {T Y : Type*} [Fintype T]

omit [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedIdealReference_site_error
    (c : T → ℂ)
    (site : frozenTuple → label → EuclideanJetLayers U O → Finset (Fin dim) → Y)
    (factor : T → frozenTuple → label → Finset (Fin dim) → Y → ℂ)
    (envelope : frozenTuple → label → EuclideanJetLayers U O → ℝ)
    (δ : ℝ≥0) {ε mass : ℝ} (hε : 0 ≤ ε) (hZ : 0 < Z)
    (hpoint : ∀ u r y,
      ‖(allocatedRefinedIdealProfile B U b hR hσ S x rows X modulus q reference residue hb o bW d δ u r y : ℂ) -
        ∑ i : T, c i * ∏ v : Finset (Fin dim), factor i u r v (site u r y v)‖ ≤ ε * envelope u r y)
    (hmass : ∀ u r, (∑ t : cells × window,
      ‖allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
        reference N hW mesh base cells test u r t‖ *
      envelope u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val))) ≤ mass) :
    ‖allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
        N hW mesh base cells point test Z δ -
      ∑ i : T, c i * allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
        (fun u r y => ∏ v : Finset (Fin dim), factor i u r v (site u r y v))‖ ≤ (ε * mass) / Z := by
  rw [allocatedRefinedIdealReference_as_complex, ← allocatedRefinedComplexReference_sum]
  exact allocatedRefinedComplexReference_pointwise_error B U b S x X hM selection hx modulus q
    reference N hW mesh base cells point test Z _ _ envelope hε hZ hpoint hmass

theorem allocatedRefinedTupleReference_site_error
    (c : T → ℂ)
    (site : frozenTuple → label → EuclideanJetLayers U O → Finset (Fin dim) → Y)
    (factor : T → frozenTuple → label → Finset (Fin dim) → Y → ℂ)
    (envelope : frozenTuple → label → EuclideanJetLayers U O → ℝ)
    (δ : ℝ≥0) {ε mass E : ℝ} (hε : 0 ≤ ε) (hZ : 0 < Z)
    (hbefore : ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus s hA q reference residue hb o bW d
        N hW mesh base cells point test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
        N hW mesh base cells point test Z δ‖ ≤ E)
    (hpoint : ∀ u r y,
      ‖(allocatedRefinedIdealProfile B U b hR hσ S x rows X modulus q reference residue hb o bW d δ u r y : ℂ) -
        ∑ i : T, c i * ∏ v : Finset (Fin dim), factor i u r v (site u r y v)‖ ≤ ε * envelope u r y)
    (hmass : ∀ u r, (∑ t : cells × window,
      ‖allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
        reference N hW mesh base cells test u r t‖ *
      envelope u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val))) ≤ mass) :
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x rows X hM selection hx modulus s hA q reference residue hb o bW d
        N hW mesh base cells point test Z -
      ∑ i : T, c i * allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
        (fun u r y => ∏ v : Finset (Fin dim), factor i u r v (site u r y v))‖ ≤ E + (ε * mass) / Z := by
  have hafter := allocatedRefinedIdealReference_site_error B U b hR hσ S x rows X hM selection hx
    modulus q reference residue hb o bW d N hW mesh base cells point test Z c site factor envelope δ hε hZ hpoint hmass
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hbefore hafter)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedReferenceBufferMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "reference" => allocatedLongJetReference B U b S O
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := O) a)

theorem allocatedPhysicalProfile_integrable_mass (hR : ∀ j, 0 < R j)
    (hσ1 : ∀ j, σ j ≤ 1) (f : (output → ℝ) → ℝ) (hf : Measurable f)
    {T : ℝ} (hT : 0 ≤ T)
    (hb : ∀ v, 0 ≤ f v ∧ f v ≤ (∏ q : output, R q.1.val.1)⁻¹)
    (hs : ∀ v, f v ≠ 0 → ‖fun q : output => v q / R q.1.val.1‖ ≤ T) :
    Integrable (allocatedUnmaskedLongProfileDensity B U b S f) reference ∧
      (∫ z, allocatedUnmaskedLongProfileDensity B U b S f z ∂reference) ≤
        (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
  let box := allocatedPhysicalLongJetBox B U b S O T
  let Jv : ℝ := ∏ q : output, R q.1.val.1
  have hJv : 0 < Jv := Finset.prod_pos (fun q _ => hR q.1.val.1)
  have hscale : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  have hbox := allocatedPhysicalLongJetBox_measurable B U b S O T
  have hg : Integrable (box.indicator (fun _ => Jv⁻¹)) reference :=
    (integrableOn_const (allocatedPhysicalLongJetBox_measure_lt_top B U b S O T).ne).integrable_indicator hbox
  have hdom (z : AllocatedLongJetRows B U b S O) :
      f (allocatedLongJetRealCoordinates B U b S z) ≤ box.indicator (fun _ => Jv⁻¹) z := by
    by_cases hz : f (allocatedLongJetRealCoordinates B U b S z) = 0
    · rw [hz]
      exact Set.indicator_nonneg (fun _ _ => (inv_pos.mpr hJv).le) z
    · have hmem := allocatedPhysicalLongJetBox_of_normalizedCoordinates B U b S O hR hT z (hs _ hz)
      rw [Set.indicator_of_mem hmem]
      exact (hb _).2
  have hi : Integrable (fun z => f (allocatedLongJetRealCoordinates B U b S z)) reference := by
    apply hg.mono' (hf.comp (allocatedLongJetRealCoordinates_measurable B U b S)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by rw [Function.comp_apply, Real.norm_of_nonneg (hb _).1]; exact hdom z)
  refine ⟨hi.div_const scale, ?_⟩
  change (∫ z, f (allocatedLongJetRealCoordinates B U b S z) / scale ∂reference) ≤ _
  rw [integral_div]
  apply (div_le_iff₀ hscale).mpr
  calc
    _ ≤ ∫ z, box.indicator (fun _ => Jv⁻¹) z ∂reference := integral_mono hi hg hdom
    _ = Jv⁻¹ * (reference).real box := by
      rw [integral_indicator hbox, setIntegral_const, smul_eq_mul]
      ring
    _ ≤ Jv⁻¹ * ((2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) * Jv * scale) :=
      mul_le_mul_of_nonneg_left
        (allocatedPhysicalLongJetBox_measure_bound B U b S O hR hσ1 hT) (inv_nonneg.mpr hJv.le)
    _ = _ := by field_simp [hJv.ne']

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "invVolume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))⁻¹
local notation "radius" => idealSiteEnvelopeRadius α m

local notation "reference" => allocatedLongJetReference B U b S jets

theorem allocatedSiteBuffer_integrable_mass (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1) :
    Integrable (allocatedUnmaskedLongProfileDensity B U b S (allocatedSiteBuffer (α := α) B U b S)) reference ∧
      (∫ z, allocatedUnmaskedLongProfileDensity B U b S (allocatedSiteBuffer (α := α) B U b S) z ∂reference) ≤
        (4 * radius + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) := by
  have h := allocatedPhysicalProfile_integrable_mass (O := jets) B U b S hR hσ1 (T := 2 * radius)
    (allocatedSiteBuffer (α := α) B U b S) (allocatedSiteBuffer_measurable (α := α) B U b S)
    (mul_nonneg (by norm_num) (idealSiteEnvelopeRadius_pos α m).le)
    (allocatedSiteBuffer_range (α := α) B U b S hR) (allocatedSiteBuffer_support (α := α) B U b S)
  simpa only [show 2 * (2 * radius) + 1 = 4 * radius + 1 by ring] using h

theorem allocatedSiteBuffer_integral_le_exp (hR : ∀ j, 0 < R j) (hσ1 : ∀ j, σ j ≤ 1) :
    (∫ z, allocatedUnmaskedLongProfileDensity B U b S (allocatedSiteBuffer (α := α) B U b S) z ∂reference) ≤
      Real.exp ((Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) : ℝ) *
        (((m : ℝ) + 3) * Fintype.card α + 6)) :=
  (allocatedSiteBuffer_integrable_mass B U b S hR hσ1).2.trans
    (idealSiteBuffer_volume_le_exp α m _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable (m dim : ℕ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

theorem exists_allocated_reference_buffer_mass :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {D pNum Psp sLog : ℝ}
    (_hdims : AllocatedComparisonDimensions (G := G) B (Fin dim) jets D)
    (_hpNum : 0 ≤ pNum) (_hPsp : 0 ≤ Psp) (_hsLog : 0 ≤ sLog)
    (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp pNum) (_hSlog : (S.value : ℝ) ≤ Real.exp sLog)
    (_hσ1 : ∀ j, σ j ≤ 1) (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ D)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hMkPsp : (Mk : ℝ) ≤ Real.exp Psp) (_hqDim : dim ≤ m + 1)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hClog : ∀ j, (C j : ℝ) ≤ Real.exp pNum) (_hVlog : ∀ j, (V j : ℝ) ≤ Real.exp pNum)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (modulus : ℕ) [NeZero modulus]
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    (_hperiodSize : modulus ≤ Mk ^ (m + 1))
    (_hperiodSp : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    {P Rrank : ℝ} (_hP : 0 ≤ P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (_hτP : 1 / τ ≤ Real.exp P) (_hstride : ∀ t, (q t : ℝ) ≤ Real.exp P)
    (_hsize : ∀ t, Real.exp ((P + K) ^ K) ≤ (N t : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j))
    (_hRank : Real.exp ((P + K) ^ K) ≤ Rrank)
    (spatialMesh : ℝ) (_hspatialMesh : 0 < spatialMesh)
    (_hdegreePsp : ((m + 1 : ℕ) : ℝ) ≤ Psp) (_hdimPsp : ((dim + 1 : ℕ) : ℝ) ≤ Psp)
    (_hGPsp : (Fintype.card G : ℝ) ≤ Psp) (_hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (Dsp : ℝ) (_hDsp : Dsp ≤ Real.exp Psp) (_hWscale : W ≤ Dsp * (S.value : ℝ)),
    let gain := allocatedSiteEnvelopeGain m D Psp
    let input := allocatedSiteBufferInput m D pNum gain sLog (normalizedSiteCutoffBound : ℝ)
    let budget := allocatedProfileFourierOutput input
    budget ≤ P →
    ∀ test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ, (∀ w, ‖test w‖ ≤ 1) → ∀ u r,
      (∑ t : cells × spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4,
        ‖allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hMk selection hx modulus q
          reference N _hW spatialMesh base cells test u r t‖ *
        |allocatedCoveredProfileDensity B U b hR hσ S x u (reference u r) jetRows hb o bW d
          (fun j _ => standardLatticeClosedQuarterBox (J j))
          (allocatedLongProfileDensity B U b S x jetRows modulus (residue u r)
            (allocatedSiteBuffer (α := Fin dim) B U b S))
          (physicalCubeEuclideanSample U d p hm
            (allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r t.1 t.2.val))|) ≤
        Real.exp (siteReferenceMassLog m D Psp) := by
  obtain ⟨K, hK, hwindow⟩ := exists_allocated_reference_profile_window_bound m dim
  refine ⟨K, hK, ?_⟩
  intro G _ _ I _ n B _ J _ U b R σ hR hσ S x D pNum Psp sLog hdims hpNum hPsp hsLog hRi hSlog hσ1 hJ
    Mk hMk selection hx hMkPsp hqDim _ hb o Q _ bW d _ C V hC hV hClog hVlog ν _ _ modulus _ hperiod hperiodSize hperiodSp
    X _ _ q hq reference residue N hN W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift hbudget base cells hmass
    p hp hm P Rrank hP hX hdim hτP hstride hsize hrank hRank spatialMesh hspatialMesh
    hdegreePsp hdimPsp hGPsp hXPsp Dsp hDsp hWscale gain input budget hinput test htest u r
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * Psp
  let Cm : ℝ≥0 := ⟨Real.exp w, (Real.exp_pos w).le⟩
  let A : ℝ≥0 := Real.toNNReal (coefficientDeckPeriodCap jets Q modulus) *
    Cm ^ Fintype.card (LayerSamplerAxis I n)
  let buffer := allocatedSiteBuffer (α := Fin dim) B U b S
  let cap : ℝ≥0 := ‖(∏ t : (Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, jets a.val.1), R t.1.val.1)⁻¹‖₊
  let lip := allocatedSiteBufferLip (α := Fin dim) B U b S ⟨Real.exp pNum, (Real.exp_pos pNum).le⟩
  let Merr : ℝ := A * Real.exp ((Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) : ℝ) *
    (((m : ℝ) + 3) * Fintype.card (Fin dim) + 6))
  let Vsp := (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin dim) × X) *
    (((1 + W) / S.value) ^ dim) ^ Fintype.card X
  let Csp := ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
    anisotropicSpatialDensityCap selection (1 / (Mk : ℝ))) ^ Fintype.card X
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hPsp
  have hCm : 1 ≤ (Cm : ℝ) := Real.one_le_exp_iff.mpr hw
  have hQ (j : Fin m) : (Fintype.card (Q j) : ℝ) ≤ D :=
    (Nat.cast_le.mpr (coefficientLatticeBasis_card_le U b hb bW j)).trans (hJ j)
  have hAg : (A : ℝ) ≤ Real.exp gain :=
    allocatedProfileGain_le_exp B hdims hQ Mk modulus hperiodSize Cm hPsp hw hMkPsp le_rfl
  have hmasks uu rr j z :=
    And.intro (allocatedIntegerKernelMask_bound B U b S x jetRows hMk selection hx
      (by simpa only [Fintype.card_fin] using hqDim) (fun _ => Subtype.val_injective)
      (fun _ z => z.property) j modulus (residue uu rr j) z).1
      (allocatedIntegerKernelMask_le_exp B U b S x jetRows hMk selection hx
        (by simpa only [Fintype.card_fin] using hqDim) (fun _ => Subtype.val_injective)
        (fun _ z => z.property) hMkPsp j modulus (residue uu rr j) z)
  have hg : 0 ≤ gain := allocatedSiteEnvelopeGain_nonneg m hdims.nonneg hPsp
  obtain ⟨hL, h4Q, _hpQ, _hDQ, hamb, hδ, hLip, hfreq, hcoeff⟩ :=
    allocatedSiteBuffer_fourier_budget (α := Fin dim) B U b S hdims hpNum hg hsLog hJ
      (fun j => (hR j).le) hRi A hAg hSlog C V hClog hVlog
  have hquarterP : 1 / (1 / 4 : ℝ) ≤ Real.exp P := by
    norm_num
    exact (h4Q.trans hinput).trans (by linarith [Real.add_one_le_exp P])
  have heq : (fun z => |buffer z - 0|) = buffer := by
    funext z
    rw [sub_zero, abs_of_nonneg (allocatedSiteBuffer_range B U b S hR z).1]
  have hwindowBound := hwindow (ε := (1 / 4 : ℝ)) B U b hR hσ S x hMk selection hx hb o bW d C V hC hV ν
    modulus hperiod hperiodSp q hq reference residue N hN hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift
    hbudget base cells hmass p hp hm hP hX hdim hτP hstride (by norm_num) hquarterP hsize hrank hRank
    spatialMesh hspatialMesh Cm hCm hmasks (fun _ => buffer) (fun _ _ => 0) cap 0 lip 0
    (fun _ => allocatedSiteBuffer_lipschitz B U b S hR _ hRi) (fun _ => LipschitzWith.const 0)
    (fun _ => allocatedSiteBuffer_abs_le B U b S hR) (by intro _ _; simp)
    (δf := (1 / 4 : ℝ)) (L := allocatedProfileFourierInput input) (by norm_num) hL hamb hδ
    hLip (hfreq.trans (Real.exp_le_exp.mpr hinput)) (hcoeff.trans (Real.exp_le_exp.mpr hinput))
    (by intro _; rw [heq]; exact (allocatedSiteBuffer_integrable_mass B U b S hR hσ1).1)
    Merr (by
      intro _
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (allocatedSiteBuffer_integral_le_exp B U b S hR hσ1) A.coe_nonneg) test htest u r
  have hsmall : Merr + 2 * (1 / 4 : ℝ) + 1 / 4 ≤ Real.exp (allocatedSiteEnvelopeMassLog m D Psp) :=
    allocatedSiteEnvelope_sample_mass_le m hdims.nonneg hPsp hdims.outputs hdims.cube hAg
  have hS1 : 1 ≤ (S.value : ℝ) := by exact_mod_cast S.positive
  have hperiodPsp := coefficientErrorPeriod_exp_sq hPsp hdegreePsp hMkPsp hperiodSize
  have hsp : 0 ≤ Csp * Vsp ∧ Csp * Vsp ≤ Real.exp (coefficientErrorSpatialLog Psp) :=
    coefficientErrorSpatialFactor_exp_bound dim X selection hPsp hMk hMkPsp hperiodPsp
      hdimPsp hGPsp hXPsp hS1 hW hDsp hWscale
  have hcombined : Csp * (Vsp * (Merr + 2 * (1 / 4 : ℝ) + 1 / 4)) ≤ Real.exp (siteReferenceMassLog m D Psp) := by
    calc
      _ = (Csp * Vsp) * (Merr + 2 * (1 / 4 : ℝ) + 1 / 4) := by ring
      _ ≤ (Csp * Vsp) * Real.exp (allocatedSiteEnvelopeMassLog m D Psp) :=
        mul_le_mul_of_nonneg_left hsmall hsp.1
      _ ≤ Real.exp (coefficientErrorSpatialLog Psp) * Real.exp (allocatedSiteEnvelopeMassLog m D Psp) :=
        mul_le_mul_of_nonneg_right hsp.2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; rfl
  have hzero : (fun uu rr => allocatedCoveredProfileDensity B U b hR hσ S x uu (reference uu rr) jetRows hb o bW d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
      (allocatedLongProfileDensity B U b S x jetRows modulus (residue uu rr) (fun _ => 0))) =
      (fun _ _ _ => 0) := by
    funext uu rr y
    have hlzero : allocatedLongProfileDensity B U b S x jetRows modulus (residue uu rr)
        (fun _ => 0) = (fun _ => 0) := by
      funext z
      simp only [allocatedLongProfileDensity, mul_zero, zero_div]
    rw [hlzero]
    exact allocatedCoveredProfileDensity_zero B U b hR hσ S x uu (reference uu rr) jetRows hb o bW d
      (fun j _ => standardLatticeClosedQuarterBox (J j))
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) y
  rw [hzero] at hwindowBound
  exact (show _ ≤ _ by simpa only [allocatedRefinedCoveredError, sub_zero] using hwindowBound).trans hcombined

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCoveredSiteBuffer
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

local notation "radius" => idealSiteEnvelopeRadius α m
local notation "reference" => allocatedLongJetReference B U b S jets
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := jets) a)

variable (x : G → IntegerScalarCubeBox α S.value) (modulus : ℕ)

local notation "jetRows" => (fun j => (Subtype.val : jets j → Finset α))

noncomputable def allocatedMaskedSiteEnvelope
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) (z : AllocatedLongJetRows B U b S jets) : ℝ :=
  (∏ a, allocatedLongJetMask B U b S x jetRows modulus residue a (z a)) *
    allocatedIdealSiteEnvelope B U b S z / scale

theorem allocatedMaskedSiteEnvelope_measurable
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) :
    Measurable (allocatedMaskedSiteEnvelope B U b S x modulus residue) := by
  have hm : Measurable (fun z : AllocatedLongJetRows B U b S jets =>
      ∏ a, allocatedLongJetMask B U b S x jetRows modulus residue a (z a)) :=
    Finset.measurable_prod _ (fun a _ =>
      (allocatedLongJetMask_measurable B U b S x jetRows modulus residue a).comp (measurable_pi_apply a))
  exact (hm.mul (allocatedIdealSiteEnvelope_measurable B U b S)).div_const _

theorem allocatedMaskedSiteEnvelope_abs_le
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) (hR : ∀ j, 0 < R j)
    {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ≤ C)
    (z : AllocatedLongJetRows B U b S jets) :
    |allocatedMaskedSiteEnvelope B U b S x modulus residue z| ≤
      C ^ Fintype.card (LayerSamplerAxis I n) * (allocatedIdealSiteEnvelope B U b S z / scale) := by
  have hs : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  unfold allocatedMaskedSiteEnvelope
  rw [abs_div, abs_mul, abs_of_nonneg (allocatedIdealSiteEnvelope_nonneg B U b S hR z), abs_of_pos hs]
  calc
    _ ≤ (C ^ Fintype.card (LayerSamplerAxis I n) * allocatedIdealSiteEnvelope B U b S z) / scale :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (allocatedLongJetMask_product_bound B U b S x jetRows modulus residue hC hm z)
          (allocatedIdealSiteEnvelope_nonneg B U b S hR z)) hs.le
    _ = _ := by ring

theorem allocatedMaskedSiteEnvelope_integrable
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) (hR : ∀ j, 0 < R j)
    {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ≤ C) :
    Integrable (allocatedMaskedSiteEnvelope B U b S x modulus residue) reference := by
  have hmajor := ((allocatedIdealSiteEnvelope_integrable (α := α) B U b S hR).div_const scale).const_mul
    (C ^ Fintype.card (LayerSamplerAxis I n))
  apply hmajor.mono' (allocatedMaskedSiteEnvelope_measurable B U b S x modulus residue).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs]
  exact allocatedMaskedSiteEnvelope_abs_le B U b S x modulus residue hR hC hm z

theorem allocatedMaskedSiteEnvelope_integral_abs_le
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) (hR : ∀ j, 0 < R j)
    (hσ1 : ∀ j, σ j ≤ 1) {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ≤ C) :
    (∫ z, |allocatedMaskedSiteEnvelope B U b S x modulus residue z| ∂reference) ≤
      C ^ Fintype.card (LayerSamplerAxis I n) *
        (2 * radius + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) := by
  have hmajor := ((allocatedIdealSiteEnvelope_integrable (α := α) B U b S hR).div_const scale).const_mul
    (C ^ Fintype.card (LayerSamplerAxis I n))
  calc
    _ ≤ ∫ z, C ^ Fintype.card (LayerSamplerAxis I n) *
        (allocatedIdealSiteEnvelope B U b S z / scale) ∂reference :=
      integral_mono (allocatedMaskedSiteEnvelope_integrable B U b S x modulus residue hR hC hm).abs
        hmajor (allocatedMaskedSiteEnvelope_abs_le B U b S x modulus residue hR hC hm)
    _ = C ^ Fintype.card (LayerSamplerAxis I n) *
        (∫ z, allocatedIdealSiteEnvelope B U b S z / scale ∂reference) := by rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (allocatedIdealSiteEnvelope_normalized_integral_le B U b S hR hσ1)
      (pow_nonneg (zero_le_one.trans hC) _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "hLayer" => layerSamplerDegree I n

local notation "radius" => idealSiteEnvelopeRadius α m
local notation "reference" => allocatedLongJetReference B U b S jets
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := jets) a)

variable (x : G → IntegerScalarCubeBox α S.value) (modulus : ℕ)

local notation "jetRows" => (fun j => (Subtype.val : jets j → Finset α))

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Module.Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (Ω : ∀ j : Fin m, BoundedBooleanJet α (j.val + 1) → Set (EuclideanSpace ℝ (J j)))
variable (hΩm : ∀ j t, MeasurableSet (Ω j t))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : jets j => ν j))

include hΩm hΩ in
theorem allocatedCoveredSiteEnvelope_integral_abs_le
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) (hσ1 : ∀ j, σ j ≤ 1)
    {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ≤ C) :
    (∫ y, |allocatedCoveredProfileDensity B U b hR hσ S x u v jetRows hb o bW d Ω
      (allocatedMaskedSiteEnvelope B U b S x modulus residue) y| ∂haar) ≤
      C ^ Fintype.card (LayerSamplerAxis I n) *
        (2 * radius + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) := by
  exact (allocatedCoveredProfileDensity_integral_abs B U b hR hσ S x u v jetRows
    hb o bW d Ω hΩm hΩ ν (allocatedMaskedSiteEnvelope B U b S x modulus residue)
    (allocatedMaskedSiteEnvelope_measurable B U b S x modulus residue)
    (allocatedMaskedSiteEnvelope_integrable B U b S x modulus residue hR hC hm)).trans
      (allocatedMaskedSiteEnvelope_integral_abs_le B U b S x modulus residue hR hσ1 hC hm)

include hΩm hΩ in
theorem allocatedCoveredSiteEnvelope_goodKernel_mass
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) (hσ1 : ∀ j, σ j ≤ 1)
    {M : ℕ} {κ p : ℝ} (hM : 0 < M) (selection : α ↪ G)
    (hx : GoodScalarKernelTuple selection κ M x) (hq : Fintype.card α ≤ m + 1)
    (hp : 0 ≤ p) (hMp : (M : ℝ) ≤ Real.exp p) :
    (∫ y, |allocatedCoveredProfileDensity B U b hR hσ S x u v jetRows hb o bW d Ω
      (allocatedMaskedSiteEnvelope B U b S x modulus residue) y| ∂haar) ≤
      Real.exp ((Fintype.card (LayerSamplerAxis I n) : ℝ) * ((m * 2 ^ (m + 1) : ℕ) * p) +
        (Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) : ℝ) *
          (((m : ℝ) + 3) * Fintype.card α + 5)) := by
  let w : ℝ := (m * 2 ^ (m + 1) : ℕ) * p
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) hp
  have hC : 1 ≤ Real.exp w := Real.one_le_exp_iff.mpr hw
  have hm (j : Fin m) (z : jets j → ℤ) :
      0 ≤ allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x jetRows j modulus (residue j) z ≤ Real.exp w := by
    exact ⟨(allocatedIntegerKernelMask_bound B U b S x jetRows hM selection hx hq
      (fun _ => Subtype.val_injective) (fun _ z => z.property) j modulus (residue j) z).1,
      allocatedIntegerKernelMask_le_exp B U b S x jetRows hM selection hx hq
        (fun _ => Subtype.val_injective) (fun _ z => z.property) hMp j modulus (residue j) z⟩
  apply (allocatedCoveredSiteEnvelope_integral_abs_le B U b S x modulus hR hσ
    u v hb o bW d Ω hΩm hΩ ν residue hσ1 hC hm).trans
  calc
    _ ≤ (Real.exp w) ^ Fintype.card (LayerSamplerAxis I n) *
        Real.exp ((Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) : ℝ) *
          (((m : ℝ) + 3) * Fintype.card α + 5)) :=
      mul_le_mul_of_nonneg_left (idealSiteEnvelopeRadius_volume_le_exp α m _) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "invVolume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))⁻¹
local notation "radius" => idealSiteEnvelopeRadius α m

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "jetRows" => (fun j => (Subtype.val : jets j → Finset α))
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "quarter" => (fun j (_ : jets j) => standardLatticeClosedQuarterBox (J j))
local notation "buffer" => allocatedSiteBuffer (α := α) B U b S
local notation "profile" => allocatedCoveredProfileDensity B U b hR hσ S x u v jetRows hb o bW d quarter

theorem allocatedCoveredSiteEnvelope_le_buffer_majorant (modulus : ℕ)
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (A : ℝ≥0)
    (hA : ∀ (z : AllocatedLongJetRows B U b S jets) (r : ∀ j, jets j → Q j → ZMod d),
      |∏ a, allocatedLongJetMask B U b S x jetRows modulus residue a (z a)| *
        coefficientDeckJetDensity root dirs jetRows d r ≤ A)
    (y : EuclideanJetLayers U jets) :
    |profile (allocatedMaskedSiteEnvelope B U b S x modulus residue) y| ≤
      allocatedProfileErrorMajorant B U b S o hR hσ x u v jetRows A buffer (fun _ => 0) d y := by
  have hquarter (j : Fin m) (_t : jets j) :
      standardLatticeClosedQuarterBox (J j) ⊆ standardLatticeSmallBox (J j) :=
    standardLatticeClosedQuarterBox_subset_smallBox (J j)
  have hcomp := allocatedCoveredProfileDensity_abs_mono B U b S hR hσ x u v jetRows hb o bW d
    quarter hquarter (allocatedMaskedSiteEnvelope B U b S x modulus residue)
    (allocatedLongProfileDensity B U b S x jetRows modulus residue buffer) (by
      intro z
      simp only [allocatedMaskedSiteEnvelope, allocatedLongProfileDensity, abs_div, abs_mul,
        abs_of_nonneg (allocatedIdealSiteEnvelope_nonneg B U b S hR z),
        abs_of_nonneg (allocatedSiteBuffer_range B U b S hR _).1]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (allocatedIdealSiteEnvelope_le_buffer B U b S hR z) (abs_nonneg _))
        (abs_nonneg _)) y
  have hmajor := allocatedProfileDifference_le_majorant B U b S o hR hσ x u v jetRows
    hb bW d modulus residue A hA buffer (fun _ => 0) y
  rw [congrFun (allocatedCoveredProfileDensity_sub B U b hR hσ S x u v jetRows hb o bW d
    quarter hquarter (allocatedLongProfileDensity B U b S x jetRows modulus residue buffer)
      (allocatedLongProfileDensity B U b S x jetRows modulus residue (fun _ => 0))) y] at hmajor
  have hsub : (fun z => allocatedLongProfileDensity B U b S x jetRows modulus residue buffer z -
      allocatedLongProfileDensity B U b S x jetRows modulus residue (fun _ => 0) z) =
      allocatedLongProfileDensity B U b S x jetRows modulus residue buffer := by
    funext z
    simp only [allocatedLongProfileDensity, mul_zero, zero_div, sub_zero]
  rw [hsub] at hmajor
  exact hcomp.trans hmajor

variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : jets j => ν j))

include hb bW in
theorem allocatedSiteBuffer_majorant_integrable_mass (hσ1 : ∀ j, σ j ≤ 1)
    (A M : ℝ≥0) (hInv : ∀ j, (R j)⁻¹ ≤ M) (C V : Fin m → ℝ≥0)
    (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j) :
    Integrable (allocatedProfileErrorMajorant B U b S o hR hσ x u v jetRows A buffer (fun _ => 0) d) haar ∧
      (∫ y, allocatedProfileErrorMajorant B U b S o hR hσ x u v jetRows A buffer (fun _ => 0) d y ∂haar) ≤
        (A : ℝ) * Real.exp ((Fintype.card (Σ a : LayerSamplerAxis I n, jets a.1) : ℝ) *
          (((m : ℝ) + 3) * Fintype.card α + 6)) := by
  have heq : (fun w : output → ℝ => |buffer w - 0|) = buffer := by
    funext w
    rw [sub_zero, abs_of_nonneg (allocatedSiteBuffer_range B U b S hR w).1]
  have hi : Integrable (allocatedUnmaskedLongProfileDensity B U b S (fun w : output → ℝ => |buffer w - 0|))
      (allocatedLongJetReference B U b S jets) := by
    rw [heq]
    exact (allocatedSiteBuffer_integrable_mass B U b S hR hσ1).1
  have hm := allocatedProfileErrorMajorant_integrable_mass (Cg := 0) (Kg := 0) B U b S o hR hσ x u v jetRows hb bW d ν
    A buffer (fun _ => 0) hi (allocatedSiteBuffer_lipschitz B U b S hR M hInv) (LipschitzWith.const 0)
    (allocatedSiteBuffer_abs_le B U b S hR) (by intro _; simp) C V hC hV
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [heq]
  exact mul_le_mul_of_nonneg_left (allocatedSiteBuffer_integral_le_exp B U b S hR hσ1) A.coe_nonneg

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedGridlessProfileBound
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
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value

theorem exists_allocated_ambient_grid_factor
    (C : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (K : ℝ≥0) (D : ℕ)
    (hscale : ∀ a : {a // grid a}, allocatedGridAxisScale B U b S a ≤ K)
    (hD : ∀ a : {a // grid a}, Fintype.card (O a.val.1) ≤ D) :
    ∃ g : (JetAmbientIndex O J → UnitAddCircle) → ℝ,
      LipschitzWith ((Fintype.card {a // grid a} * (D * (2 * K ^ 2))) *
        (∑ j, C j * Fintype.card (J j))) g ∧
      (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ w : JetAmbientIndex O J → ℝ, (∀ i, |w i| ≤ 1 / 4) →
        g (fun i => (w i : UnitAddCircle)) =
          allocatedNormalizedGridInterpolation B U b hR hσ S u rows
            (allocatedGridAmbientCoordinates B U b S o w) := by
  obtain ⟨hbound, hLip⟩ := allocatedNormalizedGridInterpolation_bounds
    B U b hR hσ S u rows K D hscale hD
  exact exists_real_quarter_torus_extension
    (fun w => allocatedNormalizedGridInterpolation B U b hR hσ S u rows
      (allocatedGridAmbientCoordinates B U b S o w)) _
    (hLip.comp (allocatedGridAmbientCoordinates_lipschitz B U b S o C hC))
    0 1 zero_le_one (fun w => hbound _)

theorem exists_allocated_ambient_grid_factor_uniform
    (C : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖) :
    let K : ℝ≥0 := (S.value : ℝ≥0) ^ (layerTailDegree m + 1)
    let D := Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    ∃ g : (JetAmbientIndex O J → UnitAddCircle) → ℝ,
      LipschitzWith ((Fintype.card {a // grid a} * (D * (2 * K ^ 2))) *
        (∑ j, C j * Fintype.card (J j))) g ∧
      (∀ z, g z ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ w : JetAmbientIndex O J → ℝ, (∀ i, |w i| ≤ 1 / 4) →
        g (fun i => (w i : UnitAddCircle)) =
          allocatedNormalizedGridInterpolation B U b hR hσ S u rows
            (allocatedGridAmbientCoordinates B U b S o w) := by
  intro K D
  apply exists_allocated_ambient_grid_factor B U b hR hσ S u rows o C hC K D
  · exact fun a => (allocatedGridAxisScale_bounds B U b S a).2
  · intro a
    apply Fintype.card_le_of_injective (fun t : O a.val.1 => (⟨a.val, t⟩ : Σ c : LayerSamplerAxis I n, O c.1))
    intro t w h
    exact eq_of_heq (Sigma.mk.inj h).2

theorem allocatedAmbientGridFactor_chart
    (g : (JetAmbientIndex O J → UnitAddCircle) → ℝ)
    (hvalue : ∀ w : JetAmbientIndex O J → ℝ, (∀ i, |w i| ≤ 1 / 4) →
      g (fun i => (w i : UnitAddCircle)) =
        allocatedNormalizedGridInterpolation B U b hR hσ S u rows
          (allocatedGridAmbientCoordinates B U b S o w))
    (x : G → IntegerScalarCubeBox α S.value)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U b S))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (z : MixedCoveredJetSource I O Q n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d (fun j _ => standardLatticeClosedQuarterBox (J j))) :
    g (coveredJetAmbientTorus U d (mixedCoveredJetChart U o b hb bW d z)) =
      allocatedGridJetDensity B U b hR hσ S x u v rows
        (fun a => coefficientJetAxisEquiv O I n z.1 a.val) := by
  rw [coveredJetAmbientTorus_chart U b hb o bW d z]
  have hsmall : ∀ a, |mixedJetAmbientPoint U b o z.1 a| ≤ 1 / 4 := by
    rintro ⟨j, t, i⟩
    exact (hz j (Set.mem_univ j) t (Set.mem_univ t)).1 i
  rw [hvalue _ hsmall, allocatedGridAmbientCoordinates_point,
    allocatedNormalizedGridInterpolation_grid B U b hR hσ S u rows x v]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter

noncomputable def allocatedGridlessCoveredProfile (f : AllocatedLongJetRows B U b S O → ℝ) :
    EuclideanJetLayers U O → ℝ :=
  restrictedChartDensity chart region 1 (fun z : MixedCoveredJetSource I O Q n d =>
    (coefficientDeckJetDensity root dirs rows d z.2 / coveredJetArrayScale (O := O) U) *
      f ((split z.1).2))

theorem allocatedCoveredProfileDensity_grid_factor
    (g : (JetAmbientIndex O J → UnitAddCircle) → ℝ)
    (hvalue : ∀ w : JetAmbientIndex O J → ℝ, (∀ i, |w i| ≤ 1 / 4) →
      g (fun i => (w i : UnitAddCircle)) =
        allocatedNormalizedGridInterpolation B U b hR hσ S u rows
          (allocatedGridAmbientCoordinates B U b S o w))
    (f : AllocatedLongJetRows B U b S O → ℝ) :
    allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d quarter f =
      fun y => g (coveredJetAmbientTorus U d y) *
        allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d quarter
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  unfold allocatedCoveredProfileDensity
  symm
  apply restrictedChartDensity_eq_of_values chart region hinj
  · intro z hz
    rw [allocatedGridlessCoveredProfile, restrictedChartDensity_apply chart region 1 _ hinj hz, one_mul,
      allocatedAmbientGridFactor_chart B U b hR hσ S u rows o g hvalue x v hb bW d z hz]
    unfold allocatedCoveredFixedFactor
    ring
  · intro y hy
    rw [allocatedGridlessCoveredProfile, restrictedChartDensity_zero chart region 1 _ hy, mul_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter

theorem allocatedCoveredProfileDensity_grid_factor_on_chart
    (g : (JetAmbientIndex O J → UnitAddCircle) → ℝ)
    (hvalue : ∀ z : MixedCoveredJetSource I O Q n d, z ∈ region →
      g (coveredJetAmbientTorus U d (chart z)) =
        allocatedGridJetDensity B U b hR hσ S x u v rows
          (fun a => coefficientJetAxisEquiv O I n z.1 a.val))
    (f : AllocatedLongJetRows B U b S O → ℝ) :
    allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d quarter f =
      fun y => g (coveredJetAmbientTorus U d y) *
        allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d quarter
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  unfold allocatedCoveredProfileDensity
  symm
  apply restrictedChartDensity_eq_of_values chart region hinj
  · intro z hz
    rw [allocatedGridlessCoveredProfile, restrictedChartDensity_apply chart region 1 _ hinj hz,
      one_mul, hvalue z hz]
    unfold allocatedCoveredFixedFactor
    ring
  · intro y hy
    rw [allocatedGridlessCoveredProfile, restrictedChartDensity_zero chart region 1 _ hy, mul_zero]

theorem allocatedCoveredProfileDensity_grid_error_on_chart
    (g : (JetAmbientIndex O J → UnitAddCircle) → ℂ) (ε : ℝ)
    (hvalue : ∀ z : MixedCoveredJetSource I O Q n d, z ∈ region →
      ‖(allocatedGridJetDensity B U b hR hσ S x u v rows
          (fun a => coefficientJetAxisEquiv O I n z.1 a.val) : ℂ) -
        g (coveredJetAmbientTorus U d (chart z))‖ ≤ ε)
    (f : AllocatedLongJetRows B U b S O → ℝ) (y : EuclideanJetLayers U O) :
    ‖(allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d quarter f y : ℂ) -
      g (coveredJetAmbientTorus U d y) *
        (allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y : ℂ)‖ ≤
      ε * restrictedChartDensity chart region 1
        (fun z : MixedCoveredJetSource I O Q n d =>
          |(coefficientDeckJetDensity root dirs rows d z.2 / coveredJetArrayScale (O := O) U) *
            f ((split z.1).2)|) y := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d quarter
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  unfold allocatedCoveredProfileDensity allocatedGridlessCoveredProfile
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    simp only [restrictedChartDensity_apply chart region 1 _ hinj hz, one_mul]
    let a := allocatedGridJetDensity B U b hR hσ S x u v rows
      (fun a => coefficientJetAxisEquiv O I n z.1 a.val)
    let w := coefficientDeckJetDensity root dirs rows d z.2 / coveredJetArrayScale (O := O) U
    have he : ((allocatedCoveredFixedFactor B U b hR hσ S x u v rows Q d z.1 z.2 *
        f ((split z.1).2) : ℝ) : ℂ) = (a : ℂ) * ((w * f ((split z.1).2) : ℝ) : ℂ) := by
      dsimp [a, w, allocatedCoveredFixedFactor]
      push_cast
      ring
    rw [he, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hvalue z hz) (abs_nonneg _)
  · simp [restrictedChartDensity_zero chart region 1 _ hy]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]

local notation "gridRef" => allocatedFrozenJetReference B U b S O
local notation "longRef" => allocatedLongJetReference B U b S O
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := O) (E := Q) (n := n) d

noncomputable def allocatedGridlessWeightedKernel
    (g : AllocatedFrozenJetRows B U b S O → ℝ) (f : AllocatedLongJetRows B U b S O → ℝ)
    (z : MixedCoveredJetSource I O Q n d) : ℝ :=
  g ((split z.1).1) * f ((split z.1).2) * coefficientDeckJetDensity root dirs rows d z.2

theorem allocatedGridlessWeightedKernel_measurable
    (g : AllocatedFrozenJetRows B U b S O → ℝ) (f : AllocatedLongJetRows B U b S O → ℝ)
    (hg : Measurable g) (hf : Measurable f) :
    Measurable (allocatedGridlessWeightedKernel B U b S x u v rows (Q := Q) d g f) := by
  have hs : Measurable (fun z : MixedCoveredJetSource I O Q n d => split z.1) :=
    (split).measurable.comp measurable_fst
  have hd : Measurable (coefficientDeckJetDensity root dirs rows d : (∀ j, O j → Q j → ZMod d) → ℝ) :=
    measurable_of_finite _
  exact ((hg.comp (measurable_fst.comp hs)).mul (hf.comp (measurable_snd.comp hs))).mul
    (hd.comp measurable_snd)

theorem allocatedGridlessWeightedKernel_mass_data
    (g : AllocatedFrozenJetRows B U b S O → ℝ) (f : AllocatedLongJetRows B U b S O → ℝ)
    (hg : Integrable g gridRef) (hf : Integrable f longRef) :
    Integrable (allocatedGridlessWeightedKernel B U b S x u v rows (Q := Q) d g f) raw ∧
      (∫ z, |allocatedGridlessWeightedKernel B U b S x u v rows (Q := Q) d g f z| ∂raw) =
        (∫ z, |g z| ∂gridRef) * ∫ z, |f z| ∂longRef := by
  let μd := (PMF.uniformOnFinite (∀ j, O j → Q j → ZMod d)).toMeasure
  let fd : (∀ j, O j → Q j → ZMod d) → ℝ := coefficientDeckJetDensity root dirs rows d
  let e := MeasurableEquiv.prodCongr split (MeasurableEquiv.refl (∀ j, O j → Q j → ZMod d))
  let F (z : (AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O) ×
      (∀ j, O j → Q j → ZMod d)) : ℝ := g z.1.1 * f z.1.2 * fd z.2
  let : IsProbabilityMeasure (realDensityMeasure μd fd) := coefficientDeckJetDensity_probability _ _ rows d
  have hfd := boundedDensity_mass μd fd (measurable_of_finite _) (coefficientDeckJetDensity_nonneg _ _ rows d)
    (coefficientDeckJetDensity_le_card _ _ rows d)
  have hFi : Integrable F (((gridRef).prod longRef).prod μd) := (hg.mul_prod hf).mul_prod hfd.1
  have he : MeasurePreserving e raw (((gridRef).prod longRef).prod μd) :=
    (coefficientJetAxisSplit_measurePreserving O I n grid).prod (MeasurePreserving.id μd)
  refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mpr hFi, ?_⟩
  change (∫ z, |F (e z)| ∂raw) = _
  rw [he.integral_comp e.measurableEmbedding (fun z => |F z|)]
  have habs : (fun z => |F z|) = (fun z => |g z.1.1| * |f z.1.2| * fd z.2) := by
    funext z
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_of_nonneg (coefficientDeckJetDensity_nonneg root dirs rows d z.2)]
  rw [habs, integral_prod_mul (μ := (gridRef).prod longRef) (ν := μd)
    (fun z : AllocatedFrozenJetRows B U b S O × AllocatedLongJetRows B U b S O => |g z.1| * |f z.2|) fd,
    integral_prod_mul (μ := gridRef) (ν := longRef) (fun z => |g z|) (fun z => |f z|), hfd.2, mul_one]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "root" z => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z
local notation "dirs" z => allocatedPhysicalCubeDirections B U b S x z

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

theorem allocatedWholeDeckDensity_eq (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hlabel : principalResidueLabel M y = principalResidueLabel M y₀)
    (r : ∀ j, O j → Q j → ZMod d) :
    coefficientDeckJetDensity (root y) (dirs y) rows d r =
      coefficientDeckJetDensity (root y₀) (dirs y₀) rows d r := by
  unfold coefficientDeckJetDensity
  have h := congrArg (fun p : PMF (∀ j, O j → Q j → ZMod d) =>
    (Fintype.card (∀ j, O j → Q j → ZMod d) : ℝ) * (p r).toReal)
      (allocatedWholeDeckJet_law_eq B U b S x y y₀ rows Q M hperiod hlabel d)
  convert h using 6

theorem allocatedWholeGridlessProfile_eq (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hlabel : principalResidueLabel M y = principalResidueLabel M y₀)
    (f : AllocatedLongJetRows B U b S O → ℝ) :
    allocatedGridlessCoveredProfile B U b S x (principalAxisRestrict grid y)
      (principalAxisRestrict (fun a => ¬grid a) y) rows hb o bW d f =
    allocatedGridlessCoveredProfile B U b S x (principalAxisRestrict grid y₀)
      (principalAxisRestrict (fun a => ¬grid a) y₀) rows hb o bW d f := by
  unfold allocatedGridlessCoveredProfile
  simp only [principalAxisJoin_restrict,
    allocatedWholeDeckDensity_eq (Q := Q) B U b S x y y₀ rows d M hperiod hlabel]

noncomputable def allocatedWholeMaskedGridlessProfile (M : ℕ)
    (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ) :
    EuclideanJetLayers U O → ℝ :=
  allocatedGridlessCoveredProfile B U b S x (principalAxisRestrict grid y)
    (principalAxisRestrict (fun a => ¬grid a) y) rows hb o bW d
    (allocatedLongProfileDensity B U b S x rows M
      (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
        (principalAxisRestrict grid y) rows j (principalAxisRestrict (fun a => ¬grid a) y)) M) f)

theorem allocatedWholeMaskedGridlessProfile_eq (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hlabel : principalResidueLabel M y = principalResidueLabel M y₀)
    (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ) :
    allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d M f =
      allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d M f := by
  have hres : (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict grid y) rows j (principalAxisRestrict (fun a => ¬grid a) y)) M) =
    (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) M) :=
    funext (allocatedWholeNonkernelJetMatrix_residue B U b S x y y₀ rows M hlabel)
  unfold allocatedWholeMaskedGridlessProfile
  rw [hres]
  exact allocatedWholeGridlessProfile_eq B U b S x y y₀ rows hb o bW d M hperiod hlabel _

theorem exists_allocatedWholeMaskedGridlessProfile_by_residue (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ) :
    ∃ P : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod M) →
        EuclideanJetLayers U O → ℝ,
      ∀ z : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S),
        allocatedWholeMaskedGridlessProfile B U b S x z rows hb o bW d M f =
          P (principalResidueLabel M z) := by
  let profile := fun z => allocatedWholeMaskedGridlessProfile B U b S x z rows hb o bW d M f
  refine ⟨fun r => if hr : ∃ z, principalResidueLabel M z = r then profile hr.choose else 0, ?_⟩
  intro z
  have hr : ∃ w, principalResidueLabel M w = principalResidueLabel M z := ⟨z, rfl⟩
  simp only [dite_eq_left hr]
  exact allocatedWholeMaskedGridlessProfile_eq B U b S x z hr.choose rows hb o bW d M
    hperiod hr.choose_spec.symm f

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter

theorem allocatedGridlessCoveredProfile_measurable
    (f : AllocatedLongJetRows B U b S O → ℝ) (hf : Measurable f) :
    Measurable (allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f) := by
  apply mixedCoveredJet_restrictedDensity_measurable U o b hb bW d quarter
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  have hs : Measurable (fun z : MixedCoveredJetSource I O Q n d => split z.1) :=
    (split).measurable.comp measurable_fst
  have hd : Measurable (coefficientDeckJetDensity root dirs rows d : (∀ j, O j → Q j → ZMod d) → ℝ) :=
    measurable_of_finite _
  exact ((hd.comp measurable_snd).div_const _).mul (hf.comp (measurable_snd.comp hs))

theorem allocatedGridlessCoveredProfile_mul_eq
    (g : AllocatedFrozenJetRows B U b S O → ℝ) (f : AllocatedLongJetRows B U b S O → ℝ)
    (χ : EuclideanJetLayers U O → ℝ)
    (hχ : ∀ z ∈ region, χ (chart z) = g ((split z.1).1)) :
    (fun y => χ y * allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y) =
      restrictedChartDensity chart region 1 (fun z =>
        allocatedGridlessWeightedKernel B U b S x u v rows d g f z / coveredJetArrayScale (O := O) U) := by
  have hinj := mixedCoveredJetChart_injOn U o b hb bW d quarter
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  apply restrictedChartDensity_eq_of_values chart region hinj
  · intro z hz
    rw [allocatedGridlessCoveredProfile, restrictedChartDensity_apply chart region 1 _ hinj hz,
      one_mul, hχ z hz]
    unfold allocatedGridlessWeightedKernel
    ring
  · intro y hy
    rw [allocatedGridlessCoveredProfile, restrictedChartDensity_zero chart region 1 _ hy, mul_zero]

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "gridRef" => allocatedFrozenJetReference B U b S O
local notation "longRef" => allocatedLongJetReference B U b S O
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

theorem allocatedGridlessCoveredProfile_weighted_mass
    (g : AllocatedFrozenJetRows B U b S O → ℝ) (f : AllocatedLongJetRows B U b S O → ℝ)
    (χ : EuclideanJetLayers U O → ℝ)
    (hχ : ∀ z ∈ region, χ (chart z) = g ((split z.1).1))
    (hgm : Measurable g) (hfm : Measurable f)
    (hgi : Integrable g gridRef) (hfi : Integrable f longRef) :
    Integrable (fun y => χ y * allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y) haar ∧
      (∫ y, |χ y * allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y| ∂haar) ≤
        (∫ z, |g z| ∂gridRef) * ∫ z, |f z| ∂longRef := by
  have heq := allocatedGridlessCoveredProfile_mul_eq B U b S x u v rows hb o bW d g f χ hχ
  have hm := allocatedGridlessWeightedKernel_measurable B U b S x u v rows (Q := Q) d g f hgm hfm
  have hk := allocatedGridlessWeightedKernel_mass_data B U b S x u v rows (Q := Q) d g f hgi hfi
  have hi := mixedCoveredJet_normalized_integrable U o b hb bW d ν quarter
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) _ hm hk.1
  have he := (mixedCoveredJet_normalized_integral_abs_le U o b hb bW d ν quarter
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)) _ hm hk.1).trans_eq hk.2
  exact ⟨by simpa only [← heq] using hi, by simpa only [← heq] using he⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter

noncomputable def allocatedChartGridMultiplier (g : AllocatedFrozenJetRows B U b S O → ℝ) :
    EuclideanJetLayers U O → ℝ :=
  restrictedChartDensity chart region 1 (fun z => g ((split z.1).1))

omit [∀ j, Fintype (O j)] in
theorem allocatedChartGridMultiplier_apply (g : AllocatedFrozenJetRows B U b S O → ℝ)
    (z : MixedCoveredJetSource I O Q n d) (hz : z ∈ region) :
    allocatedChartGridMultiplier B U b S O hb o bW d g (chart z) = g ((split z.1).1) := by
  rw [allocatedChartGridMultiplier, restrictedChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz, one_mul]

theorem allocatedChartGridMultiplier_measurable (g : AllocatedFrozenJetRows B U b S O → ℝ)
    (hg : Measurable g) : Measurable (allocatedChartGridMultiplier B U b S O hb o bW d g) := by
  apply mixedCoveredJet_restrictedDensity_measurable U o b hb bW d quarter
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  exact hg.comp (measurable_fst.comp ((split).measurable.comp measurable_fst))

omit [∀ j, Fintype (O j)] in
theorem allocatedChartGridMultiplier_mean {A : Type*} [Fintype A]
    (p : FiniteProbabilityWeights A) (g : A → AllocatedFrozenJetRows B U b S O → ℝ) :
    (fun y => p.mean (fun a => allocatedChartGridMultiplier B U b S O hb o bW d (g a) y)) =
      allocatedChartGridMultiplier B U b S O hb o bW d (fun z => p.mean (fun a => g a z)) := by
  apply restrictedChartDensity_eq_of_values chart region
    (mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)))
  · intro z hz
    simp only [allocatedChartGridMultiplier_apply B U b S O hb o bW d _ z hz]
  · intro y hy
    simp only [allocatedChartGridMultiplier, restrictedChartDensity_zero _ _ _ _ hy, p.mean_const]

variable {α : Type*} [DecidableEq α] (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

theorem allocatedCoveredProfileDensity_grid_multiplier (f : AllocatedLongJetRows B U b S O → ℝ) :
    allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d quarter f =
      fun y => allocatedChartGridMultiplier B U b S O hb o bW d
        (allocatedGridJetDensity B U b hR hσ S x u v rows) y *
          allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y := by
  symm
  rw [allocatedGridlessCoveredProfile_mul_eq B U b S x u v rows hb o bW d
    (allocatedGridJetDensity B U b hR hσ S x u v rows) f
    (allocatedChartGridMultiplier B U b S O hb o bW d
      (allocatedGridJetDensity B U b hR hσ S x u v rows))
    (allocatedChartGridMultiplier_apply B U b S O hb o bW d _)]
  unfold allocatedCoveredProfileDensity
  congr 1
  funext z
  change (allocatedGridJetDensity B U b hR hσ S x u v rows ((split z.1).1) *
      f ((split z.1).2) * _ / coveredJetArrayScale (O := O) U) =
    (allocatedGridJetDensity B U b hR hσ S x u v rows ((split z.1).1) *
      _ / coveredJetArrayScale (O := O) U) * f ((split z.1).2)
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter

noncomputable def allocatedComplexGridMultiplier (g : AllocatedFrozenJetRows B U b S O → ℂ)
    (y : EuclideanJetLayers U O) : ℂ :=
  (allocatedChartGridMultiplier B U b S O hb o bW d (fun z => (g z).re) y : ℂ) +
    (allocatedChartGridMultiplier B U b S O hb o bW d (fun z => (g z).im) y : ℂ) * Complex.I

omit [∀ j, Fintype (O j)] in
theorem allocatedComplexGridMultiplier_apply (g : AllocatedFrozenJetRows B U b S O → ℂ)
    (z : MixedCoveredJetSource I O Q n d) (hz : z ∈ region) :
    allocatedComplexGridMultiplier B U b S O hb o bW d g (chart z) = g ((split z.1).1) := by
  simp only [allocatedComplexGridMultiplier,
    allocatedChartGridMultiplier_apply B U b S O hb o bW d _ z hz, Complex.re_add_im]

omit [∀ j, Fintype (O j)] in
theorem allocatedComplexGridMultiplier_zero (g : AllocatedFrozenJetRows B U b S O → ℂ)
    (y : EuclideanJetLayers U O) (hy : y ∉ chart '' region) :
    allocatedComplexGridMultiplier B U b S O hb o bW d g y = 0 := by
  simp only [allocatedComplexGridMultiplier, allocatedChartGridMultiplier,
    restrictedChartDensity_zero _ _ _ _ hy, Complex.ofReal_zero, zero_mul, zero_add]

theorem allocatedComplexGridMultiplier_measurable (g : AllocatedFrozenJetRows B U b S O → ℂ)
    (hg : Measurable g) : Measurable (allocatedComplexGridMultiplier B U b S O hb o bW d g) := by
  exact ((allocatedChartGridMultiplier_measurable B U b S O hb o bW d _
    (Complex.measurable_re.comp hg)).complex_ofReal).add
      (((allocatedChartGridMultiplier_measurable B U b S O hb o bW d _
        (Complex.measurable_im.comp hg)).complex_ofReal).mul_const Complex.I)

omit [∀ j, Fintype (O j)] in
theorem allocatedChartGridMultiplier_nonneg (g : AllocatedFrozenJetRows B U b S O → ℝ)
    (hg : ∀ z, 0 ≤ g z) (y : EuclideanJetLayers U O) :
    0 ≤ allocatedChartGridMultiplier B U b S O hb o bW d g y := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedChartGridMultiplier_apply B U b S O hb o bW d _ z hz]
    exact hg _
  · rw [allocatedChartGridMultiplier, restrictedChartDensity_zero _ _ _ _ hy]

omit [∀ j, Fintype (O j)] in
theorem allocatedComplexGridMultiplier_norm (g : AllocatedFrozenJetRows B U b S O → ℂ)
    (y : EuclideanJetLayers U O) :
    ‖allocatedComplexGridMultiplier B U b S O hb o bW d g y‖ =
      allocatedChartGridMultiplier B U b S O hb o bW d (fun z => ‖g z‖) y := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedComplexGridMultiplier_apply B U b S O hb o bW d _ z hz,
      allocatedChartGridMultiplier_apply B U b S O hb o bW d _ z hz]
  · rw [allocatedComplexGridMultiplier_zero B U b S O hb o bW d _ y hy,
      allocatedChartGridMultiplier, restrictedChartDensity_zero _ _ _ _ hy, norm_zero]

omit [∀ j, Fintype (O j)] in
theorem allocatedGridMultiplier_error
    (f : AllocatedFrozenJetRows B U b S O → ℝ)
    (g : AllocatedFrozenJetRows B U b S O → ℂ)
    (w : AllocatedFrozenJetRows B U b S O → ℝ) (E : ℝ)
    (he : ∀ z, ‖(f z : ℂ) - g z‖ ≤ E * w z) (y : EuclideanJetLayers U O) :
    ‖(allocatedChartGridMultiplier B U b S O hb o bW d f y : ℂ) -
        allocatedComplexGridMultiplier B U b S O hb o bW d g y‖ ≤
      E * allocatedChartGridMultiplier B U b S O hb o bW d w y := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    simpa only [allocatedComplexGridMultiplier_apply B U b S O hb o bW d _ z hz,
      allocatedChartGridMultiplier_apply B U b S O hb o bW d _ z hz] using he ((split z.1).1)
  · simp only [allocatedComplexGridMultiplier_zero B U b S O hb o bW d _ y hy,
      allocatedChartGridMultiplier, restrictedChartDensity_zero _ _ _ _ hy,
      Complex.ofReal_zero, sub_zero, norm_zero, mul_zero, le_refl]

end Erdos3.VectorPolynomial

end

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

theorem allocatedGridlessScale_cancel (c : ℝ) :
    c / longScale / coveredJetArrayScale (O := O) U =
      c * allocatedGridJetScale B U b S (O := O) * covolumes := by
  rw [← allocatedGridLongJetScale_covolume B U b S]
  have hg := (allocatedGridJetScale_pos B U b S (O := O)).ne'
  have hl : longScale ≠ 0 := (Finset.prod_pos
    (fun a _ => allocatedLongJetOutputScale_pos B U b S (O := O) a)).ne'
  have hc := (coveredJetArrayScale_pos (O := O) U).ne'
  field_simp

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
theorem allocatedGridlessCoveredProfile_abs_le
    (f : AllocatedLongJetRows B U b S O → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ z (r : ∀ j, O j → Q j → ZMod d),
      coefficientDeckJetDensity root dirs rows d r * |f z| ≤ c / longScale)
    (y : EuclideanJetLayers U O) :
    |allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f y| ≤
      c * allocatedGridJetScale B U b S (O := O) * covolumes := by
  rw [← allocatedGridlessScale_cancel B U b S c]
  have hl : 0 < longScale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedGridlessCoveredProfile, restrictedChartDensity_apply chart region 1 _
      (mixedCoveredJetChart_injOn U o b hb bW d quarter
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz, one_mul]
    rw [abs_mul, abs_div, abs_of_nonneg (coefficientDeckJetDensity_nonneg root dirs rows d z.2),
      abs_of_pos (coveredJetArrayScale_pos (O := O) U)]
    calc
      _ = (coefficientDeckJetDensity root dirs rows d z.2 *
          |f ((coefficientJetAxisSplit O I n grid z.1).2)|) / coveredJetArrayScale (O := O) U := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hf _ _) (coveredJetArrayScale_pos (O := O) U).le
  · rw [allocatedGridlessCoveredProfile, restrictedChartDensity_zero chart region 1 _ hy, abs_zero]
    exact div_nonneg (div_nonneg hc hl.le) (coveredJetArrayScale_pos (O := O) U).le

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedGridlessMeasurableResidue
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Classical

theorem exists_measurable_fiber_family {A R Y : Type*} [MeasurableSpace Y]
    (F : A → R) (f : A → Y → ℝ) (hf : ∀ a, Measurable (f a))
    (he : ∀ a b, F a = F b → f a = f b) :
    ∃ P : R → Y → ℝ, (∀ r, Measurable (P r)) ∧ ∀ a, f a = P (F a) := by
  let P (r : R) : Y → ℝ := if hr : ∃ a, F a = r then f hr.choose else fun _ => 0
  refine ⟨P, ?_, ?_⟩
  · intro r
    dsimp only [P]
    split_ifs with hr
    · exact hf hr.choose
    · exact measurable_const
  · intro a
    have ha : ∃ b, F b = F a := ⟨a, rfl⟩
    dsimp only [P]
    rw [dite_eq_left ha]
    exact he a ha.choose ha.choose_spec.symm

end Erdos3

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "root" z => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z
local notation "dirs" z => allocatedPhysicalCubeDirections B U b S x z

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

theorem allocatedWholeMaskedGridlessProfile_measurable (M : ℕ)
    (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
    (hf : Measurable f) :
    Measurable (allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d M f) := by
  unfold allocatedWholeMaskedGridlessProfile
  apply allocatedGridlessCoveredProfile_measurable
  exact allocatedLongProfileDensity_measurable B U b S x rows M _ f hf

theorem exists_allocatedWholeMaskedGridlessProfile_measurable_by_residue (M : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
    (hf : Measurable f) :
    ∃ P : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod M) →
        EuclideanJetLayers U O → ℝ,
      (∀ r, Measurable (P r)) ∧
      ∀ z : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S),
        allocatedWholeMaskedGridlessProfile B U b S x z rows hb o bW d M f =
          P (principalResidueLabel M z) := by
  exact exists_measurable_fiber_family (principalResidueLabel M)
    (fun z => allocatedWholeMaskedGridlessProfile B U b S x z rows hb o bW d M f)
    (fun z => allocatedWholeMaskedGridlessProfile_measurable B U b S x z rows hb o bW d M f hf)
    (fun z w h => allocatedWholeMaskedGridlessProfile_eq B U b S x z w rows hb o bW d M hperiod h f)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedNormalizedConditionalHaar
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "root" z => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z
local notation "dirs" z => allocatedPhysicalCubeDirections B U b S x z

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (M : ℕ)

local notation "split" => coefficientJetAxisSplit O I n grid
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "residue" => fun j => integerResidueMatrix
  (allocatedNonkernelJetMatrix B U b S x (principalAxisRestrict grid y) rows j
    (principalAxisRestrict (fun a => ¬grid a) y)) M

theorem allocatedWholeMaskedGridlessProfile_window_mass
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (χ : EuclideanJetLayers U O → ℝ)
    (hχ : ∀ z ∈ region, χ (chart z) = allocatedGridWindowWeight B U b S O selected W p ((split z.1).1))
    (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
    (hf : Measurable f) {T C Cf : ℝ}
    (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
    (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hfb : ∀ v, |f v| ≤ Cf)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j M ((residue) j) z ∧
      allocatedIntegerKernelMask B U b S x rows j M ((residue) j) z ≤ C) :
    Integrable (fun z => χ z * allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d M f z) haar ∧
      (∫ z, |χ z * allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d M f z| ∂haar) ≤
        (∏ a, if selected a then ((W a).card : ℝ) else 1) *
          ((C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
            (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)) := by
  have hw := allocatedGridWindowWeight_mass_data B U b S O selected W p
  have hwm := allocatedGridWindowWeight_measurable B U b S O selected W p
  have hl := allocatedLongProfileDensity_integrable B U b S x rows M (residue) f hf hT hs hC hCf hfb hm
  have hlm := allocatedLongProfileDensity_measurable B U b S x rows M (residue) f hf
  have hbnd := allocatedLongProfileDensity_integral_abs_bound B U b S x rows M (residue) f hf hT hs hC hCf hfb hm
  have he := allocatedGridlessCoveredProfile_weighted_mass B U b S x
    (principalAxisRestrict grid y) (principalAxisRestrict (fun a => ¬grid a) y)
    rows hb o bW d ν (allocatedGridWindowWeight B U b S O selected W p)
    (allocatedLongProfileDensity B U b S x rows M (residue) f) χ hχ hwm hlm hw.1 hl
  refine ⟨he.1, ?_⟩
  have hbound := he.2
  rw [hw.2] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hbnd (Finset.prod_nonneg (fun _ _ => by
    split_ifs <;> positivity)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "tuples" => principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)

noncomputable def allocatedWholeMaskedCoveredProfile
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (q : ℕ) (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ) :
    EuclideanJetLayers U O → ℝ :=
  allocatedCoveredProfileDensity B U b hR hσ S x (principalAxisRestrict grid y)
    (principalAxisRestrict (fun a => ¬grid a) y) rows hb o bW d quarter
    (allocatedLongProfileDensity B U b S x rows q
      (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
        (principalAxisRestrict grid y) rows j (principalAxisRestrict (fun a => ¬grid a) y)) q) f)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype α] in
theorem allocatedWholeMaskedCoveredProfile_grid_multiplier
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (q : ℕ) (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ) :
    allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f =
      fun z => allocatedChartGridMultiplier B U b S O hb o bW d
        (allocatedGridJetDensity B U b hR hσ S x (principalAxisRestrict grid y)
          (principalAxisRestrict (fun a => ¬grid a) y) rows) z *
            allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d q f z :=
  allocatedCoveredProfileDensity_grid_multiplier B U b S O hb o bW d hR hσ x
    (principalAxisRestrict grid y) (principalAxisRestrict (fun a => ¬grid a) y) rows _

variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))

theorem allocatedWholeMaskedCoveredProfile_conditional_mean
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
    (z : EuclideanJetLayers U O) :
    (FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) =
      allocatedChartGridMultiplier B U b S O hb o bW d
        (allocatedSupportedGridJetDensity B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell) z *
          allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f z := by
  simp_rw [allocatedWholeMaskedCoveredProfile_grid_multiplier]
  have hsame : (FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean (fun y =>
      allocatedChartGridMultiplier B U b S O hb o bW d
        (allocatedGridJetDensity B U b hR hσ S x (principalAxisRestrict grid y)
          (principalAxisRestrict (fun a => ¬grid a) y) rows) z *
            allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d q f z) =
      (FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean (fun y =>
        allocatedChartGridMultiplier B U b S O hb o bW d
          (allocatedGridJetDensity B U b hR hσ S x (principalAxisRestrict grid y)
            (principalAxisRestrict (fun a => ¬grid a) y) rows) z *
              allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f z) := by
    apply (FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean_congr_on_support
    intro y hy
    have hlabel := (Finset.mem_filter.mp (condition_weight_support (tuples) _ hcell y hy).1).2
    rw [allocatedWholeMaskedGridlessProfile_eq B U b S x y y₀ rows hb o bW d q hperiod hlabel]
  rw [hsame, (FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean_mul_const]
  have hmean := congrFun (allocatedChartGridMultiplier_mean B U b S O hb o bW d (FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell)
    (fun y => allocatedGridJetDensity B U b hR hσ S x (principalAxisRestrict grid y)
      (principalAxisRestrict (fun a => ¬grid a) y) rows)) z
  simp_rw [allocatedGridJetDensity_conditional_mean B U b hR hσ S x rows q
    (principalResidueLabel q y₀) hcell] at hmean
  rw [hmean]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (y y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "root" z => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x z
local notation "dirs" z => allocatedPhysicalCubeDirections B U b S x z

variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (M : ℕ)

local notation "split" => coefficientJetAxisSplit O I n grid
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := Q) U o b d quarter
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "residue" => fun j => integerResidueMatrix
  (allocatedNonkernelJetMatrix B U b S x (principalAxisRestrict grid y) rows j
    (principalAxisRestrict (fun a => ¬grid a) y)) M

theorem allocatedWholeMaskedGridlessProfile_window_integral_mass
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (χ : EuclideanJetLayers U O → ℝ)
    (hχ : ∀ z ∈ region, χ (chart z) = allocatedGridWindowWeight B U b S O selected W p ((split z.1).1))
    (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
    (hf : Measurable f)
    (hi : Integrable (allocatedUnmaskedLongProfileDensity B U b S f) (allocatedLongJetReference B U b S O))
    {C Mf : ℝ} (hC : 1 ≤ C)
    (hMf : (∫ z, |allocatedUnmaskedLongProfileDensity B U b S f z| ∂allocatedLongJetReference B U b S O) ≤ Mf)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j M ((residue) j) z ∧
      allocatedIntegerKernelMask B U b S x rows j M ((residue) j) z ≤ C) :
    Integrable (fun z => χ z * allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d M f z) haar ∧
      (∫ z, |χ z * allocatedWholeMaskedGridlessProfile B U b S x y rows hb o bW d M f z| ∂haar) ≤
        (∏ a, if selected a then ((W a).card : ℝ) else 1) *
          (C ^ Fintype.card (LayerSamplerAxis I n) * Mf) := by
  have hw := allocatedGridWindowWeight_mass_data B U b S O selected W p
  have hwm := allocatedGridWindowWeight_measurable B U b S O selected W p
  have hl := allocatedLongProfileDensity_integral_mass B U b S x rows M (residue) f hf hi hC hm
  have hlm := allocatedLongProfileDensity_measurable B U b S x rows M (residue) f hf
  have he := allocatedGridlessCoveredProfile_weighted_mass B U b S x
    (principalAxisRestrict grid y) (principalAxisRestrict (fun a => ¬grid a) y)
    rows hb o bW d ν (allocatedGridWindowWeight B U b S O selected W p)
    (allocatedLongProfileDensity B U b S x rows M (residue) f) χ hχ hwm hlm hw.1 hl.1
  refine ⟨he.1, ?_⟩
  have hlong := hl.2.trans (mul_le_mul_of_nonneg_left hMf (pow_nonneg (zero_le_one.trans hC) _))
  have hbound := he.2
  rw [hw.2] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hlong (Finset.prod_nonneg (fun _ _ => by
    split_ifs <;> positivity)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (selected : {a // allocatedGridAxis (I := I) U b S.value a} → Prop) [DecidablePred selected]
variable (W : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, Finset (CoefficientJetAxisRow O a.val))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
variable (hf : Measurable f) {T C Cf : ℝ}
variable (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
variable (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hfb : ∀ v, |f v| ≤ Cf)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "density" => allocatedSupportedGridJetDensity B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "weight" => allocatedGridWindowWeight B U b S O selected W laws
local notation "χ" => allocatedChartGridMultiplier B U b S O hb o bW d weight
local notation "profile" => allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "massBound" => (∏ a : {a // allocatedGridAxis (I := I) U b S.value a},
  ite (selected a) (Nat.cast (Finset.card (W a)) : ℝ) 1) *
  ((C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
    (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a)))
local notation "residue" => fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q

variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j q (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x rows j q (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ C)

include hf hT hs hC hCf hfb hm in
theorem allocatedConditionalWindow_mass :
    Integrable (fun z => χ z * profile z) haar ∧
      (∫ z, |χ z * profile z| ∂haar) ≤ massBound := by
  exact allocatedWholeMaskedGridlessProfile_window_mass B U b S x y₀ rows hb o bW d ν q
    selected W laws χ (allocatedChartGridMultiplier_apply B U b S O hb o bW d weight)
    f hf hT hs hC hCf hfb hm

include hf hT hs hC hCf hfb hm in
theorem allocatedConditionalProfile_haar_error
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (g : AllocatedFrozenJetRows B U b S O → ℂ) (hg : Measurable g)
    {E : ℝ} (hE : 0 ≤ E) (he : ∀ z, ‖(density z : ℂ) - g z‖ ≤ E * weight z) :
    Integrable (fun z =>
      ((FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
        allocatedComplexGridMultiplier B U b S O hb o bW d g z * (profile z : ℂ)) haar ∧
    (∫ z, ‖((FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
        allocatedComplexGridMultiplier B U b S O hb o bW d g z * (profile z : ℂ)‖ ∂haar) ≤ E * massBound := by
  simp_rw [allocatedWholeMaskedCoveredProfile_conditional_mean B U b hR hσ S x rows hb o bW d q y₀ hcell hperiod f]
  let a := allocatedChartGridMultiplier B U b S O hb o bW d density
  let c := allocatedComplexGridMultiplier B U b S O hb o bW d g
  let D : EuclideanJetLayers U O → ℂ := fun z => ((a z * profile z : ℝ) : ℂ) - c z * (profile z : ℂ)
  change Integrable D haar ∧ (∫ z, ‖D z‖ ∂haar) ≤ E * massBound
  have hdm : Measurable density := by
    change Measurable (fun z : AllocatedFrozenJetRows B U b S O => ∏ a, ((laws a) (z a)).toReal)
    exact Finset.measurable_prod _ (fun a _ =>
      (measurable_of_countable (fun z => ((laws a) z).toReal)).comp (measurable_pi_apply a))
  have ham : Measurable a := allocatedChartGridMultiplier_measurable B U b S O hb o bW d density hdm
  have hcm : Measurable c := allocatedComplexGridMultiplier_measurable B U b S O hb o bW d g hg
  have hpm : Measurable profile :=
    allocatedWholeMaskedGridlessProfile_measurable B U b S x y₀ rows hb o bW d q f hf
  have hDm : Measurable D := ((ham.mul hpm).complex_ofReal).sub (hcm.mul hpm.complex_ofReal)
  have hw := allocatedConditionalWindow_mass B U b hR hσ S x rows hb o bW d ν q y₀ hcell selected W f hf hT hs hC hCf hfb hm
  have hχ (z : EuclideanJetLayers U O) : 0 ≤ χ z :=
    allocatedChartGridMultiplier_nonneg B U b S O hb o bW d weight
      (allocatedGridWindowWeight_nonneg B U b S O selected W laws) z
  have hbnd (z : EuclideanJetLayers U O) : ‖D z‖ ≤ E * |χ z * profile z| := by
    have heq : D z = ((a z : ℂ) - c z) * (profile z : ℂ) := by
      dsimp only [D]
      push_cast
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ z)]
    exact (mul_le_mul_of_nonneg_right
      (allocatedGridMultiplier_error B U b S O hb o bW d density g weight E he z)
      (abs_nonneg (profile z))).trans_eq (mul_assoc E (χ z) |profile z|)
  have hmajor : Integrable (fun z => E * |χ z * profile z|) haar := by
    simpa only [Real.norm_eq_abs] using hw.1.norm.const_mul E
  have hDi : Integrable D haar := hmajor.mono' hDm.aestronglyMeasurable (ae_of_all _ hbnd)
  refine ⟨hDi, ?_⟩
  calc
    (∫ z, ‖D z‖ ∂haar) ≤ ∫ z, E * |χ z * profile z| ∂haar := integral_mono hDi.norm hmajor hbnd
    _ = E * ∫ z, |χ z * profile z| ∂haar := integral_const_mul _ _
    _ ≤ E * massBound := mul_le_mul_of_nonneg_left hw.2 hE

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (selected : {a // allocatedGridAxis (I := I) U b S.value a} → Prop) [DecidablePred selected]
variable (W : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, Finset (CoefficientJetAxisRow O a.val))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
variable (hf : Measurable f) {T C Cf : ℝ}
variable (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
variable (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hfb : ∀ v, |f v| ≤ Cf)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "density" => allocatedSupportedGridJetDensity B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "weight" => allocatedGridWindowWeight B U b S O selected W laws
local notation "χ" => allocatedChartGridMultiplier B U b S O hb o bW d weight
local notation "profile" => allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "massBound" => (∏ a : {a // allocatedGridAxis (I := I) U b S.value a},
  ite (selected a) (Nat.cast (Finset.card (W a)) : ℝ) 1) *
  ((C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
    (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a)))
local notation "residue" => fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q

variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j q (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x rows j q (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ C)

local notation "longBound" => (C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
  (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a))

include hf hT hs hC hCf hfb hm in
theorem allocatedConditionalProfile_selected_haar_error
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (g : AllocatedFrozenJetRows B U b S O → ℂ) (hg : Measurable g)
    {N ε V : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hcard : (∏ a, if selected a then ((W a).card : ℝ) else 1) ≤ V * N)
    (hzero : ∀ z, (¬∀ a, selected a → z a ∈ W a) →
      allocatedSelectedGridMass B U b S O selected laws z = 0 ∧ g z = 0)
    (he : ∀ z, ‖(N : ℂ) * (allocatedSelectedGridMass B U b S O selected laws z : ℂ) - g z‖ ≤ ε) :
    Integrable (fun z =>
      ((FiniteProbabilityWeights.condition
        (principalTupleWeights (α := α) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
        (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
          (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
      allocatedComplexGridMultiplier B U b S O hb o bW d
        (allocatedPartialGridApproximation B U b S O selected laws N g) z * (profile z : ℂ)) haar ∧
    (∫ z, ‖((FiniteProbabilityWeights.condition
        (principalTupleWeights (α := α) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
        (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
          (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
      allocatedComplexGridMultiplier B U b S O hb o bW d
        (allocatedPartialGridApproximation B U b S O selected laws N g) z * (profile z : ℂ)‖ ∂haar) ≤
      (ε * V) * longBound := by
  have hmG := allocatedPartialGridApproximation_measurable B U b S O selected laws N g hg
  have herr (z : AllocatedFrozenJetRows B U b S O) :=
    allocatedPartialGridApproximation_error B U b S O selected laws W g hN hzero he z
  have h := allocatedConditionalProfile_haar_error B U b hR hσ S x rows hb o bW d ν q y₀ hcell
    selected W f hf hT hs hC hCf hfb hm hperiod
    (allocatedPartialGridApproximation B U b S O selected laws N g) hmG (div_nonneg hε hN.le) herr
  refine ⟨h.1, h.2.trans ?_⟩
  have hb : 0 ≤ longBound := by
    have hc : 0 ≤ C := zero_le_one.trans hC
    positivity
  calc
    (ε / N) * massBound ≤ (ε / N) * ((V * N) * longBound) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hb) (div_nonneg hε hN.le)
    _ = (ε * V) * longBound := by field_simp [hN.ne']

include hf hT hs hC hCf hfb hm in
theorem allocatedConditionalProfile_natural_haar_error
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (g : AllocatedFrozenJetRows B U b S O → ℂ) (hg : Measurable g)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hzero : ∀ z, (¬∀ a, selected a → z a ∈ allocatedFrozenNaturalWindow B U b S α O a) →
      allocatedSelectedGridMass B U b S O selected laws z = 0 ∧ g z = 0)
    (he : ∀ z, ‖(allocatedSelectedNaturalVolume B U b S O selected : ℂ) *
      (allocatedSelectedGridMass B U b S O selected laws z : ℂ) - g z‖ ≤ ε) :
    Integrable (fun z =>
      ((FiniteProbabilityWeights.condition
        (principalTupleWeights (α := α) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
        (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
          (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
      allocatedComplexGridMultiplier B U b S O hb o bW d
        (allocatedPartialGridApproximation B U b S O selected laws
          (allocatedSelectedNaturalVolume B U b S O selected) g) z * (profile z : ℂ)) haar ∧
    (∫ z, ‖((FiniteProbabilityWeights.condition
        (principalTupleWeights (α := α) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
        (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
          (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
      allocatedComplexGridMultiplier B U b S O hb o bW d
        (allocatedPartialGridApproximation B U b S O selected laws
          (allocatedSelectedNaturalVolume B U b S O selected) g) z * (profile z : ℂ)‖ ∂haar) ≤
      (ε * allocatedSelectedNaturalWindowVolume B U b S α O selected) * longBound := by
  exact allocatedConditionalProfile_selected_haar_error B U b hR hσ S x rows hb o bW d ν q y₀ hcell
    selected (allocatedFrozenNaturalWindow B U b S α O) f hf hT hs hC hCf hfb hm hperiod g hg
    (allocatedSelectedNaturalVolume_pos B U b S O hR selected) hε
    (allocatedFrozenNaturalWindow_selected_card_le B U b S α O hR selected) hzero he

include hf hT hs hC hCf hfb hm in
theorem allocatedConditionalProfile_budgeted_haar_error
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (g : AllocatedFrozenJetRows B U b S O → ℂ) (hg : Measurable g)
    {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ z, (¬∀ a, selected a → z a ∈ allocatedFrozenNaturalWindow B U b S α O a) →
      allocatedSelectedGridMass B U b S O selected laws z = 0 ∧ g z = 0)
    (he : ∀ z, ‖(allocatedSelectedNaturalVolume B U b S O selected : ℂ) *
      (allocatedSelectedGridMass B U b S O selected laws z : ℂ) - g z‖ ≤ δ / (allocatedGridWindowEarlyVolume (G := G) B α O + 1)) :
    Integrable (fun z =>
      ((FiniteProbabilityWeights.condition
        (principalTupleWeights (α := α) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
        (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
          (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
      allocatedComplexGridMultiplier B U b S O hb o bW d
        (allocatedPartialGridApproximation B U b S O selected laws
          (allocatedSelectedNaturalVolume B U b S O selected) g) z * (profile z : ℂ)) haar ∧
    (∫ z, ‖((FiniteProbabilityWeights.condition
        (principalTupleWeights (α := α) B (layerSamplerDegree I n)
          (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
        (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
          (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
      allocatedComplexGridMultiplier B U b S O hb o bW d
        (allocatedPartialGridApproximation B U b S O selected laws
          (allocatedSelectedNaturalVolume B U b S O selected) g) z * (profile z : ℂ)‖ ∂haar) ≤
      δ * longBound := by
  let V := allocatedGridWindowEarlyVolume (G := G) B α O
  have hV : 0 ≤ V := allocatedGridWindowEarlyVolume_nonneg (G := G) B α O
  have hVp : 0 < V + 1 := by linarith
  have hε : 0 ≤ δ / (V + 1) := div_nonneg hδ.le hVp.le
  have h := allocatedConditionalProfile_natural_haar_error B U b hR hσ S x rows hb o bW d ν q y₀ hcell
    selected f hf hT hs hC hCf hfb hm hperiod g hg hε hzero he
  refine ⟨h.1, h.2.trans ?_⟩
  have hlong : 0 ≤ longBound := by
    have hc : 0 ≤ C := zero_le_one.trans hC
    positivity
  have heV : δ / (V + 1) * V ≤ δ := by
    calc
      _ ≤ δ / (V + 1) * (V + 1) := mul_le_mul_of_nonneg_left (by linarith) hε
      _ = δ := div_mul_cancel₀ δ hVp.ne'
  apply mul_le_mul_of_nonneg_right _ hlong
  exact (mul_le_mul_of_nonneg_left
    (allocatedSelectedNaturalWindowVolume_le_early B α O U b S selected) hε).trans heV

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedLongResidueProfile
noncomputable section
namespace OAI

section

namespace Erdos3

theorem principalResidueLabel_eq_of_dvd {D α : Type*} {B : D → Type*} {h : D → ℕ}
    {L : PrincipalTupleIndex B h → ℕ}
    (y y₀ : PrincipalIntegerTuples B h α L) {q refined : ℕ}
    (hdiv : q ∣ refined)
    (hlabel : principalResidueLabel refined y = principalResidueLabel refined y₀) :
    principalResidueLabel q y = principalResidueLabel q y₀ := by
  exact integerResidueMatrix_reduce (fun j i => (y j i : ℤ))
    (fun j i => (y₀ j i : ℤ)) hdiv hlabel

namespace VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "quarter" => (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

variable (u : PrincipalAxisTuples (B := B) (h := layerSamplerDegree I n) (α := α)
  (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v v₀ : PrincipalAxisTuples (B := B) (h := layerSamplerDegree I n) (α := α)
  (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S))

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedCoveredProfileDensity_long_residue_eq (q : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hlabel : principalResidueLabel q v = principalResidueLabel q v₀)
    (f : AllocatedLongJetRows B U b S O → ℝ) :
    allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d quarter f =
      allocatedCoveredProfileDensity B U b hR hσ S x u v₀ rows hb o bW d quarter f := by
  have hwhole : principalResidueLabel q (principalAxisJoin grid u v) =
      principalResidueLabel q (principalAxisJoin grid u v₀) := by
    rw [principalResidueLabel_join, principalResidueLabel_join, hlabel]
  have hgridless : allocatedGridlessCoveredProfile B U b S x u v rows hb o bW d f =
      allocatedGridlessCoveredProfile B U b S x u v₀ rows hb o bW d f := by
    have heq := allocatedWholeGridlessProfile_eq B U b S x
      (principalAxisJoin grid u v) (principalAxisJoin grid u v₀) rows hb o bW d q hperiod hwhole f
    simpa only [principalAxisRestrict_join_left, principalAxisRestrict_join_right] using heq
  have hgrid : allocatedGridJetDensity B U b hR hσ S x u v rows =
      allocatedGridJetDensity B U b hR hσ S x u v₀ rows := by
    funext z
    simp only [allocatedGridJetDensity_frozen_blocks B U b hR hσ S u rows]
  rw [allocatedCoveredProfileDensity_grid_multiplier,
    allocatedCoveredProfileDensity_grid_multiplier, hgrid, hgridless]

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedMaskedProfile_eq_whole_of_long_residue (q : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hlabel : principalResidueLabel q v₀ = principalResidueLabel q v)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod q))
    (hresidue : ∀ j, integerResidueMatrix
      (allocatedNonkernelJetMatrix B U b S x u rows j v) q = residue j)
    (f : ((Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ) :
    allocatedCoveredProfileDensity B U b hR hσ S x u v₀ rows hb o bW d quarter
      (allocatedLongProfileDensity B U b S x rows q residue f) =
    allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d
      (principalAxisJoin grid u v) q f := by
  simp only [allocatedWholeMaskedCoveredProfile,
    principalAxisRestrict_join_left, principalAxisRestrict_join_right]
  rw [show (fun j => integerResidueMatrix
    (allocatedNonkernelJetMatrix B U b S x u rows j v) q) = residue from funext hresidue]
  exact allocatedCoveredProfileDensity_long_residue_eq B U b hR hσ S x rows hb o bW d
    u v₀ v q hperiod hlabel _

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRefinedWholeReference
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

local notation "frozenTuple" => PrincipalAxisTuples (α := Fin dim) grid sides
local notation "label" => (PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a))
  (fun a => layerSamplerDegree I n (Subtype.val a)) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q))
local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides
local notation "refined" => residueRefinedPeriod modulus q

noncomputable def allocatedRefinedWholeTerm
    (profile : frozenTuple → label → EuclideanJetLayers U O → ℂ)
    (y : fullTuple) : ℂ :=
  let u := principalAxisRestrict grid y
  let r := principalResidueLabel refined (principalAxisRestrict (fun a => ¬grid a) y)
  ∑ t : cells × window,
    allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
      reference N hW mesh base cells test u r t *
    profile u r (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q
      reference base cells u r t.1 t.2.val))

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedComplexReference_whole
    (profile : frozenTuple → label → EuclideanJetLayers U O → ℂ) :
    allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z profile =
    (whole).complexMean (allocatedRefinedWholeTerm (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile) /
      (Z : ℂ) := by
  unfold allocatedRefinedComplexReference allocatedRefinedWholeTerm
  rw [principalTupleWeights_partition grid sides (allocatedPrincipalSides_pos B U b S)]
  simp only [principalAxisRestrict_join_left, principalAxisRestrict_join_right,
    FiniteProbabilityWeights.fiberLaw_complexMean]
  rfl

noncomputable def allocatedWholeProfileReferenceTerm
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple) : ℂ :=
  let u := principalAxisRestrict grid y
  let r := principalResidueLabel refined (principalAxisRestrict (fun a => ¬grid a) y)
  ∑ t : cells × window,
    allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
      reference N hW mesh base cells test u r t *
    profile y (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q
      reference base cells u r t.1 t.2.val))

noncomputable def allocatedWholeResidueProfile
    (profile : (∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) →
      AllocatedLongJetRows B U b S O → ℝ) (y : fullTuple) : EuclideanJetLayers U O → ℝ :=
  let u := principalAxisRestrict grid y
  let v := principalAxisRestrict (fun a => ¬grid a) y
  allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d
    (fun j _ => standardLatticeClosedQuarterBox (J j))
    (profile (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus))

omit [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedFamilyReference_whole
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hRefined : 0 < refined)
    (hsize : ∀ a, (Fintype.card (Fin dim) + 1) * refined ≤
      principalAxisLength (fun a => ¬grid a) sides a)
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (hresidue : ∀ u r v,
      (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 →
      ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue u r j)
    (profile : (∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) →
      AllocatedLongJetRows B U b S O → ℝ)
    (factor : EuclideanJetLayers U O → ℂ) :
    allocatedRefinedComplexReference (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test Z
      (fun u r z => (allocatedCoveredProfileDensity B U b hR hσ S x u (reference u r) rows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (profile (residue u r)) z : ℂ) * factor z) =
    (whole).complexMean (allocatedWholeProfileReferenceTerm (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test
      (fun y z => (allocatedWholeResidueProfile B U b hR hσ S x rows modulus hb o bW d profile y z : ℂ) * factor z)) /
      (Z : ℂ) := by
  rw [allocatedRefinedComplexReference_whole]
  apply congrArg (fun z : ℂ => z / (Z : ℂ))
  apply (whole).complexMean_congr_support
  intro y hy
  let u := principalAxisRestrict grid y
  let v := principalAxisRestrict (fun a => ¬grid a) y
  let r := principalResidueLabel refined v
  have hlong : (long).weight v ≠ 0 := by
    have heq := principalTupleWeights_partition_weight grid sides
      (allocatedPrincipalSides_pos B U b S) y
    rw [heq] at hy
    exact (mul_ne_zero_iff.mp hy).2
  have hmass := principalResidueCell_mass_pos
    (fun a : {a // ¬grid a} => B a.val) (fun a => layerSamplerDegree I n a.val)
    (principalAxisLength (fun a => ¬grid a) sides)
    (fun a => allocatedPrincipalSides_pos B U b S ⟨a.1.val, a.2⟩)
    refined hRefined r hsize
  have hcond : (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 := by
    have hlaw : allocatedLongResidueWeights B U b S refined hRefined r hsize =
        (long).condition (Finset.univ.filter (fun w => principalResidueLabel refined w = r)) hmass := by
      exact principalResidueWeights_eq_condition
        (fun a : {a // ¬grid a} => B a.val) (fun a => layerSamplerDegree I n a.val)
        (principalAxisLength (fun a => ¬grid a) sides)
        (fun a => allocatedPrincipalSides_pos B U b S ⟨a.1.val, a.2⟩)
        refined hRefined r hsize
    rw [hlaw]
    change ((if v ∈ Finset.univ.filter (fun w => principalResidueLabel refined w = r)
      then (long).weight v else 0) /
        (long).mass (Finset.univ.filter (fun w => principalResidueLabel refined w = r))) ≠ 0
    have hv : v ∈ Finset.univ.filter (fun w => principalResidueLabel refined w = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    rw [ite_eq_left hv]
    exact div_ne_zero hlong hmass.ne'
  have hlabel : principalResidueLabel modulus (reference u r) = principalResidueLabel modulus v :=
    principalResidueLabel_eq_of_dvd _ _ ⟨∏ t, q t, rfl⟩ (href u r)
  have heq : allocatedCoveredProfileDensity B U b hR hσ S x u (reference u r) rows hb o bW d
      (fun j _ => standardLatticeClosedQuarterBox (J j)) (profile (residue u r)) =
      allocatedWholeResidueProfile B U b hR hσ S x rows modulus hb o bW d profile y := by
    unfold allocatedWholeResidueProfile
    change allocatedCoveredProfileDensity B U b hR hσ S x u (reference u r) rows hb o bW d
      (fun j _ => standardLatticeClosedQuarterBox (J j)) (profile (residue u r)) =
      allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (profile (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus))
    rw [show (fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus) =
      residue u r from funext (hresidue u r v hcond)]
    exact allocatedCoveredProfileDensity_long_residue_eq B U b hR hσ S x rows hb o bW d
      u (reference u r) v modulus hperiod hlabel _
  unfold allocatedRefinedWholeTerm allocatedWholeProfileReferenceTerm
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun z : ℝ =>
    allocatedRefinedProfileCoefficient (τ := τ) (ξ := ξ) B U b S x X hM selection hx modulus q
      reference N hW mesh base cells test u r t * ((z : ℂ) * factor
        (point (allocatedRefinedReferenceReconstruction B U b S x X modulus q
          reference base cells u r t.1 t.2.val)))) (congrFun heq _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedLocalResidueReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (X : Type*) [Fintype X]
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus] (H : X → ℝ)
variable {W : ℝ} (hW : 0 ≤ W) (mesh : ℝ)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
local notation "labels" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus)

noncomputable def allocatedResidueSpatialKernel
    (r : labels) (v : X → (Unit ⊕ Fin dim) → ℤ) : ℂ :=
  let ker := fun g => (0 : ℤ) + (x g none : ℤ)
  let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker
    (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
  let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hp W S.value
    hW (Nat.cast_pos.mpr S.positive)
  ∏ t, spatialSiteApprox (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
    (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
      (liftResidueMatrix (principalSpatialResidueColumns modulus (fun _ => (0 : ℤ)) id r)))
    modulus f (H t) 4 mesh (v t)

theorem allocatedResidueSpatialKernel_norm_le
    (hH : ∀ t, 0 < H t) (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hmesh : 0 < mesh)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (r : labels) (v : X → (Unit ⊕ Fin dim) → ℤ) (hv : v ∈ spatialWindow H 4) :
    ‖allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r v‖ ≤
      ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X := by
  let ker := fun g => (0 : ℤ) + (x g none : ℤ)
  let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker
    (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
  let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hp W S.value
    hW (Nat.cast_pos.mpr S.positive)
  obtain ⟨y, _hy⟩ := (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
    sides (allocatedPrincipalSides_pos B U b S)).exists_weight_pos
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hC := anisotropicSpatialDensityCap_nonneg selection hκ.le
  have hroot (g : G) : |(ker g : ℝ)| ≤ 1 + W := by
    have h := (allocatedPhysicalCube_root_budget B U b S (fun _ => 0) x y (.inl g)).trans hbudget
    change |(ker g : ℝ)| ≤ W at h
    linarith
  have hD (i : Fin dim) (g : G) : |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value :=
    allocatedPhysicalCube_directions_bound B U b S x y i (.inl g)
  have hminor : 1 / (M : ℝ) ≤
      |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) / (S.value : ℝ))).det| := by
    change 1 / (M : ℝ) ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hf := (canonicalSpatialSiteDensity_bounds selection ker (scalarCubeDifferenceMatrix x) hp
    hW (Nat.cast_pos.mpr S.positive) (by exact_mod_cast S.positive) hκ hroot hD hminor).1
  exact residueSpatialSite_norm_le _ _ modulus hperiod (fun _ : X => f) H (by norm_num) hmesh hC
    (fun _ => hf) (fun _ => principalSpatialResidueColumns modulus (fun _ => (0 : ℤ)) id r) v
    ((mem_spatialWindow_scaled_iff H hH 4 v).mp hv)

noncomputable def allocatedResidueSpatialWindowWeight
    (r : labels) (v : X → (Unit ⊕ Fin dim) → ℤ) : ℂ :=
  if v ∈ spatialWindow H 4 then
    allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r v
  else 0

theorem allocatedResidueSpatialWindowWeight_norm_le
    (hH : ∀ t, 0 < H t) (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hmesh : 0 < mesh)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection))
    (r : labels) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    ‖allocatedResidueSpatialWindowWeight B U b S x X hM selection hx modulus H hW mesh r v‖ ≤
      ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ))) ^ Fintype.card X := by
  unfold allocatedResidueSpatialWindowWeight
  split_ifs with hv
  · exact allocatedResidueSpatialKernel_norm_le B U b S x X hM selection hx modulus H hW mesh
      hH hbudget hmesh hperiod r v hv
  · rw [norm_zero]
    exact pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg modulus) _)
      (anisotropicSpatialDensityCap_nonneg selection (one_div_nonneg.mpr (Nat.cast_nonneg M)))) _

variable (q : X → ℕ) {τ : ℝ}
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
    (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
    (allocatedPrincipalSides B U b S))

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedRefinedSpatialKernel_residue
    (N : X → ℕ)
    (u : PrincipalAxisTuples (α := Fin dim) grid sides)
    (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) :
    allocatedRefinedSpatialKernel (τ := τ) B U b S x X hM selection hx modulus q reference N hW mesh u r =
      allocatedResidueSpatialKernel B U b S x X hM selection hx modulus (trimmedSpatialRootScale τ N q) hW mesh
        (principalResidueLabel modulus (principalAxisJoin grid u (reference u r))) := by
  funext v
  simp only [allocatedRefinedSpatialKernel, allocatedResidueSpatialKernel, principalSpatialColumns_residue]

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedRefinedSpatialKernel_whole_residue
    (N : X → ℕ)
    (href : ∀ u r, principalResidueLabel (residueRefinedPeriod modulus q) (reference u r) = r)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides) :
    allocatedRefinedSpatialKernel (τ := τ) B U b S x X hM selection hx modulus q reference N hW mesh
      (principalAxisRestrict grid y)
      (principalResidueLabel (residueRefinedPeriod modulus q) (principalAxisRestrict (fun a => ¬grid a) y)) =
      allocatedResidueSpatialKernel B U b S x X hM selection hx modulus (trimmedSpatialRootScale τ N q) hW mesh
        (principalResidueLabel modulus y) := by
  rw [allocatedRefinedSpatialKernel_residue]
  have hlabel := principalResidueLabel_eq_of_dvd
    (reference (principalAxisRestrict grid y)
      (principalResidueLabel (residueRefinedPeriod modulus q) (principalAxisRestrict (fun a => ¬grid a) y)))
    (principalAxisRestrict (fun a => ¬grid a) y) ⟨∏ t, q t, rfl⟩
    (href (principalAxisRestrict grid y)
      (principalResidueLabel (residueRefinedPeriod modulus q) (principalAxisRestrict (fun a => ¬grid a) y)))
  rw [principalResidueLabel_join, hlabel, ← principalResidueLabel_join, principalAxisJoin_restrict]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical Matrix

noncomputable def allocatedSpatialCoefficientCap {G : Type*} [Fintype G] {dim : ℕ}
    (X : Type*) [Fintype X] (selection : Fin dim ↪ G) (M modulus : ℕ) (mesh : ℝ) : ℝ :=
  ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
    (intervalSiteCount 4 mesh : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
    ((modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) *
      anisotropicSpatialDensityCap selection (1 / (M : ℝ)))) ^ Fintype.card X

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (X : Type*) [Fintype X]
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus] {W : ℝ} (hW : 0 ≤ W) (mesh : ℝ)

local notation "labels" => PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus
local notation "terms" => X → SpatialSiteLabel (Fin dim) modulus 4 mesh

noncomputable def allocatedSpatialExpansionCoefficient (r : labels) (t : terms) : ℂ :=
  let ker := fun g => (0 : ℤ) + (x g none : ℤ)
  let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker
    (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
  let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hp W S.value
    hW (Nat.cast_pos.mpr S.positive)
  ∏ z : X, spatialSiteCoefficient (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
    (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
      (liftResidueMatrix (principalSpatialResidueColumns modulus (fun _ => (0 : ℤ)) id r)))
    modulus f 4 mesh (t z)

theorem allocatedResidueSpatialKernel_expansion (H : X → ℝ) (r : labels)
    (v : X → (Unit ⊕ Fin dim) → ℤ) :
    allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r v =
      ∑ t : terms, allocatedSpatialExpansionCoefficient B U b S x X hM selection hx modulus hW mesh r t *
        ∏ i, vectorResidueSiteWeight 4 mesh H (fun z => (t z).1 i) (fun z => (t z).2 i)
          (fun z => spatialStar (v z) i) := by
  unfold allocatedResidueSpatialKernel allocatedSpatialExpansionCoefficient
  exact vectorSpatialSiteExpansion _ _ modulus _ H 4 mesh v

theorem allocatedSpatialExpansionCoefficient_sum_le
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ))
          (scalarCubeDifferenceMatrix x) selection)) (r : labels) :
    (∑ t : terms, ‖allocatedSpatialExpansionCoefficient B U b S x X hM selection hx modulus hW mesh r t‖) ≤
      allocatedSpatialCoefficientCap X selection M modulus mesh := by
  let ker := fun g => (0 : ℤ) + (x g none : ℤ)
  let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker
    (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
  let f := canonicalSpatialSiteDensity selection ker (scalarCubeDifferenceMatrix x) hp W S.value
    hW (Nat.cast_pos.mpr S.positive)
  obtain ⟨y, _hy⟩ := (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).exists_weight_pos
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hroot (g : G) : |(ker g : ℝ)| ≤ 1 + W := by
    have h := (allocatedPhysicalCube_root_budget B U b S (fun _ => 0) x y (.inl g)).trans hbudget
    change |(ker g : ℝ)| ≤ W at h
    linarith
  have hD (i : Fin dim) (g : G) : |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value :=
    allocatedPhysicalCube_directions_bound B U b S x y i (.inl g)
  have hminor : 1 / (M : ℝ) ≤
      |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) / (S.value : ℝ))).det| := by
    change 1 / (M : ℝ) ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hf := (canonicalSpatialSiteDensity_bounds selection ker (scalarCubeDifferenceMatrix x) hp
    hW (Nat.cast_pos.mpr S.positive) (by exact_mod_cast S.positive) hκ hroot hD hminor).1
  let extra := Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection)
    (liftResidueMatrix (principalSpatialResidueColumns modulus (fun _ => (0 : ℤ)) id r))
  have hfull : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection) extra := by
    dsimp only [extra]
    rw [pivotFullImage_split]
    exact hperiod.trans le_sup_left
  have hindex : ((pivotFullImage (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
      extra).toAddSubgroup.index : ℝ) ≤ (modulus : ℝ) ^ Fintype.card (Unit ⊕ Fin dim) := by
    exact_mod_cast residueLatticeImage_index_le _ modulus hfull
  exact vectorSpatialSiteCoefficient_sum_bound _ (fun _ : X => extra) modulus (fun _ => f)
    4 mesh (fun _ => hindex) (fun _ => hf)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (X : Type*) [Fintype X]
variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus] (H : X → ℝ)

variable {W : ℝ} (hW : 0 ≤ W) (mesh : ℝ)

theorem allocatedResidueSpatialKernel_remesh (Q : ℝ≥0) (hQ : 1 ≤ Q)
    (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
    (hroot : ∀ g, |((x g none : ℤ) : ℝ)| ≤ 1 + W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (hH : ∀ t, 0 < H t) (hmesh : 0 < mesh) (coarse : ℝ) (hcoarse : 0 < coarse)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus)
    (v : X → (Unit ⊕ Fin dim) → ℤ) (hv : v ∈ spatialWindow H 4) :
    ‖allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r v -
      allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW coarse r v‖ ≤
      Fintype.card X *
        (4 * (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (mesh + coarse)) *
        (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X := by
  let root := fun g => (0 : ℤ) + (x g none : ℤ)
  let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection
  let C := Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)
    (liftResidueMatrix (principalSpatialResidueColumns modulus (fun _ => (0 : ℤ)) id r))
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x root hκ hx
  let f := canonicalSpatialSiteDensity selection root (scalarCubeDifferenceMatrix x) hp W S.value
    hW (Nat.cast_pos.mpr S.positive)
  have hL1 : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hroot' : ∀ g, |(root g : ℝ)| ≤ 1 + W := by
    intro g
    simpa only [root, zero_add] using hroot g
  have hD : ∀ i g, |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value := by
    intro i g
    have hg := Finset.mem_Ico.mp (x g (some i)).property
    change |((x g (some i) : ℤ) : ℝ)| ≤ S.value
    exact_mod_cast abs_le.mpr ⟨hg.1, hg.2.le⟩
  have hminor : 1 / (M : ℝ) ≤
      |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) / (S.value : ℝ))).det| := by
    change 1 / (M : ℝ) ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hf := canonicalSpatialSiteDensity_lipschitz_ratio selection root (scalarCubeDifferenceMatrix x)
    hp hW (Nat.cast_pos.mpr S.positive) hκ hroot' hD hminor hQ hratio
  have hcap := (canonicalSpatialSiteDensity_bounds selection root (scalarCubeDifferenceMatrix x)
    hp hW (Nat.cast_pos.mpr S.positive) hL1 hκ hroot' hD hminor).1
  have hfull : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤ pivotFullImage A C := by
    dsimp only [A, C]
    rw [pivotFullImage_split]
    exact hperiod.trans le_sup_left
  have hi : ((pivotFullImage A C).toAddSubgroup.index : ℝ) ≤
      (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) := by
    exact_mod_cast residueLatticeImage_index_le _ modulus hfull
  have hv' := (mem_spatialWindow_scaled_iff H hH 4 v).mp hv
  have h := vectorSpatialSiteApprox_remesh A (fun _ : X => C) modulus (fun _ => hfull)
    (fun _ => f) (fun _ => hf) H (by positivity)
    (anisotropicSpatialDensityCap_nonneg selection hκ.le) (fun _ => hi) (fun _ => hcap)
    (by norm_num : (0 : ℝ) < 4) hmesh hcoarse v hv'
  simpa only [allocatedResidueSpatialKernel, f, A, C, root, hp, NNReal.coe_mul,
    Real.coe_toNNReal _ (anisotropicSpatialDensityLip_nonneg selection hκ.le)] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset (Fin dim))

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

local notation "whole" => principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides (allocatedPrincipalSides_pos B U b S)
local notation "frozen" => allocatedFrozenTupleWeights (α := Fin dim) B U b S
local notation "long" => allocatedLongTupleWeights (α := Fin dim) B U b S

variable {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (q : X → ℕ)
variable [NeZero (residueRefinedPeriod modulus q)]
variable (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
  (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
  ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Kcov : Fin m → Type*} [∀ j, Fintype (Kcov j)]
variable (bW : ∀ j, Module.Basis (Kcov j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S) → EuclideanJetLayers U O → ℝ)
variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (C₀ ρ δ mesh : ℝ) (base : X → ℤ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (point : (X → (Unit ⊕ Fin dim) → ℤ) → EuclideanJetLayers U O)
variable (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) (Cg Z : ℝ)

local notation "frozenTuple" => PrincipalAxisTuples (α := Fin dim) grid sides
local notation "label" => (PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a))
  (fun a => layerSamplerDegree I n (Subtype.val a)) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q))
local notation "window" => spatialWindow (α := Fin dim) (trimmedSpatialRootScale τ N q) 4

local notation "fullTuple" => PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) sides
local notation "refined" => residueRefinedPeriod modulus q

noncomputable def allocatedResidueWeightedProfileTerm
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple) : ℂ :=
  let u := principalAxisRestrict grid y
  let r := principalResidueLabel refined (principalAxisRestrict (fun a => ¬grid a) y)
  let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
  let A := ∏ t, ∏ i, physicalSpatialOutputScale (Fin dim)
    (trimmedSpatialRootScale τ N q t) (trimmedSpatialSlopeScale W τ N q t) S.value i
  let reconstruction := allocatedRefinedReferenceReconstruction B U b S x X modulus q reference base cells u r
  ∑ t : cells × window,
    (selectedResidueCellWeight q cells V t.1 : ℂ) *
      (allocatedResidueSpatialKernel B U b S x X hM selection hx modulus
        (trimmedSpatialRootScale τ N q) hW mesh (principalResidueLabel modulus y) t.2.val / (A : ℂ)) *
      test (reconstruction t.1 t.2.val) * profile y (point (reconstruction t.1 t.2.val))

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
  [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
  [NeZero (residueRefinedPeriod modulus q)] in
theorem allocatedWholeProfileReferenceTerm_residue_weighted
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (profile : fullTuple → EuclideanJetLayers U O → ℂ) (y : fullTuple) :
    allocatedWholeProfileReferenceTerm (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile y =
    allocatedResidueWeightedProfileTerm (τ := τ) (ξ := ξ)
      B U b S x X hM selection hx modulus q reference N hW mesh base cells point test profile y := by
  have hker := allocatedRefinedSpatialKernel_whole_residue (τ := τ)
    B U b S x X hM selection hx modulus hW mesh q reference N href y
  simp only [allocatedWholeProfileReferenceTerm, allocatedResidueWeightedProfileTerm,
    allocatedRefinedProfileCoefficient, hker]

noncomputable def allocatedWholeIdealReference (δ : ℝ≥0) : ℂ :=
  let f := physicalActiveProfileIdeal (G := G) (B := B) (G × Option (Fin dim)) (layerSamplerDegree I n)
    grid (fun a => rows a.val.1) (fun a => R a.1) (fun a => hR a.1) δ
  (whole).complexMean (allocatedResidueWeightedProfileTerm (τ := τ) (ξ := ξ)
    B U b S x X hM selection hx modulus q reference N hW mesh base cells point test
    (fun y z => (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y modulus f z : ℂ))) /
      (Z : ℂ)

omit [∀ j, DecidableEq (O j)] in
theorem allocatedRefinedIdealReference_residue_weighted (δ : ℝ≥0)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hRefined : 0 < refined)
    (hsize : ∀ a, (Fintype.card (Fin dim) + 1) * refined ≤
      principalAxisLength (fun a => ¬grid a) sides a)
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (hresidue : ∀ u r v,
      (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 →
      ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue u r j) :
    allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
      B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
      N hW mesh base cells point test Z δ =
    allocatedWholeIdealReference (τ := τ) (ξ := ξ)
      B U b hR hσ S x rows X hM selection hx modulus q reference hb o bW d
      N hW mesh base cells point test Z δ := by
  let f := physicalActiveProfileIdeal (G := G) (B := B) (G × Option (Fin dim)) (layerSamplerDegree I n)
    grid (fun a => rows a.val.1) (fun a => R a.1) (fun a => hR a.1) δ
  have h := allocatedRefinedFamilyReference_whole (τ := τ) (ξ := ξ)
    B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
    N hW mesh base cells point test Z hperiod hRefined hsize href hresidue
    (fun r => allocatedLongProfileDensity B U b S x rows modulus r f) (fun _ => 1)
  have hfirst : allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
      B U b hR hσ S x rows X hM selection hx modulus q reference residue hb o bW d
      N hW mesh base cells point test Z δ =
      (whole).complexMean (allocatedWholeProfileReferenceTerm (τ := τ) (ξ := ξ)
        B U b S x X hM selection hx modulus q reference N hW mesh base cells point test
        (fun y z => (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y modulus f z : ℂ))) /
          (Z : ℂ) := by
    rw [allocatedRefinedIdealReference_as_complex]
    simpa only [mul_one, allocatedRefinedIdealProfile, allocatedWholeResidueProfile,
      allocatedWholeMaskedCoveredProfile] using h
  rw [hfirst]
  unfold allocatedWholeIdealReference
  apply congrArg (fun z : ℂ => z / (Z : ℂ))
  apply congrArg (whole).complexMean
  funext y
  exact allocatedWholeProfileReferenceTerm_residue_weighted (τ := τ) (ξ := ξ)
    B U b S x X hM selection hx modulus q reference N hW mesh base cells point test href _ y

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical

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

theorem exists_allocatedWholeResidueReference (modulus : ℕ) (hmodulus : 0 < modulus)
    (hsize : ∀ a, (Fintype.card (Fin dim) + 1) * modulus ≤ sides a) :
    ∃ reference : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus) → fullTuple,
      ∀ r, principalResidueLabel modulus (reference r) = r ∧
        (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n) sides
          (allocatedPrincipalSides_pos B U b S)).weight (reference r) ≠ 0 := by
  have h := fun r => principalResidue_positive_witness B (layerSamplerDegree I n) sides
    (allocatedPrincipalSides_pos B U b S) modulus hmodulus hsize r
  exact ⟨fun r => (h r).choose, fun r => (h r).choose_spec⟩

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

noncomputable def allocatedReferenceTupleOfWhole (y : fullTuple) : fullTuple :=
  principalAxisJoin grid (principalAxisRestrict grid y)
    (reference (principalAxisRestrict grid y)
      (principalResidueLabel refined (principalAxisRestrict (fun a => ¬grid a) y)))

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedReferenceTupleOfWhole_label
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r) (y : fullTuple) :
    principalResidueLabel refined (allocatedReferenceTupleOfWhole B U b S X modulus q reference y) =
      principalResidueLabel refined y := by
  unfold allocatedReferenceTupleOfWhole
  rw [principalResidueLabel_join, href, ← principalResidueLabel_join, principalAxisJoin_restrict]

variable (x : G → IntegerScalarCubeBox (Fin dim) S.value)

noncomputable def allocatedWholeResidueReconstruction (base : X → ℤ)
    (r : labels) (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q) :=
  physicalResidueReconstruction
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (wholeReference r))
    (allocatedPhysicalCubeDirections B U b S x (wholeReference r)) base
    (boundedColumnResidueRepresentative q a) q

noncomputable def allocatedResidueReferenceShift (y : fullTuple)
    (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q) :=
  let old := allocatedReferenceTupleOfWhole B U b S X modulus q reference y
  let chosen := wholeReference (principalResidueLabel refined y)
  physicalResidueOffsetShift
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x old)
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x chosen)
    (allocatedPhysicalCubeDirections B U b S x old)
    (allocatedPhysicalCubeDirections B U b S x chosen)
    (boundedColumnResidueRepresentative q a) q

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedResidueReferenceShift_spec
    (hq : ∀ t, 0 < q t)
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (hwhole : ∀ r, principalResidueLabel refined (wholeReference r) = r)
    (base : X → ℤ) (y : fullTuple)
    (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q) :
    let shift := allocatedResidueReferenceShift B U b S X modulus q reference wholeReference x y a
    (∀ t, shift t ∈ integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ)) ∧
    (∀ v, physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x
        (allocatedReferenceTupleOfWhole B U b S X modulus q reference y))
      (allocatedPhysicalCubeDirections B U b S x
        (allocatedReferenceTupleOfWhole B U b S X modulus q reference y)) base
      (boundedColumnResidueRepresentative q a) q v =
        allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
          (principalResidueLabel refined y) a (v + shift)) ∧
    (∀ t i, |(shift t i : ℝ)| ≤ Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) := by
  have hlabel : principalResidueLabel refined
      (allocatedReferenceTupleOfWhole B U b S X modulus q reference y) =
      principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) := by
    rw [allocatedReferenceTupleOfWhole_label B U b S X modulus q reference href, hwhole]
  have hrep (k) (t) : |(boundedColumnResidueRepresentative q a (k,t) : ℝ)| ≤ q t := by
    have h := boundedColumnResidueRepresentative_bounds q hq a (k,t)
    rw [abs_of_nonneg (by exact_mod_cast h.1 :
      (0 : ℝ) ≤ boundedColumnResidueRepresentative q a (k,t))]
    exact_mod_cast h.2.le
  exact allocatedPhysicalResidue_whole_offset_shift B U b S (fun _ => 0) x
    (allocatedReferenceTupleOfWhole B U b S X modulus q reference y)
    (wholeReference (principalResidueLabel refined y)) base
    (boundedColumnResidueRepresentative q a) q hq modulus refined
    (stride_mul_dvd_residueRefinedPeriod modulus q) hlabel hrep

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedResidueReferenceShift_normalized
    (hq : ∀ t, 0 < q t)
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (hwhole : ∀ r, principalResidueLabel refined (wholeReference r) = r)
    (H : X → ℝ) (hH : ∀ t, 0 < H t) {ε : ℝ} (hε : 0 ≤ ε)
    (hsize : ∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ ε * H t)
    (y : fullTuple) (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q) :
    ∀ t, ‖fun i => ((allocatedResidueReferenceShift B U b S X modulus q reference wholeReference x y a t i : ℤ) : ℝ) /
      H t‖ ≤ ε := by
  have hbound := (allocatedResidueReferenceShift_spec B U b S X modulus q reference wholeReference x
    hq href hwhole (fun _ => 0) y a).2.2
  intro t
  apply (pi_norm_le_iff_of_nonneg hε).2
  intro i
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hH t)]
  exact (div_le_iff₀ (hH t)).mpr ((hbound t i).trans (hsize t))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical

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

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedResidueReferenceShift_spec_at
    (hq : ∀ t, 0 < q t)
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (base : X → ℤ) (y : fullTuple)
    (hwhole : principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) = principalResidueLabel refined y)
    (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q) :
    let shift := allocatedResidueReferenceShift B U b S X modulus q reference wholeReference x y a
    (∀ t, shift t ∈ integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ)) ∧
    (∀ v, physicalResidueReconstruction
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x
        (allocatedReferenceTupleOfWhole B U b S X modulus q reference y))
      (allocatedPhysicalCubeDirections B U b S x
        (allocatedReferenceTupleOfWhole B U b S X modulus q reference y)) base
      (boundedColumnResidueRepresentative q a) q v =
        allocatedWholeResidueReconstruction B U b S X modulus q wholeReference x base
          (principalResidueLabel refined y) a (v + shift)) ∧
    (∀ t i, |(shift t i : ℝ)| ≤ Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) := by
  have hlabel : principalResidueLabel refined
      (allocatedReferenceTupleOfWhole B U b S X modulus q reference y) =
      principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) := by
    rw [allocatedReferenceTupleOfWhole_label B U b S X modulus q reference href, hwhole]
  have hrep (k) (t) : |(boundedColumnResidueRepresentative q a (k,t) : ℝ)| ≤ q t := by
    have h := boundedColumnResidueRepresentative_bounds q hq a (k,t)
    rw [abs_of_nonneg (by exact_mod_cast h.1 :
      (0 : ℝ) ≤ boundedColumnResidueRepresentative q a (k,t))]
    exact_mod_cast h.2.le
  exact allocatedPhysicalResidue_whole_offset_shift B U b S (fun _ => 0) x
    (allocatedReferenceTupleOfWhole B U b S X modulus q reference y)
    (wholeReference (principalResidueLabel refined y)) base
    (boundedColumnResidueRepresentative q a) q hq modulus refined
    (stride_mul_dvd_residueRefinedPeriod modulus q) hlabel hrep

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedResidueReferenceShift_normalized_at
    (hq : ∀ t, 0 < q t)
    (href : ∀ u r, principalResidueLabel refined (reference u r) = r)
    (H : X → ℝ) (hH : ∀ t, 0 < H t) {ε : ℝ} (hε : 0 ≤ ε)
    (hsize : ∀ t, Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0)) ≤ ε * H t)
    (y : fullTuple) (hwhole : principalResidueLabel refined (wholeReference (principalResidueLabel refined y)) = principalResidueLabel refined y)
    (a : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q) :
    ∀ t, ‖fun i => ((allocatedResidueReferenceShift B U b S X modulus q reference wholeReference x y a t i : ℤ) : ℝ) /
      H t‖ ≤ ε := by
  have hbound := (allocatedResidueReferenceShift_spec_at B U b S X modulus q reference wholeReference x
    hq href (fun _ => 0) y hwhole a).2.2
  intro t
  apply (pi_norm_le_iff_of_nonneg hε).2
  intro i
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hH t)]
  exact (div_le_iff₀ (hH t)).mpr ((hbound t i).trans (hsize t))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedSpatialKernelShift
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (X : Type*) [Fintype X] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus] (H : X → ℝ) {W : ℝ} (hW : 0 ≤ W) (mesh : ℝ)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedResidueSpatialKernel_shift
    (Q : ℝ≥0) (hQ : 1 ≤ Q) (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
    (hroot : ∀ g, |((x g none : ℤ) : ℝ)| ≤ 1 + W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (hH : ∀ t, 0 < H t) (hmesh : 0 < mesh) {ε : ℝ} (hε : 0 ≤ ε)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus)
    (v shift : X → (Unit ⊕ Fin dim) → ℤ)
    (hshift : ∀ t, shift t ∈ integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ))
    (hsize : ∀ t, ‖fun i => (shift t i : ℝ) / H t‖ ≤ ε)
    (hv : v ∈ spatialWindow H 4) (hvs : v + shift ∈ spatialWindow H 4) :
    ‖allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r (v + shift) -
      allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r v‖ ≤
      Fintype.card X *
        ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (8 * mesh + ε)) *
        (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X := by
  let root := fun g => (0 : ℤ) + (x g none : ℤ)
  let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection
  let C := Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)
    (liftResidueMatrix (principalSpatialResidueColumns modulus (fun _ => (0 : ℤ)) id r))
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x root hκ hx
  let f := canonicalSpatialSiteDensity selection root (scalarCubeDifferenceMatrix x) hp W S.value
    hW (Nat.cast_pos.mpr S.positive)
  have hL1 : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hroot' : ∀ g, |(root g : ℝ)| ≤ 1 + W := by
    intro g
    simpa only [root, zero_add] using hroot g
  have hD : ∀ i g, |(scalarCubeDifferenceMatrix x i g : ℝ)| ≤ S.value := by
    intro i g
    have hg := Finset.mem_Ico.mp (x g (some i)).property
    change |((x g (some i) : ℤ) : ℝ)| ≤ S.value
    exact_mod_cast abs_le.mpr ⟨hg.1, hg.2.le⟩
  have hminor : 1 / (M : ℝ) ≤
      |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (selection j) : ℝ) / (S.value : ℝ))).det| := by
    change 1 / (M : ℝ) ≤ |(normalizedScalarCubePivot selection x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  have hf := canonicalSpatialSiteDensity_lipschitz_ratio selection root (scalarCubeDifferenceMatrix x)
    hp hW (Nat.cast_pos.mpr S.positive) hκ hroot' hD hminor hQ hratio
  have hcap := (canonicalSpatialSiteDensity_bounds selection root (scalarCubeDifferenceMatrix x)
    hp hW (Nat.cast_pos.mpr S.positive) hL1 hκ hroot' hD hminor).1
  have hfull : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤ pivotFullImage A C := by
    dsimp only [A, C]
    rw [pivotFullImage_split]
    exact hperiod.trans le_sup_left
  have hi : ((pivotFullImage A C).toAddSubgroup.index : ℝ) ≤
      (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) := by
    exact_mod_cast residueLatticeImage_index_le _ modulus hfull
  have h := vectorSpatialSiteApprox_shift A (fun _ : X => C) modulus (fun _ => hfull)
    (fun _ => f) (fun _ => hf) H (by positivity)
    (anisotropicSpatialDensityCap_nonneg selection hκ.le) hε (fun _ => hi) (fun _ => hcap)
    (by norm_num : (0 : ℝ) < 4) hmesh v shift (fun t => hfull (hshift t)) hsize
    ((mem_spatialWindow_scaled_iff H hH 4 v).mp hv)
    ((mem_spatialWindow_scaled_iff H hH 4 (v + shift)).mp hvs)
  simpa only [allocatedResidueSpatialKernel, f, A, C, root, hp, Pi.add_apply, NNReal.coe_mul,
    Real.coe_toNNReal _ (anisotropicSpatialDensityLip_nonneg selection hκ.le)] using h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSpatialTermSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)

omit [DecidableEq G] in
theorem allocatedKernel_coefficient_sum {W : ℝ}
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (c : Option (Fin dim)) : (∑ g, |((x g c : ℤ) : ℝ)|) ≤ W := by
  have hcard : Fintype.card G ≤ Fintype.card (LayerSamplerVariables G I n B) :=
    Fintype.card_le_of_injective (Sum.inl : G → LayerSamplerVariables G I n B) Sum.inl_injective
  have hwb : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) * (S.value : ℝ) ≤ W := by
    simpa only [allocatedPhysicalRootBudget, Int.cast_zero, abs_zero, Finset.sum_const_zero, zero_add] using hbudget
  have hsum : (∑ g, |((x g c : ℤ) : ℝ)|) ≤ (Fintype.card G : ℝ) * S.value := by
    calc
      _ ≤ ∑ _g : G, (S.value : ℝ) := by
        apply Finset.sum_le_sum
        intro g _
        have hg := Finset.mem_Ico.mp (x g c).property
        exact_mod_cast abs_le.mpr ⟨hg.1, hg.2.le⟩
      _ = _ := by simp
  exact hsum.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg S.value)).trans hwb)

variable (X : Type*) [Fintype X] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus] (H : X → ℝ) {W : ℝ} (hW : 0 ≤ W) (mesh : ℝ)

theorem allocatedResidueSpatialKernel_zero_outside
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hH : ∀ t, 0 < H t) (hmesh : 0 < mesh)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus)
    (v : X → (Unit ⊕ Fin dim) → ℤ) (hv : v ∉ spatialWindow H (3 + 2 * mesh)) :
    allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r v = 0 := by
  have hcoords : ¬ ∀ t i, |((spatialStar (v t) i : ℤ) : ℝ) / H t| ≤ 3 + 2 * mesh :=
    fun h => hv ((mem_spatialWindow_scaled_iff H hH (3 + 2 * mesh) v).2 h)
  push Not at hcoords
  obtain ⟨t, i, hi⟩ := hcoords
  let root := fun g => (0 : ℤ) + (x g none : ℤ)
  let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x root
    (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
  have hroot : (∑ g, |(root g : ℝ)|) ≤ W := by
    simpa only [root, zero_add] using allocatedKernel_coefficient_sum B U b S x hbudget none
  have hD : ∀ i, (∑ g, |(scalarCubeDifferenceMatrix x i g : ℝ)|) ≤ 1 + W := by
    intro i
    have h := allocatedKernel_coefficient_sum B U b S x hbudget (some i)
    change (∑ g, |((x g (some i) : ℤ) : ℝ)|) ≤ 1 + W
    linarith
  unfold allocatedResidueSpatialKernel
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  apply spatialSiteApprox_zero_outside _ _ modulus _ (H t) 4 mesh 3 hmesh
  · exact canonicalSpatialSiteDensity_zero_outside selection root (scalarCubeDifferenceMatrix x)
      hp hW (Nat.cast_pos.mpr S.positive) hroot hD
  · exact ⟨i, hi⟩

theorem allocatedResidueSpatialWindowWeight_eq_kernel
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hH : ∀ t, 0 < H t) (hmesh : 0 < mesh) (hmargin : 3 + 2 * mesh ≤ 4)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus)
    (v : X → (Unit ⊕ Fin dim) → ℤ) :
    allocatedResidueSpatialWindowWeight B U b S x X hM selection hx modulus H hW mesh r v =
      allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r v := by
  unfold allocatedResidueSpatialWindowWeight
  split_ifs with hv
  · rfl
  · symm
    apply allocatedResidueSpatialKernel_zero_outside B U b S x X hM selection hx modulus H hW mesh
      hbudget hH hmesh r v
    exact fun h => hv (spatialWindow_radius_mono H (fun t => (hH t).le) hmargin h)

theorem allocatedResidueSpatialKernel_shift_global
    (Q : ℝ≥0) (hQ : 1 ≤ Q) (hratio : (1 + W) / (S.value : ℝ) ≤ Q)
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hperiod : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun g => (0 : ℤ) + (x g none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    (hH : ∀ t, 0 < H t) (hmesh : 0 < mesh) {ε : ℝ} (hε : 0 ≤ ε)
    (hmargin : (3 + 2 * mesh) + 2 * ε ≤ 4)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus)
    (shift : X → (Unit ⊕ Fin dim) → ℤ)
    (hshift : ∀ t, shift t ∈ integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ))
    (hsize : ∀ t, ‖fun i => (shift t i : ℝ) / H t‖ ≤ ε) :
    ∀ v, ‖allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r (v + shift) -
      allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r v‖ ≤
      Fintype.card X *
        ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (8 * mesh + ε)) *
        (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
          anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X := by
  have hroot (g) : |((x g none : ℤ) : ℝ)| ≤ 1 + W := by
    have h := (Finset.single_le_sum (fun j _ => abs_nonneg (((x j none : ℤ) : ℝ)))
      (Finset.mem_univ g)).trans (allocatedKernel_coefficient_sum B U b S x hbudget none)
    linarith
  have hs : shift ∈ spatialWindow H (2 * ε) := by
    apply spatialWindow_of_coordinate_bound H (fun t => (hH t).le) hε shift
    intro t i
    have h := (norm_le_pi_norm (fun i => (shift t i : ℝ) / H t) i).trans (hsize t)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hH t)] at h
    have hd := (div_le_iff₀ (hH t)).mp h
    simpa only [mul_comm] using hd
  have hκ : 0 ≤ 1 / (M : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg M)
  have hLip := anisotropicSpatialDensityLip_nonneg selection hκ
  have hCap := anisotropicSpatialDensityCap_nonneg selection hκ
  have hE : 0 ≤ Fintype.card X *
      ((modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
        (anisotropicSpatialDensityLip selection (1 / (M : ℝ)) * Q) * (8 * mesh + ε)) *
      (1 + (modulus : ℝ)^Fintype.card (Unit ⊕ Fin dim) *
        anisotropicSpatialDensityCap selection (1 / (M : ℝ)))^Fintype.card X := by positivity
  apply spatialWeight_shift_global H (fun t => (hH t).le)
    (allocatedResidueSpatialKernel B U b S x X hM selection hx modulus H hW mesh r)
    (by positivity : 0 ≤ 2 * ε) hE hmargin
    (allocatedResidueSpatialKernel_zero_outside B U b S x X hM selection hx modulus H hW mesh hbudget hH hmesh r)
    shift hs
  intro v hv hvs
  exact allocatedResidueSpatialKernel_shift B U b S x X hM selection hx modulus H hW mesh
    Q hQ hratio hroot hperiod hH hmesh hε r v shift hshift hsize hv hvs

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)

variable (X : Type*) [Fintype X] {M : ℕ} (hM : 0 < M) (selection : Fin dim ↪ G)
variable (hx : GoodScalarKernelTuple selection (1 / (M : ℝ)) M x)
variable (modulus : ℕ) [NeZero modulus] (H : X → ℝ) {W : ℝ} (hW : 0 ≤ W) (mesh : ℝ)

omit [NeZero modulus] in
theorem allocatedSpatialExpansionCoefficient_term_zero_outside
    (hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (hH : ∀ z, 0 < H z) (hmesh : 0 < mesh) (hmargin : 3 + 2 * mesh ≤ 4)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin dim) → ZMod modulus)
    (t : X → SpatialSiteLabel (Fin dim) modulus 4 mesh)
    (hc : allocatedSpatialExpansionCoefficient B U b S x X hM selection hx modulus hW mesh r t ≠ 0)
    (v : X → (Unit ⊕ Fin dim) → ℤ) (hv : v ∉ spatialWindow H 4) :
    (∏ i, vectorResidueSiteWeight 4 mesh H (fun z => (t z).1 i) (fun z => (t z).2 i)
      (fun z => spatialStar (v z) i)) = 0 := by
  have hcoords : ¬ ∀ z i, |((spatialStar (v z) i : ℤ) : ℝ) / H z| ≤ 4 :=
    fun h => hv ((mem_spatialWindow_scaled_iff H hH 4 v).2 h)
  push Not at hcoords
  obtain ⟨z, i, hi⟩ := hcoords
  let root := fun g => (0 : ℤ) + (x g none : ℤ)
  let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x root
    (one_div_pos.mpr (Nat.cast_pos.mpr hM)) hx
  have hroot : (∑ g, |(root g : ℝ)|) ≤ W := by
    simpa only [root, zero_add] using allocatedKernel_coefficient_sum B U b S x hbudget none
  have hD : ∀ i, (∑ g, |(scalarCubeDifferenceMatrix x i g : ℝ)|) ≤ 1 + W := by
    intro i
    have h := allocatedKernel_coefficient_sum B U b S x hbudget (some i)
    change (∑ g, |((x g (some i) : ℤ) : ℝ)|) ≤ 1 + W
    linarith only [h]
  let f := canonicalSpatialSiteDensity selection root (scalarCubeDifferenceMatrix x) hp W S.value
    hW (Nat.cast_pos.mpr S.positive)
  let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection
  let Bextra := Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)
    (liftResidueMatrix (principalSpatialResidueColumns modulus (fun _ => (0 : ℤ)) id r))
  have hcz : spatialSiteCoefficient A Bextra modulus f 4 mesh (t z) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hc) z (Finset.mem_univ z)
  have hz := spatialSiteTerm_zero_outside A Bextra modulus f (H z) 4 mesh 3 hmesh
    (canonicalSpatialSiteDensity_zero_outside selection root (scalarCubeDifferenceMatrix x)
      hp hW (Nat.cast_pos.mpr S.positive) hroot hD) (t z) (v z) ⟨i, hmargin.trans_lt hi⟩
  simp only [vectorResidueSiteWeight]
  rw [Finset.prod_comm]
  exact Finset.prod_eq_zero (Finset.mem_univ z) ((mul_eq_zero.mp hz).resolve_left hcz)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedActualNormalizedTupleStatement
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_reference_density_family (m q : ℕ) :
    ∃ A T : ℕ, 2 ≤ A ∧ 2 ≤ T ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    ∃ g : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S) →
        EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
      (∀ y, Continuous (g y)) ∧ (∀ y z, g y z ∈ Set.Icc (0 : ℝ) cap) ∧
      (∀ y, Integrable (g y) ξ) ∧ (∀ y, (∫ z, g y z ∂ξ) = 1) ∧
      (∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U (allocatedPhysicalCubeRoot B U b S c x y)
          (allocatedPhysicalCubeDirections B U b S x y)
          (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))) =
            realDensityMeasure ξ (g y)) ∧
      ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P) (y),
        (∀ {δ : ℝ} (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P),
        let Q := allocatedJetFourierBudget m q A P
        ∃ (Index : Type) (inst : Fintype Index), letI := inst
        ∃ (frequency : Index → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ),
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ Real.exp Q) ∧
          (∑ a, ‖coeff a‖) ≤ Real.exp Q ∧
          ∀ z : CoefficientTorus (K := Fin q) U,
            ‖(g y (standardPhysicalJetMap U z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ) ∧
        ∀ {X : Type*} [Fintype X] [DecidableEq X]
          {Pmass : ℝ} (_hQ : allocatedJetFourierBudget m q A P ≤ Pmass)
          (_hX : (Fintype.card X : ℝ) ≤ Pmass)
          (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ Pmass)
          (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
          (hm : ∀ j e, coefficients (p j) e ∈ U j)
          (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
          {Rrank W τ ξ₀ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : ξ₀ ≤ 1) (_hρ : 0 < ρ)
          (_hτP : 1 / τ ≤ Real.exp Pmass) (_hstride : ∀ t, (stride t : ℝ) ≤ Real.exp Pmass)
          (_hsize : ∀ t, Real.exp ((Pmass + T) ^ T) ≤ (N t : ℝ))
          (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j))
          (_hRank : Real.exp ((Pmass + T) ^ T) ≤ Rrank)
          (_hspatial : ∀ t, 8 * (1 + W) * (stride t : ℝ) * ρ ≤ (ξ₀ * τ) * (N t : ℝ))
          (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
          (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
            (2 * allocatedPhysicalEntryBudget B U b S c)) ≤ ρ)
          (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))
          (base : X → ℤ)
          (residue : ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride),
          let H := trimmedSpatialRootScale τ N stride
          (∑ v ∈ spatialWindow H 4, g y (physicalCubeEuclideanSample U d p hm
              (physicalResidueReconstruction (allocatedPhysicalCubeRoot B U b S c x y₀)
                (allocatedPhysicalCubeDirections B U b S x y₀) base
                (boundedColumnResidueRepresentative stride residue) stride v))) ≤
            (4 * (30 / smoothProbabilityProfile 0) ^ Fintype.card (Option (Fin q) × X)) *
              (∏ t, ∏ _i : Unit ⊕ Fin q, H t) := by
  obtain ⟨A, T, hA, hT, hsource⟩ := exists_allocated_reference_jet_mass m q
  refine ⟨A, T, hA, hT, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  obtain ⟨d, hd, hdb, hsource⟩ := hsource B U b S c x hP hG hc hL hperiod
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap cover ξ
  choose g hgc hgb hgi hgm hglaw hdata using
    fun y => hsource y hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, ?_⟩
  intro hm hK hRP hσP hcount hI hn hJ hAP hCP hVP y
  exact hdata y hm hK hRP hσP hcount hI hn hJ hAP hCP hVP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def allocatedActualTupleStatement (m dim : ℕ) (keepProjection : Bool := false) : Prop :=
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
      )

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedActualTupleComparison (m dim : ℕ) : allocatedActualTupleStatement m dim := by
  unfold allocatedActualTupleStatement
  classical
  obtain ⟨A, Amass, hA, hAmass, hfamily⟩ := exists_allocated_reference_density_family m dim
  refine ⟨A, Amass, hA, hAmass, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hfamily⟩ := hfamily B U b S (fun _ => 0) x hP hG
    (fun _ => by simpa only [Int.cast_zero, abs_zero] using (Real.exp_pos P).le) hL hx.2
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  let _ := coefficientTorus_compact_of_lattice (K := LayerSamplerVariables G I n B) U
  have hsmall₀ := allocatedPhysicalChartRadius_density_small (G := G) B (Fin dim) Cinv R
    hCinv (fun j => (hR j).le) hsmall
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hdata⟩ :=
    hfamily hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall₀ μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, ?_⟩
  intro hm₀ hK hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ Pmass hQ hX hXdim
    poly hpoly hmem N stride hs Rrank W τ ξ₀ ρ C₀ δ mesh Z hW hτ hξ hξ1 hρ
    hτP hstride hsize hrank hRank hspatial hρ8 hρshift hbudget hC₀ hLC hWC hmeshSize hδ
    hρmove hmesh hZ base cells hmass test htest Kcov _ bW Pc E T η hPc hE hT hη hη1
    hMP hRupper hRi hσi hcountc hηE hstridec hlarge
  have hN (t : X) : 0 < N t := by
    exact_mod_cast (Real.exp_pos _).trans_le (hsize t)
  have hcomparison := allocatedGoodKernel_original_mass_tuple_density B U b hR hσ S x rows X
    hM selection hx (by simpa only [Fintype.card_fin] using hdim)
    (fun _ => Subtype.val_injective) (fun _ z => z.property) hσ1 hPc hE hT hη hη1
    hMP hRupper hRi hσi hcountc hηE hlarge
  unfold allocatedMassTupleStatement at hcomparison
  obtain ⟨modulus, hmodulus, hrest⟩ := hcomparison
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hstrideData⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ :=
    hstrideData stride hs hstridec
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod, s, hsA, hi,
    hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  have hcap : 0 ≤ cap := pow_nonneg (NNReal.coe_nonneg _) _
  unfold allocatedRefinedTupleMassEstimate
  exact hcompare hb o Cinv hCinv hchart hsmall bW d μ ν g hgc
    (fun y z => (hgb y z).1) hglaw N hN hW hτ hρ hbudget hC₀ hLC hWC hξ hξ1
    hspatial hmeshSize hρ8 hδ hρshift hρmove hmesh base cells hmass
    (physicalCubeEuclideanSample U d poly hmem) test htest hcap hZ
    (fun y v => (hgb y (physicalCubeEuclideanSample U d poly hmem v)).2)
    (fun y y₀ a => (hdata hm₀ hK hRP hσP hcount hI hn hJ hAP hCP hVP y).2
      hQ hX hXdim poly hpoly hmem N stride hs hW hτ hξ1 hρ hτP hstride hsize hrank hRank
      hspatial hρ8 hρshift y₀ base a)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem allocatedActualTupleComparison_withProjection (m dim : ℕ) : allocatedActualTupleStatement m dim true := by
  unfold allocatedActualTupleStatement
  classical
  obtain ⟨A, Amass, hA, hAmass, hfamily⟩ := exists_allocated_projected_density_family m dim
  refine ⟨A, Amass, hA, hAmass, ?_⟩
  intro G _ _ I _ _ n B _ _ J _ U b R σ S x P hP hG hL M hM selection hx hdim
  obtain ⟨d, hd, hdb, hfamily⟩ := hfamily B U b S (fun _ => 0) x hP hG
    (fun _ => by simpa only [Int.cast_zero, abs_zero] using (Real.exp_pos P).le) hL hx.2
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨d, hd, hdb, ?_⟩
  intro _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    O rows density cap cover ξ
  let _ := coefficientTorus_compact_of_lattice (K := LayerSamplerVariables G I n B) U
  have hsmall₀ := allocatedPhysicalChartRadius_density_small (G := G) B (Fin dim) Cinv R
    hCinv (fun j => (hR j).le) hsmall
  obtain ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, hdata⟩ :=
    hfamily hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall₀ μ ν
  refine ⟨g, hgc, hgb, hgi, hgm, hglaw, hprojection, ?_⟩
  intro hm₀ hK hRP hσP hcount hI hn hJ hAP hCP hVP X _ _ Pmass hQ hX hXdim
    poly hpoly hmem N stride hs Rrank W τ ξ₀ ρ C₀ δ mesh Z hW hτ hξ hξ1 hρ
    hτP hstride hsize hrank hRank hspatial hρ8 hρshift hbudget hC₀ hLC hWC hmeshSize hδ
    hρmove hmesh hZ base cells hmass test htest Kcov _ bW Pc E T η hPc hE hT hη hη1
    hMP hRupper hRi hσi hcountc hηE hstridec hlarge
  have hN (t : X) : 0 < N t := by
    exact_mod_cast (Real.exp_pos _).trans_le (hsize t)
  have hcomparison := allocatedGoodKernel_original_mass_tuple_density B U b hR hσ S x rows X
    hM selection hx (by simpa only [Fintype.card_fin] using hdim)
    (fun _ => Subtype.val_injective) (fun _ z => z.property) hσ1 hPc hE hT hη hη1
    hMP hRupper hRi hσi hcountc hηE hlarge
  unfold allocatedMassTupleStatement at hcomparison
  obtain ⟨modulus, hmodulus, hrest⟩ := hcomparison
  let : NeZero modulus := ⟨hmodulus.ne'⟩
  obtain ⟨hmod, hspatialPeriod, hperiod, s, hsA, hi, hstrideData⟩ := hrest
  obtain ⟨hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, hcompare⟩ :=
    hstrideData stride hs hstridec
  let : NeZero (residueRefinedPeriod modulus stride) := ⟨hRefined.ne'⟩
  refine ⟨hN, modulus, hmodulus, hmod, hspatialPeriod, hperiod, s, hsA, hi,
    hRefined, hdiv, hbound, hlengths, reference, residue, href, hr, ?_⟩
  have hcap : 0 ≤ cap := pow_nonneg (NNReal.coe_nonneg _) _
  unfold allocatedRefinedTupleMassEstimate
  exact hcompare hb o Cinv hCinv hchart hsmall bW d μ ν g hgc
    (fun y z => (hgb y z).1) hglaw N hN hW hτ hρ hbudget hC₀ hLC hWC hξ hξ1
    hspatial hmeshSize hρ8 hδ hρshift hρmove hmesh base cells hmass
    (physicalCubeEuclideanSample U d poly hmem) test htest hcap hZ
    (fun y v => (hgb y (physicalCubeEuclideanSample U d poly hmem v)).2)
    (fun y y₀ a => (hdata hm₀ hK hRP hσP hcount hI hn hJ hAP hCP hVP y).2
      hQ hX hXdim poly hpoly hmem N stride hs hW hτ hξ1 hρ hτP hstride hsize hrank hRank
      hspatial hρ8 hρshift y₀ base a)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

universe uX

def allocatedActualNormalizedTupleStatement (m dim : ℕ) (keepProjection : Bool := false) : Prop :=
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
        {D : ℝ} (_hD : D ≤ Real.exp p)
        {Perr Pmass : ℝ} (_hPerr : P ≤ Perr)
        (_hAccuracy : allocatedCoefficientAccuracyLog m p (Etarget + 1) ≤ Perr)
        (_hQ : allocatedScalarSamplingBudget m dim A P Perr ≤ Pmass)
        (_hnormdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Pmass)
        (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (_hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
        (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
        (N stride : X → ℕ) (_hs : ∀ t, 0 < stride t)
        {Rrank W τ ξ₀ ρ C₀ δ mesh : ℝ}
        (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ₀) (_hξ1 : ξ₀ ≤ 1) (_hρ : 0 < ρ)
        (_hWScale : W ≤ D * S.value) (_hWP : W ≤ Real.exp Pmass)
        (_hξP : ξ₀⁻¹ ≤ Real.exp Pmass)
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
        (_hmesh : 0 < mesh) (base : X → ℤ)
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
          (allocatedCoefficientAccuracyLog m p (Etarget + 1))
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
        allocatedRefinedTupleScalarEstimate B U b hR hσ S x rows X hM selection hx modulus s hA
          stride reference residue hb o bW d g N hN hW hτ hξ C₀ ρ δ mesh base cells hmass
          (physicalCubeEuclideanSample U d poly hmem) test cap Z (Z * Real.exp (-Etarget))
      )

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BufferedCoordinateProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {D : Type*} [Fintype D] (P : D → Prop) [DecidablePred P]
variable (r : ℝ≥0) (hr : 0 < r) (f : (D → ℝ) → ℂ)

noncomputable def bufferedCoordinateProjection (z : D → ℝ) : ℂ :=
  (normalizedCoordinateCutoff D r hr z : ℂ) * f (coordinateZeroProjection P z)

theorem bufferedCoordinateProjection_norm_le (hf : ∀ z, ‖f z‖ ≤ 1) (z : D → ℝ) :
    ‖bufferedCoordinateProjection P r hr f z‖ ≤ 1 := by
  have hc := (normalizedCoordinateCutoff_spec D r hr).2.2.1 z
  rw [bufferedCoordinateProjection, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hc.1]
  exact (mul_le_mul hc.2 (hf _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem bufferedCoordinateProjection_lipschitz {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    LipschitzWith (L + Fintype.card D * normalizedSiteCutoffBound / (2 * r))
      (bufferedCoordinateProjection P r hr f) := by
  have hc := normalizedCoordinateCutoff_spec D r hr
  have hcLip : LipschitzWith (Fintype.card D * normalizedSiteCutoffBound / (2 * r))
      (fun z => (normalizedCoordinateCutoff D r hr z : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Complex.isometry_ofReal.dist_eq]
    exact hc.2.2.2.2.2.dist_le_mul z w
  have hc1 (z : D → ℝ) : ‖(normalizedCoordinateCutoff D r hr z : ℂ)‖ ≤ (1 : ℝ≥0) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.2.2.1 z).1]
    exact (hc.2.2.1 z).2
  have h := lipschitz_mul_of_bounds _ _ hcLip (hf.comp (coordinateZeroProjection_lipschitz P))
    (Bf := 1) (Bg := 1) hc1 (fun z => hf1 (coordinateZeroProjection P z))
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [bufferedCoordinateProjection, Function.comp_def, one_mul, mul_one] using h.dist_le_mul z w

theorem bufferedCoordinateProjection_hasCompactSupport :
    HasCompactSupport (bufferedCoordinateProjection P r hr f) := by
  have hc : HasCompactSupport (fun z => (normalizedCoordinateCutoff D r hr z : ℂ)) :=
    (normalizedCoordinateCutoff_spec D r hr).2.1.comp_left Complex.ofReal_zero
  exact hc.mul_right

theorem bufferedCoordinateProjection_eq (z : D → ℝ) (hz : ∀ d, |z d| ≤ (r : ℝ)) :
    bufferedCoordinateProjection P r hr f z = f (coordinateZeroProjection P z) := by
  rw [bufferedCoordinateProjection, (normalizedCoordinateCutoff_spec D r hr).2.2.2.1 z hz,
    Complex.ofReal_one, one_mul]

theorem bufferedCoordinateProjection_nonzero_box (z : D → ℝ)
    (hz : bufferedCoordinateProjection P r hr f z ≠ 0) : ∀ d, |z d| ≤ 2 * (r : ℝ) := by
  apply (normalizedCoordinateCutoff_spec D r hr).2.2.2.2.1 z
  intro hc
  apply hz
  rw [bufferedCoordinateProjection, hc, Complex.ofReal_zero, zero_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFullSiteRadius
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def allocatedSiteRootAllowance (α : Type*) [Fintype α] (m : ℕ) : ℝ :=
  1 + (2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (m + 1) + idealSiteEnvelopeRadius α m

theorem allocatedSiteRootAllowance_one_le (α : Type*) [Fintype α] (m : ℕ) :
    1 ≤ allocatedSiteRootAllowance α m := by
  have h := (idealSiteEnvelopeRadius_pos α m).le
  unfold allocatedSiteRootAllowance
  have hp : 0 ≤ (2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (m + 1) := by positivity
  linarith

theorem allocatedSiteRootAllowance_le_exp (α : Type*) [Fintype α] (m : ℕ) :
    allocatedSiteRootAllowance α m ≤ Real.exp (((2 * m : ℕ) + 5) * (Fintype.card α : ℝ) + 5) := by
  let q : ℝ := Fintype.card α
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ Fintype.card α ≤ Real.exp q := by
    calc
      _ ≤ (Real.exp 1) ^ Fintype.card α := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; simp only [mul_one]; rfl
  have hmain : (2 : ℝ) ^ Fintype.card α * (q + 1) ^ (m + 1) ≤ Real.exp (((m : ℝ) + 2) * q) := by
    calc
      _ ≤ Real.exp q * (Real.exp q) ^ (m + 1) :=
        mul_le_mul hp (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp q) _)
          (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  let L : ℝ := ((m : ℝ) + 2) * q + (((m : ℝ) + 3) * q + 3)
  have hmainL : ((m : ℝ) + 2) * q ≤ L := by
    dsimp [L]
    have h : 0 ≤ ((m : ℝ) + 3) * q := by positivity
    linarith
  have henvL : ((m : ℝ) + 3) * q + 3 ≤ L := by
    dsimp [L]
    have h : 0 ≤ ((m : ℝ) + 2) * q := by positivity
    linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have henv := (idealSiteEnvelopeRadius_le_exp α m).trans (Real.exp_le_exp.mpr henvL)
  have hunit : 1 ≤ Real.exp L := Real.one_le_exp_iff.mpr hL
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ 3 * Real.exp L := by
      unfold allocatedSiteRootAllowance
      have hm := hmain.trans (Real.exp_le_exp.mpr hmainL)
      change 1 + (2 : ℝ) ^ Fintype.card α * (q + 1) ^ (m + 1) + idealSiteEnvelopeRadius α m ≤ _
      linarith
    _ ≤ Real.exp 2 * Real.exp L := mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [L, q]; push_cast; ring

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (α : Type*) [Fintype α]

theorem allocatedSiteJetSize_root_allowance (j : Fin m) :
    (Fintype.card (BoundedBooleanJet α (j.val + 1)) : ℝ) * allocatedSiteJetSize (G := G) B α j ≤
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * (allocatedSiteRootAllowance α m + Fintype.card α) ^ (j.val + 1)) := by
  let N : ℝ := Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
  let H := allocatedSiteRootAllowance α m
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr
      ⟨constantCoefficientSlot (LayerSamplerVariables G I n B) (j.val + 1)⟩)
  have hH : 1 ≤ H := allocatedSiteRootAllowance_one_le α m
  have hcount : (Fintype.card (BoundedBooleanJet α (j.val + 1)) : ℝ) ≤ (2 : ℝ) ^ Fintype.card α := by
    exact_mod_cast (show Fintype.card (BoundedBooleanJet α (j.val + 1)) ≤ 2 ^ Fintype.card α from by
      simpa using Fintype.card_le_of_injective (fun r : BoundedBooleanJet α (j.val + 1) => r.val) Subtype.val_injective)
  have hpow : ((Fintype.card α : ℝ) + 1) ^ (j.val + 1) ≤ ((Fintype.card α : ℝ) + 1) ^ (m + 1) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])
      (Nat.succ_le_succ (Nat.le_of_lt j.isLt))
  have hsize : allocatedSiteJetSize (G := G) B α j ≤ N * H := by
    have he := (idealSiteEnvelopeRadius_pos α m).le
    have hm := mul_le_mul_of_nonneg_left hpow
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Fintype.card α))
    dsimp only [allocatedSiteJetSize, H, allocatedSiteRootAllowance]
    change N * _ + _ ≤ N * _
    nlinarith [mul_le_mul_of_nonneg_left hm (zero_le_one.trans hN), mul_le_mul_of_nonneg_right hN he]
  have hbase : 1 ≤ H + Fintype.card α := hH.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hHpow : H ≤ (H + Fintype.card α) ^ (j.val + 1) := by
    rw [pow_succ]
    have hp : (1 : ℝ) ≤ (H + Fintype.card α) ^ j.val := one_le_pow₀ hbase
    calc
      H ≤ H + Fintype.card α := le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = 1 * (H + Fintype.card α) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (zero_le_one.trans hbase)
  calc
    _ ≤ (2 : ℝ) ^ Fintype.card α * (N * H) :=
      mul_le_mul hcount hsize (allocatedSiteJetSize_nonneg B α j) (by positivity)
    _ ≤ (2 : ℝ) ^ Fintype.card α * (N * (H + Fintype.card α) ^ (j.val + 1)) := by gcongr
    _ = _ := by ring

theorem allocatedSiteChartRadius_budget (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    {R : Fin m → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hsmall : ∀ j, R j ≤ allocatedPhysicalChartRadius (G := G) B α C (allocatedSiteRootAllowance α m) j)
    (j : Fin m) :
    (Fintype.card (BoundedBooleanJet α (j.val + 1)) : ℝ) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * (allocatedSiteJetSize (G := G) B α j * R j))) ≤ 1 / 4 := by
  have hb := allocatedPhysicalChartRadius_bound (G := G) B α C hC
    (allocatedSiteRootAllowance_one_le α m) hR hsmall (allocatedSiteRootAllowance_one_le α m) le_rfl j
  have hw : 0 ≤ C j * (((Fintype.card (I j) : ℝ) + 1) * R j) :=
    (mul_nonneg (hC j) (mul_nonneg (by positivity) (hR j)))
  have hf := mul_le_mul_of_nonneg_right (allocatedSiteJetSize_root_allowance (G := G) B α j) hw
  calc
    _ = (Fintype.card (BoundedBooleanJet α (j.val + 1)) * allocatedSiteJetSize (G := G) B α j) *
      (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) := by ring
    _ ≤ _ := hf
    _ ≤ 1 / 4 := hb

theorem allocatedSiteChartRadius_le_original (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (j : Fin m) :
    allocatedPhysicalChartRadius (G := G) B α C (allocatedSiteRootAllowance α m) j ≤
      allocatedPhysicalChartRadius (G := G) B α C 1 j := by
  have hH := allocatedSiteRootAllowance_one_le α m
  have hCj := hC j
  unfold allocatedPhysicalChartRadius
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem allocatedSiteChartRadius_inv_le_exp (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    {P : ℝ} (hP : 0 ≤ P)
    (hallow : ((2 * m : ℕ) + 5) * (Fintype.card α : ℝ) + 5 ≤ P)
    (hCP : ∀ j, C j ≤ Real.exp P)
    (hNP : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Real.exp P)
    (hIP : ∀ j, (Fintype.card (I j) : ℝ) ≤ Real.exp P) (j : Fin m) :
    (allocatedPhysicalChartRadius (G := G) B α C (allocatedSiteRootAllowance α m) j)⁻¹ ≤
      Real.exp (3 * (P + 1) + Fintype.card α + 2 +
        (j.val + 1 : ℕ) * (P + Fintype.card α + 1)) :=
  allocatedPhysicalChartRadius_inv_le_exp B α C hC (allocatedSiteRootAllowance_one_le α m) hP
    ((allocatedSiteRootAllowance_le_exp α m).trans (Real.exp_le_exp.mpr hallow)) hCP hNP hIP j

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (α : Type*) [Fintype α]

theorem allocatedSiteJetSize_le_allowance (j : Fin m) :
    allocatedSiteJetSize (G := G) B α j ≤
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        allocatedSiteRootAllowance α m := by
  let N : ℝ := Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr
      ⟨constantCoefficientSlot (LayerSamplerVariables G I n B) (j.val + 1)⟩)
  have hpow : ((Fintype.card α : ℝ) + 1) ^ (j.val + 1) ≤
      ((Fintype.card α : ℝ) + 1) ^ (m + 1) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])
      (Nat.succ_le_succ (Nat.le_of_lt j.isLt))
  have he := (idealSiteEnvelopeRadius_pos α m).le
  have hm := mul_le_mul_of_nonneg_left hpow
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Fintype.card α))
  unfold allocatedSiteJetSize allocatedSiteRootAllowance
  change N * _ + _ ≤ N * _
  nlinarith [mul_le_mul_of_nonneg_left hm (zero_le_one.trans hN),
    mul_le_mul_of_nonneg_right hN he]

noncomputable def allocatedFullSiteRadius : ℝ≥0 :=
  ⟨1 + (2 : ℝ) ^ Fintype.card α * ∑ j : Fin m, allocatedSiteJetSize (G := G) B α j,
    add_nonneg zero_le_one (mul_nonneg (pow_nonneg (by norm_num) _)
      (Finset.sum_nonneg (fun j _ => allocatedSiteJetSize_nonneg B α j)))⟩

theorem allocatedFullSiteRadius_one_le : 1 ≤ allocatedFullSiteRadius (G := G) B α := by
  change (1 : ℝ) ≤ 1 + (2 : ℝ) ^ Fintype.card α * ∑ j : Fin m, allocatedSiteJetSize (G := G) B α j
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (by norm_num) _)
    (Finset.sum_nonneg (fun j _ => allocatedSiteJetSize_nonneg B α j)))

theorem allocatedFullSiteRadius_pos : 0 < allocatedFullSiteRadius (G := G) B α :=
  zero_lt_one.trans_le (allocatedFullSiteRadius_one_le B α)

theorem allocatedFullSiteRadius_dominates (j : Fin m) :
    (2 : ℝ) ^ Fintype.card α * allocatedSiteJetSize (G := G) B α j ≤
      allocatedFullSiteRadius (G := G) B α := by
  have h := Finset.single_le_sum (fun k _ => allocatedSiteJetSize_nonneg (G := G) B α k)
    (Finset.mem_univ j)
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num) _)).trans
    (le_add_of_nonneg_left zero_le_one)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedMaskedProfileCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "reference" => allocatedLongJetReference B U b S O
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := O) a)

variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)] (d : ℕ) [NeZero d]

local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

theorem allocatedLongProfileDensity_deck_bound
    (A Cf : ℝ≥0)
    (hA : ∀ (z : AllocatedLongJetRows B U b S O) (r : ∀ j, O j → Q j → ZMod d),
      |∏ a, allocatedLongJetMask B U b S x rows modulus residue a (z a)| *
        coefficientDeckJetDensity root dirs rows d r ≤ A)
    (f : (output → ℝ) → ℝ) (hf : ∀ w, |f w| ≤ Cf)
    (z : AllocatedLongJetRows B U b S O) (r : ∀ j, O j → Q j → ZMod d) :
    coefficientDeckJetDensity root dirs rows d r *
      |allocatedLongProfileDensity B U b S x rows modulus residue f z| ≤
        ((A * Cf : ℝ≥0) : ℝ) / scale := by
  have hs : 0 < scale := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U b S a)
  rw [allocatedLongProfileDensity, abs_div, abs_mul, abs_of_pos hs]
  calc
    _ = ((|∏ a, allocatedLongJetMask B U b S x rows modulus residue a (z a)| *
        coefficientDeckJetDensity root dirs rows d r) *
        |f (allocatedLongJetRealCoordinates B U b S z)|) / scale := by ring
    _ ≤ ((A : ℝ) * Cf) / scale := div_le_div_of_nonneg_right
      (mul_le_mul (hA z r) (hf _) (abs_nonneg _) A.coe_nonneg) hs.le
    _ = _ := rfl

theorem allocatedLongProfileDensity_period_bound
    (period : ℕ) [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C Cf : ℝ≥0) (hC : 1 ≤ (C : ℝ))
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ≤ C)
    (f : (output → ℝ) → ℝ) (hf : ∀ w, |f w| ≤ Cf)
    (z : AllocatedLongJetRows B U b S O) (r : ∀ j, O j → Q j → ZMod d) :
    coefficientDeckJetDensity root dirs rows d r *
      |allocatedLongProfileDensity B U b S x rows modulus residue f z| ≤
      (((Real.toNNReal (coefficientDeckPeriodCap O Q period) *
        C ^ Fintype.card (LayerSamplerAxis I n) * Cf : ℝ≥0) : ℝ)) / scale := by
  apply allocatedLongProfileDensity_deck_bound B U b S x rows modulus residue u v d
    (Real.toNNReal (coefficientDeckPeriodCap O Q period) * C ^ Fintype.card (LayerSamplerAxis I n))
    Cf ?_ f hf z r
  intro w s
  have hp (j) : integerScalarLattice (O j) (period : ℤ) ≤
      (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).mulVecLin.range := by
    rw [← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j]
    exact (hperiod j).trans (allocatedPartitionedJetMatrix_kernel_range_le B U b S x u v rows j)
  have hd := coefficientDeckJetDensity_period_bound root dirs rows d period hp s
  have hmask := allocatedLongJetMask_product_bound B U b S x rows modulus residue hC hm w
  simp only [NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal _ (coefficientDeckPeriodCap_nonneg O Q period)]
  exact (mul_le_mul hmask hd (coefficientDeckJetDensity_nonneg root dirs rows d s)
    (pow_nonneg C.coe_nonneg _)).trans_eq (mul_comm _ _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedFullSiteRadiusBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (α : Type*) [Fintype α]

theorem allocatedFullSiteRadius_le_exp {P : ℝ} (hP : 0 ≤ P)
    (hm : (m : ℝ) ≤ Real.exp P) (hq : (Fintype.card α : ℝ) ≤ P)
    (hH : allocatedSiteRootAllowance α m ≤ Real.exp P)
    (hN : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Real.exp P) :
    (allocatedFullSiteRadius (G := G) B α : ℝ) ≤ Real.exp (4 * P + 1) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ Fintype.card α ≤ Real.exp P := by
    calc
      _ ≤ (Real.exp 1) ^ Fintype.card α := pow_le_pow_left₀ (by norm_num) htwo _
      _ = Real.exp (Fintype.card α : ℝ) := by rw [← Real.exp_nat_mul]; simp only [mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr hq
  have hj (j : Fin m) : allocatedSiteJetSize (G := G) B α j ≤ Real.exp (2 * P) := by
    calc
      _ ≤ _ := allocatedSiteJetSize_le_allowance B α j
      _ ≤ Real.exp P * Real.exp P := mul_le_mul (hN j) hH
        (zero_le_one.trans (allocatedSiteRootAllowance_one_le α m)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hs : (∑ j : Fin m, allocatedSiteJetSize (G := G) B α j) ≤ Real.exp (3 * P) := by
    calc
      _ ≤ ∑ _j : Fin m, Real.exp (2 * P) := Finset.sum_le_sum (fun j _ => hj j)
      _ = (m : ℝ) * Real.exp (2 * P) := by simp
      _ ≤ Real.exp P * Real.exp (2 * P) := mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmultip : (2 : ℝ) ^ Fintype.card α * ∑ j : Fin m, allocatedSiteJetSize (G := G) B α j ≤
      Real.exp (4 * P) := by
    calc
      _ ≤ Real.exp P * Real.exp (3 * P) := mul_le_mul hp hs
        (Finset.sum_nonneg (fun j _ => allocatedSiteJetSize_nonneg B α j)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hunit : 1 ≤ Real.exp (4 * P) := Real.one_le_exp_iff.mpr (by positivity)
  change 1 + _ ≤ _
  calc
    _ ≤ Real.exp (4 * P) + Real.exp (4 * P) := add_le_add hunit hmultip
    _ = 2 * Real.exp (4 * P) := by ring
    _ ≤ Real.exp 1 * Real.exp (4 * P) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem allocatedFullSiteRadius_buffered_lipschitz
    (p : LayerSamplerAxis I n → Prop) [DecidablePred p]
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    LipschitzWith (L + Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound)
      (bufferedCoordinateProjection p (allocatedFullSiteRadius (G := G) B α)
        (allocatedFullSiteRadius_pos B α) f) := by
  apply (bufferedCoordinateProjection_lipschitz p _ (allocatedFullSiteRadius_pos B α) f hf hf1).weaken
  apply add_le_add le_rfl
  have hden : (1 : ℝ≥0) ≤ 2 * allocatedFullSiteRadius (G := G) B α := by
    nlinarith [allocatedFullSiteRadius_one_le (G := G) B α]
  apply (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr
  exact le_mul_of_one_le_right (by positivity) hden

end Erdos3.VectorPolynomial

end

end OAI
end

